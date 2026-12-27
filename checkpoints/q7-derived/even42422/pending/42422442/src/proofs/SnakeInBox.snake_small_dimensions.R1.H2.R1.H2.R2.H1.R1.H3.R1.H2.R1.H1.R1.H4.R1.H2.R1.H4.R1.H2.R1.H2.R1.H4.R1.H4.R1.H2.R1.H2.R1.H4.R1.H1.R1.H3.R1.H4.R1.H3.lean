import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s40149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660831105059) (lf 1130533258909286422) (lf 57349)) (node (lf 129754989961386) (lf 10939662432) (lf 1153055656032239652) (lf 129754989961386)) (node (lf 65427317907527) (lf 810740296735686696) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975260727) (lf 864791190456238134) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1215988393071165446) (lf 107212987695134) (lf 891820488761327684) (lf 1215988393071165446)) (node (lf 100617327796375) (lf 783712101901647900) (lf 9076870070726705397868) (lf 100617327796375)) (node (lf 6510338135) (lf 783720898799976492) (lf 6510338135) (lf 6510338135)) (node (lf 141304224653533) (lf 1135012667535917120) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286299) (lf 95668450951214) (lf 1130538762775740532) (lf 1286299)) (node (lf 4094074909) (lf 1144000075715706908) (lf 4094074909) (lf 4094074909)) (node (lf 7986815079) (lf 1144008871808598060) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 1135024762163822678) (lf 3440927) (lf 3440927))) (node (node (lf 127005875364007) (lf 963875879145439267) (lf 135247849455630) (lf 127005875364007)) (node (lf 47833655336967) (lf 864777995511398430) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129856929839) (lf 1116988373153480750) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424599) (lf 118757658394636) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 864780749122306076) (lf 1130522264732368932) (lf 1597587)) (node (lf 130854635823270) (lf 1135043458626453624) (lf 1044942872669356080) (lf 130854635823270)) (node (lf 9076798002144061571222) (lf 9297978760649094119464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 1144014369366573110) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5704491029) (lf 864783498371137576) (lf 140750642962500) (lf 5704491029)) (node (lf 4362526761) (lf 9297969746852769595420) (lf 4362526761) (lf 4362526761)) (node (lf 23623114840) (lf 9297969755648862617644) (lf 23623114840) (lf 23623114840)) (node (lf 9445881521099734106302) (lf 117654187327560) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966579351) (lf 864790095440904244) (lf 972867685371379720) (lf 14966579351)) (node (lf 4362592311) (lf 9371702681051725103134) (lf 4362592311) (lf 4362592311)) (node (lf 16577781959) (lf 9297969756748374245422) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 1144052852273938544) (lf 3244331) (lf 3244331))) (node (node (lf 2751782921) (lf 13086916680) (lf 1062930883168043028) (lf 2751782921)) (node (lf 48933166948361) (lf 86868935409694) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 864790089333997620) (lf 62129856913457) (lf 62129856913457)) (node (lf 3195235) (lf 138001863180302) (lf 3195235) (lf 3195235)))) (node (node (node (lf 107763146588293) (lf 85769423708188) (lf 891803996086911014) (lf 107763146588293)) (node (lf 92487031301390908245950482) (lf 711654510547943452) (lf 140753863868464) (lf 92487031301390908245950482)) (node (lf 5973385289) (lf 1116985074618269736) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077785) (lf 1144014369366868022) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691241495) (lf 783720904101576748) (lf 140754334302278) (lf 3691241495)) (node (lf 516157) (lf 864776896805077020) (lf 516157) (lf 516157)) (node (lf 1925351) (lf 864785692898099244) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 139646433132620) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 1135006070465912884) (lf 1044942872669356040) (lf 29140078370853)) (node (lf 17114325175) (lf 7084333437505344225310) (lf 17114325175) (lf 17114325175)) (node (lf 136355080093924) (lf 864786792409727022) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522875) (lf 10402267144) (lf 3522875) (lf 3522875))) (node (node (lf 127554691580068) (lf 6443073603) (lf 972859988790083606) (lf 127554691580068)) (node (lf 59928551710733) (lf 1116979577060327454) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329415253) (lf 1144013269854912564) (lf 68727329415253) (lf 68727329415253)) (node (lf 3457393) (lf 1130494775867523092) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4899020807) (lf 878300893987373086) (lf 138001997414448) (lf 4899020807)) (node (lf 134702322458773) (lf 9371702679952213475356) (lf 1153040265150922822) (lf 134702322458773)) (node (lf 1810635) (lf 9371909852132142661672) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933528) (lf 1116998268757835840) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 963870385950048390) (lf 94568939520044) (lf 1099005862830047336) (lf 963870385950048390)) (node (lf 1564843) (lf 85768350105628) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 1116987273641558060) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 117654187327572) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 100062001127478) (lf 140753326931976) (lf 8412490009117514285188)) (node (lf 1663171) (lf 810734800788160542) (lf 1663171) (lf 1663171)) (node (lf 68727060930637) (lf 1144009971320061998) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424585) (lf 138005084798984) (lf 3424585) (lf 3424585))) (node (node (lf 59926403964965) (lf 136347495596099) (lf 747687701318516772) (lf 59926403964965)) (node (lf 14430134419) (lf 774711501327269928) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 9298122882434240004148) (lf 139104933028021) (lf 139104933028021)) (node (lf 3219847) (lf 140754333892628) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 756694358065217564) (lf 1130538756467507222) (lf 1106053)) (node (lf 26941189349391) (lf 136352529055840) (lf 1107976775717486630) (lf 26941189349391)) (node (lf 103367511432038939215151126) (lf 810740298346299432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113039213253971786519593014) (lf 9371810780636921724982) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 3422740499) (lf 1116999920575774750) (lf 1130522266879852612) (lf 3422740499)) (node (lf 135802505322663) (lf 783712103512260636) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054815) (lf 9150368781461153497132) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513899808129212) (lf 1144019866925006912) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 107214061273134) (lf 81367081844744) (lf 1286173)) (node (lf 8389107741) (lf 6346436652957855711262) (lf 8389107741) (lf 8389107741)) (node (lf 7449927751) (lf 9298276000423524368428) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 1144031961552912470) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707362447522) (lf 107215269396544) (lf 1062977062656868366) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 9150449838557864919070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291503) (lf 9372062977818008420398) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440987) (lf 129752774836236) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 89620667269148) (lf 1130533259848810532) (lf 1409359877)) (node (lf 35737416622121) (lf 1144052856904466556) (lf 1062958370958917680) (lf 35737416622121)) (node (lf 1777753) (lf 864783493069537320) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 1144014369366638646) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626131) (lf 963862690173468712) (lf 1130522267014070342) (lf 99516339626131)) (node (lf 991287) (lf 819740899189112860) (lf 991287) (lf 991287)) (node (lf 843843) (lf 819749695282135084) (lf 843843) (lf 843843)) (node (lf 141304359002361) (lf 7516979272) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1581215) (lf 107214463926324) (lf 891803990382395400) (lf 1581215)) (node (lf 4228309039) (lf 7084324430306089467934) (lf 4228309039) (lf 4228309039)) (node (lf 62129454243913) (lf 819750794793762862) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359023) (lf 10401972232) (lf 3359023) (lf 3359023))) (node (node (lf 26940786647049) (lf 13087014984) (lf 8781532965983954173972) (lf 26940786647049)) (node (lf 12101460469257547055112) (lf 963857187447930910) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1657386792662171696) (lf 864790090944610356) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3178857) (lf 138004279394318) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617319431) (lf 1134996726765027356) (lf 1130531060959739942) (lf 2617319431)) (node (lf 12282388627) (lf 6346436651858344083484) (lf 8707755023276515573828) (lf 12282388627)) (node (lf 8120901705) (lf 92365419806760) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300021) (lf 105558217130048) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 47830836371475) (lf 810742495423397932) (lf 1071975468972752984) (lf 47830836371475)) (node (lf 516147) (lf 9371810766343270563868) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 9371810775139363586092) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 1135024762163740748) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044026257412) (lf 864791188308672547) (lf 972886377069330440) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 7895990176750040891422) (lf 1581121) (lf 1581121)) (node (lf 136355080093864) (lf 9371810776238875213870) (lf 136355080093864) (lf 136355080093864)) (node (lf 3473729) (lf 108862053597192) (lf 3473729) (lf 3473729))) (node (node (lf 15570641060) (lf 136347495530531) (lf 7969876227838769135638) (lf 15570641060)) (node (lf 12249124496039062568972) (lf 1134993975838375966) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528305913909) (lf 98963563315252) (lf 66528305913909) (lf 66528305913909)) (node (lf 3228021) (lf 1130511268542185492) (lf 3228021) (lf 3228021)))) (node (node (node (lf 1006739467) (lf 864777994168983582) (lf 138004279394352) (lf 1006739467)) (node (lf 1098977826827436180) (lf 7084324429206577840156) (lf 8707908156658962727000) (lf 1098977826827436180)) (node (lf 1827019) (lf 1144006672785342504) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 105559559405632) (lf 1040507) (lf 1040507))) (node (node (lf 5972877333) (lf 107213927350316) (lf 140753058881640) (lf 5972877333)) (node (lf 1466523) (lf 1144000075715477532) (lf 1466523) (lf 1466523)) (node (lf 15906709733) (lf 94564443127852) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 1144031961552699476) (lf 3244303) (lf 3244303))) (node (node (lf 30239724216359) (lf 1116999922186387510) (lf 972867685371379724) (lf 30239724216359)) (node (lf 55531042086981) (lf 9371756724247253647390) (lf 55531042086981) (lf 55531042086981)) (node (lf 68726792233005) (lf 1116988373153251374) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 17181925384) (lf 3457357) (lf 3457357))) (node (node (lf 59926672416781) (lf 138551552344148) (lf 891802890870849572) (lf 59926672416781)) (node (lf 48933972254741) (lf 6641611585233067819048) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618513076) (lf 1135006070466150452) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3441021) (lf 1130494776001740822) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 783715955829489692) (lf 1130494776941264932) (lf 1597573)) (node (lf 61026049810447) (lf 139646433230915) (lf 8781623047872106397734) (lf 61026049810447)) (node (lf 119311441649815) (lf 9371756729744811786280) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538391) (lf 1135007169977581622) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161191059) (lf 1144021518340046878) (lf 1130533261996294212) (lf 14161191059)) (node (lf 1107989974220161174) (lf 9371729701549977747484) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14967038111) (lf 7084360466799689891884) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529086) (lf 5637767240) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279055281468424204) (lf 107214061436974) (lf 747680004065902600) (lf 1279055281468424204)) (node (lf 16980123837) (lf 7084306415907579953182) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 7084360467899201519662) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 136347495825504) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 1116998268757762112) (lf 7231799298206673846292) (lf 1384489)) (node (lf 1035945575395639430) (lf 86867861635102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 819754093328646196) (lf 16040943791) (lf 16040943791)) (node (lf 3375457) (lf 135250333057036) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 107212853379100) (lf 1107975678689460260) (lf 2483134469)) (node (lf 62125695672361) (lf 6641539521041959993372) (lf 1071975465952673840) (lf 62125695672361)) (node (lf 5973401685) (lf 9150449844055423057960) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957968363702) (lf 9298122883533751631926) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 98966516703378) (lf 92365419733032) (lf 1130533262130511942) (lf 98966516703378)) (node (lf 434217) (lf 819740901605031964) (lf 434217) (lf 434217)) (node (lf 942115) (lf 819749697698054188) (lf 942115) (lf 942115)) (node (lf 141304291885304) (lf 139646433361992) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 319523) (lf 963869287243235380) (lf 107756703318024) (lf 319523)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 108807751488355205487820872) (lf 819750797209681966) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244337) (lf 85222083428360) (lf 3244337) (lf 3244337))) (node (node (lf 57727112224777) (lf 138551552344136) (lf 9003074038853966594068) (lf 57727112224777)) (node (lf 7181279307) (lf 1134993975838146590) (lf 7181279307) (lf 7181279307)) (node (lf 7986913395) (lf 9371810779537410097204) (lf 7986913395) (lf 7986913395)) (node (lf 3342697) (lf 134150821412878) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764852231) (lf 1144000075715338268) (lf 1130534359494672422) (lf 4764852231)) (node (lf 7852171315) (lf 7084306414808068325404) (lf 9076770969544670511172) (lf 7852171315)) (node (lf 2031833) (lf 963862685006069800) (lf 2031833) (lf 2031833)) (node (lf 141303956299993) (lf 105560633049152) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 118209782145171) (lf 864785697394393132) (lf 140751984590875) (lf 118209782145171)) (node (lf 417835) (lf 85767544733724) (lf 417835) (lf 417835)) (node (lf 1597603) (lf 94564443029548) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 138546787385420) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 107214598111286) (lf 1044953867785797640) (lf 99517145063557)) (node (lf 140750441922748) (lf 9297942726354516951070) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040960235) (lf 95663954657326) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 138003205521416) (lf 3195205) (lf 3195205))) (node (node (lf 11745468587) (lf 117653516222531) (lf 1153030366324899862) (lf 11745468587)) (node (lf 1958087) (lf 9372080983420424912926) (lf 1958087) (lf 1958087)) (node (lf 112434676557187077582258228) (lf 963869282075836468) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3252619) (lf 1130522263658627092) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143932933) (lf 107212987498526) (lf 138004682096688) (lf 42333143932933)) (node (lf 3691405335) (lf 774704904257503260) (lf 1153052360986968152) (lf 3691405335)) (node (lf 2056403) (lf 9298275998224501112872) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 1144019866924777536) (lf 2056427) (lf 2056427))) (node (node (lf 172041) (lf 810743593928343587) (lf 1130537662727225452) (lf 172041)) (node (lf 2056347) (lf 9298122869240100470812) (lf 2056347) (lf 2056347)) (node (lf 16443613413) (lf 963864884700430380) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 139646433230932) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120685952352403462) (lf 1144014369366499382) (lf 1062957271447273484) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 7896026205547059920926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127590573) (lf 963865985285799982) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342675) (lf 137998775795724) (lf 3342675) (lf 3342675))) (node (node (lf 90673421238059478307651596) (lf 117660831187030) (lf 7969876235535350530084) (lf 90673421238059478307651596)) (node (lf 12544182333624451366932) (lf 783718699776720936) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1135043461982748852) (lf 1144013269855240244) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3359103) (lf 1130511268676403222) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597575) (lf 878300893853155356) (lf 1130511269615927332) (lf 1597575)) (node (lf 104465350082726) (lf 138551552344176) (lf 1153051258119880742) (lf 104465350082726)) (node (lf 135804653068487) (lf 7896026211044618059816) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672183) (lf 100062001201206) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1946329107) (lf 783718705078321192) (lf 1130537660042870852) (lf 1946329107)) (node (lf 4362526773) (lf 7896017197248293535772) (lf 4362526773) (lf 4362526773)) (node (lf 193520556818520) (lf 7896017206044386557996) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304358953199) (lf 6443139144) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302559) (lf 1144009971319816227) (lf 1062931982679457800) (lf 1302559)) (node (lf 12684992669) (lf 756691605259616286) (lf 12684992669) (lf 12684992669)) (node (lf 15638257831) (lf 7896017207143898185774) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 1144050653250650208) (lf 3260711) (lf 3260711))) (node (node (lf 57727112241189) (lf 1144019866924638272) (lf 1153003977911222292) (lf 57727112241189)) (node (lf 57730333745223) (lf 1144001175227007006) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718383) (lf 819754095744565300) (lf 17114718383) (lf 17114718383)) (node (lf 3490145) (lf 137999715434510) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 89620667432988) (lf 91269867372582) (lf 4630814725)) (node (lf 11216124826914795126824) (lf 711654508132024348) (lf 1108015258624950320) (lf 11216124826914795126824)) (node (lf 8120901719) (lf 92364614467624) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 1135007169977778230) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 1130537660177088582) (lf 1237015)) (node (lf 8120705065) (lf 864776895194464284) (lf 8120705065) (lf 8120705065)) (node (lf 1925349) (lf 864785691287486508) (lf 1925349) (lf 1925349)) (node (lf 141304157634752) (lf 6443139148) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1368227) (lf 98962489499700) (lf 129749620228104) (lf 1368227)) (node (lf 12953575583) (lf 9297933719155262193694) (lf 12953575583) (lf 12953575583)) (node (lf 108807751488355205487591464) (lf 864786790799114286) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277113) (lf 90170355646472) (lf 3277113) (lf 3277113))) (node (node (lf 7046766601) (lf 13086916684) (lf 7969732112650693017622) (lf 7046766601)) (node (lf 1663115) (lf 9150548917749667250206) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 98962489540660) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 1130485979774369812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 140754334040102) (lf 11208417415)) (node (lf 64324987297813) (lf 756690505747988508) (lf 1153051260133146692) (lf 64324987297813)) (node (lf 680011) (lf 963862685677174824) (lf 680011) (lf 680011)) (node (lf 136905641238745) (lf 105558754033728) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 118209782145159) (lf 94568939356204) (lf 1062977065811017832) (lf 118209782145159)) (node (lf 1548459) (lf 1116978477548535836) (lf 1548459) (lf 1548459)) (node (lf 7852597349) (lf 94563637755948) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 139646433361996) (lf 3227913) (lf 3227913))) (node (node (lf 125906229502117) (lf 100061195821110) (lf 1108004263508508680) (lf 125906229502117)) (node (lf 614467) (lf 810734799177547806) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 95663954690094) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 138004547862536) (lf 3211591) (lf 3211591))) (node (node (lf 15772016811) (lf 13087014996) (lf 1153049058022850582) (lf 15772016811)) (node (lf 5839167571) (lf 7084324435803647606824) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028083) (lf 1144013269855010868) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375481) (lf 1071941933398343700) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9887797121270128132100) (lf 107212987596830) (lf 138005219033136) (lf 9887797121270128132100)) (node (lf 65424633258023) (lf 9371720694350722990108) (lf 9076861061328427384936) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 6715398563727063498796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347516) (lf 9298122889031309770816) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1261056275651919880) (lf 878301994572759086) (lf 1099009161364930670) (lf 1261056275651919880)) (node (lf 4362575917) (lf 1134992876326617116) (lf 4362575917) (lf 4362575917)) (node (lf 16443547813) (lf 9371909854331165917228) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 1135043453861691476) (lf 3490077) (lf 3490077))) (node (node (lf 100616656707719) (lf 107215269199936) (lf 1108015258624950284) (lf 100616656707719)) (node (lf 125357547602052) (lf 9297978755151535980574) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554371817644) (lf 95665028595758) (lf 138554371817644) (lf 138554371817644)) (node (lf 3473749) (lf 10402267148) (lf 3473749) (lf 3473749))) (node (node (lf 130304812884133) (lf 1135024762163740739) (lf 1153040262869221412) (lf 130304812884133)) (node (lf 1761367) (lf 9297942731852075089960) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 864791188845625398) (lf 69827109511223) (lf 69827109511223)) (node (lf 3473791) (lf 1130522263792844822) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548869) (lf 734173611149213724) (lf 1071941933532561430) (lf 548869)) (node (lf 1062952877763674276) (lf 7516979267) (lf 972868784883105830) (lf 1062952877763674276)) (node (lf 65426780905495) (lf 810740297004122152) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162423) (lf 864791191529979958) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1215997189164187654) (lf 86868935335966) (lf 1130512371275055172) (lf 1215997189164187654)) (node (lf 135801968418983) (lf 783712102170083356) (lf 1153055660864077932) (lf 135801968418983)) (node (lf 8523620447) (lf 7895990184446622285868) (lf 8523620447) (lf 8523620447)) (node (lf 139104664527069) (lf 1144019866924875840) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302683) (lf 95662344003630) (lf 140754334679156) (lf 1302683)) (node (lf 8389107765) (lf 9298275991627431346204) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 1116987273641852972) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 1144031961552781398) (lf 3473695) (lf 3473695))) (node (node (lf 127005338427527) (lf 963875879145463872) (lf 17180262414) (lf 127005338427527)) (node (lf 12027736550504451858498) (lf 7896071241543333707806) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129856897071) (lf 1135002771931398190) (lf 62129856897071) (lf 62129856897071)) (node (lf 3539287) (lf 138003205521420) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7158066364012550996100) (lf 864776894858919964) (lf 1044925283906158628) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 1144050653250650179) (lf 1062957271447273520) (lf 1071961176664260774)) (node (lf 9076770979996205891734) (lf 9371765736944066543656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421687) (lf 100062001266742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5704687637) (lf 92363808899107) (lf 140750642700356) (lf 5704687637)) (node (lf 532535) (lf 9371756723147742019612) (lf 532535) (lf 532535)) (node (lf 843877) (lf 9371756731943835041836) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 1117010363385823304) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459926) (lf 864790088998453300) (lf 1044925280483049480) (lf 999903581552459926)) (node (lf 4362592303) (lf 6420241643651337650206) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 9371756733043346669614) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 9372081032898448162936) (lf 3375405) (lf 3375405))) (node (node (lf 7046766631) (lf 117660831105096) (lf 1098959680723877908) (lf 7046766631)) (node (lf 57729259970569) (lf 1116979577060163614) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722695729) (lf 864790089602433076) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260771) (lf 108862053597198) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1105927) (lf 107212853608476) (lf 1130512369261789222) (lf 1105927)) (node (lf 12282405043) (lf 9150296715071022415900) (lf 140753998102576) (lf 12282405043)) (node (lf 8120901717) (lf 1134999473396187176) (lf 8120901717) (lf 8120901717)) (node (lf 8121131113) (lf 9298276005921082507318) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838725143) (lf 878297596391964716) (lf 1044953871208480856) (lf 5838725143)) (node (lf 499755) (lf 864776897878818844) (lf 499755) (lf 499755)) (node (lf 1990887) (lf 864785693971841068) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 117654187327564) (lf 3227907) (lf 3227907))) (node (node (lf 88253503491431971867082756) (lf 1144013272338382900) (lf 1062957271447273480) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 783713201413275678) (lf 12819226783) (lf 12819226783)) (node (lf 1117020816129425576) (lf 864786793483468846) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 16844718088) (lf 3350935) (lf 3350935))) (node (node (lf 127554691580068) (lf 13087014988) (lf 1044917583901753366) (lf 127554691580068)) (node (lf 59928551661581) (lf 1134993975838244894) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415221) (lf 98961684267060) (lf 68727329415221) (lf 68727329415221)) (node (lf 3482023) (lf 85222083657748) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899020805) (lf 819744752982736926) (lf 118757658394672) (lf 4899020805)) (node (lf 846776247694688404) (lf 6420241642551826022428) (lf 8707908146763358076998) (lf 846776247694688404)) (node (lf 2056413) (lf 92366493712424) (lf 2056413) (lf 2056413)) (node (lf 1153058410180968664) (lf 1135012667535753280) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 963870386419851398) (lf 94564442988588) (lf 1130537662458789992) (lf 963870386419851398)) (node (lf 1564827) (lf 85769423847452) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 1135001672419475500) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 117655261069396) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 107214598307894) (lf 140753461166088) (lf 8412526037914533249156)) (node (lf 1728707) (lf 810734801861902366) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 963865983540953134) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457353) (lf 135250333057032) (lf 3457353) (lf 3457353))) (node (node (lf 59926403964941) (lf 136352529055828) (lf 8560036937906308562980) (lf 59926403964941)) (node (lf 1089988771729391762) (lf 774711502401011752) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641205941) (lf 9371909858729212428340) (lf 136905641205941) (lf 136905641205941)) (node (lf 3375485) (lf 738675561106538518) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 774708756574732316) (lf 140747891458070) (lf 1138821)) (node (lf 26941189316623) (lf 138549404860512) (lf 140748628820006) (lf 26941189316623)) (node (lf 119311441748167) (lf 810740299420041256) (lf 119311441748167) (lf 119311441748167)) (node (lf 113038991888536552793096246) (lf 100062001168438) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5570224147) (lf 1134993975838007326) (lf 1044942876092203076) (lf 5570224147)) (node (lf 135801968320663) (lf 783712104586002460) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 9297942734051098345516) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 9298276011418640646208) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478020865789331144716) (lf 107214061338670) (lf 972858889278226440) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 6420223629252828135454) (lf 12953559221) (lf 12953559221)) (node (lf 7449927719) (lf 9372062976718496792620) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 9298276023513268551766) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 105560632983587) (lf 1108015258624950286) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 9298023791147809767454) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503521126143666995246) (lf 9372080992216517935150) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3490139) (lf 130852286480396) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 107212853313564) (lf 1071946881670430756) (lf 2483101701)) (node (lf 62125695688745) (lf 6198817663272125448220) (lf 140750776483888) (lf 62125695688745)) (node (lf 53332287348821) (lf 7896071247040891846696) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 963870382258569270) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339626117) (lf 963877533915988008) (lf 1044943975603830854) (lf 99516339626117)) (node (lf 4362510377) (lf 819740899725983772) (lf 4362510377) (lf 4362510377)) (node (lf 843811) (lf 819749695819005996) (lf 843811) (lf 843811)) (node (lf 141304359002305) (lf 136347495694408) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1581213) (lf 98966985932852) (lf 972868784883023880) (lf 1581213)) (node (lf 4228309023) (lf 774706002158518302) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642313) (lf 819750795330633774) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408175) (lf 16844423176) (lf 3408175) (lf 3408175))) (node (node (lf 57727649128485) (lf 7516782627) (lf 7969885233938512265236) (lf 57727649128485)) (node (lf 12101532535098123534344) (lf 86867861733406) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1657386792662138928) (lf 864790092018352180) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3211625) (lf 129752774836238) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764803079) (lf 1134992876326379548) (lf 1062940781927301158) (lf 4764803079)) (node (lf 16308953267) (lf 6420223628153316507676) (lf 1153030369411907652) (lf 16308953267)) (node (lf 1777878) (lf 92366493548584) (lf 1777878) (lf 1777878)) (node (lf 136905775554793) (lf 105558754000960) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 47832447049751) (lf 878300894926897196) (lf 1130534362850115672) (lf 47832447049751)) (node (lf 516139) (lf 85768350007324) (lf 516139) (lf 516139)) (node (lf 1925315) (lf 94563100852268) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 1144031961552699468) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 864791194952532022) (lf 1044943972181000200) (lf 99517413531813)) (node (lf 1441187619047702576) (lf 783713203023888414) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136355080077480) (lf 95662612480046) (lf 136355080077480) (lf 136355080077480)) (node (lf 3506497) (lf 138001997414408) (lf 3506497) (lf 3506497))) (node (node (lf 1400875) (lf 138551552344140) (lf 8781532967083465801750) (lf 1400875)) (node (lf 1495254455082844172) (lf 1144001175227334686) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 68727329300565) (lf 1116991671688069172) (lf 68727329300565) (lf 68727329300565)) (node (lf 3277173) (lf 891797948303196180) (lf 3277173) (lf 3277173)))) (node (node (node (lf 111062084173963) (lf 864777994370547742) (lf 129752774836272) (lf 111062084173963)) (node (lf 9002857884217955877012) (lf 774704902646890524) (lf 9003074076237361938520) (lf 9002857884217955877012)) (node (lf 2056415) (lf 1116985074618597416) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 105560633147456) (lf 2072827) (lf 2072827))) (node (node (lf 188425) (lf 1135014320024813612) (lf 140754334580840) (lf 188425)) (node (lf 2056371) (lf 963856088607408156) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 94565516869676) (lf 16443580645) (lf 16443580645)) (node (lf 3293455) (lf 7516979284) (lf 3293455) (lf 3293455))) (node (node (lf 88858040197222780681601030) (lf 1135007169977540662) (lf 1062939679260966924) (lf 88858040197222780681601030)) (node (lf 46734412128261) (lf 7084369466302363254814) (lf 46734412128261) (lf 46734412128261)) (node (lf 110016824881924623630630988) (lf 1135002771931168814) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490125) (lf 10401988620) (lf 3490125) (lf 3490125))) (node (node (lf 59926403915789) (lf 139646433132611) (lf 972867685371478052) (lf 59926403915789)) (node (lf 64327403610133) (lf 6715398561528040243240) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863540) (lf 1144013269855109172) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3473789) (lf 85222217875478) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138823) (lf 783712101566103580) (lf 90170355744804) (lf 1138823)) (node (lf 61026049777679) (lf 139651063988320) (lf 1153040263003439142) (lf 61026049777679)) (node (lf 135804250415255) (lf 7084369471799921393704) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775538359) (lf 1144014369366540342) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12013723795) (lf 774711505823563816) (lf 1071964473856475204) (lf 12013723795)) (node (lf 1107986125593821334) (lf 6715425576528734748700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2089183) (lf 810742495758942252) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 7516815432) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832345237) (lf 107214061568046) (lf 82466593488904) (lf 14832345237)) (node (lf 12685058221) (lf 756691603649003550) (lf 12685058221) (lf 12685058221)) (node (lf 16040927463) (lf 810743595270570030) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 138546787516512) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 1135012670153392192) (lf 7305586274501646270484) (lf 26940786663461)) (node (lf 48933166964805) (lf 86868935376926) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 819754093865517108) (lf 17114718439) (lf 17114718439)) (node (lf 3408225) (lf 17181138956) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 963859940924637212) (lf 1130538757407031332) (lf 4630618117)) (node (lf 62126769446957) (lf 6715326497336932417564) (lf 140751984590896) (lf 62126769446957)) (node (lf 53332287348809) (lf 9298023796645367906344) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150697582724241866934) (lf 9371909859828724056118) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966046916740) (lf 107213658783784) (lf 1071965573368102982) (lf 98966046916740)) (node (lf 8120606761) (lf 9150404801462079504412) (lf 8120606761) (lf 8120606761)) (node (lf 548899) (lf 9150404810258172526636) (lf 548899) (lf 548899)) (node (lf 1157564759124410560) (lf 1135043453861691464) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 352291) (lf 963869282075697204) (lf 108856349163528) (lf 352291)) (node (lf 8523341855) (lf 774706003769131038) (lf 8523341855) (lf 8523341855)) (node (lf 108807751488355205487820840) (lf 9150404811357684154414) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195187) (lf 137998641561608) (lf 3195187) (lf 3195187))) (node (node (lf 3288670217) (lf 139651063988296) (lf 9076861015148939018260) (lf 3288670217)) (node (lf 5167996939) (lf 1144001175227105310) (lf 5167996939) (lf 5167996939)) (node (lf 16577896691) (lf 98961147363380) (lf 16577896691) (lf 16577896691)) (node (lf 3195245) (lf 138005219033102) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617434119) (lf 1144021518205829148) (lf 1130537658029604902) (lf 2617434119)) (node (lf 3557072917) (lf 756690504137375772) (lf 1153040265016705092) (lf 3557072917)) (node (lf 778323) (lf 92365419872296) (lf 778323) (lf 778323)) (node (lf 136905775456473) (lf 1116998268757803072) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100615985488007) (lf 878307491996762156) (lf 140751985139800) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 963856087936237596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8929278100447367282850) (lf 94565516771372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 139646433230924) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 100060658843683) (lf 1062968266563715080) (lf 125906229469349)) (node (lf 1597507) (lf 9371729702649489375262) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 95665028399150) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 127553751547912) (lf 3227973) (lf 3227973))) (node (node (lf 11611234443) (lf 117660831105108) (lf 8707836062781040951318) (lf 11611234443)) (node (lf 1958111) (lf 6420241649148895789096) (lf 1958111) (lf 1958111)) (node (lf 112434528969722038816768052) (lf 98962489638964) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3277175) (lf 1044920335634071572) (lf 3277175) (lf 3277175)))) (node (node (node (lf 42334217674757) (lf 86866519416862) (lf 134150821412912) (lf 42334217674757)) (node (lf 3691307031) (lf 774704905331245084) (lf 1153055659521900632) (lf 3691307031)) (node (lf 1728667) (lf 9372062974519473537064) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 963875879816708160) (lf 2072701) (lf 2072701))) (node (node (lf 5972860937) (lf 810743601377476654) (lf 1108015261108060268) (lf 5972860937)) (node (lf 9224227824150015983770) (lf 9371909845535072895004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 963864885774172204) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 136347495825492) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 1144021519950659638) (lf 1062968266563715084) (lf 100617059377319)) (node (lf 15302435010) (lf 819742000042917918) (lf 15302435010) (lf 15302435010)) (node (lf 138554371817700) (lf 9150548926545760272430) (lf 138554371817700) (lf 138554371817700)) (node (lf 3375445) (lf 90170355646476) (lf 3375445) (lf 3375445))) (node (node (lf 90673421238057828838834188) (lf 117660831318102) (lf 1153029267752779812) (lf 90673421238057828838834188)) (node (lf 12544308436063486623764) (lf 7895990182247599030312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 9298276004821570879540) (lf 2023543) (lf 2023543)) (node (lf 3383707) (lf 891797948437413910) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 819744752848519196) (lf 891802896575283236) (lf 1204363)) (node (lf 1071961176664260774) (lf 139651063988336) (lf 1153052357631524902) (lf 1071961176664260774)) (node (lf 135804116066455) (lf 819747497601056808) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440087) (lf 100063074943030) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139004465171) (lf 810740302842593320) (lf 1107993270875504708) (lf 29139004465171)) (node (lf 3691421737) (lf 810733701276532764) (lf 3691421737) (lf 3691421737)) (node (lf 193520556818520) (lf 810742497369554988) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304358887647) (lf 7516880968) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10551960965571011592206) (lf 1144021519413788718) (lf 140747554865160) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 756691606333358110) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 810743596881182766) (lf 16577847527) (lf 16577847527)) (node (lf 3309863) (lf 1144052852273938528) (lf 3309863) (lf 3309863))) (node (node (lf 3288670247) (lf 1144021520621748288) (lf 738671705970737172) (lf 3288670247)) (node (lf 48933166964745) (lf 86867056361502) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144045712696983726) (lf 9150404814656219037748) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3514795) (lf 91269867290638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 85768349966364) (lf 137999849750566) (lf 11074183301)) (node (lf 11216124835161333661736) (lf 711654508668895260) (lf 140753326932016) (lf 11216124835161333661736)) (node (lf 53332287332425) (lf 963862685005971496) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147509) (lf 1144014369366736950) (lf 8121147509) (lf 8121147509))) (node (node (lf 2080563219) (lf 1144006675268616232) (lf 1130538759688732742) (lf 2080563219)) (node (lf 991297) (lf 864776895462899740) (lf 991297) (lf 991297)) (node (lf 1990885) (lf 864785691555921964) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 7516880972) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 107214464090164) (lf 17180262408) (lf 1400995)) (node (lf 17114341567) (lf 9371720695450234617886) (lf 17114341567) (lf 17114341567)) (node (lf 108807751488355205353373736) (lf 864786791067549742) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359035) (lf 137999715434504) (lf 3359035) (lf 3359035))) (node (node (lf 89464347790445215167578120) (lf 117653516156995) (lf 747680004737122326) (lf 89464347790445215167578120)) (node (lf 15772246155) (lf 9298122870339612098590) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 98963563282484) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342703) (lf 738675560972320788) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13355901063) (lf 878297595452440606) (lf 107762541953072) (lf 13355901063)) (node (lf 99517816152213) (lf 756690506821730332) (lf 8560262136579375169606) (lf 99517816152213)) (node (lf 12765696389844098957338) (lf 963862686750916648) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 141303956185305) (lf 963875879145537600) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 819742003734659206) (lf 107213927055404) (lf 1130533264412213352) (lf 819742003734659206)) (node (lf 1548443) (lf 1134992876326453276) (lf 1548443) (lf 1548443)) (node (lf 7047258181) (lf 963864884029259820) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 1135043453861691468) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565637) (lf 107214598209590) (lf 140751984590856) (lf 125905692565637)) (node (lf 680003) (lf 810734799445983262) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 95665028431918) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 130852286480392) (lf 3227975) (lf 3227975))) (node (node (lf 8633859947400709554314) (lf 7516880963) (lf 9076861016248450646038) (lf 8633859947400709554314)) (node (lf 5704933395) (lf 774711499716657192) (lf 5704933395) (lf 5704933395)) (node (lf 136905641320629) (lf 963869282746941492) (lf 136905641320629) (lf 136905641320629)) (node (lf 3424633) (lf 1098963531162615828) (lf 3424633) (lf 3424633)))) (node (node (node (lf 25840603750411) (lf 963857187447791646) (lf 17181138992) (lf 25840603750411)) (node (lf 65424633258007) (lf 6641611578635998052380) (lf 1153051262549065832) (lf 65424633258007)) (node (lf 16980353181) (lf 7084333445201925619756) (lf 16980353181) (lf 16980353181)) (node (lf 1711436586065756220) (lf 9371909865326282195008) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1269787) (lf 864786790262095907) (lf 1108016360619688046) (lf 1269787)) (node (lf 4362575901) (lf 1144000075715575836) (lf 4362575901) (lf 4362575901)) (node (lf 15369543845) (lf 94565516967980) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 1144052852273938516) (lf 3522845) (lf 3522845))) (node (node (lf 127005875314855) (lf 105564055699520) (lf 972868784883023886) (lf 127005875314855)) (node (lf 125357547602052) (lf 9371765731446508404766) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135037413930598572) (lf 1116988373153349678) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3539285) (lf 107762541953036) (lf 3539285) (lf 3539285))) (node (node (lf 103365704237220) (lf 1135024766928781398) (lf 8707908128071660404772) (lf 103365704237220)) (node (lf 65426915254343) (lf 9371729708147047514152) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440279127) (lf 864791189114060854) (lf 66528440279127) (lf 66528440279127)) (node (lf 3506559) (lf 1044920335768289302) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548875) (lf 711654507528044572) (lf 1130534358420930582) (lf 548875)) (node (lf 129754989961380) (lf 13087146080) (lf 1044926379994775590) (lf 129754989961380)) (node (lf 103367511432038939215151174) (lf 810740297540993064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 9150449851752004452406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1204243) (lf 107212987826206) (lf 972885277557686299) (lf 1204243)) (node (lf 135801968418967) (lf 783712102706954268) (lf 1153056760912593012) (lf 135801968418967)) (node (lf 6510338079) (lf 783720899605282860) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345131196) (lf 1116998268758130752) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 107214061240366) (lf 140754334695542) (lf 1269907)) (node (lf 4094009373) (lf 9372062967922403770396) (lf 4094009373) (lf 4094009373)) (node (lf 7047274535) (lf 1135001672419770412) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 1117010363386036310) (lf 3490079) (lf 3490079))) (node (node (lf 127005875298439) (lf 963877535526600768) (lf 1071975465952673806) (lf 127005875298439)) (node (lf 12027664485213765386246) (lf 864777996316704798) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 69826572574767) (lf 1144009971320356910) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359067) (lf 127553751547916) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 878307490923020316) (lf 1130531060825522212) (lf 1089541)) (node (lf 35737416622125) (lf 1144050657881211000) (lf 140750642249776) (lf 35737416622125)) (node (lf 9076798002144061472918) (lf 864783492264230952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805995245751) (lf 100063075008566) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29139004465157) (lf 107213658587176) (lf 140754334285892) (lf 29139004465157)) (node (lf 8120705079) (lf 7084369465202851627036) (lf 8120705079) (lf 8120705079)) (node (lf 942181) (lf 7084369473998944649260) (lf 942181) (lf 942181)) (node (lf 9445881521099197104318) (lf 1135024762163740744) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302685) (lf 107214463893556) (lf 140748494503944) (lf 1302685)) (node (lf 4362592287) (lf 6641602572536254922782) (lf 4362592287) (lf 4362592287)) (node (lf 15503777959) (lf 7084369475098456277038) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 10402881544) (lf 3391789) (lf 3391789))) (node (node (lf 57727112241161) (lf 6443040803) (lf 140747420860436) (lf 57727112241161)) (node (lf 57730333745161) (lf 1134993975838081054) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792662171752) (lf 864790090139303988) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3309923) (lf 118757658394638) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1006706695) (lf 1116982328255512604) (lf 1130522264866586662) (lf 1006706695)) (node (lf 12148170899) (lf 9297870667660967264284) (lf 7969885260326791331908) (lf 12148170899)) (node (lf 6510288969) (lf 1144006672785145896) (lf 6510288969) (lf 6510288969)) (node (lf 8121032793) (lf 9372062982216054931510) (lf 8121032793) (lf 8121032793))) (node (node (lf 5838921751) (lf 810742494416699427) (lf 1130531064315183192) (lf 5838921751)) (node (lf 499739) (lf 9150449837458353291292) (lf 499739) (lf 499739)) (node (lf 1892547) (lf 9150449846254446313516) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 117655261069388) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 1144013269854871604) (lf 1107993268392067080) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 783713201681711134) (lf 17114325167) (lf 17114325167)) (node (lf 128108541542568) (lf 9150449847353957941294) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375425) (lf 107762541953032) (lf 3375425) (lf 3375425))) (node (node (lf 127554691580068) (lf 7516815395) (lf 1062931982679670806) (lf 127554691580068)) (node (lf 1495254455082893380) (lf 1144001175227203614) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 68727597867093) (lf 963869282075770932) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 882786895388696596) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4899282953) (lf 819741998096760862) (lf 138003205521456) (lf 4899282953)) (node (lf 1098981675319574692) (lf 6641602571436743295004) (lf 9076861042636729712710) (lf 1098981675319574692)) (node (lf 1810587) (lf 1116985074618466344) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 1144019866924712000) (lf 2056315) (lf 2056315))) (node (node (lf 1543675913) (lf 107213927219244) (lf 1108013062084804712) (lf 1543675913)) (node (lf 2056383) (lf 1116978477548601372) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 1144008871808434220) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 1117010363385823316) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 100066497790006) (lf 140753863868424) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9150395795362336374814) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 95663954755630) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162443) (lf 138005219033096) (lf 3162443) (lf 3162443))) (node (node (lf 26941055082509) (lf 138549404860500) (lf 1153012775078117412) (lf 26941055082509)) (node (lf 64327135158341) (lf 9297933724652820332584) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 98963563479092) (lf 139104664461493) (lf 139104664461493)) (node (lf 3391869) (lf 1130493676490096662) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 774704902311346204) (lf 140754333909014) (lf 1204357)) (node (lf 61026184060967) (lf 138546787385411) (lf 7969876236634862157862) (lf 61026184060967)) (node (lf 122610110881991) (lf 9150395800859894513704) (lf 122610110881991) (lf 122610110881991)) (node (lf 113039213249465437307715638) (lf 100063074910262) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10134659219) (lf 1135014319085289502) (lf 1130531062973005892) (lf 10134659219)) (node (lf 855784546461073558) (lf 9150368772665060474908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827031) (lf 9371729710346070769708) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 9372062987713613070400) (lf 2089087) (lf 2089087))) (node (node (lf 1279038238836817932) (lf 963877534318641198) (lf 140747420631048) (lf 1279038238836817932)) (node (lf 12953559213) (lf 6641584558137745408030) (lf 12953559213) (lf 12953559213)) (node (lf 7986798663) (lf 9372080991117006307372) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 9372062999808240975958) (lf 3227941) (lf 3227941))) (node (node (lf 8486322021408760414342) (lf 105560633008192) (lf 140753461166094) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 9371810767442782191646) (lf 15503909063) (lf 15503909063)) (node (lf 17114718443) (lf 7084369478396991160372) (lf 17114718443) (lf 17114718443)) (node (lf 3539291) (lf 134150821412876) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 89620667334684) (lf 1130534359360454692) (lf 4630585349)) (node (lf 62126769446959) (lf 6346391615862070296604) (lf 1044953867785797680) (lf 62126769446959)) (node (lf 48934106603593) (lf 864783493874843688) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805189939383) (lf 963870383332311094) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 810733704834072708) (lf 92365419511843) (lf 1130531063107223622) (lf 810733704834072708)) (node (lf 532533) (lf 7896026204447548293148) (lf 532533) (lf 532533)) (node (lf 876611) (lf 7896026213243641315372) (lf 876611) (lf 876611)) (node (lf 141304358969537) (lf 138546787385416) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12886196380) (lf 98961684193332) (lf 1044926379994693640) (lf 12886196380)) (node (lf 8523341879) (lf 774706002426953758) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642281) (lf 7896026214343152943150) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 10401988616) (lf 3457327) (lf 3457327))) (node (node (lf 2751766537) (lf 13087146056) (lf 9002983966861419020308) (lf 2751766537)) (node (lf 12101532535098123517960) (lf 86868935475230) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1657386792527921200) (lf 9150449850652492824628) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3260777) (lf 130852286480398) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1543626759) (lf 1135014318951071772) (lf 1130533259983028262) (lf 1543626759)) (node (lf 1482805) (lf 6641584557038233780252) (lf 8560262135479863541828) (lf 1482805)) (node (lf 16644776150) (lf 1134999473396219944) (lf 16644776150) (lf 16644776150)) (node (lf 136905775554777) (lf 963875879145504832) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100615985488019) (lf 819749693805658147) (lf 1130537661385048152) (lf 100615985488019)) (node (lf 516123) (lf 85769423749148) (lf 516123) (lf 516123)) (node (lf 1925283) (lf 94563637723180) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 7516979276) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 864791188510081078) (lf 1098987168514752520) (lf 95119098552453)) (node (lf 17248559295) (lf 783713204097630238) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 95663149350958) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 118753161601032) (lf 3522881) (lf 3522881))) (node (node (lf 3154485291) (lf 139646433067075) (lf 1153029266813255702) (lf 3154485291)) (node (lf 1663175) (lf 9298275992726942973982) (lf 1663175) (lf 1663175)) (node (lf 68727329169461) (lf 1135006070465986612) (lf 68727329169461) (lf 68727329169461)) (node (lf 3162487) (lf 1130512368053829652) (lf 3162487) (lf 3162487)))) (node (node (node (lf 42333143932939) (lf 878307491057238046) (lf 138004547862576) (lf 42333143932939)) (node (lf 1098981675319459988) (lf 774704902915325980) (lf 9076861052532334362712) (lf 1098981675319459988)) (node (lf 1826971) (lf 1134999473396514856) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 1116998268757901376) (lf 2089211) (lf 2089211))) (node (node (lf 5972877321) (lf 1144008874291871788) (lf 1071986464089030764) (lf 5972877321)) (node (lf 1400987) (lf 963856089681149980) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 1116987273641623596) (lf 15638241477) (lf 15638241477)) (node (lf 3326223) (lf 136347495694420) (lf 3326223) (lf 3326223))) (node (node (lf 88859811084653856798556166) (lf 1135014320695902262) (lf 118753161773068) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 819741998432305182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016382146554406048989228) (lf 1144009971320127534) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539277) (lf 85222083428364) (lf 3539277) (lf 3539277))) (node (node (lf 90673421238059478307651620) (lf 139651063988308) (lf 1044925280483147812) (lf 90673421238059478307651620)) (node (lf 64327135043605) (lf 7084333443002902364200) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498612) (lf 1116991671688364084) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3506557) (lf 137998776008726) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 878297595318222876) (lf 137999715532836) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 136352529055856) (lf 8707908129171172032550) (lf 91277957943850287122169894)) (node (lf 135804116164807) (lf 819747495990444072) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672231) (lf 100061195894838) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7748434236364146507923) (lf 774711499381112872) (lf 1130534361507938372) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 7084360458003596869660) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826975) (lf 810742496027377708) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 138546787221576) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832607389) (lf 1135002771931029550) (lf 891795194289242120) (lf 14832607389)) (node (lf 12685058205) (lf 756691603917439006) (lf 12685058205) (lf 12685058205)) (node (lf 16577798375) (lf 810743595539005486) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 139646433362016) (lf 3211559) (lf 3211559))) (node (node (lf 2751782949) (lf 1135012667535679552) (lf 7969669061156398088212) (lf 2751782949)) (node (lf 57729259987013) (lf 1116979577060130846) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 7896026217641687826484) (lf 140203773452463) (lf 140203773452463)) (node (lf 3440993) (lf 85222217662478) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 963856087936163868) (lf 140748495478820) (lf 2483200005)) (node (lf 62126769446953) (lf 7084261378811794538524) (lf 1062977062656868400) (lf 62126769446953)) (node (lf 66526963769431) (lf 9371810772940340330536) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372058511608756486326) (lf 100063075106870) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810733704834072708) (lf 92369916395560) (lf 1130534361642156102) (lf 810733704834072708)) (node (lf 991285) (lf 9297978754052024352796) (lf 991285) (lf 991285)) (node (lf 106994141370981130044981282) (lf 9297978762848117375020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291885248) (lf 1144050653250650184) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 417827) (lf 98962489376803) (lf 118753161773064) (lf 417827)) (node (lf 12953575607) (lf 774706004842872862) (lf 12953575607) (lf 12953575607)) (node (lf 108807456308923179341512744) (lf 9297978763947629002798) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326259) (lf 85222217662472) (lf 3326259) (lf 3326259))) (node (node (lf 7046832169) (lf 5637767203) (lf 1153051256911921172) (lf 7046832169)) (node (lf 12175328511995280900106) (lf 963857188119035934) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16443662547) (lf 98961684234292) (lf 16443662547) (lf 16443662547)) (node (lf 3309933) (lf 17181138958) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764917767) (lf 756694358199435294) (lf 1130538757541249062) (lf 4764917767)) (node (lf 7852171301) (lf 756690504942682140) (lf 8707908145663846449220) (lf 7852171301)) (node (lf 778315) (lf 92366493614120) (lf 778315) (lf 778315)) (node (lf 141303956283625) (lf 1135012667535720512) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 118208171532423) (lf 107213927022636) (lf 140751984877656) (lf 118208171532423)) (node (lf 1564861) (lf 85768350040092) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 1116987273641525292) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 136347495825484) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130181) (lf 107214598144054) (lf 1071975465952673800) (lf 125905424130181)) (node (lf 565315) (lf 6715425577628246376478) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 95663149383726) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 138004279394312) (lf 3293509) (lf 3293509))) (node (node (lf 15772000427) (lf 10939531348) (lf 1153040261929697302) (lf 15772000427)) (node (lf 130856783528134) (lf 6641602578033813061672) (lf 130856783528134) (lf 130856783528134)) (node (lf 112434676543674628493180980) (lf 98963563380788) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3309943) (lf 1130531059751780372) (lf 3309943) (lf 3309943)))) (node (node (node (lf 42334217805837) (lf 107212987531294) (lf 138005084799024) (lf 42334217805837)) (node (lf 7986405415) (lf 9150359765465805717532) (lf 1153056759033544792) (lf 7986405415)) (node (lf 2056395) (lf 9372080988917983051816) (lf 2056395) (lf 2056395)) (node (lf 68727329366077) (lf 963875880890449984) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 729109) (lf 819750793317302307) (lf 1130538762238869612) (lf 729109)) (node (lf 1548349) (lf 85769423945756) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 9150548925446248644652) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 138546787516500) (lf 3440925) (lf 3440925))) (node (node (lf 96218610196615) (lf 105557948629027) (lf 140751984590860) (lf 96218610196615)) (node (lf 13222035588) (lf 819742001116659742) (lf 13222035588) (lf 13222035588)) (node (lf 1135037413930598572) (lf 9298122879135705120814) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391829) (lf 91269867290636) (lf 3391829) (lf 3391829))) (node (node (lf 90673421238059478307602444) (lf 1117010363385823299) (lf 7969885242734605287460) (lf 90673421238059478307602444)) (node (lf 12544308434414017740820) (lf 783718700582027304) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69827109511283) (lf 9372062981116543303732) (lf 69827109511283) (lf 69827109511283)) (node (lf 3408255) (lf 1130512368188047382) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597579) (lf 819740898585133084) (lf 1130512369127571492) (lf 1597579)) (node (lf 130853629149350) (lf 1135043456478969976) (lf 891820483057057840) (lf 130853629149350)) (node (lf 9076798002144061571270) (lf 819747498674798632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775440055) (lf 1116992771199696950) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 46731190509587) (lf 819747494782369827) (lf 1130538759554515012) (lf 46731190509587)) (node (lf 450613) (lf 810733702350274588) (lf 450613) (lf 450613)) (node (lf 193520556818520) (lf 810742498443296812) (lf 193520556818520) (lf 193520556818520)) (node (lf 140204310388959) (lf 136347495596104) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10551960982613777399830) (lf 819754099167117364) (lf 747687700647411720) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 9150341752166807830558) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 810743597954924590) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 1135043453861691504) (lf 3326247) (lf 3326247))) (node (node (lf 26940786663433) (lf 13086851144) (lf 7231871355800711905300) (lf 26940786663433)) (node (lf 57729259986953) (lf 963857187447865374) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946281) (lf 9297978767246163886132) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539297) (lf 10402267150) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 107212853477404) (lf 882796796832153638) (lf 13221666949)) (node (lf 1466419) (lf 7895918118056491204636) (lf 1108016358136594480) (lf 1466419)) (node (lf 66526963769429) (lf 92365419773992) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295513) (lf 1116992771199991862) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3691175955) (lf 1144021519011135528) (lf 140750777180230) (lf 3691175955)) (node (lf 991273) (lf 864776895999770652) (lf 991273) (lf 991273)) (node (lf 1876163) (lf 864785692092792876) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 136347495596108) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 1116991674574110772) (lf 891820483057057800) (lf 1466531)) (node (lf 12819292335) (lf 6641611579735509680158) (lf 12819292335) (lf 12819292335)) (node (lf 136904835915945) (lf 864786791604420654) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391803) (lf 91269867290632) (lf 3391803) (lf 3391803))) (node (node (lf 128104447402149) (lf 117660831105100) (lf 7305658333195195957270) (lf 128104447402149)) (node (lf 59928551710789) (lf 9371909846634584522782) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 1116991671688036404) (lf 2007157) (lf 2007157)) (node (lf 3375473) (lf 1130493676355878932) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13356032135) (lf 810737553727979550) (lf 138001863180336) (lf 13356032135)) (node (lf 134702322573477) (lf 9150341751067296202780) (lf 9002983994349209714758) (lf 134702322573477)) (node (lf 1827037) (lf 9150548923247225389096) (lf 1827037) (lf 1827037)) (node (lf 1153058410315284712) (lf 105559559340096) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 963857191810515078) (lf 94568939421740) (lf 1071984265065775208) (lf 963857191810515078)) (node (lf 2056381) (lf 1144000075715411996) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 94564443062316) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 1144050653250650188) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436549) (lf 963877534855512118) (lf 1062977062656868360) (lf 125906229436549)) (node (lf 1614019) (lf 810734799982854174) (lf 1614019) (lf 1614019)) (node (lf 62129722712141) (lf 1116988373153185838) (lf 62129722712141) (lf 62129722712141)) (node (lf 3293511) (lf 138004682096648) (lf 3293511) (lf 3293511))) (node (node (lf 1417261) (lf 13087146068) (lf 1153051257046138902) (lf 1417261)) (node (lf 102158438002440724053245970) (lf 774711499985092648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576181) (lf 963869283820683316) (lf 139104664576181) (lf 139104664576181)) (node (lf 3449251) (lf 1130537656821645332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 25840603750407) (lf 963877533244899358) (lf 17181925424) (lf 25840603750407)) (node (lf 65424633159703) (lf 6715398554930970476572) (lf 1153055660595642472) (lf 65424633159703)) (node (lf 16913244316) (lf 783720897994670124) (lf 16913244316) (lf 16913244316)) (node (lf 1711436586065690684) (lf 105560633245760) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 237595) (lf 878307492130979886) (lf 1130538762373087342) (lf 237595)) (node (lf 8389140541) (lf 1116978477548830748) (lf 8389140541) (lf 8389140541)) (node (lf 1892455) (lf 1116987273641721900) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 117655261151318) (lf 3359007) (lf 3359007))) (node (node (lf 127004935774343) (lf 105558753960000) (lf 140748628738062) (lf 127004935774343)) (node (lf 1630279) (lf 864777994706092062) (lf 1630279) (lf 1630279)) (node (lf 138554371768492) (lf 1135002771931267118) (lf 138554371768492) (lf 138554371768492)) (node (lf 3359063) (lf 108862053597196) (lf 3359063) (lf 3359063))) (node (node (lf 1062952877763674276) (lf 1144031961552699459) (lf 9076861023945032040484) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 6715425583125804515368) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440148023) (lf 864791189650931766) (lf 66528440148023) (lf 66528440148023)) (node (lf 3539327) (lf 1130531059885998102) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878288799225069596) (lf 1130537656955863062) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 136347495694403) (lf 1062940778772693030) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 7896017203845363302440) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113039213253971786519593046) (lf 9298023804341949300790) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1543675923) (lf 1116979577060089886) (lf 972885282054144068) (lf 1543675923)) (node (lf 105015642742935) (lf 7895990175650529263644) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604055) (lf 783720900679024684) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 1135012667536048192) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 95662612267043) (lf 675621309442588680) (lf 1269899)) (node (lf 8389107757) (lf 9372080982320913285148) (lf 8389107757) (lf 8389107757)) (node (lf 7986864231) (lf 1144008871808729132) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 1135024762163953750) (lf 3522847) (lf 3522847))) (node (node (lf 6715398561535624495238) (lf 105559559266368) (lf 140751984590862) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 864777997390446622) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324271) (lf 9298276001523035996206) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391835) (lf 138004279394316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 107212853280796) (lf 1062939682415673380) (lf 872488965)) (node (lf 62125695688749) (lf 1144052852273938499) (lf 1044943972181000240) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 864783492532666408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 1135007169977679926) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801187861) (lf 107213658685480) (lf 972886381565771846) (lf 46732801187861)) (node (lf 450601) (lf 819740898920677404) (lf 450601) (lf 450601)) (node (lf 827459) (lf 819749695013699628) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 1144031961552699464) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953313437) (lf 98961147199523) (lf 91262686642184) (lf 12953313437)) (node (lf 8523358271) (lf 6715389548831227346974) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 819750794525327406) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 138003205521435) (lf 3457325) (lf 3457325))) (node (node (lf 3288670245) (lf 6443040835) (lf 7969876226739257507860) (lf 3288670245)) (node (lf 12101532535098123534404) (lf 1144001175227039774) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13577312605488510992432) (lf 7896071253637961613364) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342691) (lf 127553751547918) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1543577607) (lf 1116999920441557020) (lf 1044926383417786406) (lf 1543577607)) (node (lf 16308936883) (lf 9371657643955939688476) (lf 8560181070686570725444) (lf 16308936883)) (node (lf 8120967257) (lf 963862685006004264) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 9372080996614564446262) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30238650327059) (lf 810742501865848876) (lf 1130533263338471512) (lf 30238650327059)) (node (lf 1007677) (lf 9298023790048298139676) (lf 1007677) (lf 1007677)) (node (lf 1892515) (lf 9298023798844391161900) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1117010363385823308) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 140750642249736) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 783713202218582046) (lf 17114325151) (lf 17114325151)) (node (lf 1117020816129425576) (lf 9298023799943902789678) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408193) (lf 138001863180296) (lf 3408193) (lf 3408193))) (node (node (lf 15570641062) (lf 13087146060) (lf 140747555078166) (lf 15570641062)) (node (lf 1495254455082893324) (lf 1116979577060458526) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 68727597867061) (lf 98962489573428) (lf 68727597867061) (lf 68727597867061)) (node (lf 3195253) (lf 882790749048438804) (lf 3195253) (lf 3195253)))) (node (node (node (lf 9740205152082650513412) (lf 878301993499017246) (lf 127553751547952) (lf 9740205152082650513412)) (node (lf 1098981675319574676) (lf 6715389547731715719196) (lf 1153051260267364422) (lf 1098981675319574676)) (node (lf 1827027) (lf 1134999473396383784) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 963875879145603136) (lf 1024123) (lf 1024123))) (node (node (lf 188437) (lf 94568939651116) (lf 1130538761970434152) (lf 188437)) (node (lf 1466539) (lf 1134992876326518812) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 963864884029325356) (lf 6778560549) (lf 6778560549)) (node (lf 3211535) (lf 1135024762163740756) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 107214598438966) (lf 82466593488908) (lf 1368103)) (node (lf 46734412161093) (lf 9297969747952281223198) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792429645) (lf 95665028497454) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391821) (lf 17181138952) (lf 3391821) (lf 3391821))) (node (node (lf 59926672416805) (lf 138546787287107) (lf 882795691481890852) (lf 59926672416805)) (node (lf 64327403610181) (lf 9371720700947792756776) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 1116991671688233012) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3416479) (lf 747682760361295894) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 783712100156727324) (lf 747687708499165220) (lf 1335429)) (node (lf 61026184060943) (lf 138551552344160) (lf 7969885243834116915238) (lf 61026184060943)) (node (lf 135804250415303) (lf 9297969753449839362088) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672243) (lf 1116992771199664182) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12013707411) (lf 1144001175226966046) (lf 1062957274601717828) (lf 12013707411)) (node (lf 1107989974220161190) (lf 9297942725255005323292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587351) (lf 6715425585324827770924) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529118) (lf 9372081002112122585152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279055281468424212) (lf 95663954616366) (lf 738672804676943880) (lf 1279055281468424212)) (node (lf 12953559197) (lf 6715371534432717832222) (lf 12953559197) (lf 12953559197)) (node (lf 7986798631) (lf 6715425586424339398702) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 9372081014206750490710) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707295297670) (lf 107215269527616) (lf 6124994653782087483412) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 86867056328734) (lf 14430036103) (lf 14430036103)) (node (lf 140203773485231) (lf 819754093060210740) (lf 140203773485231) (lf 140203773485231)) (node (lf 3318163) (lf 138005084798988) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 85767544659996) (lf 1130537657895387172) (lf 1409392645)) (node (lf 35737416605737) (lf 6420178592157042720796) (lf 1062968266563715120) (lf 35737416605737)) (node (lf 66526426882133) (lf 864783494948585512) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372063017957968363734) (lf 9150548930943806783542) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85771907383428) (lf 92369916264488) (lf 1062958374113345606) (lf 85771907383428)) (node (lf 8120705077) (lf 819740900531290140) (lf 8120705077) (lf 8120705077)) (node (lf 942147) (lf 819749696624312364) (lf 942147) (lf 942147)) (node (lf 141304224751809) (lf 139646433230920) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 303139) (lf 963869282075574307) (lf 140748628738056) (lf 303139)) (node (lf 4228243487) (lf 774706002963824670) (lf 4228243487) (lf 4228243487)) (node (lf 62129453998121) (lf 819750796135940142) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211569) (lf 16844439560) (lf 3211569) (lf 3211569))) (node (node (lf 7046766629) (lf 136352529055816) (lf 1153040261795479572) (lf 7046766629)) (node (lf 1663051) (lf 1116979577060229150) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 9298023803242437673012) (lf 1990771) (lf 1990771)) (node (lf 3309929) (lf 138004682096654) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617368583) (lf 1144003926019784732) (lf 1071947981182058534) (lf 2617368583)) (node (lf 3557187621) (lf 6715371533333206204444) (lf 9002983993249698086980) (lf 3557187621)) (node (lf 16644776150) (lf 1144006672785178664) (lf 16644776150) (lf 16644776150)) (node (lf 141303956300009) (lf 105559559307328) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118208171532435) (lf 819749701120606252) (lf 1130538760896692312) (lf 118208171532435)) (node (lf 1007679) (lf 1134992876326420508) (lf 1007679) (lf 1007679)) (node (lf 1990851) (lf 963864884029227052) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 136347495694412) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 878307492667850806) (lf 140750776483848) (lf 125905692598437)) (node (lf 17248559293) (lf 9150368773764572102686) (lf 17248559293) (lf 17248559293)) (node (lf 7315742795) (lf 963865983540854830) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 118757658394632) (lf 3547567) (lf 3547567))) (node (node (lf 90068884478223274941366282) (lf 139651063988300) (lf 7969885235038023893014) (lf 90068884478223274941366282)) (node (lf 1827015) (lf 9372062969021915398174) (lf 1827015) (lf 1827015)) (node (lf 112434676557187077582389300) (lf 1144013269854945332) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3211639) (lf 972862741596012564) (lf 3211639) (lf 3211639)))) (node (node (node (lf 24740957888517) (lf 86866250719262) (lf 130852286480432) (lf 24740957888517)) (node (lf 1499191) (lf 7895981168451274506268) (lf 1153051261475323992) (lf 1499191)) (node (lf 1728715) (lf 1144006672785473576) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 1135012667535818816) (lf 2056435) (lf 2056435))) (node (node (lf 729111) (lf 1144021519279570988) (lf 1130534364192292972) (lf 729111)) (node (lf 2056363) (lf 9150548916650155622428) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 1144008871808499756) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 138546787385428) (lf 3424537) (lf 3424537))) (node (node (lf 88859811120682653817520134) (lf 1144014371850010678) (lf 972885277557686284) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 819741998700740638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639725) (lf 963865984212058158) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227987) (lf 85222217662476) (lf 3227987) (lf 3227987))) (node (node (lf 90673421184014633310388236) (lf 117654187327555) (lf 140748494602276) (lf 90673421184014633310388236)) (node (lf 12544308436063486623812) (lf 783718698971414568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1135041812513980596) (lf 1135006070466281524) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3539325) (lf 882787994900324374) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335431) (lf 810737553593761820) (lf 882795697320525860) (lf 1335431)) (node (lf 131403384971431) (lf 138546787516483) (lf 9076861025044543668262) (lf 131403384971431)) (node (lf 118211661586583) (lf 819747496258879528) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672215) (lf 963870381587398710) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1220629) (lf 783718697226534947) (lf 1098986071620747332) (lf 1220629)) (node (lf 9076653868811560468630) (lf 810733699934355484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587295) (lf 810742496564248620) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 139646433067080) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282651873428) (lf 1135014320159031342) (lf 972859988789870600) (lf 990895282651873428)) (node (lf 16980091061) (lf 7895963155152276619294) (lf 16980091061) (lf 16980091061)) (node (lf 15638257863) (lf 810743596075876398) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 1135043453861691488) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 1135014321366990912) (lf 8559964871516177481748) (lf 22542605918217)) (node (lf 40136939708425) (lf 1134993975838048286) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 819754094670823476) (lf 16040911023) (lf 16040911023)) (node (lf 3473761) (lf 90170355646478) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 963877533110681628) (lf 140754334023716) (lf 4630683653)) (node (lf 11215908654132681343016) (lf 711654507863588892) (lf 140753058463792) (lf 11215908654132681343016)) (node (lf 6510288983) (lf 92364077596712) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 1116992771199860790) (lf 2039929) (lf 2039929))) (node (node (lf 98966516703364) (lf 1116985077504344104) (lf 1098987171132375110) (lf 98966516703364)) (node (lf 532521) (lf 9371765730346996776988) (lf 532521) (lf 532521)) (node (lf 1892581) (lf 9371765739143089799212) (lf 1892581) (lf 1892581)) (node (lf 141304291852480) (lf 117653516222540) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 1351843) (lf 98966986031156) (lf 127550328537096) (lf 1351843)) (node (lf 12953575599) (lf 9150359766565317345310) (lf 12953575599) (lf 12953575599)) (node (lf 108807751456828358694338600) (lf 9371765740242601426990) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 137998775795720) (lf 3424567) (lf 3424567))) (node (node (lf 57727649128457) (lf 5637767235) (lf 738672805482364950) (lf 57727649128457)) (node (lf 1925323) (lf 963857189192777758) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 963869282075738164) (lf 16443662515) (lf 16443662515)) (node (lf 3162479) (lf 17181925390) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4765048839) (lf 774708756708950046) (lf 140748629696550) (lf 4765048839)) (node (lf 7852171285) (lf 7895963154052764991516) (lf 9076861041537218084932) (lf 7852171285)) (node (lf 778267) (lf 1116985074618368040) (lf 778267) (lf 778267)) (node (lf 141303956283609) (lf 1144019866924679232) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 118209782210711) (lf 94563100622883) (lf 140754334449752) (lf 118209782210711)) (node (lf 1548467) (lf 85769423781916) (lf 1548467) (lf 1548467)) (node (lf 7315726437) (lf 1135001672419442732) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 138546787516492) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499013) (lf 100066497560630) (lf 1098997064119549960) (lf 99517413499013)) (node (lf 581699) (lf 7084360459103108497438) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 963865983540887598) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 129752774836232) (lf 3162439) (lf 3162439))) (node (node (lf 11745452171) (lf 6443139139) (lf 8707908120375079010326) (lf 11745452171)) (node (lf 1728595) (lf 6715389554328785485864) (lf 1728595) (lf 1728595)) (node (lf 112434676557187076642734132) (lf 1135006070466052148) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3342711) (lf 1062934734143586324) (lf 3342711) (lf 3342711)))) (node (node (node (lf 9887652997285959254020) (lf 86867056287774) (lf 135250333057072) (lf 9887652997285959254020)) (node (lf 7986405399) (lf 9297933718055750565916) (lf 8781713156148537688168) (lf 7986405399)) (node (lf 1663131) (lf 6641611587432091074604) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756268) (lf 9150548936441364922432) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 729097) (lf 819750800632234030) (lf 140754334613612) (lf 729097)) (node (lf 4362575925) (lf 1116978477548699676) (lf 4362575925) (lf 4362575925)) (node (lf 16443547845) (lf 9298122878036193493036) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 139646433362004) (lf 3473693) (lf 3473693))) (node (node (lf 127005338443943) (lf 105557948653632) (lf 1062977062656868364) (lf 127005338443943)) (node (lf 125357547602052) (lf 9150404802561591132190) (lf 125357547602052) (lf 125357547602052)) (node (lf 130307833233580) (lf 9371909855430677545006) (lf 130307833233580) (lf 130307833233580)) (node (lf 3424597) (lf 137999849668620) (lf 3424597) (lf 3424597))) (node (node (lf 130303739125925) (lf 1117010368419266646) (lf 8707836070477622345764) (lf 130303739125925)) (node (lf 12544308436063486509076) (lf 783718701655769128) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 69827109511255) (lf 9372080995515052818484) (lf 69827109511255) (lf 69827109511255)) (node (lf 3441023) (lf 972862741730230294) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335443) (lf 878301993364799516) (lf 972867689868099620) (lf 1335443)) (node (lf 130854635823274) (lf 1135043453861691459) (lf 972885277557686320) (lf 130854635823274)) (node (lf 8191327264458147414166) (lf 9150404808059149271080) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775308983) (lf 1135007169977614390) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3557007381) (lf 819747502097350696) (lf 140750642249755) (lf 3557007381)) (node (lf 8120623157) (lf 9150395794262824747036) (lf 8120623157) (lf 8120623157)) (node (lf 23623114846) (lf 9150395803058917769260) (lf 23623114846) (lf 23623114846)) (node (lf 9445881521099734106334) (lf 139646433132616) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399822) (lf 864790088797028387) (lf 90163174998024) (lf 10551960982613777399822)) (node (lf 1564735) (lf 9297915704756752678942) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 9150395804158429397038) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 1144050653250650224) (lf 3457321) (lf 3457321))) (node (node (lf 57727649128487) (lf 5637734467) (lf 972858889278455828) (lf 57727649128487)) (node (lf 57730333745221) (lf 86867861667870) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856946225) (lf 9371765743541136310324) (lf 62129856946225) (lf 62129856946225)) (node (lf 3162467) (lf 107762541953038) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221798021) (lf 89620667564060) (lf 1130511269750145062) (lf 13221798021)) (node (lf 3691421747) (lf 711654509474201628) (lf 140753461166128) (lf 3691421747)) (node (lf 6510288981) (lf 92366493515816) (lf 6510288981) (lf 6510288981)) (node (lf 8121147497) (lf 1135007169977909302) (lf 8121147497) (lf 8121147497))) (node (node (lf 2080563207) (lf 783720896249823267) (lf 140750776918086) (lf 2080563207)) (node (lf 11511308769138041061416) (lf 7896071240443822080028) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1876131) (lf 7896071249239915102252) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 138546787287116) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 972885277557686280) (lf 1351717)) (node (lf 12819292319) (lf 6715398556030482104350) (lf 12819292319) (lf 12819292319)) (node (lf 136904835899561) (lf 7896071250339426730030) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 137999849668616) (lf 3506491) (lf 3506491))) (node (node (lf 11342758052) (lf 10939531340) (lf 1153012774138593302) (lf 11342758052)) (node (lf 42336231399437) (lf 86868935573534) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867123) (lf 1135006070465953844) (lf 68727597867123) (lf 68727597867123)) (node (lf 3408241) (lf 747682760227078164) (lf 3408241) (lf 3408241)))) (node (node (node (lf 108862792450183) (lf 810734798842003486) (lf 108862053597232) (lf 108862792450183)) (node (lf 103915996881045) (lf 9297915703657241051164) (lf 9076770970644182138950) (lf 103915996881045)) (node (lf 1810643) (lf 9298122875837170237480) (lf 1810643) (lf 1810643)) (node (lf 1153058410315284696) (lf 105560633081920) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 963870386419851410) (lf 94564442800163) (lf 1130534363923857512) (lf 963870386419851410)) (node (lf 1564851) (lf 963856087936303132) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 94565516804140) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 1144052852273938508) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855906) (lf 100062001020963) (lf 1108015258624950280) (lf 8412526040113757855906)) (node (lf 1630403) (lf 7896017198347805163550) (lf 1630403) (lf 1630403)) (node (lf 68726792478797) (lf 1135002771931103278) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342663) (lf 134150821412872) (lf 3342663) (lf 3342663))) (node (node (lf 24741897609229) (lf 136350381572180) (lf 9003083047152732979222) (lf 24741897609229)) (node (lf 16309215443) (lf 7895981175048344272936) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 9150548929844295155764) (lf 139104933028069) (lf 139104933028069)) (node (lf 3187075) (lf 1130538756333289492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9961448981879698046982) (lf 86867861594142) (lf 891820483057057819) (lf 9961448981879698046982)) (node (lf 93696104730988573316399126) (lf 7084333436405832597532) (lf 1153056760107286632) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 783720898263105580) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 1116998268757999680) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253979) (lf 95662343831587) (lf 140754334629998) (lf 253979)) (node (lf 4094074925) (lf 1134992876326748188) (lf 4094074925) (lf 4094074925)) (node (lf 7449944167) (lf 1135001672419639340) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 1117010363385905238) (lf 3408159) (lf 3408159))) (node (node (lf 100617059360903) (lf 107215269298240) (lf 118753161773070) (lf 100617059360903)) (node (lf 56630687899719) (lf 864777994974527518) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1144009971320225838) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 138001997414412) (lf 3408215) (lf 3408215))) (node (node (lf 129753983303844) (lf 1144031966183538774) (lf 1153051257985663012) (lf 129753983303844)) (node (lf 65426781003799) (lf 7084360464600666636328) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 7896071254737473241142) (lf 69826975260759) (lf 69826975260759)) (node (lf 107214463729699) (lf 1062934734277804054) (lf 107214463729699) (lf 107214463729699)))))))
set_option maxRecDepth 524288 in
private def p40149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f0a995c48326551ece3f087b2a7cb138c1f685d2a7c7020c372c7df0dc915b60f484df078615b239dc7f30e760b4a9f0c53f09a54ebe098819d275d4f7e2d9862ea5b304e496c53dda71a020a9e1d3690b62182c9e1871ca7b7187c14953d180ae4f429ecc30d03f54f5e1c393d581061ba43ad53d384e605ba3eac4a7094a128c20186db04ee1d743ea860aa7a34eac9d2936982624da22b6c54d0ad94f3e28b9302a79b13142638022a74b4e943ae53cb8a1a0e1a20ac41508f14c6e1af851526354f262848386a78f012c1c353c58c1e134a144c04b27550a0e141828905e54f0e3a187d68f431f843d084b48c1b14341ab86db08061d7430687d58f1e1f520c6c13903194f0630587c50fbe1f329dfc4ed06f14ef6098804926d3143c9b453bb8aa215da1bcc35d06f14ee62d9867f0bcd4ede37986fea76b076417953b3805a10921bcc03d06f14ec6098851102dd4ebe105816ca75b1d749d2816ca7570d5c28683fb07111e7e00480190f3d4ea60048015015d4e9e3a88758a74b1e3c38d53a38992166a9d0c4d70a6d4e6e9cd8536a73f14dc9cec38727374d343d45399841a05b2212c35509c60f9c1b7438586ae0e12211c42308ce10929cbc5b309ee134a9cac3e906dd4e4e1ae879e8db714342018388824304849bd42958f1e1b6a149c29305be0a529c8c4eb0cb2151a9a3c12f268d4e3e2f382470af14e3638b86e98fa21ba29c5c00d0012036a9c4c00901b909b630b861901bd09a613682d704d14e1e07f866909060ccc349929902394b6602e92d88c0f12d430387a10fc21f3a972c34525c94c76276854081c7118c22e83410d45037e071801501bd17c630c931c8bd70c9424293348afb0af415b8dac8af317c425d85ea897315f425c8578a70b1fac393c7c30e4d4e0e2818536a7030a2c0e0537f8aa2166a9bec33d05194dee04680dca6f312dc25c859a8f631d0c3d84145825e00c40f58144a6ef023405947db85a61f6c3f153758272063e291818ea6e70cdc97753718ffa1d06169874f0e811cde3fb87dd0e6d4dbe28d86990c610dee1ae84fb06f54db6318862f0516107a3e3c7e10f8d4dae09d81d300454d5e0259356a6d309d40b75367802e134a9b2c511070f0d5c1c345d586ae015c1c4414989ca05242ea93638e1e1f2e3dc87caa6c3090c179535f85b60bb40fd535d8272147c269535b8e261b52385c0670e161f8436b47318fa21cc29acc7130f514d5e1ab83870eaf019c3ab87df0da94d560e882189fbb094c7ee535387de1fa43bbc7dd0eed16e6269866f0b7211e29a8c5130a851f9615482bb1bf11f6e3f9873a8d931f94364879309391b2e36587da86db0d541b6534f86ae0e0a9a6c7df0ead4d2e13a8c14a69304bc0a246798cce19e233bc6670ced16d633785b508f14d1e12984dd006a051a9a2c4db073e14da9a1c08d015d4d0624b83470d494cd699a849ca67f19b4247862b0d454aae16782c125554cf607f832b0182047298ac32326294cee33485f70d1d4ce618385690cf94cde24f933586964cce3cc879b0e954cc621d84988f7f15843df532f86761a92344c4090f021c02087c0fd093a0fac08740b78cd61a1c34485b309e2134a058c0b1001a02da996c03d06e91b0600386c10d7d4cae24f869526534a5c3c846ef8fba1bba993c3450d4d4c962768372a64713bc0de8544a643168427f8538a63f13740a2530386be4c0a98ec3410d414c6e2078390a633092c179531784860a3a98ac2fd06954c4e01e80b28d4f19b435347398f721ce2988c35d06f54c3e1ae8137007e008a986c4f306e54c2e2c587a90f6f1f7c3db43cf879a0f3c20b8478a6133ebc7d68478a60f4c143d5437789f600fc1bb47558f1e1d52982c7e10e1518ce2d98632a60710441c85301811e0bca975c08d00760984059406b820e01aa12ec25d09f216dc2f746fda5d61bf297fc57f043d1b4e37e86d325fb1e4424f52fb89ea15da97cc3d1043d4bde336818f0a3e148c35352f58a460632979c139031d4bc604980daa5df074410f52ed8b32087a975c7f30f214ba626485e8a5cf4b4c24f52e58cda124c2cc86a4a5c704e4292818ea5c31ab43548e80a5bf1d4c371c7d10dc54b7635586ad1db54b6e33586888ea31f843a852d98a4a063296bc7910efb1fcc3be52d58de61e4a392c7e70e494b4e94f87928f031b2c3c052d18eaa1e3c38852cf861a4aea350c66d0d414b363a887e10f5519ee2e383030cf51f063e085a8a597074410d52c98a2a15022a5c4b70c6115262a484b70a954b1e36787eca58b156c95d47f18a3618c23e0c7f10fe61ef2366c6cd0f814b0e18292aaa5834a5c3f152b586024ad295fc29705ce088a95ec13b027a0bca95dc1d104014ae629685aaa56f199c33d52b58cce171c33d52b38e8e1bce3f386f2a563052c18981faa55f0d841b18478a55b0f6420452ab8ac619f2954c243254f074418982f2a54b03f408752a3a53e1d1a3cfc4f706f11d3638487138fbe1c4a368c6d10e991af635e879f09691cb63e1872c8e531fcc39452a1837216b23dfc5a90cfa1efc94fc7e70fc94a763a2929b8fe61bf294cc7fb0e0b1e6c38252978fe61fc294ac2d7051d4a4e18a8264a5230c4c0fe528f86964a363f887f30e891b3e36786f8a51703f417d810ea51303fc242832502394a1e2ac82ed08f1) (ReplayFast.packedGroup 6 0x457c1ce9265074a49b494093030a4a485c8c58049042601a49ee947e881b4f8c93c915f0746495c072932d2365102e1e6840d081611e2a3fc2132875050e1298142a72700f49c9547d805a4d5aa23c1bd288d4e662859398a7c7462c9f19178a8eb0954a3a547b89d619542a053e3a2be48e4940820f008a5194013806927c651e68af806701ee03ac078926d23b646cc9e793bf24ca0e5c92b547789ce0db2a34c50b004e51a2a3ac4e5028d51ce1cb8386a8e3009c9ab546f84860a42a36d1b301e2457aa35c0f1236551a6109806728cf4d6c0b65465a2be06cc91c53e3a7c61b52a31c059288d5186075915ea8bf14940c5545d8d761b7c03c5405809e5012a2dc03103ca4d22a2cc3f90715515e029827327f9515601c8395028e4c1c9c1543da87a1eaaa29c243067a0a42a28c3132575513e2778160a89b4c143d58534a8970fa41b754498a261502a23c51909de51160c6818b02c64aa40b0544385c20802a20c4fb02c150fe246841ca87b4c140a3543b8a0a06940b65439867e0a42a1bc24d01614fce02a93f28c67148c1458632a86b046409654338f221272a18c6fb022150be19a8350a85b127439a8792a7ab01449e4820f27a950ae1218262a853148c0c547ad8c161e143d6542783b2134aa12c30b04c9508e107858aa73f140c26d939ea8431254091541f81761b0296fc4df00d200cc0f4807925be0db2a0ec51309d2150aa0dc34105e55066379928aa7a7014c9e953f98b6619249fc478f8aa21e3aa0bc4db0c8a05baa0ac4d90c8614daa09c4e306dd50469fe93a50711503e24a833f02455036105816c8fc3144410587e0800f001c041540580d2478e10591e2a7eb1ea429953dfa7ba05aa9d3c5150c964f7a003c6e9000d14ee9d383888a7314ec2518538a7e31ea429853e9892e048a80ed01b203a11e295fc33d257d4f0e027820b0a0a05b29dcc4db0a694ebe28e8390a75b18e42995397a6ca4e369d293b0a52b4a541a8536d8546365a3f9c7f326c94cee26c86430a754ce62799310a63f14fc97bc6530cb216ec26952c3a6ca144410587f2a50f4a7c3c351e381064e340b647f38ebe1c740b647e78fce47b40cd91e28fcf068c0da91e08fc34f740b847df8a4a0e423eec2f30aae166a3eac52326d9052609781488f7f199c3df441989ae10623e9c50528091f4628493ac8c1b015430647c380aa1f523dcc13925ed1e9e33892868f4b0e649fa47a3808a4fc23cdc275278515b62cf856c8f3301249d7478f86ba4e5a36dc3570db51e36097931e8f17199c99c4789890e4cea08fc0ff023d050e0978142828f04bc0a3411181fa0442085c0fd0215043607e810c86e30d541b8411d81fe047208dc0ff023505c6098817082d704c40b5438986ae0e220b6c13102d91a4633486908d2f19a434b46938cd21a4a347c6690d1d1e1e33392c28cf7199c33d438b86ae0e2a33ec6670cf91a5633486948e9f19249dc47078e9e1c1a37dc74f0df51cf63cd873c8ed71e6c3cc47438f361daa361c7430d851b1e3a186c68ddb1d0c37646dd8e861b72362c78f0d891d763c7875c8dd71e3c37547698f861da23b1c7c30ec51c7e3e1871e8ec31f743b047358fce1cd2390c7e70e411d9e3f387668e7f1fcc39f47858f721f4a0e7c7d1039d09063f082408dc31f8437043b58fbe0ed235dc7df0d7512d63d384b48ee31e9425a476f8f4612d222dc78d08b51d963c4845a8e7f1e1422d473d8f16116a39ac78708b50f763b883dc8e671dbc1ee43b58eca0ed2169c73f05a51c8639e82d284831ccc12046c38e6a09020e7c721039d001e36180068d771aec00346c58d8a001a363c6c7000d4f9e2648574a79301449e453b180ae4ec2144c39b051105162708144a6cb015c9b25347835e4d1a996c35d26594cbe336932ea61b0d74986532586ba4c92981c05b26054c8e28c9322812b041404a45bb8cde16ea0edc13b03b51a7e336869e8d4719b435146a58cda1a920c5c1390315062609c8188822f040408b4165826e05920b1c13702c5057e09b815e82c304dc0b041878272061a1bac35d06e9156633885588d0f19ac34346858cd61a121c8c35f07210f8e1b183e28247040c091468b8cd61a2a9cdc309256d0dce1ae8372a5eb016497a535989264fa29a0c52127cd4cfe1a0933ea5c719b49a052cd80ba4b8a1bbc35d06ed1f3617382e1051d0e0e281835727360e0a102c39f259905be282813126b205ba0ffc1ff05b2081235fc59d0a6112c63d587a90fc21f7c35f87cd000e12c4305540b80d2020aa04c5510ae54aa619e92a88127024c07046f98df20b4c3cd873e8e3b1d0c38e4419836a10629e9c1a327a5501e1fc80e0a7f3146c9fc5395891e4c9a966c037268a4b349ca5405834618fc9b49359a6b214da97ac13905164bd2a01d39d0a6918ce3268632a80311bc21353ff8f261dd63f38774a72b0d5426d9394a7e70d5c9f9436f86aa0dba9fec13102dd4f4e098850527a54fee18b82f2a75b04c49e4821327594fe634c862e831f016409c828b031d4ee627893b8a7ef140c1c353f589b219049c153f387fa0e229ccc13127314fc628293aea7df136c27f85a10a694fb6281939c8f631b743d88534a7d71ec436e53e98b324c9a20cc5a30a69105620c8414a79f016c9e753e786be016c20d8390a7870684024850f0c76)) (q (ReplayFast.packedGroup 6 0xd7c1e1905f133a23561cb8f40809f0b6c1768201020a0b8c08388d52a620864a9d953d026e4c3c011835f2a7e3dd47b58f7b1efa013c96183971e5154fe0f49541118154f617182db05da080446a82192a620414083953f03d254f4460802306ba550646c83c3207a082c7cf553f9eea3dac7b9820b03ce2302a9ec2e305b60bb410088d5043254c4a9e81e9097e23641e1931111ce168c845553d83d2230426684c7097e239c2cd822d11a22364988854107861ab4850553b91aa0414083953b03d2230411588e911ce008aa9bc105020e54daa9dc1911eea064c0cf8f73289e3e12a9cd35b00cd54de0b08137097a008a46cc105020e236446d8022aa6754cc0c981a91e7954ce807819d1e7154c616d82ed0402235408281072a62008ca99908f2a6b12fc9885533a09604dc81381931f12504c38487132a660f4485755338a22015ca99553185b60bb410088d520963e241ae835f211e42bc019851100ae54c481381e509ce064c9a487090e2654cea068faaaa63412c1af90af0a220d748478033097a05840c88f572a5b0e5c9ab544d8a4e071a46ac105020e04e4011835d06be12f4a268f89211e42bc01988d5204e05840c881bd1eae43641d1952b8a064d5a46ac4bd0a3e079446a90d92a5206442a2552986ba423c273803306be42bc7ab83972a5523561af90af06ba423c1ca88d4a89b0d741af88c303ce138446d95291ef63df401c952d1f0a168c2818395035651343c6552d88ca079c46d95290a3e0b6c47485612a5a3e4aa97c0f71f0154a60f3835d0a3e0b6c23283c32a52422c4748561214254b6475947b0d1554ae025870aaa53079c2d188e8918712f41af835d118607a446d83c3202e42040b081bd1e8a422c1ce88d4918704140808f2901e202bc7b648c1820a041c46188c10045549e0f38f72aa4b00ec79480f11ed9046e061811aaa4701d4088552186c60d7c20f551f8922187c06b8420aa3b04ec09c8218aa37033c06a8022aa33120c33480fd0e69545e2288422aa2b05ec0e1551383ae087aa88c5dd0bca134aa87c483291a4ca424e550d8902120c73d45ed898612dc2f6548d865a5232a85d2d5093d11a623784690841542608f81f58dfa12720f7c1f5058607baa83d29729ca15fc1ea5401891a50041ea5505890612145c65503863a1a1aa80c3d908620fcaa6cc47b29b153de17c822529ed53fe2cc821ca9fb0d14110c617091e1a8a10ec22105c20872a7dc61726b153e6364878aa9ef07340f854f582e60a4aa79c33d02e653c63e6821a82cb13bc0b254ef868a1a92946d28d0d2506262918188a9db0f8404a54eb86224b6aa74d3410fbe0a3aa68d4d10fd1539e2c294e58666122c34a54a7812e529a879c4f121e615da9d1c4c32745476e0e691daa94b089ca5254e38e761c8c0f654e180b2061aa6fc6190d455236241948ca9bb0df41ea54db839a089c0f854d9863a4b6aa6bc09707e153562f08686a9a713c49dd54d18eee0fca204c0b90811533e1dc806aa99b05fc9be54cb8d8a1dc2a59c487296553261938692a98f1fbca4a54c58606173495b54c383a216641a2821ea983052c13154bf8b0a1a52a5ec14b037d52ee1218266a91f122ca4754b9a54619f23a1c74307891cde39b8692a96f147c0c454b5a52e1a520cbc19724091dee37d877aa96717dc34954b183f613d40b154af8612156c33e54ad829652a4a55c67f03f952a60a58264a94f16f413354a58b0a1f063e08694a947158c3c3938503d9528694c811e8b6b16d42f6549f813e4a92a4ec2e703f9526e17081fca933156c1e254978b8a4ada1e3c455078d52562e2939aa92715a457f546b80ea51aaa48c6050d25523e196948d8bf21a4aa43c23f0e7551ae1b3948728d60f2aa43c2ff00ea029c08554798a320622a36c3c728d71da437b54658be61a4a3a1c7430fd9518e2e2926aa89707eca1bc1d50ae546f601e9338a25302e42f98290a22b2cd403a8a40a22305cc10c415f89de057a029d1bd00a6015c02a911080a746f48948053222946f60238049009646f2a09c4e728b550460d39280a7f7069ca2d53dd89d6462a940c03928ea4b4421252658a2205b292bc5ed0bce090c9fd470b8e16516a90bd3dd05e546ce015870b28c1462e28986550a85457e1f69412a1eb0fe41379410881b519420650f3899217b2206d26522be462c02291b324ae00b403386d5269a43cc90b840d07a243d293cd437028d49968d99257081a457c1cb9280a47301a40b591fd80fe031c36051db8e761c8c0f851b3a65a51b28bcc0290742512a87ad36524c943ce8af9239036643cc8fe802b290e49e48c5804528f21b5c98280f123664efc92b84e728b645e2879d15f290e49e487a90f3037a476ca31803b28d5522e0c592a90319522601d84f904c2058aa43c40d2502457ca43802722f1521e281915f073a48e40db9356a8c31374a2d53e38a060e7401584dd24d94f762ab81daa3b751848ed528187a24992206d3e324f24a04a32840d27ba47f48bc92392907137427f85a1289a516aa40c027008a019a9eed3e324f24a04a409483052a1ebc9ee5483a2be520c022918aa90b10443ef5483881a457c8bc802728ca019aa40c5a124714f76206928127c649e427f94650a6a4ee426a9257007e4c42936c7b100cd1036936840d23b549b68bc93e324f2) (q (ReplayFast.packedGroup 6 0x3d3c0f4802507b62304489854f8e1a1b8c796806900f10f6e1c98cca876b0fac16d82ed0402013c11d8f2508523ca40f4802501f6040c46c835509be0f0c46b8b2d19ba3cb4242849b00d21e4403c86df0dc60f443a98f4906e23e4c35d83db0e7e153c1da48d9809e08ec1f58f2903d200944608f45025e00f448983d11e920d5c7c98f2d00d223627c9c0511e59244e27093fa91b33f6c79847b189d619642a043eb84760fac3d883d11ef91ec61f5823b009e00947b589131f0a144c0d987b1072e0e6c7bd8f81263a196c7c947b1804a244c7c2804b00ce1b5c36a8751260a1c4c3d888d9037a3dd4288940c8f633dcc27087b091b300940828107261e00ec7bd8f6d09be45e48af8f8127223e323d8d52726923dca1f5c23b009e009416d82ed04020fac46c87b11f4e244e02585a309ae06dc1ce850324d91ec6025835703d2009403487b11226422c01f803d20463f4c09781a9028a3f6e384870d0d761b8c04c807692270e5c96f47b18b46135c0db839d0a061ec4a4048d987a207a485585a311b200f444a48d992264202464c3c307460db2284d35b29010fae28481a909c2516c38882950476013c01283d107d61c2ca40804b1f450fae16d88c90a2607a4176820107d60e5c46c9097007a03c47ed48d988ca0b6c345813f05d2099412a903519290fae23282db0d1606a4270945b0e221d540f4802505da080485b83eb11b23f3e32d90bc91b34c7484083c306e233842e28ce287d742dc09f82db05d2429c1d09081007a09ac7e5825907d6325a464c51309d61504a3d865901ee434a284c1e9009e0b6c1768201020a041c28488c9037e4c3c01d84ef02a2462c7e783c311b13f3e16d8465192a3f3c96d8655056a33827e7c10114da325404f8c9505c60ba47e38fcf19c217a414f85b3051e32a27e7c65919960e847e7518b88ca0b6c080868b231632545368ce319b217340538fdaa3170f0c84b8fc704ae40d664e85611941232628481e904760b6c1768201119254cc9dc84eb231640d29dcc2db08ca1a2c5f28be30ac22f72464c23b009e0b6c1768201020a041c987803b09de057c0f482db05d206cc9dc450983d208ec02782db05da080408282e9020e06cc4648509261e00ec277815f2773099c5ee918b07864282464c1bd009e14267cb8069036607a401288c90dae1b8403c83c30a114b7e1e192de8f6b1ed43aa836c84770bb4171821f04753eee982872e91833d1401f8f38912b03c47e54509a02e00f40788fba8477230411d85091e720b6c1768201009e22542cf952717c6072446486d90e623efc7cb501f890a5422464c02508ee11b423284731192019c025804701ee40747f193cf203d232607880f701d63eec80f8fe3007a4f3c80b83972035142679c81912a6606dc0c58519204508ee460823b032254cc0d481ab031614647a9423b8a120b6c1768201009e230444a95270b3e0514386873104760d243d3c101020604b2284c2db05da080402788c1112a549c232846d08ee11cc3d380251ee63ca427081a926921c2438985091eea01249cc45098a9a167c7b984e1004a06a49a493050f561c24097800f00220b6c17493b91f0a146497988c91ef60d5428486bd0b5e134c2758f8d04ca095464e45098a0e14247c88f7d263654ba464cf73025e003c00882db05d200f42768f6d04c6134c12985af119231dc35e85070b123e443118ca2a77313fc29a83a3073a0e947bd8f7d1f0200f4a428f6d01ca3dba7dfc20f04712256a93902b1eb63efc0978f8b004a040408181a9028a22545e98a4916121c449dc8fd9007a424c1e18bdca7733e2c7d6806900fa02643624fbf9f1606440a2870d0dc63efc01e8f5b01e23f627dfcf8b004a040c84983c318fe2cb423b846d08ca11cc03c807b2611230602782db05da08040828101020e4c3c01d88c121263e2c7ad8fd9078607a45368fbf02a2027c64a4fbf97ba06740db904f21ba239e28c818a9183041c082930f009e0b6c1768201118254942cf81e911ce244e1e18cde91cf07a47a288e7207a062c29285192102422c1ce81b717b5239e106819d17a5230601d8107020a4c3c01281512a4a23047a288d981e23f1a461c40f052123060f481010786137c2b68c7f14da32543da820d0eaa0db41b880a71f7e3cc40de83a31fa5013e16d82ed040204141718107009e239c09b813f261e54dca988023118223640f488c31f163dd410d859f041a244a46cc35f05da04041718f8921da423c85788d90436412c106890900ea205246cc509006606440de8f5721b20e5c02580670b424fac9dc48c185b60bb410088e72a62013c17188d921da54a410f88c0aa53083c7d548d985b60bb41008107020a239c09b80232a6204fc02782e31186086c46c953c91cf013c16d82ed04020b8ca9a821f2a4e041408388c12a7a23648769027041a412c09c8023098a062c0c8952891b323641e18105020e550401184bf11ce4c44a9f554186ba23a4a9fc59f212554f64608105020e3e247c5859f041a3dd409c88e90045549ea9e95271f1154f60f281e9204d54eea9d820f0416413aa9dc47708da11942398f9b041a4c22a9ac2db05da080483595351ef1013e16d82ed0402013c8358f792a6254d680981eb020a041c46c83c320b60d74a9a8022aa633de48358105020e04dc987802320b6) (ReplayFast.packedGroup 6 0x4c3484040b5813a137c7948f5b1e7216840f281ab28c21c343988fbf1e59027602384df05da04141718107261e02747948f5b1e8a16841ca8f491e5a087c10780b50322067ca2f8f3c816b041c082813706be008c0808bf71516053464380751ab502760838105261e04dc26f81b707460e7484990810b420d7c011803b1f8e424c176810105c6087c7cf820f17ee2a2c0a8809f1a39011e26f842521da06dc9dc83db004e011ca9580b4808f027487684df084a4ee41ed8107020a4c3c09b835f004600ec0db82ed05c64be402386d5052a1c4c3d786e1112a3eb43d1904f0a4a4c0c3ff48958b424fbc6a9820f1f3d1ffe7ec80e520051b8686493ef210d011e013948100ce3e9402388c11f2902d67ed8894813b43b426f842527720f6c0138107020a4c3c02784f5026e06dc0808551263a42f41aa84db07a23e8c034804529021b5c36a87510dc21c4c372836f0f46020c82082070aee147c0c581dd029a052c03b8023016a3f2c04e80a70ffe1b0298ed0ed09be10949dc931d07b7041c082930f09be3e047bd935b07b63e2a9adc107020a4c3c7bd802d09b6137c0db85a109fe4fbc9ad87a91efa4d349e343db805a0f6a9dcc4df21da4f342d093b91ee63e2c01583db87a20f6c7be53cfa0e63dea9dcc4df279a168487681b7004e4ee426f81b708ee11b4232847307a240ac8d9804526114f368768425279a0b6c17681fb02022b3466980751d254f3626f81b71f023dcc26e802b26b63df4281804b28054d6e26f81b707a23e2c27f853527d64d6a9dcd52b036e11dc236846508e640748d980451f454d6e033804726b54e467b680e526b723047b7531d804e0f6a98dcf731efa012c9f150eda1da3d6c26f85a11eb60bb41718f2d043e083c6a9527980d24f52876c4df036a013c7b390ed1e8a3ca41e88f490a0649b493c8f62a5ef0fe406e52798aa23e4c31c8f5f09e219fc2b9526d8aa2146c34c859b1e5a081c034918b80a24f5a7c9cf93273d45e60d59460a1db3ca426f804f05da041416d8107261e07ec79c81ab29063d6c839c55109e615da212c4df009e0bb408282db020e109407b8f291e8a13cc98781fb1e7206aca309483260a3d6c3d5855120e619047af8f670cfe15d2839c107020a4c3c79c81ab09ba4e0c83950bd87a24202212c4df0c8a109284bc04b07113f6e0828101007602ba212c4db020a04040da8fdb0a6e08143d58751260a03dc7948f310066504c2128f391ebe00ec13080b49fb713fc2818fdb01ee41ce1e88f489fb703dc7ad48d78aa24d7226fc8d709bd1d3e99c905a8c7b140431e853689bf137c833874f03723d023a7c4df20ce3f6c3a78f4107460dcc82d48c1820a040c20880dc8e9f137c83388c1004a418c0278f41212e1d3c033501382ae07ea3a7c2950f5e1b5c982901320b6136c83985370e9e18fc83b507389fe140c83783d120bd1d3ea0a90730e9e41ea809c03f007a404c9a38fc2a12f012c024804720be40e47f5852526053f6e460802520c6137c833804f09aa12dc27984f520b63f6c02090671e820e8c8098101212e1c4493c5097852a019c025804720be4c0c7f54fdb835e404a46ac105020202ba460c10502023d0407880af1f85137e083810509be3f6c0118913009e23041af905f06ba416c26584e905da0b6c171846505d21d4c3d8865b0ca61a1c83b857503f64c8c46a9039051e40d613a89509fb7013c09b82db05da07ec26684e90aed244e0828107279923661d086d70daa1d449a693b3051241cc325907689bf3d0426f804f032213a42a28519034240e246bc0f71e81137e26f88c19e8203dc83144df89be416c01288c109fa145c82f952d1e81230602788c10ea713a42a044df809e13a401f803d20263d040d684df0ea623042a047558aa24bdc2a047539f863d0408184fd0a32145c81c905f009203947f5836d07f24e2c13793b10e361d741c544e184ea2ff21b6c10502060372030c4e90a89013e027806106da416c01f90131e8206b416d82ed0402013c030906b1ef20db482d84df007e00f47e180250eaa419c80981450e220a547a084e10ea6417c025839d00cd1d4e981875289c3419c8098145260a1eac384871303d613847a0846d05c613f446b839d20be0f44292852120de40e40e190770d4e167402493fd17ce17e429948d7a02607ac7a0810502062f6c072951501b63faa3aac03f202641ac7bc81450e121c4c01e8fc31e82040c3aa88d720be146481c93b101ca09bc9c58fea91af4c74460c65b20f51d569e7875381ca3faa26fc03d1f861d4c7a0436d80c23de4835804f06da07ac26f90128ea703cc831436d80c2013c1b684df80763d040788fc286db01847bc906b009e009416d82ed04023d0480983c309be0bb417182e9035a05145ee8711039206fc3aa851906da0e5c1d0905f20c64c0c98d92f905224bca11dc1010161018611d80611ead0f6e0db952a80c308ec02783db211e00947c48061204e00ec1da40618352504c388829500c242bc025839700cd01860d494130e220a5438486e500c252047d5406180c20f448768fab07d701a4107808287b700f47ab83b581e23f5a11dc3b5009e08ec1f58f291e9e0f447a483db078623047a284e112264c143d593251ea6168c0d58503073214d21edc3eb0476013c16d82ed04023ca41da83d11e92)))) (q (q (ReplayFast.packedGroup 6 0x3d0417682db01d21e947a981bd03f63ce40f287fe8f4b06442a880591e6a0ff402180190732140c1c287590eba4c143d791790f4a3ce47af84f526ba16cc3228f630f8614da074c51f0aa2166c02c8f3507fa010c00c82e908e652dc44a83850eb24c140748f31114e3d4c8bc8f3909ea52249ae86230b75229e2a882e305d213a4a0e935d0c260a4244ac399114d1e8e01287571e7a016479a83fd085211b4239837d083e3ca403480430f4605d40bf8183112a020c374875b0716140c453c0611ea522561fe8f291e820bb416d810304023d5c0f48cad01822cc23ffd0731e8a0e4c79a83fd085211b4239837d083e333a3d1c02500b23cd41fe842908da11cc1be841f0f463d4c1cc8d4e8f470404214846d08e60df40128059083e3cd41fe8a871e520bb416d93231aae07ec03a8c828eaf3d040cd80251e82144479480690086478a3a9c61708391d367c281e52045137e26f8f7a8e63187c148470d88ee11b423284731efa079480e44df83ca405a1f5c25517a9020607b9086808f03ac7b74025808e137c04080251f0a43747a9870d0e621d34823819d00924e6438b86e907d51d361af90dd020a041c09c8023007a00ec84590230352504c38486e507d73e9c02283ea8e63011c0128f5301e23f4a386c047004a42ac02380251ea6020486e8f8509be1c34845839724f23e9a386d30d009d0096040847708da009428b83d4804b0bb404082db004a07ec02784e90e1a0522388cf75209e410493c8f9a8e1b04dc082810706be008c0a685448a9f3dec7be8f8127664eac7c6864b1f210f6e013802d1ef5052623b846d07a901069748574804b013c25c846505b600943438107020a13a42bb84cb099a008c260808109be156c176810105c60ba402083db0292054410d85410c9e1abc147953b0a9e1c443868c87151634746ad946b1acd1c4663d8d3b1a2234f4a358a7e8e1b08cc63c829918ed153e63e8d53046634e211dd0b721f24f247d8404185b60ba40128265009e153c083810509d215dc26584cd004608ec020409d9f22426c11b9030804b013c25c867f020e041427485770996133401180250982153c08085450a821ec40c8864b0bc202741ed80b100810276027854f013a020426f871121f6413c7d6850f0e191c4682b850b1f6a1c3602287990e1a1c6c03482951f023dec1d080668e1b01148f1454f89d20dca04ec4df0102013c79484b91e8a3d6c27482ed05c602741ed821b09d20f6c79e820d1ece19fc09b8f451ebe05242a7803b02a23cc41f682571a2d153e2748105020e008c265857682930b6c174815f029254da1edc2db05d214640de854302be54dc2f081498076099a04ecf5b1e720f6c04e81e50ce600cc16d82e91ece19fc2a78f5f04ca09540a483671925153e33f8f5f0b623d8c327875287b73ce427e85190a2e3cf4a998f49041a015ca09874d02d9027627393fb03ca00cc2a7408181020f6c04e46e18dc20e6c1cb90868dc342041d090a68db300ac0138f7287b7013c27493ba846f06a4a09409d809e0204839804709be3e147a9908b0366027481194130e220a5411b94811f4d08de1cb86d8813b13d49dd4081809e011c26f82ed05b607ec1ed870d1f0a06cc0ee84f5013a08dc0838105261e422c1aa80270dc20f44855804b0102019c10386d50dca502c7d346e1a18643941b686d987a242aa1b6c04b0eae0a2211bc027020e0414987908b09ea0f44855804b046e13f4489851f0076411c7e9819d01ca019c7fd86d506da4d341fc9096846f0f44855804b004e08dc872850d0db206440ce904703163e9c103806927ad1b66286804b020a040c03386d5269a1b6c84b92f71ff508de1e890ab06aa154437081b3046e0d2487486990d6d08de025802700ce020436c82070e6208da040c0270096019c36a86e5269a1b5c7d39357070a4d9403480810956411c360818f01923fea370c2db08ca194432686e08e1b144c027855105b60bb40fd846d05c61c343ff88950d461e8a44ac51305b60bb40fd804f0aa222543d1d3230f45225602782db05da07ec27a85510d5215ca3ffc51309ea15023d1c2ed05c608642cd470d8a26013c16d82ed03f613d42a0804f0aa20b6c17681fb09ea1194327864b0dc31a1c2b943db89be011c02782db05da07ec27a809d020e041498781371e523d147a9851307a20f6c7a786e1004600ec0a681571e62150c1f487a31e9e3d24080846d08e63d8c20e83fb1ba2027c56f46e187b60f442898107020a4c3c27a86e11e7a06f40c685430e1a1e8e3278f668e1b041423682e305d211cc081841d01ba0a42370c3db1e9e3d2428984f508da11cc37085430e1a3d8c20e83fb033622aa386cf4f1e8a192c7af819b07ce229a370c51107b63d3c0c893d1084b3d8c9368f6687b7144c27a81370aa20b8c17484730ea6194c2a293231ec60a3c98f90351e7902760838105261e0f4404e8f491e8a3d4c1c985130a823d3c32d8f66813b02741cb83a12156429c2898fcf0a810276840908b0736144c2a090870cb64282023c04f05da041416d8107008e02741ed930f03f641ca1edc3d1016a0e8c1ce90bc816b3d241ca8f44813b011c26f804f013a02d41d283a3073a0f6c7c08f7b1efa46f49c843db87b64c34849425984b22f521edc1b7261a168480b8f9f03ca51847dd8fbe8357) (q (ReplayFast.packedGroup 6 0x1fca02fd39d2829011e14a80250086006405e804f019213d402390ab20be3e8c7be806900be520436a87130dca4f0c8208083040e083c85985510a3e4d742a893a30ae6154400b801905b6119407481ab016d03a623682e305d211cc2dd867f0d45017e1d183772101011e01280bd00be0e7428180e900b251c402340e9873a009402180bd01d2009c7bc8f6b25863dd2074c503073a02f49ab405f804a010c00480bd009e419c7c28fa7004e109403386d50e26017c7fd8059208e14443cc405f809e419c7d38f85004a0024212927921ba154402180bd004e019c36a934d019213d414a801700320b6c23280b90db6017c872851f01d2081c0d580b7281106ae2a886990b3503a60278009084a010c05e802700ce1b54372940a81930a540128043017a013c17682e302064d7c36c81ab00ce1b5c36a9305269a12ac1ab80e9040e08640bf821f00b205d426f906720463e147d38ffb025e1c2c0f280690d82128c58480c90711137e1ab8025008602f436c80670daa1b949a6935f0a060e2426f8f971ee63f8c034807f0192032c44e86ba89bf009402180bd00ce1b549a6850307120d5c37286d7025e137c7ce8f791fd601a436080c900fd137e05e8503009e46cca3e93ce895742ac82f870d0f1a406a074c0e9017a1b640278295035654ac01281c302fa016402180bd0db2013c14a81ab00ce1b549a686d7260a005c83390231f0a3e9c7fd94130e1649e436d908b09ca4374872878f21c106ae0128009084a42ac1d181aa884b0e741cb9339211503a614a80e902910dee7cb93c9205503a614a86d9017a03a4212905f2a56419a074c295009e4d7c839857f017a03a45e9870d09be0e5c5f740e9a6be04041bd80e917c6296c03a8c4a86f7040c1138b09065e2f840818b09090a11b4239849f0f224a6c94b933d023a53945eb80b901862f9c5ef862b084d0a56012805d06f6070c17182ed0432010c00480bd009e0f4499c8295208e403c81c8f75095640f214ac02500860a5483790dd20563e2c84984ab874646ca14ac6d926be0094021816d0e360a5403384ab04262f4c28484df07461d32284d0670746416a0b6c50b273205b41098f9c86f7009402e81c706f512ae7d383a31f3d0dee1bd90671ef200947ce805d2072010c05e84ab28d20f4483744ab87460ddc82d43b5a5ce19f21bdc02500ba02f41bd83d12a750dee171802505da017410c805b05d2040c585838f17de2fd45f984850866126c3c8929b267a0a345f540bd806202f40d980eb1fd502f6018802500b202f2063c711207102f60d081b3207102d63158296809f02f405a908f009e031c7ff805b1eae42bc1ce90d9277e0ed2063cf57009e002407288d51fad02f605a908f009e010c00482ed05b6040c1bd8f57018e017402c8fab215e3ffc1ab906b04023e24013948100d21b5c36a934d0a1205e4255886f16da02f4360450997b65104a9344ab86ae010c28486c109564d5a284c0c90709031e7d5904b1eae0dec02780c71ffe016c857851120d63e242848798818f412c7ab837b009e010c8358f890416009ca408069018e1b521bdcf5706f61d5c86c437b816a423c027800903620dec8134757809e00240c882ed05b641ac10081a9289e409a05ad06b1eae06cc02787571eae00b4835805d215e02d402180670dae4c143ad84a30a06436499190272a4e4d223adc04f0eae017485780b528fa3d5a3abd06b016a013c021904b1eae00b40ce875b215e14443ab475ba0d6412c7ab819d005a02d4027804300b63eac7ff820b00ce1b5406380691f111d5e7d595390f3102d60278f57072e42bc02d80b482d70414083813900ba008a063c1310dca1c4c0b6816b00fe12a406386ba8eab122c08f46e7807654da2d7c3090cf91096833839d20bd096602e945e82871c9c3a440fb8916523c94c933c81d34c6c7c240b581d63ffa018c0311e59022e274801700320ba423985130ea900c67a0802500623d2402e805b05c60bb410c8f3d0416022c79a8f3d05c60ba4146819b04e62faa045c0311e9206447a0802500ba3cf402d8f2900d2010c1058f3504e64f7a018c08b03221d5c7a086e7041e3d6c1ab8f2900d200940048031037a3d4c1bd850306fa3d1405a92df1eae3e4c31f84248063009402c8f351e523d0402180091e721e9401881e5025e064404386bb0e12050a045cf41004a1d5c02c8f3501d20d5c79480691e4a010c17680fb05b6040c2d781fb1e7204bc0f28031034e09645f08b091e8a121424d94130f221c2435d8bdd011618361df873e8b5f1d5c7a086e7041e3d6c10394b70eb63d4c137851f004a016479a837d1e52006412c8f45016a4b7c7ab855109ea166c9ae868d0b5e188c3068f628eb7009402c800900320bb416d944f114e080212ccf291e82009400482ed05b60404174933927521e7c1008f571e623d7c0f494411e7209ac0d382588dcf0094794875700b23cd41ab80690086002404186e70eb61e8c36080870f4b235479847a3806200cc79c83771e891d6e1be84ab025e4f5c79c8377264602d47a9475786fa3ca40348f41004a010c0818f3d00be082c28887e1010609bc37480df0eb65162074c0250eae3cf402c8f3507fa10a4236847306fa107c7948f4105da0b6c3d18207041e3d6c07482011eae07a4667844519e103a601280591e52) (ReplayFast.packedGroup 6 0x146c9d18630a0d71fec3828602a0cf05641ed4f63868a3d8a831c61908ed417e24388c0a0b71a24225505786864a9a827c2b71165412e30f8f00a08f10c495650418c3e035c148503d88921104776460389164cf2300c6010c061af49f8503980b2500280dc2431f9e4aa4337901a9ebf4a949cd80971ebd40d615b82a318353e2e24b83471f150916122808d04c540c617e92b6a05718ac353502785760adc632502385f60be4538501b84864aa419e8671199d3d8e2ca858f1ec5038e354861901c61a1a80bc5e302a609a2807c1d91ed915661db858d0ab110262f98408a0074abc05b4fff827e09927fdc5f326b13fde1b383ca9fe71e3c7f3d29902393f8e3c7912902393dae09e8f6a9fb34bfca724fd785be098a7e9c67103aa0bca7e7c31302b2178c132427984f208527e5c6191f093f1e2b181cd03d93efe0ac85e304d13eee24986a49f6b16f444e4f2d9e5a1c2a7d8c105048a4a9a7d6c309254a4b1c9cd4faba9ee3e9e39386f69f4b01640c54fa388623bb27cfc5e704cd3e7605480ab00453e6e22e81169f2f0aec1518e369f2b4acc1a54f9386460c945a54f918aa207f27c6c31305ce096c0fd4f8b8f7201640914f898a3e04e40a484d303aa080a7c2c4930d453e0e17382d905da3d5a7c0c2e705b209927bece2b01862dca7bdc2470b753de61328267007605827bac6cd0e91238647088e509a528065008a0509a53dce2b18cdc9edf185c9ca4f6d876e15627b5c24500453d9e2f1865c9ec70c4c95392bd048e134a7afc5bd04d53cc63148f309eb70d1433686290c463d5e95e942705e53d4e1918f528387052c0e14f53864234ba7a7c24705e53d26a4e826a9e8b0bcc95e81d509a53d0602c87b89e7b055c0ff4f39892e0d1c3534f358b2a134a798c62309a53cb630c93589e531d6c6e94f25867e0bca6b3c0cb091204726a9c5610cf9353e0a981c89a4f15fc10a4ccf89a62f5c0c0828e98fb090c44e4bf78b821e825ebc6130c3a134a5e9c24328712db60a581c892270cc4a5249038612528a480c6692655041e1ca8106813b195c04e44e789ce5152063c39f018d23661ca939e91ab13dc1b948c1866252fa26fc48109bd032627f80c89157012ca39411b8912046a453c301293d227618994a8912f0124a3f473386b61cca1eec35b07b91b0e09a86c2848304d412041cf8266073a44ac3052a451e3e245878e8e9b0cb43a6446d862e11b2437c30902210ba624982e88fff00e4a3b41ab8a3606aa3f9c05724c91f861d093b2806f00dc8af4633882618ca3efc19f27851b6e02a86da8fa3083c3e1c54d0b151c5e24a871682d70d7c0b547c1807e51023d8c47b2a051e9e02e87de8f4b0ccc94d929709161e3c08e85f3017210823d1c301088e127496a949e8f33122c3f187ef25364a5c368811f29ca083c98a478f86661a4a3c6c3090de64a7c95294a727351d6e050875786124a923a7c17326f91d3624394908e2f0d0c091471189061272386d4fb0e171ae497246e9862604049548463022d1b9606092888db3120424e46d39f063e0423c468981ae503a22bc689023909e694b86950d22115c13c873a8d830b8416a81fc8d7f1224061811c8a9f19a4995853b8afe4dca285c49d0a134ca434944df88564ab2255c33d2221128e1938585045a1f0223bc497068e1a8a236c5e10d09109617382d7029607f21edc313293a09921bdc31302965274a54436d85fa525a174c5930c2a1a7a171c1110df61fbc33e42958b1a134a11bc6d3023d05be30a93c482db0d1c9f4414989e2235a083c503005a136c0839383088610e429d836e820f00b43d587a90ea24d341b780ed8862425a074c0492875032626b86be818f068ca0b409d8cfe1ac2018c27302dd00a6014803081170a44966408180ae032203fc0570fa1011e01c84e7269100a60278047013a0524023802901d2009402d804f267213a428b854100fe022c1d08080811703ac7fb407f85b60b8c32d83510f4d00a604580e9009e02f4176810505c6041c14a802906be05ac10c83d12a762404011804300b60b8c17682192a7623fc48182e900ce1b5c36a87130dca01fc0b68f751f363f9c063828d1a4d01fe23b846d08ca11cc7c5904f261248e4801402988da00a4232847708e6013c02380e9267242047be808b052a02f4012804300ce1b5c9828237203a1b54372871306aa0bb41718fa3013a01a4859821f02da083c820807f037a016444b941f1fe5027607680248053011c04e802700520f6c9df8f6c852b4ce41ed423b80324d9a063c06923f902760278047004a03b402580bd00ce1b54389808b01d213a499c80c70a32012c03386d5269a4c8c1bd86d7260a1d441be854128ea08ec3d8864b0a9e0274a09836d210d031e1be80c72a764992076c017003213a417682e30aa2144c26985450a8203b42cd8175043103b623682e305d211cc30786a328f616ea045c04f01d203b482f8295008e4ce482d84e9017a022c831802d0096019c1b688d9259241da045c47708da009404583d4852b0e5c3a740ed81d2013c076829520c60e843a74295804a3e741af80e902d640e40248047017a013c045906f02da084c38b86e928163de2076c0251f3a0d7c074816b2072012402380bd009e03b4831808b20de51a47bc40ed804a016c0768fea81d3002401240c98a22))) (q (ReplayFast.packedGroup 6 0x15c42ef8684a347095412991a2aa6303f407f8a3eaa531f8c3c352f180b24bc2a92c09f2a49490619e952880834904020923a83bf0bfc0ef8255049e54c2acfc61f01b9567618883352aa5561e2b19586ab37084c90555998692553415d8de6ab2f00ec0fd559584fa0472ac9c0d70e2d4db6156936cab230bf433e553daa7a36a2ac7c3671cd116e629085b8ab1b028ca80558b86560ccc71d5589839a0bfc39055878b8e19e2ac2c4f503914ece19993b29fe70cf40b9833309161d3c7f9828eab07158c183929f0cf951ae0e683070cce1c94390824f1f8d3b467b98ed119fe15947894f73a8d615847b9546ba8d633eaac0c8a7155d55fe18d85d90d0d55f618d82f2aaf713d42b955798682124cab5858d0d4d400e1a3866d02064af480192daaaef186435355758f0a1822801c56f200555ce37988a6aae3156c0ff54878652521aab7c5c51ba516de2db85e8aadb1724777556b8926134c79885930d4d55a619d86ad06a1549e19b830d2a4d559e125828eaacb05cc19e92caaa3b0d0ca8e55638a560d9c1d35561a52e3f62aafc57f0d1d55760e884aaaab70c0c6a95559a98e4b1ca625557890e376aaaad4a70fe954ee0b393da85a30b4411e953aaaa71abc1a85551856a3c5aaa7c321064e38eaaa6c2ad056a39fa0f0c1e126e140ae1a0902aaa97145c269554985ae0a42aa3c53f038d548e3549062a9b74a5c4604fa7a9b63e9ca9145ed8b6617b43185339a67234bc1968d7eaa8b0ad46bd52bf82e64afaa9fc17309560874a07c2e7281d53c619e81732a7e1c143fd878f29ca17cc2bf94f0aa7f0ccc245811d017254fc255554386821864aa0c6ad0d454a5619a86ad0c324a527e5c3411f9554fe173874e9f0b0d0430c86ad1f0954f614e82ad1c01529e18494a6aa770a3ca9bc1670429540ea8188a6814b1ab4972409b813602943635535853a54ce15a8e36aa631d043f78678808313c4020552f850208620b1c4ef02c554b67f187e3256954a694b8fe305ce3f62a93c1d1258a1fd47ec552581462b82a8ac4ef03fd540e37d87ef256953de2de865ea9bf0ac415e8de6a98f0c0405392a4a58b0c2494f92c49acf0cac6b354bf8fc619ea962d2c50cf952a6604829d1835529e379929f254a095c9cd54a5866e0d42009c01303b5528e15382b11b2d528627585e8a937084439d45d78fda1b3c45345d18c063c52252c5d7094a1742a4bc2f903d94bb61a192ec9e6b163c79a549189ba051aa47c55307a9521618b93c30d15520e18b80112a225206133803b04c951fe35592e4a8fb09940a98576a8e7122c199811c8eab0ccc3aa4f97a8e63e5c700473181721cc2a3bcfe30e8940f681e8e9908863aaaa39cf97055239fa956d2ad216e319281ad0351c020a9c6165471a8be4f0aa35c5691d9951a606280c1176951862bf821ca8bf13c42ba545b81560574134540f8d32503aa2ac1d7299d51060bf821c8b4f1b342d35385a70a19e2a1dc48f0d4d4ab685b92aca8735394199848b2941058613193cd02c1509e07d8962a83b32bc68080fb19f9505e12185e30bb6333a9dac6712769504e34c82f3281f085c147540d8b22165c269540b898215d28ded297237a19a419580ff25364a5c9f8873b0396087aa01c0d3019a008a9fec05904314fee132803b26854fc6196848b0f1e09ec08e4f4f8cde3d3a9f5c21f0432147c0c64ee188863b829f4c47b02025364801855125c54f8e2f086a90f61152e2d9854b0bcd4f7e17c834a9a4f059c69353d78b7a025ca805041867e41024dfc9bf1386008a9eac5bd1ffd4f465a58d7f0c0634ba7f1c48b06664a6c94b8fe2a79f0d04a6f53cd84c613e413353c98be6109a792c2431e494f1613282f3027e072c0f6515f891210c48af42d38e0a0b4a9e1c26509ea3de29dfc44106ce0fbc9dcc45907894ecea5993ab8ff61c1435f53a99f4e07c213cc3310e5209e29cfc0d722514e76193834aa72b124409153918c320a429b3c6690cce3c6a951d2a306954d7e050844307ed4d6e29585aca6a3028484d53498a4218c299cc329066238ea995c1af24094c76197833117894c6e37b872703dd4c3e15d8a08a473125c95750bd8a2642f28f0c5fd08af0f642448456836307440fe41998b1a48e20cbc19923da065c89b4199833206940d891e0a6130bec97fc0a12549400e335847725c6125c28d9002a04f409c61682bd1cfd4bde1898261022d4ba6a4d83508333447c0cc9126a5870ddc0fd52ad8552306a93cc011004202ba85bc2a7216d49b628f859aa4cb124c35286a30b1a3cc291cc5932a2147f618985e50ae21a128f1c5190a853fce2f980b91fe546f62bf94e4a36716f4132517987be18442ed8f7aa2bf0f6422b4fe78666122c7f394e4a253090c14650fb88a20d9c92950f988a248ca7afc3091ebd43b689d91a501ca471a874d29b0c050b8e18482e2a1cb4a5c3a650e1a1ba06d47aa446188ba11841ea50dd9e8606e483450d988ea0f52864d03b03423d0a861d3510a8642f628a86a6a16f0af471b50b385ce07ea857d0eb03723da2855c0af04c5429e2a193510a2a1a82850c5150c61426e18492a50df6531a14ac49305d20a54352509389120ccc3a680cb1fcd423e19894b2a117096c17950878fda1b3c3ad5081a25e06b48f250778626055c0558262a0e7090c30c828ea0df) (q (ReplayFast.packedGroup 6 0x48449189202abff0c140885123836a06cc0d39122abfb0b5414855fb8f1629a2ae9c3052ba557e621989a308562682219c4330876274aafbc895194957d6241848509022ef2af9d2c70f1557c619286beabdf01649bd55ed862657ae3c695e985ce0802af3c48d07a9151ead98546a94f123420f446788ce529a37ec6fd093d579629284d2ab8b0ccc4805227888e111475a5221a4420e5c913522dab8a48b40dc9134807f00fc1ba55e3841a45eaaead24d227e57548a85133a26e44c41ca9132abc30c5c34555dfaae21fea284c509093d52d6a5a8790abbb0b7c16a8264abb304dcaec55db88f61a2a870c3271201437687090dcab9b04e4ae655d38612331a792c1031e4943860d990e0a40b195c133512da25a481292dc483093d4936ae9924d072e496aaecc13b03f9575eae9913f2bab0e548a455d3873a0e8c92255d18f162d42ae7d135035a47aa9cec2fd273957361af85250f4e45e42694095862a3e747b58094ab97156c01455c98f162a3aae3c0eb238157160d981b522a1570e08992af1f391cde27584ef04c909fe39b827eab8310fc5744f49887e10dc733403f807e3d22adfc3172a221a2a285c4830a1544b60da81b3033644b2adec0eb226956ee18a8f6b04ce099409b8f9c831f063c20e55b9865e56aaad9c1372b6556de192834a9e8b0c4c7a255b59cc2331444a8ac4ab6704e40df55b18de62252ad7c32f1a75188e1a086232acd56b617d82f905fa29da37ec6fd023956ae24281f50239569e79886a6a83719b4121941a9e930c4c01e8f48ab030b9c16c826aa40b560490281b9224d56060d081a3226d3a76223843f088a3a72ab8c76b093d4846107820b242148c61099230a5470bf49519030975f111c21f8baea9a70c8ca69556f865e0cac692555185462cfa8b6d16d03d647aaa9ac485064a08daa94c447087e39b2a84c32f203d537e43a88590f162232a69c321167d16ce12185b2812b045c011845f012952fe24283252a11529e23783d49f3f44d4078919e8b67099c2d98f9ea9471dac250549f886e111c21f8ee49f3f4f347cf546b890210129e8c437088e39da7ecd29703a20cf47ec536788be16ea959c89525664f7a98dc0750aca4c6c44a5339864e0c945e24fa780ea15947d3528782562a6a8cec32f0d7d169e2d387f8a2231ec4a6994d8a09713c42bb404182560102794c059083d0106794804129453ca619a904b15363ca418883509e533ca4186942e9e5337a46f28c9b0f0e1fb43678f28a0970cd402094df20d60d44ace830d0562412c52c506b8562318a825c30117c2319c04f904a8b2f06042cb821c80830104972849306764cbc351858d025204ac1a88311061a41ac6f2893b126e2d8468d8a9b1bd2326c1979287044e158c6cb80c10552379c136816f238a14fcac2506b86760d4418683112a6241ac8ce953504424ce4888832f053a38e46578e2b044e51ac37f86bea673569c5b9519da67e4f3caa295ad2aa20cbc15a919d15ed41ae57a8bbf1af20a74197906b1c694b0e184929f2ae219f2943d33f285e376c188830d0d7e37a464d91a9a50e1bfa8cec8a70de21bec94d87ef0d7e4ad477f506ba67e3bf4395c72b0d7d1be607d8de68ba323049608d5280830104094812b0ba21be4188835105c20c7c19b906b1bd62a6c5b08d971a36122c30185850dfe1c1437987fb0d2e374c0588db901424bfc1828c9b04ea08046e392c30ade0d9c8d4926d233941aea53831106a20cdc094812b0ba2527c245906b11821fd4379829d2b0141ae9e88a890e5755cc37f46f9825204ac2e886f91bd62a6c5b08de91b2e180c37f86f31e511be6095812920d60b5417a82d9061a1be410f857f294e56b4a72848b2ac21fec37894be8df34d9ca9893390e562bec6bf8e3b1a02027c11f81cd0df24a92835c351066e41aca53c29d1c7541aea538e39178635f4245906aa94f527c245952911824f4454494a70dfd54a63fa87fb0de652fe382933d2b01527e14e8b728e5754c4ad6848b297e527c71c872b1af952fe2458c85195e41ae83588c0a93f4444460822728d61fd2888c29d1a5d174657a8bbf1bca38d42e886ff0de6531c775472b8b0a122c07f823f065a19a41139589039a1fd437f872aa0974a949638786808350bc19a82d705ea0b64188830f061a04a4ad59111209601046f58a9b16c237a4a948c9a808356acad68041293e55bc6808cfd1fc652fa020d5452aa20104acac2b519f901062b181cd0082171c12a890315ed412ead5904b1bd62d846f48c9b1a36122c2b188c12b074b0433e504bab56412ca4f95ad2ade3404aca8a70aadf089c6bf8a892a533f8ca94549f9afa089c67f504bab5654c49b395ad20963c6c57d956f1a01412e7f186f10fc6412ca4f8a70a097412c54487871af9412e24583330b0a23043fa87f90ff6560cac4872d0e0a0b4435f904aab5b28fc599956f178556ae78a8af5177e3794acac8a71fc61bc2ab7c5d70f0d1cae39586972b2a0852a54c23f2b1104860908292a947528ca5454dfa9be302415a8c64a8d30c3c1a84f7da8d23df22f4c4f90bd155b6ab7956d1bd155be2e3956eab5305cc3e684aaab4f0a745b052178036092490b55a5889a48ca9f4c347020219b418e92bd27d156661a3906304420382aa6d54d2b3236a2ad1c13d003e005c06e8296ab43) (ReplayFast.packedGroup 6 0x32e619e95a6986f02843ab92d52519294e19d95408f6b1ed4529914e86f3193c3298379186e1ed48a3924b268203ac8e64c378c9e194c1bc8c3707420e4c65c9341229d32e6327865306f230dc1d080ef223530de7b9925286f3193c329829b06f230dc8ad80f5221930de07b80f1235d294e92583a124c11ed63da915b072e494a3dac3930736451a2eac195241515b6024819d00cd129628885d486e30f0c01987b50ad90a6e27686530c9e0a6c929864f0ca60a6c8ad864f0ca6294cb13829b986e294c14d84ed09d213bc26a864b0c9e18dc1b880f719724594892803907ce095425294749973193c27680f7228d0dc61b89161074249621b8c0f70ac615848929165228e0f9c023803906e130de529853f09da13bc28a86530c9e47cc8fc83a107265094892861f032a42048a7805d0319294e14d8ef50a7e13a4277864f14a630dc72a8c2529b211b48078ab91b4232e4724814100ea15948b54c3794a60a6c29f84ed09d2192c329864f23fe310c8078c3917b645bc61b51ff8c9e194c32584e909da14fc14d8a53055647fc23682b7188547fe6df900f1b6a324c6d9916f8aca4a0a529c29b1dea14fc27484ef0c96194c327916f23fe294c9748c010542363a974ca530c9e194c32584ef09d214fc77a829b22de47fc15582991829294e14d864f0ca6192c27784e90a7e3bd48b791ff0be6187c30c92e914a60aac6224a538be6193c32584ef09d214fc14d86531dea45bc8ff861f0c324ba452982ab1875294e32786530c9613bc274853f1dea0a6c8b791ff0be6187c30c8a5325d337046008db7046a3152529cc5514a608b4119823517de2f6c968c3192575294e2438c55299208d4aaa8a52a3ff47fc6d0526786664eac3c751ff856230928b7d16f23fe37e41538c24a3ff309430f82431c9a3f3c1328cb925d2158c937926723fe0ff497a91dca2df45bc15182b70be6305430f8619187631546224f959f2a4a2a946c42b0db145be119823507b62f6a62ac327090e4a349ce429b9dea14fc14d8c3f056e394214dc64f0ca613b429f8ef50536494c62a916f056e39ac2168e74a2df193c32984ed0a7e3bd414d925318aa187c8b784411cd545be150932898ab30bc62a8c5b0c3e0a8c60e4c55885a315214dc29b0c9e194c2208f73ac4e456a14dc53f1ee60e4c1d08c550a7e3bd473582a12652193c32584ef0536187c121826525d2453a7b9c64f0ca6192c27784e909da14fc77a916f1ee60a6c73584d505464ca41218fcf056e2f8c937856925a14ca615b8c1c853714fc14d8c0b1dea36ac327865309da37546dd82a11b32187c6ee842d2652494a14dc53f1dea0a6c61f82ab1ca14d8e24195df29910a6e32786530c9613bc27484ed0a7e3bd48b78f73053630bc62a85cd26c60a6460e53638c3e4d8c62d429b8c9e194c32584ef09d213b429f8ef522de3dcc1558e6b0b9a0a6c701861f1cea4d8e2169272a2df5364236900f22de39f472f8dab198639446178e6b06ce050421d91f0a2df45bc61f82ab1b7545be9b18a5b18aa2f8c6258c63087601d41b3916ea6c70aac6f28dd52c424ca66ea83671b914ba616a82d726821e9c1464f739dea14fc74382b718d93bd627684e909de192c329864f26c63dcc77a5201890a127c994878e9deb586c77a9219056236fa77ad2e92c363bd490092192b9e08c41588ca0a403586c22284411ddd3bd6b0d8ef52c363c4c21d8065227e0d9c76b4f73a6c613b4277864b0ca6193c7b991f923e60f9c8b281ad240147ce8f99146a84b50940ca9124a84b42048a387a70726453a7b9cf7326c613bc32582a7056238946ea824328494a0eb119282a4330c2caee8350a0d741ac6f24509890614228f9c1ad23e53dceb1284e909de193c90c85630ac23dcc9748ccb888a332a7b9d2e91ee548669b184e909de193cb1551ffa3fe065490c562ba476069c8ff5625a6c613bc329864f23f347e40d6915aa6c714fc27684e909de192c329864f2c4a4d8a974c30d25d158a609580aeac4f0e5c075926126824752968d1f924e600e4a3a8371a5a20dc2b12d627187e318c22296272c4a49bc8fc92730ad209545f183db1815589eb12856124de158494191ff24b24a041c99267268203bc8ee5625986e31242228c4b24de47e4939856304aa2f741ed8c02ac4749bc1f39258ac4310ec929561d8ac24a0a9b1c64b09d2193c29f84ef0ca6586c6218c67088a5872252d36309495876b0d8c67189a31b4095961d14be07fc63a8be525ca0c147d38bf8ac3f043496a849aac3b17cc285922123f249cc199832d17f2095458f8c21181e1c5c1429424ac370c443425619888e1282b0bc0c1065656aa9dbc757276e0472b0ac23327bd584e388850b0f264a7c31d9030ac230bf4119856329724f7aaf0c5e12bc1583e2d486cd0f2d5836a51874aac170d1435056098d564cfa9b8c669039a4dc44605607890210d424e54d1a98a1734a68560586024a92910c3310a15487691083a3073a4872b01c7cf0c15574e1a192ee820f012c08355a185f6574a807c31b2b4116462c8900e85b70bb4014855b05b608022a7c3330a9d52b618994aca63f14f498f54e980b653a2b00c445087e392aa5ac43714ad419e27590668f330c8c3cc5231890652d424e521185762d3a8c2c2652726098a8bdd20322f64614106917ea407))))) (q (q (q (ReplayFast.packedGroup 6 0x508c797402780a606f40c880271eaa3d0c281805f05123d4432283850f524d341c38f4723fe148c7b2841987f64d3a1c3c387004e0a247a8805f083213e47b083e71d3510660138053037a3d541448f510c8a136c1c3805f06ae19c4337866d026e10647ac89ad1d6226ac9ae84d31eba05ec291854d1c1a18047b244198ce219ac2b94387804e014c0de8f551e8619c433585a32af63d621c2d3830a72135482a428980be014c0de80271eaa140c7a181910cda0a243ae87af083250547ac8f61013a3da2144c053004e06f47aa805f27ee09860288f2e80cf104c9c6405f80a606f401395a71ea9009e1be8053037a017cae78053037a017c025837d04c21d7c36e8067004e3e1a130c26123fe13f49e3426180a606f402f804b06fa423401680670daa09849a6828900960e1c286864b21cd0a261be804b00be014c0de908d005a019c36a934d0dae1d4413090c50fc20a2487190e70c9243aa033c053037a019a130c04b0daa4d3413093cb21cd0986025934907f20e1202fc053032219c43378503073a017c1ae84fb23fe4d7429193ed282a0984322863f219e58ac88042618ce219ac9d08261264215cc87742618ce219ac2b9906c80bf017c025805303224bac0838261219a03ac80388d90c6e18fc8808413269109860298191274a0984083804b01e203ac7e88fb90c663f7c31f88d8a74b13e4337866b0bdd4bae02f909901e203ac7e492eb1fe14e36337866d0a460a2c31a405f83220e74281804b00bd4d26337866d0a4618ba87ac66f0cda4d2282ac6710cd6168c2b98f589ca71484207862e8c834264320908880a7014c0e349698d6a19723f2d34122dd192e32890ea894b19bc336862f0c620fe413784a480cf0644ae78066810303dc862405385ba0b9417580530a7a145414780812a5e0d443f28e0f0546394a040c13709de552c1bb952f284a4302029c13709de552c87a80530ce219bc8ff84d30102420c016864b2676150432d90c08c970644337866d0c9625a431784132c4525a632790c08c97410c02490bb2a724ef2040c46b05ca19b41758471274a0e5c325828f010225a44d9895104ea181482c89a30cb610724b4c2eb05ca0a3c0c8866d12d254bc82c496984ea25cc4b485f70949020682a907903220bbc1728081043643f410689048c974e941cb938d0c9e192c32989a121ae0f9c881538da74a0e5c0c8866f0cda18bc31883f9082609bcb1384a5a71a12929d2c1910cde19b481f8511289a4274a2c862f0c620fe4209826f26764ec49d29096a8b3193c852544da07e06449de871b0eba0a24844944d0cb64292a26d52f214943d6a268053026e3d54277954b1e9651648ff90f51e8d516679f851100ae3d0c0c882ef05ca19b4175853d0a2a144c1478f6504363d749b48275041a1c6caaa875d28b143d61b2954b1e963cfc337866d2c6e3d9487a933b0ca6104c31750f58a22015c0c8866f0cda58e431790f50c6158e63278f68ac6f3d2c79f819104ea4e5c1b2933b0a82196c7b4554b8ce219bc1af954aa7db0e7402593ecac6b19c423a82f108d6118c84e908306be16e2b19c6450c864332b18c0f7219958be07b80f11fa158b632685e6ac5713ec337866b0bce195c882562781ee4112b11c0f721510206338866d0b36081c04048c9804e135c464562181d640023e9c0490fa540261e88f5c806301241af86710cde19b409b91ff09a6135427c96212c4a00c431a840f2c4500c680491010c8600c2b11c505009219bc235866d08e210843188637006214dc7f890071ff2588c3d5562581d63ff2b11c7510fc15886337866d2c42439c84686350742103c86256218cde19b41d283a3213a4224b0dc40f0c69584e1ce83a32105573e1bb916eab4f0e549d5c3771e8d4ba626b859d0a653fa60758f5480ab43141ce8f5080a70bac172828d032211ac2388137038e13bc97493ab09fa14f42898517084e014ca97910480a7014c17282eb051a015417782e5043619b48309043216a09d4106955480ab0bbc172821b0cda01547f4905104ee100caaa8e330b0a38b202ac66d26d209d438d875d00aa4014aaa820d1fd955566998d2d0bee34daa12d0a5072e3da29d5c13705d60b9414681c709de4ba4338866f08d611c48ff84d306be109ca1295550cb2196c9d595a72b9e4304b0983971fe24264201879aac273cdc13a840312b95556235847106be109c17582e5051a4eacad395552b9f3d9485d8397213955563369554ab4f3cfc8218397207d555613a954192e625742fb8968aa5f19aca90c66d0d6150961af933b275711ac238835f084e0bac172828d0cda25444d189b30c0a41541399008a6774cec7a890a9072e422299dd33b1e8e0e6c841533b87260e847a552e98ce219bc235866d0a2a18d431884d30ca65482946c63f2209492e1bb9082a3ff19c4337813706ba13ec26951f386be19c423a866f05e211ac231813723e616e426984fd0a3a47fc84a909d0c7e4c828ffc4db27de14dc31f90fca3f343bc9f79090a3e713d427c91f30a0a413482985a3267547ce20c941521e145be856908d072e3d528b5c4db09b242628b4c1e722d10e2e2b083b480ab0154201838aa2cb144c2a2516185ce54ba8a7c3272c25451e2c28900a24b0c942429336a1030c1c2b183b49ec719b47b14f73890a0ed277ac30d2589) (q (ReplayFast.packedGroup 6 0x47ca03fc4db06be017c338847505e211ac231813720e241b427f84f50a6e16e431f907880f301e41c3906c80f31ea4389813700f243bc27a838520a21f7c7d7407980be009c2d08c3e80cf4be412c404b80be009c025806700f2140c04e948900fe18dc0649345040a1ea49a693f31f7203b47ef92f526ca3f02076c5030831032604e804b004e52247e480f31e8d027603c850300ce012c214805f22d6032432085370f524d3404e80ed1e8d032603c80670096041c06483e71ec10326033809d80be009c61c407980ce012c03c805f004e423404e90e307ce30e204ec079211a019c025805f004e52247ea83e9187101fe27c815c80cf01e486e404b80be0274033804b2112141428194150f524d342998f508097019c025805f004e19ac336807f03460e441ca86511d563ad40648eb2872b06e47b240c98a06120c24c87910f264a5c94f86930d1e0b04198867d0b3a153498580c88723027432180668347310c6228c3d090612643c88793252e4a7c349868f058219f42ce8c3e80ff01e48578067013a190c85284d90a06017c29b87a9269a14cc7b44067809601e486290e70c96012c03c90e7218a01fc0338fe91ff901fe02f90491eaa0684252851b21be01fc7d4409d809601e4337866b013a431487190e709f258b204ec66d0346136c26b809c8347012c0d187a9269a0e441ca90991ec214ce28188aa872b012c27c866f0cd6179c32b864d2209068e02581a30723433c86684f902ba192486b41a38a06017c337866b072213e40d185370c6e179a0d1c04b0372068c79f802729123d94799863301ce3cda1c8c05f072206e47b043918a6e18dca97910284c3310c61c85cd1801012e286805f07220e5402590890c7e0d948b5905d036a0982025c39500f218fc025439580f2017c846850d1eaa00b41ca4531851e06849a54395872a3d52130c2610a6d012e86e804b11b109863d4934d04c114160da9064872b43749ab426180be4fdc025c04b04c10e46286807900be43ac85284db070e43dc1c8907d0b4614c43d4934d27ee01447db43918be64a321c3c6710cd655ea1b2c6572a5d088e07b906482e306849de415d8cde19ac2f34155841a2fba03cc46b06fa009c277916521b1017e02f807906ee4cec0aa8131284905561bb805f00f24cec86081318cd619b432d86b080f301e402f95ce810b584c7a583951e8d01e602f80792b4e3d2a03cc05f07460e74925405f810a017c045813106ee4232002c7c50f921af4371800500f104c602f83a5026205740dc815482bb0ddc31b866f0cda422431f8e53213905561bb80272112055484c8171207e4b643d3826f07a20fe42079095213a13fc0ae85b10f5905c628283d1212a05743d48713112e3e820aec5330b4241720aac35f06fa009c338847505e211ac172846305d604dc27c83850b7258d4147903f04ea307c32b90a48263017c33684d706ee0276844916b21220274852409b84ea307a042d3ab00bf04dc337867106be0214269851d09fa11ac231847505e216e41c2805f0746136c01382ef05ca19b479f8f651eba0e341118f2f04263d0c2d0819f0fbe2fcc5fd87130bee4fd2042c05f073e0e8c27c84f509b60d5417282eb010a010c02d805d1e6e3cfc7a88f591ec23cbc28283d11eba1534109809b1eca0a34029409b826216c413e84b50e3a05c2042c4b709f213d426d835505ba118c1c883d1010a00ec0ae8f511eb23d847978f5d1e66045c7959303081e13fc2a683ed078601a479b8f6515a2370c4da804d0b62026c25a4085896e0e441e884f909ea136c09b8f511eb23d847ae9303081e167427f8f371eca16c4797804d0a9a0d7c797835505de11d4795806b00660f0c0348023138a0214a65405f8116017c7aa408b826e13bcaa5405f87420d94862802705de0b9417596250fca016c981841121ce4ebc29294e921be41241118fa9034209d41098bea80a719bc33685212c3500de96c88c30f4d009e17782e505d6014c0de8037004e14943d391ff011605547aa83a100be43120aac7a70a4a0bbc17282eb07460e7c02f8f5081171e9c29282ef05ca0bac7a3908d074a422402fd2f92606103c0454027806e009c02981bd1e9642b41d1924a806f009c02981bd0322017c2b58387215a180436b84f509f205540a990b1217217a436a85390f561d4401b93771f991b5e2b58053037a009c1c390ad09b6418436b86dd216219c43378f7f06e207a41e190b511b64d7236ec2ef05ba080236bc053037a009c1c3805f0ce219ac07580f11fea15ec7e68b6d029a4dda300c027070e014c83081bd215a19c433585a32af642c22f4c66f0cd618dc32185e921710e1e09b8053070a054c0aa84f909ea14942b5805f037a0644300906920ea41b436b83870da91b5e2ce83d120e1180609b8053070a054c0aa84f909ea14942b5805f03220e1c36e86010dad1b7602981bd00be04dc1c2852502aa054c1c396248daf588436a80eb200d1b5632185390f561d4446480eb1ee10e1e98183868c03168c2d083d121dd15ae1bb805f004e014c841852501d603dc7f8930321110e1e9bb962e870b19c4337835f2bc9017e0138053037a0644338866f026e3d547a18f4b06be149426984f509f23d647b085a30c8614e43d487b700be4022144c7b317ee15aa02fcf431eaa3d642d184ff0a9a) (ReplayFast.packedGroup 6 0x13961cb9251249e483428685b102e209d4271d5750e310afe36a8f810daa0d7c1ae837f0dc2008400c8011015e0c54a0d80e101d61802045c35d06be0dfc2f484bd098a1504219864f28f618dc0c8842d00420064008808b005a0e5c92f925d09c616c42e7920f037a47d4a3a825509ca1c3c33987390f961ad49f2834923560afc05780eb04de1af430045cf86be49742d8817104ea03c438a871923561f1c39c86d5049a173c15f867306921ad236ac021002202ca045c35d06be0dfc2f484bd098a1504327947b085a1b8499d8021003200449229251249e022c8f89447241a1e6c07883f90806469c8e480e101ba0cfc98b80b2811710b41ae835f06fe17a425e84c50a82193c928947b249e16c431b802100320044015947504aa139438786730e721ad41a482bf01d6022c13791c9015e1af609380da8c974ffc1f844e5805651d427282550e1e1f2c2e7464186fe03c4216835f06ba022c1cb91aa8c67251ca6388528c130304062887c8c0310b41bf835f06ba473c1cb91c8885b0d741af837f0bd2131425e854106f218cc21645e9a49a0e6c1d283a1248d10ce1ae835f0f6910061c9839922810dfe262835f06ba0dfc20095d70c824542200c35f06ba0dfc26285e907260e7c320914a8703132c26284bd099e28044e18561141d0dfe21983f9085a10cc26284bd06be00641ae95d722a21504300837f04de0de48ac860504ea27b4895935925e50dfe300895b097a13141ae835f2bae45442a08379097a13141ae835f2bae45442a085450c02064431b85e922ae138c219914907020dfc8ac85b108021a3430487cf0fae1f1c38e85d326d2095489581bd224110061af91490866456420084bd098a0d74aeb91510a821514300865f226a56a44ee84c50996166c8aa84bd0b3e454c2b986af12fe27b4251890a8c0312f4262835d06be575c8a885450a8210cc2f483670c02270c4e389cf09020de499891590f22181494b895520be56a448446018bd20d9c4e185e922ae0d9c25e84c506ba0d7caeb91510a82151421984cb09021ed499886a90f264a7c4e385731396173402f892906f6236a219c5e90866274c1b389bc886710cc1ae835f2bae454425e84c50a820d7c1b1848d0c0110ce1af85e9072610cc8a6460186f21072219c5e907ce1802216c43313e210b44ec4641a8f61ed2319c35f06c650fa300c44513b117a625e84c506ba44fc1af913d073245042a08379228a0fec222835f06c650fc4f843ed89260fb22b6c39f229515ae242832b0df914d611086ad05462092299d0870b5d14c626584c5097a133c470841912750576288940481e703cc0ae89d8836f06dc3ab452184860c4ca60451dabe62252282c45122a10e1e186956882bb03cc0ae89b9070e27721cac79309410576079815d088a12843c98395137103ce0ae80f30876128427cc7930de61d6a0d2c22d262903ce079955902ba132c26284bd099e24ec50080110042007400c89bf0ce6132c26284bd099e0d742b08573034a45c420c807511c1069626784bd098a132c500835f06ba151445980790a5e06cc8a040f382ba0d9c0d280f30f2612844e144db8dfe135e18584a584861e3220cc14b03fd0fb61af83630ea50e56379929f10de0f0c2d7439186be0d8c43e875311210e1e184838b1aa6158422a874286e31da41e24223865e04a444042058dea1ddc1f8419f887e111c4f1415d935205741af8363033e128424f847f0902120c4d189b3083a185c22389ae836f4b1c2d741a58de64a7c3ab83ed2735068e2de80971f590576214815d1351067e3c986f30eae02844d0415d861212843c986f325fe2682079c3e707d23eb2076c5510aaa087a074c4b7098215da064c0a3013e295204ecc0501422932045c0f1234d01e690e913280cf4e4c08b405f860e158c33e404b89e20dca013c377004d00de31f8645219d00ce084812c8063111c8a74027809600c40138f5501163d2a013c031009600cc856804b09de017c01386710cde04dc01b84d320c206cc452403785ca0bac28a8519217614c482140338062022c01b81a12092149407b8032806f00c404580810116017c01382e50cda0bacb128c4508224d0461d94e921ce181460a4033a18a4c0cb12403180ce00c4804804b1e9500c6018803300be009c0dc8c3e806700cc02585a320c100c6033803309ae02741e8852700be009c17282eb037201e49818037051a40148288c1504ee00c204ec06707a203dc86540798a4a148482887d321f9019e01984d70a4e017c013854d09fe019c03c905d1e8643741aa809d01d63fb4111866d08223114451934118761e842ff9078813b13fc2ce84d700be1eac0dc853480f3012c830406780f213fc019859d09ae017c01382ef05ca02747a381b70a6a1ea438980c900ce40fa064c20d01d10276019805f09ae0dc403c8527004e43749f787a90f6e0274103820d04b23dda04ec4ff006616743e140798066135c025805f21060dc47bf4033809600cc1c390b08067017c338866f026e0d7c0458079211a436c27a8f87070a134c8348033209213f428e90df041a3d540ce804928ce15b203cc3d1004e0bbc172807900ce01fe03f903b034a3d0a03fc19f036e3cfa03cc07900be009c17782e5026e424484a905d09ea0e1481f821b02a901e602f813700f201fc8fc84f5070a))) (q (ReplayFast.packedGroup 6 0x7402b8347092e008400c8125104a143435495990245015e00e805701160fb229ac0f123290fb60108019024a173c0b686a92b31015e02b844a83eb213441581db85fa354a02bc01d068e125c1af836307da185c110842708521aa406b805709421e4c37981130a6a207a089c7192515015e092801d804200643f2801d00ae036c4848113090a23e4474411390ce0a7443040579f96076c354801d0fca3cb4089885b111a2184436887d00ae0c0c1918481086e4cd2089c1db0226112c04580c31345044e24287e50d523cb40ed88f90225076e3548619003a1f941af8363091e0fb4213842901723cb40ed848503ea044a0edc861055a21b2089c4852512047419788fc80af221442d822d10d900763f2801d062a04b200ec057022619b426584c5097a008400c8011003a0d0430c87b5262e090c06e83ed0cae099c1328fdb288a076ca0d41138042006406d89090896022c4a888710226268a304c8ab10e9015e3f280210032015c16f834101b6242448880190042036c26584bd0c121c3c151857312aa259c4b6856123b924469f192790f7524261af8363091e185c21348d9a53a4c52387c86d130a253c089c4372c2d015e11092e509261a8c2498019098a008406e87b525e61f9433689090c12008400c80dd0c6e0d7c1ae870f237e47448e691c7255e015c0cd812d022623648cc91d901ea194c8ea49098fca2422304c60912ba030c4334909a7c604b2474d33d11d20c944a7490386160d423f2c019098a0084356833b044203747c292e525e6124c529863706be0d743f2887d10ce216c21b8609120622343d68879100e49e40509191232a464c8c7865300ae05a446c9196920703cc09588068fcb1ab49728f8512060cac3f24903890a1ab419d822111d223e694d87910dc123a699e86bf12b9239617d912491c30bf489248db8d523f2a465c4850d92132c25e86730ae60bf42f5867d1aa608b428792d11211205640a80f3122d23261a4812c91871da43cb48b3886e07d4af848ab864a26f4452c437018656aa451c22f27bd225ead8879289a3040c2684881908e03cc510483da5aa4bfa41bc9af104e1e8c4924831868e088240cc9291196225440c47e5865e23e23f0c49b0fbf4b5445347d386821864aa4942e8f970cbc39547c59fae0d423a9c5e10d5e1ec22bdc52f0b5913463369238870311440454223844620f41c084d1141e0bf43e944d1844620f426887d28a6317cca3744d1844620f43d6866b0702132c26284bd099e0bdc17c893b11c2049444084931426134424689f089a30e041608223107a040450290930d7e258c38292a90ff6417c4884381844620f40958223107a28144c4875307021eb423d831d09a224ec2f093e32bc2284c2988117024a22042bd82351f1a2274459457b864e0d2c3a2848d25361f12298c4cb097a15da268c223107a0e04126831d08f6008400880b3022d0e06268824d141e15ec26584bd0042004426789d90bde17342b98381016646c2268ca0f0ea628142688d53138513464ec893b0fde1b444c482a312c6090c3f48777044620f43e5893b13120a8c4b18223107a281426584bd0ae6134450983272c2a14c482744d180321ed4268812526f51346336810109a2006400e848f2b851f2e18a857b099612f41338573070216f48da95010d6a195c1f689f08f8b57c44f847af89261eb2111c7af04461d4a3d7c7c5044603cc3d78a0e8f8b042493c47af93120a8c156896312761c7612187ba88671aac02042238866283c38e822300811c76111893b0d5e1c72219c67308651c7615a8a0884470c2c3e288b30f96284c111871d141204a444094f1284d088e3e58a13061604242bd80210022244411187af285e0d444b1812905be220424580c1276e283c05787bb055228223ebc1cd044e240a3d7c7cb1426132c262835f06c204a43d7888114124ecc4f8859b2bcd1f2e185833b06a21aac21947c58f8a0c2c0848021002202bc3d784330f760b7c1a8471d866e1ebc1a8457b8af61c723a9d30f131115ee3ef89d9014624ec23d89c30f96149c26584c5097a133c4d48367140214bc4598b6d099612f41af835d0ea615ec924839d22851f2e38e87cb02561f5c4c447df812e2764051893b062a045a3ebc9d9138611444d4836713b2028c49d831501e2025c1ae914105461964a5d89628fa704ac4c447cb811626a23e4c47b063a045a3e2c2bd14111c7638e883c8f870c2ca5d47bb8bc20c5c13347b584860d049c847b38be650023d7c6af08651eb6335810108f64aba3cdc11323691d7e121875d866a0a323a9ca0f0ad2239239cd2d509411c7605089d88e3303cc05089e88e1f040408180210032037480586fd01e627ec061888c8dfb20dc06188068ddb27a407988308dc70c9c28546e1abf212721c8c47f09061214240839083b7052c0b981da8daf0d0483946d58142587a35ec08b12f1190607988528c03273c3c588ee8b9f26c407988268a1f143c4e3856911d1143e2b0856311b51436079899689cb0cdc9aa44e38f761bb4041443381e6283a216c3412a7d0dfe0f291728117131425e835f06ba0dfc2f4808b0a890afea5187ec81170d741af837f0bd212f426285410c6e10cca3d864f01161a3421681bd07da0afc320442d885a0dfc1af835d09ca497c92e920f0b6205c413a850f09c5) (q (ReplayFast.packedGroup 6 0x21c4af889a28227044c045844b092207d602b835f06c20f52089c22301e626cc24a86fc81e7088c08980f3070207d409285ce83eb088c08980f3033e0e04300849d0f264a7c1a981f5142a453c50c4353944a27b41b68a2883eb044c3008718822700441af836112fe266c286843f0906209424e81250f2221b494d83330d7e20644c240f3844603cc09286ed06a610fc241849d0f261bcc94f811303ea210a079c2230a1e18040798a1b13ba221421f849d2c2e1e44920896681e7180428786090dc20bf41c58875064a0bf407993352b56585c3d98235017225cc45e861f29e91ece19282fd24624cd42cf8f728dc3015c1af89e91452223421f83272b56142c05c87b28c131804370879125361824474888c8c130bf41c586088a1f143c09288150c02242c42d843f100e50ca40ac12506462054116914713da28a4448843f05fa17aa40ac323143628644ee888505fa10fca5f85eb041e48c2287c6ed06a6205421f8327246216142874819891a541a38cc9b105fa0e2c4ce46fd8f5a209c17d80f3134220f43884011844604a437e8601093e1e4494b87190022015c40c889111824dcc42d4819844604a437e8601093e1e4494b929b0e32015c1af83611032201c19788c1023a030caf389fe9033004402b9372900f4a6c1af836112360ccca8386bf091a243237ec05706be0d8437e4719900e286c19d812b0e32143a403c129110a0ccc111848500ae0d7c24f879125364a5c08e878f017217cca0086bf13e51f9624b801884ff08fc13f46fd89260f52320c33528dd18ce24188c08c63111c36d456b8662451a262c33b0e3110368c1959b247d0e468c09209042648f2010c0c10ad50066355932e802304ac1118019003a0e044138223003200741c089a1044600741c0812b0042004405780f308a2173c355864086c70c1497f40f38852022c3f240198252088c00c80f30de61e4c1c840f3899612f42bb82230256213440384830666127c3c8929b252e04741b180f3114e206420186ed087e18ca201c6af08d90d8e3c785f30172015c1af94010df90066111812b070210343c8879325364a5c379884d090621e400c880706661e3c08e85f3017251bc41b401980320cb419988668033006401080db098a133c318848306be0d8c201869290f3088c24184c506be008400c84cf06c60c7c19a86930c62036c201c403091a109a1c8c49f094210a41c8440d893e1034242887891d328a44fd88ab86661afa440d1ed035a44da3f3c7e7034e0654995487d86624dc2430c3112aa5216619d86a090a714bc11885ac909b214c4e7889511dd201e43a8807112a2162423c027204240641f3902e90571b2433e43ed85de0fb2201c4032a82289430289f6903f0f6405194d09003009c0fd47e5887e26823cdc30b285d1a3e241868e8eb30cb448046db8e72229a36ac43f0da918ce4e58a29109a23ac24186328d7b560ca72469d864a585231fc63f0c8618ec93f463fa50a18fc93e4633912e1262287c84301e6286208ac22d06460d2a02bc11504460074228805689a3583c2504403aa8217e42fe89fe87db009c0fe43e9866648c21e9c31729a90216042916e822b132c26283d30b36015c2bf82230852132c25e8115066e04a425083e90ae64b3c20143e98622554c22841158852088c250879d0da21e4c94f86f3022a286c4cd89cf07d2585447781d107da076c51443edac2a23bc3d6885305f627b41a58633046a4ac445e43e993360c94190889120b625ca08ac429044612843c8835f06c224041969507064e21b482d894e80af15fc045822300ae04544d990e112f104562cc8057022a022c4d68979104e241411682fb064626840508f94877b0c140f4811086bb0c147d3405780ae022c4d04057822a088c26584bd099e0d741f4801d0a1e15cc23e85e71102134421e8057081a03fc24287930f2e1b3434e80f31432272c1f686bd21aa494c93983bd07ca1cd235ec66d00321a6c01292ae8d3b088c08a801d08fa134420687970d9a220421e84bd099e179c265857306ba210c426882b0ac20fb2287c12907d21aac1888223003a04540108011015e143c21f8641814246ba287c223108e201c2239617285e207a206c4a1093e10f4242888887d315fc094840c86a719045144115844615fc26584c5097a04041a9859b07a61eb42b9869d255e04541f481270a1e10fc25092bb0805143e4f695c510f10fa6080835307a61a7495782230f5a15fc26584bd0ae60d7435a86db0d7a0bf43ac850f24de1e6c92c83e913da120c1da475986a60f4c3d684cb098a166c080869d255e045425e857325751a76111835307a61eb42bf84cb097a15cc16e82ef004e1a7435a90f70db607f428746db932e4384514469d824e1b74201849f0c03120c242889088071e443c99297253e537ca72860114510d4e0958403044600740458125135e111c1a944038446007434d87ad0d710d4e04584cb097a0d7c1ae918724c2494c8ad923322ea014403492df24de0d4c3d6857286a70d74929802d06be4984045835300420064247869d01ba49d48ea86db08061d64400941f10f91c6618886ab06a11c3e223849c8c730b0497f440d8446022c4d995c510e10fb62bf928324d6169434c86390819015e26584bd0ae6088c442888910ea223443c8561087a518a00ec01d0252) (ReplayFast.packedGroup 6 0x433484493930096098c7e890c704061b4c139c25303d62f52063cf3f074a411204dc02705d60b742de82650a4e071403f82e501363cec7a882550732031c7a59341051a3cdc1398bfc8137009c17582dd0b7a099403f83a5073a4084854802b03fa51d404d870926821c4c9e98ff884c302042938027038a01fc16e866b05d60a6c13282612c623d8214dc0810a4e009c0e2807f0b7a30fc3368c450cd6310c16e8c3d0536017c33b8bdb0ab60fb214dc48325cd09de0778fe483fb0954866419384aa42e204dc2eb05ca0a3c822809b219d04c60988171192a158464e41718ad2158c6e441319b9a32842b28dee818f3d940138f3b05ca0bac79f828f0137065427040818102010c098866b0cde010c267829b004e19c417782dd0a1a09dc04d84ed09d207f4063906520ea0d947a1905d07ce0e846da40c7804e19ac0638171032640848179019074209820c9c19303ce431c84890f1074250420c9cbdb17aa095484c83a1219905c606380271e76064c1f58f60818f009c063409b8cde19c413b809b098e1512063c1a703663cea04dc0110cde19c413b954b09a6146499291650cd619bc267829b0ce24cec2b982ef05ca086c01382dd03fa143c1b28171018e026a287cc011b76324c11890c884ef0044ad982768a1b19aca908042899f004401386710cde0b7417582650e6e195426784d30a3206fc2a444cf898e151a1b2c027202a095483a429b8caa528212bc027053640bc12b8fbc853709547ee42778a7a4f82109c0272066094c7ef40818086009c8129069034e0b7417581c901020994871825520d2009c812815517aa07947c340819eaa0d940404193804e3cec0f38f5882ab009c17782dd03f5031e0b8819303ce031c0aa904c8327009c8088847041a35320b8cbdb199a211c063c19303523cfa04dc027205a079c877405389ee0e12021cf6900a6031c13b90eb0086026c86093410c11026e013903709ba06b4015839d270603dc3d590d7260a084a021c027206e09dc87584dd00a6031c0218f69035a4414280809b053643041ce938301d603c43d4900d1fc24d340469407212d026e13b9105013619748758027206e3da40d69059038a05c4267871507464c14852934727263f8204dc27721d6014c0638f69004e40dc28690c10136072496c409b818e009c81b8f69035a41640e2809a8a1b13740d6802b073a4e0c707829d287909de7b4827701ee435a13bc05304ee4414329850e84ef00440298043004e40dc7b481ad005619c4175847104ee196488194750e121c4c0b890590272146498f818c84ef00442f38053018e009c338866f05ba0bac2e782651b7a366c49e827504ee416480685192606134c86084ed2849031e31b80c70a1e441431d85cf2205031e31b866b0cda43ac321928d0a96440a029c053018e430414dc5251ed203ac07b900d2606435a063c01100a604e401390370ce20bbc33782dd05d6031c875851909a613ac27684e90e6e440ca1290f720fa07f412a81e71925031e7b480c70c11084e2868146818f140c013903709ba3da41ce8053035a0a2c946938301ee1ea486b934d212e0fe4225405384de009c81b8f69035a00ac172866d05d64164147828d268243049d88715260a51d407b910321ae14342098147274e13748754043804e40dc7b481ad00560b9433682eb008609bc02980c720b20a3406c805b21824ec438a930528ea03dc88190d7274e1434a4890ea818f010c01390371ed206b401586710cde05e402e8185218208ec06390eb073a54aa063c027206e3da40d682dd05d613ac27687372206509412a8c0080a70b94175828f00b20a42021cf690086016430440438022010c00b867108ea0bc4235846320b2180488282132182016c02990f50b72403486b829b0cc613dc13990eb018e4292109d0590a2218048828027206e3da40d6802b0cde19b407b90d70d92440ca3a87090e261fcca2b900d08263edc31a82130a3643fa364c66b0cda19342a54601a0b2010c01390371ed206b4015827526d21c54982947522061b2402d90c10c024e5a364cf690c1303ac80646018f3e50922e7c66f0cd6173a2f3c027206e19bc335824d04aa440c32c94a08b9f13ac2f3450f8cde19b4850450d804e40dc335824d04aa440c3268578899f0b9417585f3051e4d2a265c0a1021912f616d92a8892b0ceca1d4381871a50021b0c2e705b2098a0f7c14103dd032606482b5055a30c2064cbff0576303204ec0c901390d7e1af8c53086e31421afc43f086231620cfcf49033d088e00884f511ad07d60069388833f39a42188e72822710fc67740f3812e4a2a045c5f72991015e2f984de803b50643c940118226022c0088057097a133c111801d0702067c07986b90bce4b8c096897900ae4b8c00e81f51432221450a836d090a1b220fac4cb097a15cc02b92e3003a07d4444888d10ea1714b0e41f5864a585c46595ab12da030c99f89fa81e7022c00880f30f5e022a089c08b044600741c089a081e704b424b81f48117004411180f3011625fc4cd898f087e120c24e87910f264a6c94b86f3118223f408988d306c6209409287ad10da0ccc35f848d1309044e008805703a2044c43683538686087a089c483093a1e4400896171fb2253a045c1130446180424f8791253603cc0088113025a1eb4246844b0116)))) (q (q (ReplayFast.packedGroup 6 0x7e4179409b8d0e117423286a3257a026a13fc19d273102062608243098612dc0404277863655fc80792db0ade010a023c51b25b61544023427385fa08d4adb427187b212042034011802232e2130c0112b75095e0088f4484ab0044adf425380223daa04ac0110129084e0088f9c84070044a0141fd802255aa0f0c0112af107160089416836b0044a0641b180223cd20ccc0110331064e008829482df0044932415580223d8a0a4c0111f11051e0088f56828b00447c141078022406a063c0111e6102de0088f5a813700440b7408d8022235a042c011029102060088cce80ff00445eb40558022546a029c0112a210146008936a809700449ae4047802202da021c01109a5008e008802280730c2c3e24037891e185c34f4005800a174a015c50109b24eb2000c50d010200ac00084290086194432b82ef05ca0864013852703820bac16e8265051e01fc01c80472022414c12a8036808f009c17582dd04ca009c13a9079206644047d9825504162fa201cc02705d60b74132866b0cda2ff46108c23183a306c1b283030b4600d6241882a805700d4000802b0ce211d4235866d24da0f5201bc66d17d2302c608856b181100d60008451006e000401580350afe0004021802705d60b7432b826508520204293866b0cda437401c8c0f18223024241849d02aa24043c98c0b17aa4a7c95540398a4e437401382eb05ba195c132865108d619ac336847104ae0d9401c80852626112c04684268073310c6228c3d187e0c0c24185a3076900de0408527004e072201ac2ef05ca087a015c2eb0f4e103c172852526060a4496682ef05ca4be2000c00100560202016d4290522061a015c52721b90006016804b027200041c284f700a60204b19802705d60b741328527005619846de8257007a11c43d3846b26ee1082015c081005a012c09c8001070a13dcb19802705d60b7413284f30f4e00ac029846b0cd619b42389341006a36fc6de8dc10c3e4b3438b81b116b2324c3d287e30f1636ca01ad34102720e1427b803501de09548034035804e09da000c011005600b4029804b0272020429380270ce211d4337846b08c611c40638001203a140c01a80370a46134c26a93830f524d341c480511f3100de2388475004e11ac231901d006a10747518661272603d47de4035804e0fe41fd83fd20664e347f240018022020402580c7005a014c09c80270ce219bc16e846b0cda0bac23884dd000213dc9c984d304c613f42918537083a1eac9828037180237046db814702f600d46c786051fbd00de008808109ba012c06380530cde19c409c802d000213dc26993930a4600ac109803707f60e0a01bc2531f990006008808109ba012c063802b005a014c09c81670a4e009c338866f05ba11ac33682eb08e2099400084f309a613f42918537083a19843d48ea318823ad46de934d090e05ec0c993f31c1e0fec196827e8003009c17582dd04ca020426e804b018e00ac0298527006e42c48788503270609543d587a91b7a4c149a68661028e4fcc000900107120fe49c640378102137402580c700a600dc0c993830f564c140a282551f1d00de01382eb05ba0994029803707da324a01bc0530cd636fc2b18dba805700b4029804b0102009c81084dd035e00dc85480c727061eac98293471fa24e4c866947500563d4201bc081004e4084793802d00a6012c09c852705ba1994335866d05d60e143d384f309ee431c1329633219a07f46e08dbf1b7a19d4330861f0be64d049668d8f1ff21c5c0d8832d04e22d6464981e10f1d00b6029804b02720204016908901360e1401c87ab006e4d047fc80eb1ea100de0139021035e137401b90cf0a0214da01cc027204200e40d784dd260a011c0a3805503f9026e0139021035e1374337866b2152031c2739383049a07f43d59305008e17bc02ac4f1218e079c832402d80a6012c0408043005a015404d80f71e8d031e337846b0cda11c431b87d5006d026e26e866f08d619b42388645035e4a0406381072172026c01c84dd0cde19ac9828047028e09342f784f12162079c83040c789ba19bc235866b08e23d2c7b084e7270609343d58751260a1ffc02385ef0af213c43248f59083a3d942b483fb1d49026e3d5863d217619243ea4055804e11d4235846308e2406480e8027202a009c0da81071e7500b6029804b0102009c02a8645202a00b42d083d1205900b60139015036a406409c83850a721eac3d487510f6e026c0168f3a8137009c80c84d506de211c278902907a240b47cc84ff0fa10156008804b0f4e014c09c80810a4e009c338846b05ca19ac33684710c8a06bc0e492d904b2310c6228c412a3e187c58986610f4a505c3f18c01298a30e2029c08100a601541d2839f1e8d015684483a31ea1014e040804b00a616f4b198139013601541c284f3218e009c81081af1ea20f4401590cb28ea13fc98392e880ab149c02a90a881370e941cc8f4b074a402409c838509e60e947ac84ff074a014c2de9633004e3cec0d792e90f564c140a28f2a80a7026c09c83a5073a0e8c86690a900a6422204dc1391ea23d841cc839f1e96014c7a3404b8102149c01382ef05ba0bac03f81c504c2031c04d828d1e763d447b0839f1e8e4e4c02582631e663d64795820304e50a3601382ef08ea0b74235846305d611c41d283a32042) (q (ReplayFast.packedGroup 6 0x138497780850afe12aca6182af182229347f38fe30de2039c952479f867a074410c871505ba0b6c179830d09c24bbc042871309562c446198bff14a254b4a618c348ebb0ab46074751855a300a1f3c2ad14990b7619e866f05ba0f9a38cc2030e2d1c5619e82d704960f9a389c31b0cd60cf40e882db26320f9a042c31301091c2624786170d520d1435146fd8682503a138c42b04e107e601381f889ab0cac26a408b8906022a376c10320ad100635687d287370e6c200469f85be458213fc2270d3d0126024827e8037003400d42d1866a4c5a0a2c2e1028907ae1c28ab083bf07ac0ef42c985920b4213cc66904f11b860829216838b0cf40e2403fa61a00fa369c2ff2b0d07f61a081fc8d9313a4ac2400f801e520a34fc3071f8d199627490668cc70cd4a3442ef8636400a0b7c34102dd051617781448c8b123c231c31106761aac23180188c7b0cec35682208a1f04e4ad140b58c8a04ec09b93d901690836106918d0416486a05ac645027604dc31e95d925220c6c18c850f016a264c33188208c7b191409d81370cca18f416a81fa8c7b156c014813b027a18f433ac66b2af918f609b813b0ca618f418982ad0a1d19962ad8645027604dc0fd831b06320c4c4c988210a8e2482331d55912f5194e18c81fa8c8b56cc449801f056e2342321c755041e539231ec13b026e07ea304c4832a1514e619b85388b8f0bec7ca45a78f26127a2a5c5851fcd14de2d394e48a1f02d449045038de61e4c1fe40b58a1e152c2818937127e24f44959031087a1fb48a7876b1286581c2e382a51262121448e80b510b9140e2878503055e1822287c5030c7a143c156893e8a1f0ab4495850f251630dc37989310f260a8c288891d090a14dc42e463d8a06282c49b955913a918d619f939e8c13287449e955913bd180644c88b506465842281c50305762112281c503107d17be1a494348a07212417e88390a0608b4408951d100612141c588288a07140c15688168a07212409c813d0546140c40d82d5051e1b5c2f9861f109e315441945e7a5a6581a2eac4852679173e223950e89ab030426a40d7a8c2539205ac33f027204f406b80b48b8f10f424e45b9890a1c3a288c43f0939143e28785108b17104c22744e3890a0ce6183838a803f0ce427182d5003d15a609c81370baa47ba19cc4e3067215a442e8339066a0a7443145698ad2138c19d8943066a0a744b7456989c615a419b85b88ad3171c37984e3066a173c09586f30cd203fc271831f0ad2162ca54892a8b17162c1b188168b9f24744ab94c70256206a2e3c48b09c604e43fa831f0d2a0d3410645b991e60cd419b829d11ed08362bf840d041e08348be45a3839a1f6a2c5c23f01fe19a4ac486ff0c0515a6271833506760ce447688c710ae233c46e880b298e43a437844e38002005a187c4472c2d007e007801f027a04dcb148262802f04ec00b813d061e0c4401282f2861f162cad9830f0616138c158856889c70c2cad9830f02520ac4271458b86a204ec09e834f05e6005c012454b8a96287449f85c913c9152e2a5892b0b8a24f22b4c2bd1279138e27182a71239152e2e385cd13bd151e2eb85ae861f22e418788090616226c0948855115e229c24286f10df64a6c3f7933d256a227c27188b68a7304ec09e830d2bb2572c17944e38272005c00f813d066a138c09c813d0eb914de09c813d067e035c30f82968a4b0f442114511905a027c495450f8142028c40b450d88820d9c1eb83f08a07003c00f813d026e42aa27fc6b725b513f6327854289cf18ac9ac44e3ab3e0a3a270c33d03a2087c080831905e6092c11144dd829a06fa26cc173262d0fb616d830b03a207ec19b800128a213d47a792bd036a4dca0dcc401227906be8918881035e06e488f4085848612f4337802707da021413244d5885e4782269c485088a1f82267c6670e69130e22c83f087330c8c11292b2870b04ac70193290256380c1c28d31064638d41cc8d99062a389421f812516ea121424e879d0da2130c71f847b022e133c9ef8cb105763e3444e85e11c79133e1cc8d99062a130c71f847b022e02a4055812b1c0638d4712843f024a2dd4242849d0f224a5c1c28d3106462294716901f2b5602e44b28225041e32c4a7292b1083239040ea80510ae24f8c1c784212a2d130e0958e031c6a0e646cc8e25087e04945ba8485093a1e743688793253e0e146989591262a156c112841919610e6609582ad1c050e1671a812516ea04ac70183991c82166470d83851c5a3dbc1ff43998256380c71a812516ea0c941038e1b1c1a1114480850b0afe0e6223ac56907f511c61b383a888d716649b94463808e1a8a1f9c5c907e5006e00d801504c11086313862100850ffe15d8e3c87fb10dc36c43fb85fa52e41a54295aa020a5435f43eb8c2e176414683648447074411143e783a20e96977822384324aec11181fa873f0744a6743998be603fc19384830cd21c44a5f92312b561e443cb8507017201343b183990e7e0ffc71694011c1a0df4075838907510e661d883b309c6162a1c4c3671c490e1624488b3018610dc70195ab09360cbc19987931a62390494f85990926006471f93730f1632c21c1c36707890dbe94d928886cb123c34f42e588f653643d8827720950a6e061915e852b1ddc380428d8b26163402141f983ee) (ReplayFast.packedGroup 6 0x12143b2437186aa0d6c1ac89eb07de0dc43bc47c589e206d2279c4a10ec21e52207c83b081e120c334835b06b21f14279812910451f1641d840f09061f14404880489e713cc402440f880a20d441d835b06ae0d64428848f104e201407f8485101a208c19d881310961aac351942d217e103c86a48139076209c3c18804901b20344204783890a1e0a406c851107612843ce86d1104e201441d869d101a0c9424294c3102608b41a582c70efd209e09488231013101441a868910111f16334877e8f0703fc1ac835b0cce50b23bfc35b06b213ce07f942c880b1014417812509e5179e2f3867a8ecb0d541ad83592146427ca1644f3880a13cc06188768e0f049444544f38eca101441784f3024a21da279c35706b6120420387830e0e03fc08e82cf0efd005e2498016807b1f2401e9393262213cc2814405880a1d963b2887f024a20ea202c4050f8a121c1fc844b1e9a12741aa835b06ae1e443c9877d0eea101c07283f08fa7049443547c5890e19a41ad8359285910163b2835b06ae101441d8851100a120436c87910efa101c05c816c880b1f1420287d3111e2844240835b06ae205c41386d9128a17cc3c8877d080e02e40628bd312e11f4e1ad8357024a21fc24088170db2217c3c887930efa1dd420387d30172031444387b510c9209e1ad835728d64b5c36c4819930e1f54503440586aa0d6c1ab8a0d144e222c240849d0f221e4c3be8775080e10141f880b9018a17cc051896b08ee250409387b50d711f1640c87c4904b0494447481989020c7423d835506b612743c9877507e2045e04b81168f8b049443f4781814620623b2c35b06b203fc24480c30f8a1e0c3c08707023a0b3c3b248218256261a40ec12710f5206e29586468fa70d541ad87d28eff0d6c1ab877e903317241fb481786aa0d6ca6285cd26a52056245873e90230c54a5d480b8b7a140a3a1c35506b21d0a404c2a3103910be21782048e870bf43a1480793c208161aa835b014208149844803848641023a1c5610e86354a3bfc7390efe101a3ffc0ff06b60d6422d870702391c0624495f108721c043c087c48fe7156c96747db8ac216ba3eac35506b617149a9836c81970d6c1ab80cb080e1e0c3838d668fa717141f747d18576260a3e2c35b06ae030c20347b786164d823d9c3170bc2038a3d7d59701651eb67788f1b15f655646f542af855e28c2321d29b252e190a3cfc22d11c91ce61ac835b0e690ed618483b488a710fca6294d10fda114c3b585108e330a741518dac8ccb55b46f38eed0b9a3c5a322c53d02964a4433283db03aa176c0214601890612145d94569979e10f45d945398eb6143e21f8738834344ec0d0920a899b03d488444c78076058a25fc74b0ed6496a231c34525951086356885887d715841fd42e58aa2523a146c5150c9e150213bc4f10aa6010a00bc01708c5095600b86448427005c38c4203802e0a320fec0170841011e00b804683c3005c13b41c5802e0b920dac01707d5020600b80808023005c00841b1802e095204ac0170129069e00b82128333005c1014193802e07f20b7c01703c104f600b81c48277005c0da4139802e06c209bc0170331041e00b819281af005c0b740c7802e041a05ac017018d01fe00b807e80ab005c02a4053802e014a021c0170085008e0118017898e04e409e8017051e1eb406b40178a1e035c19f8341025a04ec09b8653034e04e400b87e7016a195426684bf0d6a15dc281450f869a02d2263c139002e04dc3f380b50c9e069e26384bf0272005c09b87e70322150a05ac017027204dc05a819b034e479213ec19b034e447206bc017056e0a9c4a540b58ad2005ead98016803f185c79c40178f5a228400b801f117254743d786011125007e3d688a1002e04ec33582ad11360c5c792879e802f1ecc33580b51142007c00b8539063e0cec44c88b51176451c45740b5816a215413e88bb09161f14192813906961d1494b80d70d2a22642c288b484fb1ecc3e28855064a04e405a834b0e8a4a6c3db86a90a1e22bc905889f251209f46b392430c2e22a205ac0b511691f1609d813705f20bec4498653101102d611980b48f6f0aec45b450f8682143a3d9c8b910aa1eb445083250f5e224cb0888b48f5f077405a47ad827604dc9ec801e8f571b44b0a450fa67e1864831850e8f5301d47d588948f3f0a8c44f475d8626506a398c0b9279105d60ba821c84a7055c1294287850e0a0417946bb810e013435d4007809a01a40034715849253b2281c31d2bb50036006800901c10b761929610855f2914a628a3a810b0cf40e8821905ba138497780850e2a15fc25582db05e60c34157868929861cc42818a5114b20c9ca5a92308a07140c5ff8c09180e0c9c21b92308a070ab44538c2d0a0630aa398cc1114c231a463083e78a06229a157c33d03a2086438a82dd05b60bcc18684e125de021438984ab055e0f9c5888bff14a230c4a618c33186a0ccc245809f0e564edc3988c2a87cf0cf40e8821925de021438984ab0f3e1d74a61833d03a2086416e84e125de021425583e7067a4bbc38a857f0f523f9c7f186f101ce1d5a3d4c33d03a20864977808509560ab4608479f867a074410c92ef010a074425582ad16190abe19e81d104324bbc04284ab0f3e1ea41578b0c8f530cf40e882190e2a0b7416d82f305ea))) (q (ReplayFast.packedGroup 6 0x8144ed88a70e861e1c002445b814e265410289e687df029c06582c50db22744102898287c70d0431585ea86e3019c053803286ab16ec02142cd81960d541ab852b09e60e9a053c2cd014e032c25087930eea043c0948876821f176403340a780ce032c24280a7021e192c3e2849d0cce0b3c3c887932b564a6c37980b90e02265406188a7267a27e44a0896b06b318ac320410f814e032c242841100ce03f41ad8359144e199c184845b0e7a1ce437d87ed0f264e6c08789ea814f019c06580a707c60b1c17d83710f890f8e053811900ce04243b288c906e31044065837107c61aac1f747658196121424e87930de6029c08c841100ce042409686ab0ec9029e05380cb090a046420880670212192c3e2849d21aa0b1c3c986f3025a114431e8765a5fe27aa380c11900ce042446444f786360dcc98684f70d09192e08c806702120b3409643ef8822032c3258a22859b104406583ef0809029e06582c501961f1424282cf059a229420880cb13fa029c4fa86a908da4c343b242cd80ce032c31b82cd0f8a0b3cad581190822042422690d5025a1aac06189fc8823032c033835b06b219a407e8483082250b237ac0f52515192e21e89ea8bb3028440641b5836a4d9c10140a793a224cc03394c7014e10ae37a8777101908160658067087e0812065c9d70196261c03382050886281c21889ef08560ab4151893910062582217c1d7033110ae065803300cd0f2619388c10f561ff2065c9d700ce02840658a110cd20d541ad83c90de21dcc1f88443140e04a443f848b06661d6c3ff8a0d018220121e4c0cb1422192c3bd40cb8856283406584c5130d032e1e489ef085e21fc0658701140d032e2158a0d0d5217641e489ef085e21fc24489d70862032a217c42f140e10ac50686a908ee183c1a38067020e4b944e0900f1406243c1ae88e2885f275c1e489ef085e019a3b6d48103310f261e4842b141a1aac4c386a9101116ee1ef8f7a87930f2424786a306ca0b7c16a833b068a261c487876d08562834343845f0b7627043428067085628342ad87a911c615c4101476d8792123c351833b130e4cfc4b083650856283414c813712710f2631589610c2e281c310862708562834033835506b21e0c9b7858d03fa0a7c49c831723fa014c4718685060a156c4e08075079250c43b64783891e10ac5068019130e185c503862b054a2582215c9c100ce10ac48794c30a3a238a215c42b130e0c8c501877f8ac21c1e11683fa8857019c33380fd06b60d643838a070c7a27bc094887f09121cd437f863d13de1ab47e5842a8e0f1c1c4eb477b825221fa383c06706120d542e292ff0ef64d7a2f5c4930bd510ae6b3896080cf10ac4eb842b00ce11044d3464b81fe0d6c1ac8669102917667e58960886b124402a81228857019c208c445087e267a207c6a9006e15440e240478d32011a1f1c991087a25f213bc38f294d0246249847b0cd6040435487b129b20ba42ec85df04ee06d423c83e301221f22202c43f088e27821f7c43f086e27ac31e89d0872b10fc4be42cd859a27d421e89d0859b10d421589e0858b10dc21f89d080cf10142078067072a104409582c50cd21f143e9835b06aa120c24e87930eea0fbc2de86690c96025c40b87c50546049442f881110c90b164be835b06b219a4241942d058a12743c9929f256e0b3428584af0952129c156914f05464f042e9441180ce0e54334840508221f443e2887a8823019c1ca840f0822120c334877f0e0d10460338395081e1e0c208480d86aa0d6c1f84783812e120c334835506b60d643c184990f221e4c39f8767078a156ca6c85032726421432b84508f07192c4db441180ce0e5420784830cd20d541ad835706b200f4a16908520fe3f1420880e71fdd192e1aa835b0c9612721cac067081e10144f78783072a280c40689390ea617844c382a3056e258445882432082227443f88e309163fcc34e890f29b61d12406c2ad053a261c402d59d12c11e0e4f78a0d14060e5440291790256261c19382a3056e58444b088b111c6187c12192b108323f3c2aa87cd02f6010a1caca0705762082033c40f080a019c1ca8783141a27bc508847b04aa261c404c2bb140d1e0e2078067072a1e0c4048a1f144611ec12a899113c204944438325090a0d541ad95ab093a1e4c3ba80e707e12026207812b0f06103c15d89991012248c092886b090a12743c9877506aa1e044be4809824a21ac3e29617059e2534ad5862b06821f5612180b905211f46092840e8f0710142078067072a27f44fc89f50fa2103c3bcc47b002d0e561ca8783024a04ac443886b0faa21da2f5c6b90d450e56095881913ad019e207840500ce0e542f588090ef227bc31e89868ef3199c3bc89830f8a20723bcc63d0cce0d6c1ac81250ef221aa404c9f90c7a26522f5c80913f2285c30b8a0d0e0e12149ac8915045a1dfc16385ea901320244e08743140520263c188090e86049444148098f06049443948059272205c4eb4395880a103c0338395144d1f161ad83590ef303fc242942c872b28443c1882480cf019c1ca86a913990e5603389cd00ce26ec3d887c529b10dc635786a91331019e03386a9142227ac1aa835b06b20dc41e2855b0a0616f41f793ff09410dc63b3839480cf0c7423d94d90f62156c2de806706e24fa43e2887b13de) (q (ReplayFast.packedGroup 6 0x18ac3e682e4881b1234815862304050836106840c91a737d436d8b048a271544289859a91a313c413548cf961a0a7c58748cb888e10fc75e48c783aa3e42461c8c3056a2d9a461c67b0cee17145ae48c18c560b42347c5f30afe1a3a1dccc7114ba1d6c62b40cf961617545f54055a842033c21a83b900a922f627495149177123c81548b9974e585c71048b798ea1e3453048b58cf61b6c52f48b38c561ac2458c8b11519213e85e884e89bb002c26e938a8a4b1234815862b0a4922c6547867b14f5137626e84349033052c40c48a9a59a22a226ecf8b09b922be100887f0ae51c5606887149153213c28b81c6909f071c42781be9143390cb0b8bcc8f73123c3dc92cd1e51227e21f8ae2913713c4445489986062a7244bc1d1061a52c49674893a73619dc56e8561160113367cf80f70999224689a80ef2225223e21f8e9a911b0cdc0e8830d259e21fc0768572820b0414980488ba89607fa444c14b110f3e049584189a59a4dd42114187a59a52dc0c38189207121e643c8b46910b48cc8ad819d2425220e8cf80e723810b9643f820105ca15ca0cdc19b225d22065908b0b0ad62c6a43fc20109ea07ea43dc17f01b24f6a43ccb5108a62cf243bc30306022b1a1f7c4452b5506d611082df006e185c80781b507dd21d62238e8c90e74b8c23b8621040521b625087930de621b4438856b14fe34f43ad8d4690e32b0c735875b1d0d21b67388ac90eb63a3a435c43f1cd513e627c851090cf37f46fd83671bf121962f093fb0f752106247856f0ae205540fe932685db0b8417681d51082012c3e648638e7a11b242fc32706422dea42ec0a11d81216e5748ae311822a1221ed495087a0afa42cc48f0d524f3a42bd2ff1bb1215604f8b3c90a337dc77d94c7160d213e277854090631aa4418484d9cae36c456484450db5212e5ab8b8108a62e2a423c43f1759189617b8404876f08040ff803b00a108de2428236808f11ec18c81370b26140c39e80470b7506c6247940107aa188431383b70e7a06c2308c8470c4a184470248478c4a211a424c0d901a2008a1b6cb4716a20db45a7484785760ab46cd48459db6372c2298ebc8e330a8c6994611856a36320f0c47b0c3618440f0462585521c6211dc62d0c4a08ea421c1d103f51fc62289517083e1fc42334841848618b412b483f9cca0aec76e403f91aa00fa41ec38f012920ee32482669073009c845405581aa0154028806a905f36c4746867b1d1d18463088649105d20de222843f1d3d20d615182ad1b3d114e051845290675314735482f8e7a140a416c467294d20ae7318e59298a368a414c2ad16c9209e35b87b0904b52dc0c48494904707ec0ff84e9286d20862f9955f043920764538dde90330d84a5582688f5f052c95881ff0cfe3e02059c015001202ca047c10103a21ebc0478674902f527c7708efe89370f0c1d6443b88760d9c24d88c3079520562888eb690270aec67a46158d52403c0f0957f02721854b0548118d5207823b8c47b0d520fba1f9c44307e51cf62b8856f008516062f08c7c8abb16042ae85a88c0f12ec9f342798b0a073413c87e28b570c9c39e458395da017c53745018c0e160c28085aa8d8b1b143b8480d893e4b4c3c54809854632b2403c2bb055a377a402c66f26311e16193832517791dbe2d886bb8c161e143b7400380061aea003c003000d0a2600182888d8f000c363477180061dc23d0c0030f4112d600184b48edf000c3b746c580061b12258c0030961181e00186068fff074c0cc47d3864a0c8c5a447d1854638b23e2d3511d6d1eae04f80a11ba11ea699e8aac8f070cac060877b81424eda3b9c5bd0ced1d9625984a08e870a8c696473d864635da070cfb12552038239cccf50a3a3b1a279c4f315dd1c06181838a8db337744538aec8c971d6c771460f8ed6176621f84a089e719ec54c424b955a229c6ca4223a57607ec111824b03f112ce21f8ee8895f02e42f986411a3112b621f8ee2895349043c844a78a5a16b222dc6412bde0b42083c6a9201e1a8c307810687e7028c1f9442b83460992208c327045a4a3c4604407897e0692202c22d06464cda1f7c2e903c10e56026807b06e31bcc94f811180060c243ab81111aa6021c017945c86b70ccc33480ff25364a5c9f8873a86af0c2c121878d014d0b3602894ce858b17843579218840b090c7f941158de21f8c1de85ae821f12fc9ce40cb912e127a053c6ff0fea1e3ca3980678be602e4320400585fa08b43df4003800a000c20280ca800b00140018067014e201c4c84005800a0454087806701960d6c1ab84a10f221e4c3be86f32516274424080e7080d00160878115000a0a8c4ac4115840a043e053898d059a25da002c68906e1000e05384110006266410289ea80070dc40538003021e185c4188f390d52001408a897d13b61d0c4db4115840a019c0018371021e20c430b8f390d52001418480a70196019c1ca92ff014210aa002c005142d043e1b88347014e019c065835b06ae0fbc16287910f261df43798775114e043c496897d13a20a8c240946b12b2101c2f987d4800b019c053899505f6166408a891480071d2c3b587470de60dc4053806707de20c4354845b0612000c97f897c8007019c1b8874b0ed60fbc41886a908b61d1c379886f253e4e6c31b84b3095e000c25484a7095a) (ReplayFast.packedGroup 6 0x1e5c37986cd013a242c594889f008e0ad45ab489f8f5e104a166c005059a227c48880211c05244624289110afe127c3c8879725361b3499e8ca5121637ea488c86b122200847024911890a58643c8879725361b3499e8ca51bf61594113935b1bf1227e5bf8b6b170e2ca42b28227113e15fc26888fd887e2e0244fc2a9171221ae3548036859b00140da82cd025a011c30842cd90d60cbc242849f0f224a6c08e80b9036a04b430881b18f9211ec0d880ab01520e3c166809490d706d4418cb6b05522e222f5c3d12a2d027600f809c836b1aa40da4413946a229c5ab409d970e2e2495c8b10803f2e1c1158b10800b21ac3448005024a250c4358689000a027400f853912f9007e1518d34800b21ac2098005003e1a242f54719960a342c28e8edc8bd7227c241856b093e4ccc477401f8bd60016209868910d6027409295ad10621c6400f857f000a23bc3a5876b094211145668cd30a3a3a4a477c94112d5001619181a52c2200143a5876b1996128238cc2bb12ca1d1c94f8719126d20c60928689106225041518cb490631d1c3a586f30ed612842228acf1d2a225466b471980be354c482441390d6027420988310d12227c241856b093e1e4c3ce86d1024a25344a28718913f21dc1518e4090ef0c8c11681a507f61d2c2b088fc9063104c2f5c09d10d61a2448a856b0546391a209c09d10d61a240928f8b10ee0aec20985eb003d1c6615682a31b3117ae2bf85eb034a00143a5876b0942111421f8e908bd717ac4a6889f2c1917ae29c8830882705b41a385eb08261ae497187190afe10fc77980051d7921de1a38055024a1a2443b801f0afe16342c98911129a23bc5734911855a244448ac2a31c7d244617d8323045a0d2c2e38749012e02843668dd70b520c4c476815704d6156ca4e487782da0d1c2f584130d721c6421f84471df121ae04e886b1a8e049453f85391a791b567318e8f158e39bc66384830da921ae43b809d024a21aa436ce8f0ad63a1a435c86b10d921de488809d024a007c2bf891510ee580425087930f2e1bcc36688711252242c5344877803e1a247c5812510ed245655d8e630a72396243bc57f122a5804250879310ee1bcc43848778ac21e4c3cb929f0d9a1f6c6a985a90b4a21dc1158527152a070c5284915958e39bc21f86db125a36ba488c09d0d1224440928915123a173c4b349159d1e399443a890909421e4c94f87db1d112446344809d068e05b47c585eb08261ae4a948719922a461a04ec719013a2444092868912f6250c241849f0f261bcc984897d854634aa4bdc689054634da4bcc2bb1b111c66488809d0e321a2409289790d1215ac4a5497985462ada4b5c2a319611c663448719090615ac24f87930de64c24418c2a31c491c6619182a31c8208b471480a10b8d13761518e44813b0274344883112220aec38c409d922220c40928689013a13724b2c9410c1f0a8c65944dd89ba15c44a082bb0e96183c5724571857629d226ec96501420aec75e839919d90276344816d024a0d1c418805512d6025c2b884dd056e02724b5c965056e0aec26e8a5c92cb0c8c2e382bb045a24da488c91112d634ec6a48483093e1e4c37989651a92120c24f87930de61e4494b812514fe1a244538d251a2252346a285e1054e22245f649778cd61adca6c87b109e215dc264855524ad25ae0928911124a25ac4888973924625c444a835d0de63a243c9925a92df12843c88793252e1bccada896f1cca543c6fd496f912a2564a468cc892d72444092896b124a248443586da924324846d8496b92221a244b7896a92e339942b58e5e92df259c2f0896d0ad60a9c4448c2e92db0a9c4448c3492d724443448967055224724b3ce030ad638224b2cc7b112a049453f49638f261bcc4ac895d053a2a524aec895114e3242488c91110620494a9484a10f2625743798abb12c332ec1b18e5892bb1a24092891110621e4c37995b512b70aa44acd5f71549255e2b2822726b524461a38831092205b43448f410c221a24418890e8ae30d1c02a81570ae1243e48789111c0915c618d81fb03fe0b9c2b8826b0cfe21ca4aac2e10ca511d6112847492a30ab41518d0e929f0c4c46e494d928e252e15181ea928f06941518ab4928b0c4c17d84050546237471f4943854629f242bc2fb114e215a4a0c323044a4f7a49fd30919dd24f698488a71a2d24ee15d8b0492730bec98484051ded24de1518e3c92670aec5464931a61235a415293091a5524b670382a7297a30ca495d5fb158d24a6ad0889525fe32f236ac0750da92496561856b1591248e661856b199121ae21f886b0ad639c2490c56b1b5524264848ac8923b3a142b58e8c92370c5c2f28684922f054c135491588ee05b42099213041648ca488c2a7297a30c2485c5651215243e1548611057a52f460943ad8a560d9c1d6490da7720fc23dfc307044e1efa485c2270b51242655285cf1589241615d8ce091fb1dac25088f9887e3b0247bced900be3b7a479c2bb1da923be307874a91db45e42f1804291d708dca9a956e91d3069c3e445b5891a16d2471ce4b1caa114c6d048d7891a4b3446b94a691bb4a7c46e423b861a090c3db8fd300a2036411d946e83430c241c5419b834206cc0cd48dda95e57aa46bd2cd031d213e24781c70c7a213a459c61f11652356246830d0d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51cc07790f8836b000c0d886b705763c7c116922721f106c600280032a0a127c3c8929b008e0cbc11b811d00fa01ec05d81b50362240428485870b1215ac3599505093e1e4c94f886d123a25c44c5880d0cf6111c2fa8923124239ac228803f24a60dac1b486c484130ad46d841b5808e0cbc00280032a0a127c3c8929b023a02e43c987750ece1adc4b881b10ad614242f98e51036a25cc49294d90f62156c2de93bf1cd506d648e844712e21adc0da89210c622494080847b104e536427885b508a211a20dace51007e43ec73541b180060014a82849f12e224743cb86cd1d12395c04e89571991027648e844712e21adc04e82b5124102767388e57007e43ea023c00500062e342b58b868007000c04e8485064a011c0da849f0f221e4c94d929f023a02e437282ad0362082417e9591256e156c2de82b7096a34a43da8d14896b0ab410482fd101a354c25a87b51a3912d64a88c7906f62faa104cd350f6a34820dac047013a000c10481b5064a121424f87910f261e7494d929f0da204743728941055a0adc05c84b505fa564495b81a50ab616f466f8c4b06f6372225ace1f0f6a3732104c047000602740da8485093e1e7419282ad0f224a6c372811d0172185ca9a80ff091e12d481583410f6a15fc2ae866711c20bf41048741047a0a422aec49f0f221ca46f7822d080a0b0c294d53727b512d624f879d0da21e4c29481a5096a23ba294c49f0f3a1b4415b89410f2632d46ce8e271c22308471f8945007e10fc1b3814b045a251c912921f0ca6195c7c041b580060274242849f0f224a6c02386e5055a127c3ce86d112821e4c35c933f05d206d425ac1eb128a36620dac1a50576390a023c003013a121424f87910f264a6c37986e5055a011c0da88591a1e34ac9f1930914f90ffe63c96151a6106d60238003013a0c94242849f0f224a6c372811d017206c624781b1057634ca023c003013a121424f879d0da22504156879125361b940238859036a32c4647879f27c6299a023c003013a121424f879d0da2250419282ad0f224a6c372811d0172011c174862b06820aeca378c9e85d30aec6594047813a000c1928485093e0ab43c8929b0dca047405c848f008e06c6815862b0bd5011e1ff879f05762acc0238d9a810f021c0034047808e06c204ec003000a02745a284b5174a2e8417481a48a0310fc5cd44b585762e8c42c82a316dd0ba63a5876b0bb22e6a04ec003000a02741748b5105fa2d346a987ed0ed6128423ac43f168d0ba690888592aa102760018005013a0ba21edc2bb166d0ec615d8bcc87230c8c23a42e986460ba41c88bc908ea2cd21c8c323045a0fac1d88b390f3a1b444a042e9838a0e441ed8bc905d24ccc98a43db8646123c1f583b10f3a1b4415b82ad05460d2c58f8b6716f20bd412186d702962274815817b118e23b21d8c4a1087e2ec21c8c22d04522f2458d82fd05d21e4c94f9591256e0ab42ad85bd06f62d8a174c8470941071619182ed045a0aec1f58bcc813b000c002809d091e071442c902b0afe0bb415d8b3712823dd448541c5803e1aa443582e90b1a071409642ed85762f1a04ec003091e001418d809d10b240ac5d784a10f2e1b3415b82ad05da2c6c5b18243029604dc13242ed856e15fc11682bb0b5220a458e855b029604dc1ed409d836a007e15d82a316ed000e002809d000634ec5a08485093e1e4494d933d1a4a4cfc2428d471a861ae41c587010582344408e80b90f69000e04e848f000a000c1f1902b0afe007c1978485046e127c03e807b0f221e4c3cb929b253e1b3408e80b90f6a580441582ed0176238c1d8880d0722330a1d8ce871216331a176c3e3017258043da8485093e1e4c94f87750ece123c815857f0176238c1768391106636aa1c8c49f0f2e1b343c9929f0eea1d9c2b087010cee169448f8da50b82172c294836708760f1422c83b107e212d401786c685db0f8c3da83410c5636bc73784d301460d9c56383f1063211641e2855b2bd20a4200fc48f205615fc1f1866d16fe2e2c5c383910f7e28d459481010632212c121917928363f3c1764003813a007c197848511d6127c03e807b0f224a6c08e807700061156242849f0f224a6c03b8793253e4cf41b8ce070f16329203bd33d1bf5000e0ee8485093e1e4c3ba87670f224a6c99e8e071292380c1b885611bfa10fc6fc886708760f1422c83f1005e000c36f8076803f001404e8b8b16fe007c594878b0fda1dac47e84a0803f001404e8b8b16fe2e1c2b0801f08aa2e0421f84a10f261d9c1e2836716f90e4629c8b80803f001404e8b7f170e244430b86371716158424f87010f261e5c5ab929f0d9a45e433b8b810b8210fc2e583910afe080c26885a502b2007c29381c887232e1c434848f0d1a0fe435382e1122a157428092b1030e0e4248ad2b1003d24465c58561171258643c9929f0cee17145c0409d891e001404e8d3b1682121424f87910f2e4a6c366933d1a4a21648158d450afe350c4888c7b0aca16942958d389223121424f879125364cf469288591a8a123c81588fb1a7a227c53f8047056a344244fc485093e1e4c37987912536132c97f8071058208dc08e80bb000d0b3629580eb0755027600282cd013a0cbc247902b0c562164a9495ab017217aa04ec48f205615fc99f885916fe2e1c5c496190f26) (ReplayFast.packedGroup 6 0x27c9db42419b46114c72c420984123a320b5c31700a61a1a089c5111cb1011e730802b855237ea002c8951991000e00283f9000600ac023811302d60b34242849f0f221e4c94d929f267a0ab41b590e126c6141c1c08637048234844788d152b2240c4144c55f0ace1dba120c63726c643842838485093e1e4494d933d0f264a7c1fc82411abe241c6aa88e12b2240c42cf854d0b9616c41449602848318dc9b190e10a0e19a41928485093e1e4494d811d01760ab499e8793253e03fc1fc83ff05fa5644818855f0ace16c430587cf04821e84099873a87ff4d8c2f990e1064a121424f87912536047405c933d0f3a1b4469a824328de0b841ff8c8b2c2a360a1ffc5f30afe41dc1d4d401299e20f21c0c0030056011c0898005059a0dac1c08d5f006235721c0c485093e1e4c94f838103b60aec6c343819b0200c46c1436b890a127c156879125364cf43c9929f1ac234dc6918d8b048620348188c8d0b7a0adc44e8bfa859b2d145a98b510906127c406879316464a7cac882ad0ab62cf415b8419161505ae0b58485064a127c3c8879325361bcc94f811d055a102c5478a8314f6250c406903104860adc53185bd113a292a0b5cb4516a62d445178483101a0ab424f8b23167a12d43c94113808e00ac0018113059a0e04156816b1a463454870857f064a121424f82ad0f224a6c99e8d0f0c3e047405c87970ec6500468b837d1a2610fc1b380eb075105ae1928485093e1e4494d811d01724cf43ce86d1063a11ec2f095e10aba43849b1857f0be60dac0b583fe8abb34dc6c282432c2a0994646814b056e2fea1c0c04700560ab41c082bb1a3d0e061668113008e0c94242849f0f224a6c08e80b90aba4d8c2f990e10afe000c35b87b10bba1794a6c940107020e3c02185550f92533c0d3455d808e00ac0018978859b00140964113808e00ac001800516a60c9c241849f0f3a1b441568b3d24222d34b0a8b2305460adc59f85811615011e0158003000a0fe46a495051a7623ec5a083331202142424f85070f221e4c94d86f3253e4cf408e8d25017e02ec0898d47101a31ec1668637098629fc2ae8d11060619f495b855f008d157669d880d18f60ccc24f87912536047405c8793253e14242f989010afe090ca37907705c2350c2b086772802533c2de838f04c1130e9cd85b103610b366a38d450cf6344469e85c50cee156c20c82bd17d906c643785af00e201b42af85670d89044e01580051682000c6a483332a0a34ec24f87912536047499e8d250f2e1d8c3c987750ece044a0b3c3670f01044e05c8d49066614242f989010afe350ca00837d1a721114089816b1a2234f41b380a3074e0fc42ce93b8822711146a182cd1a8900ae015832300060014089816709064d8c2b5849f0be61e443ce929b0da2250415b82ad0362190c99e811d021e239405c81eb1a0a2bfc6368def28de052c4aa41b18906127c1568793253e06c225ac3130de64c2446e8bb083632f245b18b35096a22020b3c113005606c4001800502cd12c65838a6114f22adc55190310296090c18991b288e30adc59041678646059c242849f0f221e4c3ce929b0de64a7c368933d023a250415b840b08e2130c15684b11bee06946f844c39a0e21dc68644b1862a12c47908c6f096b56442ad8418896306947238c750486052c7e7888a88e32c1c0d28b008817039c945416786462f445d3877f1795044e01583230362000c0028167090a127c3c8879725361d8c99e811d055a02e408993630c8617cc47280ef01d643842bf856b03d6102c6e494011baa0df42388dba8817102c870436ba2f20e0439e411380560c8c00280030362059c242849f0f224a6c08e80b90f3a1b4415682b712824cf43c986f31272044c6f88dcf154608b401e8dd91b8203ac1b39130822717841b485030ab60dac6838cb7022608b430f84d1081715fc0b5436b8bc2140c8bc81e10ade1cf41c0926d0a264f6c5b68c2286d3298453c8581156d059e0b384830ad6127c3c9879d0de61b444a082b7055a2cd44408b63029617845d68f812612194c520416782ce0ab45b44167976610fc250879d0da2250415b82a3167622042c08b7a808f159c2e186ba805700ac0b380050006541424f87912536011ca3980b90662240499e85090be615fc2b58793253e06c44b8886d12ce5004406892306d220cc4904369a7b651bc12c806385c24ac2015c04702ce00140019505093e1e4494d9473017602e499e87970ec61e4c3ba81b1066208dc03d807d0a1217cc48085890afe15ac31b83f912e2259ca008e5106fa11140b589211cd60d9c05183a9074e0fdc0328063096200aa0b5d401070219ac8bc83170bc2090c9ed946f2902099412c816b05c24c8c0a9865d0cc2010c7b686810815059e00280032a0a127c3cb86cd0ec61c7c3c987750ece1e4494d81b1171a3994197933d023a382405c81671d1e187c24f8793253e3a2435a856107161c0433b82f5124216f4121865d27b64c8c13241678c3e02e472b84451cca3a240b38cc90aca242c2bf94011ce20df40ddc36707520f1407284c282cf395c2228e7106ce059c6d8884d01460fdc1f885bd08b252642814167863617842c0824327b6099461a8167027e08ac2978065037506d615d8f1c836306c40da8003000a120c24f8791253615ac35b82ed0c86)) (q (ReplayFast.packedGroup 6 0x1e5c36687930de6585c0ad890b04aa0abc0468cb2879f052c1e6c419113622221dccb670db629121bac4a10f2e1b343c986f30f02242c59286db14590abe66a8c930c6229aa140c5610aca2ce212ac5610aca32d20c4d5d11645033e45886db1a421f6c68e404b80061144094804b0a9212843c986f3005a1ac4067818904aa0a0434c859307a217ac7d280b92b72235491688cf07710a0645d882522f509560018451005a00fc0a7882522f61a641e885eb017256e4aea8b95171e28dc21e8b968313000c01684510252012c06784a10f261ac40c48525029e02e4adc83ce8313000c01684510252012c067854909421e5c36687930de61ac4412917b0afe1a641e885eb01724e2cadc83750f0257544858b2a819f152422884a10f224a6c358818904aa033c0a7c33b0c5622ec460946f0b263e92067c0cf0cc214bc032915080970a04001802d08fa12843c9841508a24a7c3ba86b1091e000402583cd0d320f442f5841d01720f5c1ef95b904060abc0a792c316ce2f341f98bb0882b000c228802d08fa1ac40008189009609562508793253e21e4458825509a6227c68b428180061144016847d09421e4c3588001082a0a041e7832f2b7208dc05c8525082e1a642f54417a4064b3441643cfa53e1bcc3c082af0fb60d7459c43cd8676213c1e783cc882b00b423e84a10f264a7c37986b10002000c14088b10db6225463b428188a2012e19d830b109e0f341ef83cf0d32163402585eb1a9e0a0439b43cf917622a42334255901e1b6c478402d84aa00b403888370ad60e26222843f1a9901c6222888e805b000c016825506221abc094812b00e21d041c48bcb285e585c720438982520e241e79617148e1b6c5b482a70bc2222459043cf86221abca1784f71c2638a455b83670db648946cf822b075b17844448c22871304a425087930de61edcb0b959d035501c60958071025215ac3578311285e09dc27b860b06221abca17856b09421e441c48a4116ea1b6c1538b6316360e9e2f088888713190cb0b8389244909de25087930de61e7cb0b815a80e304ac09487b9091a04a40c484a10f224a5c3c986f30d8e1e5c3b1876725361abc188942f0e3e01c427b816683130eb45a141678afe0d9c912859f0b420f141d383af29b901c625087930de61e4494d879f28e61d54b0b80bb00e229f2016ce9d0059056e0f58895196100b6001812b005a000c094825503121ee42288483093a1e4c3ba86f30f224a5c94d8129091a0c4413b92010f4251cc3aa87a52c2e17cc1c6838f082e02ec1f083df02b60eb4038885b14fa2a340b3864114f501c644a86df117e01c400343ad9a9a2a0447f889e82b71cf410081ff03aa01440ad804284ef120c24e87970ec61e4c3ba8b4f0f3e2d0c5a38a2f2a1e0d9c0b383ad167e4d7c59e80650b7a090c44e8b0a831300b419892310afe48842f9856b08a2120c24e87930eea1e4494d80030252123413b86430e621d543d2838f082e480c0c486410162133213bcb93178e2eb452083670c75082e52386db16d106ae55b8895196d063e36d8d9e811b14ac9ad820f0b4900b6001812b08a2000c094848d04aa00b491991870d8a083c105927124264de49d183d1011a063c22f94ea805b12843c987750de61144001812904aa06ac7588b011b0a3bdc5e586db112a0d9c0509617065e56ac6f88d0707e2390405c82430ebe1ebc1eb833504ee00b20d5c003025209543a084a10f2e1d8c22880030252123412a83110cd6107c1e7937927460f441b99449082a0cbcad580b90bd61fc40d5851b0d16166c2ab94a7066a11cc92b441597322f3c5d985e907590f3e228841f09421e5c3b18791253604a4335834d0d7611841e6846f08e6119c1e7841506fa4b34a3787bf01621214197811f041e220a1e6c48d031e0f341c7802508f1118690195e322fd107e24683110cd6117c232846107a2107420f906f0c5a0cd414287dc88c312843cb8763025211841be86bb0f7e0cbc80f95ab041e56f23dfcb99179e558c5d946bb89421e5c366890b0d76455419780eb2b55063e0c794a68f7312843c8929725362a2c5a686610db651cc3c780671a391ede59d8895148d1cc694b929b091a541ca3987310f1d1e86241849f0f224a6c2469507240251cc398c46f0e6117e62fc8b4f145e543c3188b3f0f362cf22fcc56b24422f1c52085f90c622dd43cd8b628c7718ec9af479f8906127c3c986f30f0215ac59180cb145d1e0659a889514811dbe5a98c8d15221214065474196a62464548889f1ad91c7e5a386031a551b7e53184cb19011b1e91894e505820cc451792ff168d1b163408a910f361b6c69146bb8ad62f3c5238b3b0db62da43d786b3857a2202343c22b11011a0669b961716a519865a696171a610956001863d091e1aac19d932f2c12095422f84510f723a740ae460b9c1a585c5c9415da4260f448c39261246645d4442815c8b9710fc2238d6915ca33b41ae8ef28b870aec76d45c181ce00722d8c2a3055a36420b3c44102cd097e12f8838820f124c083459d866a1eda218c431103d0a0614092f08b0f0c9442f44d9867a1362040c33d0101026e354809a83bf199c0ef455d85760a8c70e44dd857613722a6c2ad1ba912d615d8ebc88170aec5d143ff85fa0bec56d43819d0a2e1c187838486d72e2cb0b8e06859b) (q (ReplayFast.packedGroup 6 0x504a15fc4470a3a073c59a82bf0fb5073ea8183090a3a111c24285b92c2e0e2c3c98c9d09ae32c205fd4c3017e2bf452184e314e902fe28e83c1090a2cda036c6730d62000c10383f9039e111c25087910f261bcc94f83d30f1601b405f8a2c80db21bc3ed806d22290f4e94f867b061a4b141e98a471462543c3cd8a32839f073c38c848307822bf419c8a7487831474184838b1a05073e339888c817f111c2dc96170f221e4c94f878b039e29e2036d5030a3a16e403687910f26328c462929b252e1bcc94f947329ca1e3c05f80bb0a0e130a0e7d24114cd01b6a8193510612147407e84470cce12142dc96170f221e4c379929f10de4a949cd85af00da0f0404b80990b7a16fc2af942d0e660f743e181cf0d8632dc199873a87a7074419b956107da2a8a1bac56529250abe0938adc82bb0f4c22e845f22f2178418888631206186c16f865d10ca145c213414f96d20a745bd4111912a01d49d4407d813e02e49db407b952e0a74554402d857e017a00cc8a71929005e28892d506c5000e01680030252005c5a284851ab600646b0863d1aba111cb0b849d1a521e4cb04929f1abe017c33d8c7f1a2a0c341e7814e803300b40018129002e2d141998d4b088a142425095ab2c2e17cc3c980b91a521bcc3208d15114e04ac5414017887a000c094802d002e2e9c31e8ba300322e94b0482a916dd006600b802d000604a421e8ba7025218f45d18b9b26a20aba00bc43d000600b400b863d11f2000c00b863d090a10f4094802d2b7222e405c83350c3e51bc6e787e104ed005e01688cb000600b421e841d090a585cadc807b087a000c246802d00fa388470f86ab002e006422f845111ae057203ec003005a10f403e80b9022218acb04812b06e9044674b852b04ee12743ca86cb0f261bcc05c87a31b9e090c32085f30c8e0af407385bd189e4a9444e830519c901f676e92dd267e387203dc485093a1e4cadc950900fa01ec94f805f0de600b40018453082a254c088812b1551105694f867b00be1bcc05c843d005a000c20a862b0c82249c088812b152d114e02f8003005a2724088812b15b110762428ed90c7a3b54223849d2c2e56e43c98e1b01724a7cb04862b083a3b5a21ec331000604a4016843d174216142809230887b00b4001856b0662120c0958ad71d7610fc288850b2c2e56e43c985f31c3602e43798641083f229c6e4441d8c8219ec6e44415a53e19ec6e7830b0256090c3c68adc87131e8c51c43759c3e2b6c32087a31b990abe0958a3884f734544538a8284ef04ac56e4211888e10fc676418f8ed20f1a044cd870f163222038cbd10f162cea02ecbc90f162cd2026c3b9041a354c5e38b630c622902025c375090a046499e86610fb629f2016c003009a012c038804b000600b402684a102521e4c94f8b51169a1f6c0958a2e809701341c48485093e1e4c94f8003005a012c026863d00ba36146c587db02562a4202ec003005a013404483750256121424f8793253e1e4494d811900ba1f6c3dc4089890a127c3c892970f1e17cc94d94730172000c016804d0c8204ac242849f0f264a7c08c87b9011206c454740898fb61c0453d4071825211d202ec60314f90136001804b0c7a013441b856b00e10136001804b005a12843c9804d00ba04ac94f863d02520f8202ec00300ba0134250802d025615ac3c9830b02522f243cf88dd148101760268003009600b431e81290829013602e8003009618f4016804d02560c2c250879301120abc17a4089861615ac08c84a10f26585c13b8e3f11ba07aa026c12b009a083cb0b818e809b0cbc11b95b9009a03fc2508793253e1bcc2b59221246208442c4813504f6022471f84c303d50176001802d009604a425087930de618f4000805d082a187c19a946f01a2090c18581290c7a04ac1f98fcf05b6222c0ab823a882b12843c9929f082a105e5e88b692ab62f2a20ac56b04932f245b18453175901760258003066a187cadc80b9052208f49ed8641065e08dc250848501fe00b43c986f30c7a04ac10888510522092417382d709421e4c94f878b00ba341c3808ca280bb1234172825900ba533c0fd814d0045084625087910cd215ac91882110e7610546f786db15fd1056184889886eb585c69a42f5ac2e391a157c20f0de62374b0b81aa841f585c55b420d86120dd20d8c6db1a41012e74e804b055e000a025c2f5041e000c0258129005a04ac20e81b12b7202e40c3820d20de17aa0d8c4a10f264a7c3798791252e4a6c20e86812c2e1d543c794e528e634cc47a8d3514fa013428385f5017606c217ac00300964cfc74e84a10f264a7c094802d0f3604ac20e80cf2b721e6c25087930de61e4419a835105ae0bd420a420f9d3a000c10782af891e012c997857f067604ac20b802d02520d442508793253e0c2c18682af019d083e228820e883b12843c9929f0bf20f865238bd10fb62f2a107c0030096105c8ad848d025204ac454841f041e41bc0ae841d2a2e0f8406dc05901b5107e250879125361a0407594730bf1105e2508793253e1bcc3c88003005a0cd499f942f0cc61e6c16b82f5061a033c09483f32b7210567f188d301ce0ad49528aa287e71e7c3db420fa46649c4107918680973a74001812b00950f7e28f8fa487af2c7c51587db16350dd61818a30855f0dd4197901f0942) (ReplayFast.packedGroup 6 0x12143c8929b267a0e143ce86d1005a11a434e82e90f264a7c242879125364cf41c281db00060744329841d08f6184420b92f7104d10761568e43083a0ae49588c2088d3119c23984850f224a6c99e83850f2e1b3401680031c0a111c2348455194a0c742b28415182618446fe84d71c120d149ac8599043e544c310862702ea0b9c0ec8145034e014c48b44d78f224a6c398947306fa06ec6fc4469890a1e4494d933d005a11cc233810100060c640e88653257621fc2ad847508f6530c704882728e64bdc2f685b508a202e42344475890a1e4494d933d1c0a1e4c94f8e070cee17146fe4473890a127c239832508ce000c3c8879d25361b4494482ad01720e9423a861f29ea514c26b82b717a9135e9ef9615045e302a23ac003005a119c23984a70f220e943c9929f0d724cfc920847488e7121424f800308ce11cc047802d0986216430f87970d9a56a426b8e89199230d42b282310b5a14bc72b44d78f2e1b343c987250f224a6c30f820728e61d5439880b901760df4a29960109c613dc2b284d70376140226bc56512ea368426b8c2483771e5c3b187930eea1d9c0dd45019852214c72544f79b560ac461744e399220ac45ec44d78462134e0f7807380e6001a261c003094f0cf408084e70e2625da23ec47b29b203a40b5408f863a19ac19e81012552023c3e4447388ce00b40018473094e53ec7478485020220341d2847d19920c54a0d94fd0dfa3dba1d2c33d02020c640e888050749129e2398485005a000c24f861f090a1e4494d8fd928e602e4ad4945308fa36bc1588c3288fb20346618701192111ce233802d00061ae499f83390f221e4c94f84732482000a23ac2bb1e461e2c6854473867a0404747882f0f1633240e8846f8dd2097c3294467805a04b2230ca670f162ad222fc49f29f654121b7c6f50de203bc1b74453868a123ca7786a30c4216540e8831b0e7a0802222ca6914a208c4561441785b62104a2843d3971653e45944005800a2b221dac895127e3322108c2b10af900b6095802c829f229c44a8ca0805b084431e802d00060cdc1da83d317a21abcace8903029d0f4e1da833708a60a06241833707a61abcace8903093e1e4c20b86f30501105e3c986f3114e105c5aa43d385ea127c1f687932ae62d9a1dac63d076a1114242833707a61abcace890300da127a1e9c0cb093e34343c983ed0de6229c6fb43b5866e0f4c1da82e710c2121424f879125363f8c99e8ab487a70cdc4308485066e117c94d9561267a0b9c0e88fe307a5117e24292fc88a721845224445960e5674ae0820e87bb1e443c9929b0de64cf40d54211805a000c10883dd1482290c522843d28fe291a21ec4470906173c24c8a330f221e5c94b86cd0e2628b42b28415145605cc255821d0d1e1f321eec3dd087a111422996190f261bcc26287b688a751fc5e74445979a2ce42228894887b0f7421e8453088e13141f6820a88a713145e7443d87ba10f2222c6f30f26586221ed4c317a10f7624183dd084e0c3c223950f01962c9a213c483084e111ca8787a307da2d52213cb77082f14ec3ac43dd89060a1c1878447093a1e443c992970de6225414083dd02e6208426c43dd857a2c22187c0cb166d0bd60658b38850f0fb43898b670f462f32108c02d0006084414382f5061e12141ee960914f22c045828565093e1e5c366841514c205cc25582e703ae07643e682b526fa18b455180d901a2111220ac231094d0f765838a7716062bfc99f88bb06ea111c2bf84d1046210b452f42f580060bd4187c30f07ba111c262820e87bb0084559430f956a0c3c58142f58e26530c58342878422121400183390f221e5c94d8763267a490455981eb088e1cc41be8aab2ac62a9a108c485005a000c1ee82f5050e105410884472c2e12743c986f3098a06aa108c427112a0844b0b8cb2882b121420a84472c2e0f4e0658cb4850f1214143866b2c12105c223849d0f261bcc44a83d3048610f42ce802501b2533221ec2432c12075c0ec843d0e9e136406c80d10c5a11160078022887b0af45f344178196342a143c485082e1054223849d0f261bcc44a8d0d194219b445d835911820c2c02c8217004a0a1a20ac0cb1a110bd62428003082a0bd421e8447093a13141f6806c887b00842628e44884f1214a8542f580061054a6182f5088e3c8a20ecdf3061e367220bc4852a16229a20ac3ed0e2612142738f230f4637da1eec485066e081c19c87910f264a6c94b95610de64cf4a39878f03a2229c44a80b90be60f7432088cd113e32aa1eec8c5113e325a19cc485093d0a064538895164900b601680030c7a0a0419c8a471482120c1c59081041a0fb451643398c7a12141ee92fd25364cf41fc924116020ce453c43f983d60ce453343dd890a18f419b81d107da0ed4580870115450ed6242956125f90a0631e86730a3a0f741fc8b3b166a120c14083b487f30f7431e867307da0fe424184170bae2da21fcc3dd061213e41c58bac87bb0c2428e863d066e12141c583dd1a0e4bf4ab091bd05ce3f8c65843dd861212141c584f90c7a549c77b43d3914e225465140bf81820cac166406d8f221e4c94d86f3267a229c6cf402d800601b405f844729860afc1e98a41005a28b21e9c4470cda0cdc2dc96170f264a7c3c5867b14e6299c5328561267e22ec121830b0052)))) (q (q (ReplayFast.packedGroup 6 0xb2e001800503c20b2c1728483066e127c2a787910f264a6c94f933d07aa2aa43c388611c3d0b96241924125f90b2e2418003000a0b2c3c885111d750b2e19b929b2ac24cf41738fe31c3507860958003059600141728ba1174e4b94355846b174a078459642e5800a0b2c0018467088e0014242849d0f264a7cb0b800305ca105c55488b925ca1aac2358e1f0f0e32a220bc4e7082e106c56e42e5888e121424e87932c2e0b9470d44679dba2e8c972846b090a119a239c5b925a6017a233cedd1daa4b748408ce088370fb43cd86f308361aac67283631d81106e3cd830b0d6222ec1ac86fd01b20094a0d4417a53e105c56e8a972c1219ec56d4417a53e18c46e796091b9a1e1c77a8c9485cb3b6456b841b2c120c2c121878d1dad0b2e0958003000a0b9451c8ba32c321e4c20b82cb0de610d6596836317350b961038333086a11cc22380fb09422aa44a987930de6153cad5901f05ca57fc05d846688e7008470e4435886a111c25484a088cf01bc003443586662b6446592012b561b6c2f980b90c82372a20dcad70c62372220bcba30b9e2dba165c48305960fb437887910e1e0e221eacb2d267a32a21d7cd91114e2aa21cfca39114e2d6a0a0c14103d90e2656c88a71b95006600c8a6c85cb33842e78ca88597120c1f68fd9031f2d6c1c48ba2805b159411982ca800b001400194fb005904466ce81db1b3100b60c78005005a000c092868929864bb40e582e505460aec17c8e3d156615941198110831f0014016800302da124409281290d120e7c0c781dd26b2166420d83d5075e105c22384a10f261bcc4ad441783ba3a1456295b50aca01d4a36439f800653ec00241c99b562a543ed8dae831f00b400181290d120014a618ca5055233120a8c15103910016001802d000a063c092868908e604943448483064e127c3c9879d0de61b441cf82a303d65854533439fa61222541518caa831f0d0c977857f21c21a240e88343272a03549f592b110690016001802d082e0494094839f1d122b2466480050aca032c03a818f0ded0e7e001802d073e105c09281290d12120c24f87930de625643ac857f08be1b5423388950686049409483532a260b9c16c8435053a2a5426bc5e12901119e09481250d12120c24f87930de625643ac857f14d204a44ae8317024a0d0c9ca835305ce119a22fc49f0f264a7c4068cc30fb629a220bc343272a035409281290d12074497793eb0afe4ac4344845f10990e7e016800306864e5406a812502521a241cf8417000600b41a1868902524e5406a84d6873f0e7c26bc1d127d64ac43084473854606ac2878e2888d332ac9848a6688cf21944ae445f89061d6424f8aa50fbe363222ac2a314cd105e17284dd09060aec24f87930de622541518ab2873f24244b7844710ea1824ada42e58576183a165c2f925660b2c08841e180be1fb43b58baf094106ee0b994f50d3e0a3a0bac33d26c100b600181bb005a0b9425094fb175d00b601681e10376119c001841729f605d20c1c31925760f142b941758f3a1b442c382ad0f264a7c3ba87670f224a5c0c1839f0752115415b961516122cec24186950afe05d4a2a88e888ab0a8c1c243a996c65854592439f8f264a7c038848302cd060e18c92bb073e09241e2855b2b2210741d4917911d204ec39e818304390ea65ae843f07520d9c5ac441d96ce0adc0a58b1e882f00b40f081bb003d0f6e151838504662c9a1e2c31903a221fa124c1d10ca5059e1518b27101a2de2016c02d0006092422f824903c200b40dd8b6b08ce000c3c887930f2e4a5c3b387750ec653ec5c69505065a1a545c0800316fa0d9cb008b8702ce0ea45948565078a11641d8d4d70f910ea618e92bb0f92156c04b890c82cf2e04b008b7d091a54145c386b510960f4c01f8166849300b40dd883103c3000c0f0824929f60b9624f85d90c0109260f081bb0006139c250849f090615a20f0c1bb08ce000c3c987970f3a4a7c36686d103c209240ed82b705ca187c1d4808f10b20ba4b0a856504660c9c2d48b210afe53ca174cb0909b20ba21d4c61f2b522c7a124c1e10f264a7c0dd846700060b9430f824908f6023c1568b630bc2090c26c94848493187c124878b055a2d9c15b84d9163d09260808b35018e0922172c1e10f264a7c0dd8467005a000c25382e485d30ab459242e585ca0f6c3c583b085cb040418c81d10ca64aec013855b255256444618bcc83c31e5c3668793253e06ec2338101005a000c5c381e10c3e0b945c5808f16521594ad48b11046216b42978b7c85cb1e2c6a98b290606031c5ab41e1800600b423381bb170e129c48841bb890a127c239848508ce000c3c887930f3a4a6c94f86d1267a0e1417484172512076c34e82ad03c232d4647847b0e12578465b8cab0ab61cc421f837d0376329a0f0c0b9090a1e4494d933d0632074432992bb10fe156c172847b0c2a07843e4803b083a45e409d83a8883b12143c8929b267a367c6c98d8f0e6210fc1be81ba85cb4aec0e8887f0ae636742a892b1043a123496c82e4882f0ba42338473090a1e4494d933d070a00b4001841d08aa32942b28709082d1076174846708e612143c8929b267a00b4001831903a24aec43f855b083a11ec30a8416883b156c242879125364cf42b985511ede105e7048dfd087e135a174c46708e6) (q (ReplayFast.packedGroup 6 0x1f6c6c68d251c0e0d0c0e894210cd60382040c483086e12743cb86cd0f224a5c081833f019a2b0c2b58a7f05ca29a422f8565158e19ac1878ac507aa0c5c1218f2501024ed40eb800f04250f5624e87930e4a2a5456183d506a612ac2bf844509a10f560e581412b5205cc55c8379038d050653482ff14a211140a0430f8f1210542bf8a5102e60872172c56b14fe120c97787130afe2b1c48082c10715033619f8483086e12743c9929f0de61e443be92970206225445380cd05ca1f6c18786d512ba19ac18b824328423c9405c81d70426135cada85f7208e32f2187d2ef0e2615fc6d78789018e3a2a172cdab19860c4c38992c51d0d03362418437093a1e4c37988a7112a0cfc94f87910efa040c066856b0fb634446a38c7b0626090c33a942103a602e40cc84d71a8a17dc8238d3c819b120c24e87930de6225419f8791252e040c6a18dab1986423c18982431d0a508406680d30f1a3a1c33a85e129020142143c4831cea2afc24f856b01961e4c69f8cbf253e0d0c3ed92ef1cf215fc38987591bfd0a06241812907aa10dc141849d0f221e4c94b86f3253e1d3414382e516ea22542b587db164e2cfc1408426850f120c21b849d0f264a7c1418287148215ac517830f145a2034522843d2b3a290a187c3ed0e2608345224287890610dc24e8793253e1bcc3c892970506229c44a841b0fb612a41408287061e52cc16092ff165d12a62418437093a1e4c94f82830f224a5c37988a708361f6c2b58b512b3a2d3ca598639168d106e379878116c60c341f68b4d11ba423c5e4959d178d0f56094848307aa2bb451e849f0ad61e44543929b267a490455643d58252120c1ea841b087e111c256849f0ad6032c3c8879325364a7c6b187db0986153c99e8cac87ab04a424184af093e032c3c984a916621bcc1f683d4895f120c27b849f0ad61e443c98b4925361bcc9009473114e12ba27bcbb71ae212b427b4501a9ca08f4a4d44f789061274adc92210f2602e42f986f30c821b62070d3fd01c1139e1548e8c89c737dc6c583ed1a1908361068d5289830084259441b883619cc2608bb7147a2dc42b5950f1692130e1408bb8898312743c892972c2e53947168aad0afe15ac0658d2d26e632b220dc49d0f264a7c2599617083512ce7188e2d03422ab2235cf0715da1474679441b976e28f43ed8bba87f31f6c5bc43db947a0f564538b5e875704945c1437d96ae56345c04321857a2942178c3f915690b96141874d14650a0e19988a483c312cc0f0425d971a35240308e7a84832a345778061148507867199617177901960328bce822b1ce478540659b123c34030c32f1149011e379881d129e3c2a015c745022a4f7a002c0c705e212f2001c065000653ec001804700ca00ac002824109ce000c00281e1008e00ac032806104820494241825d05f22cb41ea851119b109762418005008e00ac001812500c207840328241022613dc21f8511266a0f541ed424181a2187cad48183856e1d42089c327064a2e9a068c61f067a040418a8081048645e4a29887b276a010c068813d279a516c011826503ae097a030c003008e019403087091ede163c0c14061800607440238065005607840028061011e044a030c1d10d6a044c0e883190402060c2a884c10492009c080833d0c3e5594179825d00c21972089c2ad056e0a8c6c892b1182d0196015800500ca157203bc321064a2dba032c04703c2000c253802b008e078400286b9267e20fc1938065120a170c15d96111da901960f086b900060cf4080800503a20c6412483c5030608040138fd30aa24aa42db92cb2aca0a0c8f1863f108900ae02381e1000a0b94001800503c200ac023848500ca01dc94d811280cb121430f8e5f04821c2473295a91cb2309c21f85110f221e5c398876306fa392429780650755090672f84851cc609048408cba8483398c08080c7048100ae023812503c20014730844716fe03540f080051cc200ac65d8e5f08e6398c261804682271e4408942e5824a2dfa015c04703c20014730802b074a000a06ad6171bf5011e002846b05ca1a24271800305ca1a242358047000a078428080d50e12139a06ac68901aa106c287832129f63882287d4fb1dbe5844672441ba9f63b6206ac343272a035434481d127d64ac4a7d841a8a0311ac1728689000a120c280849e86df1214192836f093a1704ad544918cd60cf40e8831b097a0414056446b808e000c00281e1157612443848e650a1e2dfc1a18689272a035423580168a1f1c2400b8713004237ea248c1e1000a2aec001850f1cc6120c248450f8e1a3992284c8a71b4514063c986f3261213de1518e14802f2aec7328cbb1cb2120c00b44e785463882271c2a31551124627c8e5888d737ec196848303a24bbc9f5857f25621a546d18467aae61fd2023c00503c20b94344855d0d12011a20dce651c420a646e743d58f221e7494d86d100ee4cf41ea869d1c35105e2ae8dfa8817102c5bf42e5825a078609481e0859713645ee41e1800a078431e82cb174e04ac31e8add090a0b942888ec085cb12143c8879325361bcc99e88a71c42373cace830b04861e3476f42cb8256001400181e105962e8451c82e516de28e42418337093e1d643c887930afe4a6c379929f25de0f541cf878712061abc5d242e5890656745d284f91735) (ReplayFast.packedGroup 6 0x1d0c94d95d3050e1ea451e428786de0a8c5b840f3822e19ac088806500060a1c21b82830dc61c442fb8791252e03cc08092a9024a0adc1e98633110216045a743d3978e160458d40f3850e10dc38887930de61e4494b86e30bee090c1898349056e03cc31983d30bc2160438e9481012e4a2c2488a4a87a710dc33586b7089a434c9548a8d029a35a2079c4370e221e4c37986e30bee0b1c2c0871d01e6296a163cafd029a3bca143c66b07a6111c14382b7058e55742c08d72850f120caef828687a719ac193871124621e442bf9297050e0adc16395650b020de615d8d72858f12f45f942878c660adc62d82bb0b023c1208bc11100ca000c08b832709060a1c21b82830dc648c4302857f06f204241c282890ad62de4ae98d34850f0a1c084848305120a8c718428985fa0e2c4a5428789060a8c25941178222090c032831300060a1c21b82830dc617cc2fb811705120b1c7e7907711160c4c1268027083a3c941dbc7ff17a5045e1db84370e221e4c94f86f3064e48c42bf828304860c4c08b82b707a6052cab2826301e62a3a1e9c3d72ba62fe208bc4370e221e4494b86e30bee17cc1418243062618cc15b8bc91e3a31b4081833f1f9e3f4c2b98116876f10dc3888793253e120c17e838b006a40c415b855b0b7a57b41bd8a5a850f120c14383b705fa0e2c2568288876f3c1c2b582b71aea557462f42898e221e4c94f86e30be60a221d8d5710e950a1e24182b7050e169a1bcc2b7086e1c443c986e30c0a0c3c55a814d1c4d0c3e94f82fd206219f42de855b06f657b452742e5824a2d42163c12517990a2618982fd206219f42de855b2976006c10083b705c21f3402c946e850f4a7c379824306260a1c0a5826504c616f404b903125162bc2143c31318be237452b425d877e0ec2088c06500060444156825d086e1c443ce86d10dc618141418327050e0ea4092828905f20bec53242898e221e4c3798327246215fc37185f309064cd415b82890466225454e4289993a323c5ea856b29e631da143c4370dc618141418287024a2d8c5aa856b011e2cf2143c327086e48c42bf86e30c0a0adc1438a93153a2934ab2856b14f50a1e21b8327056e1b8c30292310afe1c443c986f30506053494582872ba615342b5893c850f2d8c5aa8b0d0ad6559442a425d855a0c9c2418ddd0ad6127c8708d190f221e742bf929b0da2585464c871303a236541a9933d16bd044603283490006097421b86e30e2217cc2fb86050f264a7c15686b502220a1c6f7856b056e3484ad48c0e850f1c441568793253e1b8c2f981db05fa4adc6f685bd0896197a12ec48326c6127c87085070f264a7c156892f1bc20bf415d82a30cfa0a2495b4237855a3772107cf250aaa4bec7c0420b8f6243cca6c420987e20b1c30641bb9a0a15ac645414d8eea1bcc21b83d90142132ca8c83bf07e1045e10081ff05ce074c0a68199052103e66418895150d0196032812500060194105812b2a1a39ec21b8e8909321e5437787970d9a09745c688a52c2e0c7c1608e0907160e947478cc908f60c742b28209022e030c21b80f9041e30d40b981bb038e0de472b420f84624a82104c065041604ac001950d171a3a2473d88a505820e2c747831d0cd6097421b96171c120e9408086b7041211f40ec817484170194001820b041e04942418021086e0a0c24c8b6b042743943c84021970600846ff420f8416019400181250906083c1098437050612643c88797252e1b343198b41074a2ca41e9856508f60c7411b828116220ac45ab82430bc24f0caf0428182e62084ad44237874a2ca435b8b890f62536420a84f1162215dc0ec84aa83df08c40f7421389062e0c4c083332402127c2b58237120217cc3c887931a7e15fc94d87251fb251cc65f80b90176159495f8c2b0462514c2698da6841f2e1c1418e74841704ac03240cd8f1635d2040cd2d267a2d22036c78b19e50196001808100ca54345648e7b1d1204b41fe843701961e4c3f08cc9253e36c43ed8e8f00da382427385e112da3822036c66b0626040c19f92a904863c947e981d300da02762f08fcf290201fc0cc946e80db02746a44065800604a4afa80cd086e12743c887970efa1b340328b01148e22940618061041e0c7c1608a9107162c1cace8713160a29e42b2841514c206ec2f9904715d1019609495f5019a10dc24e87930de60a04032806d07da0f743db406d8f261bcc453806d16d1019609480df2bea033421b849d0f264a7c37986810426018410587b707c22dec0628065058a1abc0a58687238d019621b868100c22dec1548064850357d40668437093a1e4c37988a7112a4a7c1408207050e1f6c27187130f6e229416092ff19dd0a1e6f883ed1a0d0a06afa80cd086e12743c986f305021dbc03083f2850357d40668437093a1e4c379828116a6229416092ff1ad90a0618695f5086e12743c9929f00c2082c1f0879b2b3a2f3c14081f5057a22049a188188503567412183350ebe0a44291862f0bba22743594213979601846c240cdabea2ef47848af3093e032c3c8879319f24a6c379929f267a229c3ed8e331bc63c3c19a83ed048656746bb8065065e111cad580b90ebe0a44291862f0bba227415e8c608103000c2418281025a040c1438437093a1e443c992970de64a7c3a6808112b22a9470188a70ad6))) (q (ReplayFast.packedGroup 6 0x226c20c4047808e2bba059cd71150e1f6c6ba404d809a0206a618064809b0194001804d02560494040835f0c320da4354847b10221f249e785f10166147c090436986d20e121afc125058f0e1415a8d4500c22e22040c12b1b4e0ad41af8e76809b01940408481086e12743c986f3253e013406782c72a460722163c481086e12743c986f3045e1e443ba82c6845f229c15a8ac4819f120421b849d0f261bcc209838500c2229c53f404d8252120421b849d0f264a7c03280f9098a10dc0678061009902060328003045e02021c2cb5700c234421b4c481086e12743c9929f06d201846a387011a850da65c3955b17150d7e1d58341090a041c73c82e98e0239d2172c44d235d07260e488a71586556c56342c7952a3694104c0fd07b24bfc26580a1041109be2e4958c845f04a455f8da700e21bec3f781ab2a46078673c955b1ce906ae9e886da834329044538b628103020424f847f090a2e0caa18111ac322ee207cc30d01f102063c986f3253e01c41ed830d010203e6356942e8103121426286d90102033657888a71bc102060d084f280e32afc4538da680cb03e40408065000601c40668111114a04941518b7a822304940f040cd824a161a038c0f901020194001826f019a0b1c0888481086e12743c8879325364a7caf8824302020cf418a93b5024a01c423d82bb179e04f4af0947d290904461218cf9035604940888785177a4f7c1178c610e9e02e41f78ea6858f09bc1638481086e12743c8879d25361b44af882e4858f33e46bb85ab03560be41129336819b000c032808101f20b1c06642e5824a2cec4a08b5284df09bc2408437093a1e4494d95f105d20b921a9c2430296098c9eb889c85d306ec092847085cb09bc163c481086e12743c8929b2be20ab40928b6884df0ab46f181bb056e31820ddc14b25620d840e981a702f252f20d5c1252be904463a5876b037503e60408065000603e4137811107fa1e4c37982a3035509be0018065010203e41378481086e12743c887930f3a4a6c379929f0da257c43db82c714f21e2c4a08b07152219ac1728243062e3c940eb82bb056e2c1453085e10eda1d3a172c2ad15450b1e0408065000603e41378481086e12743c986f306920ed2137caf319f2225437987930ec906ee2888ee881f303e441a8111090210dc0dd84dd056e0a8c1d641bb893a1e4c15b82a3061e391a088c2a31c6503e607c8111090210dc0dd424d8626074440086ec8377090c13781dd056e06ec12683691275093624e87930de6090c189928b0576025c38e8263029631ca0ddc49d056e1e4c94f824d03ba12c424e87930de60c4c945809704c6052c45b411195e60dbc5de81111e1e027415d8f0c813b090c19f81030cea074c1898fd30139044629c8ee881f303342408437093a1e4c37982ad10ae2a8a066c2ad1bc5020603280cd086e1c443ce86d1064e1b8c3028081022203e40dd82c72c2a0e12163c4370dc618141418125164d06ee08880650102033407c8315020210dc388879d0da21e4c94f86e30bee17cc1418327048606ec4a0961527be1e2c11782c708f60b9419e84d9276a31ac09e948485cb19ac6c08b4d0bc2083caf042c785ca13640928b1e8377044412180650102033407c8315020210dc3888793253e1b8c2f98283069206ec174847b06a60cf426c93b5058e11f21a9c12516450ba615b823909b22f8c0ed8be48473321c0ed8c8a83771c443c892970c66049459a40f9886e1c443ce86d10f261bcc3718605064e03e40dd961502b506ee38887930de611a20a6c2e705b2099a07cc4370e221e7436887930de61b8c2f9832701f22504b0a93df112a2a2c11784d914b503e612184370e221e4c37986e30be60a0c0a681bb0cd60c5c07c85e10e3a520404b928b145a298c5e9842f1e4906ee0a684370dc617cc24195ad04720e2c15b81bb2b522f920a6c4370e221e4c3c892970c6629cc0a68cea8473090c21b87110f3a1b4419392310afe1e4c37185f305060934ad6834b056e08e439787c706be13641748a4917ca0d4c16c878c86bf56b421b87110f264a7c37185ff0bee322c53190310cfa05342b385d281f310dc38887930dc617dc53a814d19d9033604080650006033407c84bf064e0d7cb0a87d086bf120c656849f0f22049494d933d166103e624188090546032c55640cd8222019400180f9097e044403283270006033421f8ce72c2a12b2066c243062a0c9c1af83a7067a04049da83490dc603342f9847b08fa1364163c6b70bc25212066c7110f264a7c37185f3064e033426c82c727be1e2c1178c5e819b033464140f989060ec4193835f01f2182437a8a6f2c2a2bb21d3cc832c2a35c21afc9410ad633ca07cc3270dc61c442f987930de603e426c835f14de228c52b435f912a0b1e15b8bde850f025c38e4117990635d428e8a8681e729bc1c88af0810304440328003022e03cc040843705061b8c38886050f224a5c1438385056e18cc1898125167e2c3c0a58842850f020421b86e30c0a0c9c918857f05060a1c15b82c703a20d4c9588b0e858f55541d38bea850f10dc37185f70c0a1c443c98791252e0adc3198c1d074e0b1a040c483050e049492d879125364a5c1e982b70c6602040e892b118320d7cb0b8b1687a712b47169617176d0a1e24187d1093e43842b587910afe) (q (ReplayFast.packedGroup 6 0xc25c833b011204863568902811310dc240849d0f264a7c3798791253606840618d670112037c0ad8255089e474a044c089086e120424e87970d9a1e4c94f86f300e206143c5889516062bfc1ba841514bd022645282c100c210dc240849d0f264a7c37980890242073c0aa41a181260bd415f83c0830b22941608481030a0e2c68482bd17c906165398d05039e340a0aac8951915012e023803f00ca012c0a7c6ab02230cec481404d89ea0992025c065000604ac02684932a86012c51e8bbb057e2ee2025c485009620340658af0809729bc67b81cf19e9011e023812500ca00fc023812b0096120421b849d0f261dd40888141058e0326108861100e203220a0c0030d521ec4a6c85bd0bbe15dc2a885f101be0df421b88a501860c7c8ea864d0d4104460258481086e12743c9929f007e011c095806506d23cb4070c36b06e21e2cb0b8b28809700fc023812b00ca000c6d38b83197e12140258e79004239d41a0849f0f2e1b341588c2b00e234fc485857f1f761aa415a8e7680e305cca7f404b890a0ba2023c03f00ca000c0238129009601c42408437093a1e4c379895d152a05b407092e50d5208ba070c7930de625745348ac30aca2a5417f87970d9a1c9453f81cd044e242c4b181410b5a07b42bf8527027e4e0479c407180e22afc65f80cf8dee1bcc03a87690f2639d424f80818aca0f1a023c0470259012e0258481086e12743c986f3253e2574495404b957e32fc28e8e78808f00fc02384c500c9011e0018065008e10dc240849d0f2e1b343c9929f0de6068445280612c2e0b040408121014a53fc025838b05e22c0c53b8aa102e60dd420a88b48103053c45381310b5d011e02386ab09264b940588081019e550c1e9820d090a2cc451e835d1691033e2e582e481031eac54c80a315bd011e023846b090a127c3c986f3253e02043ed8582812728b43c58a448103053c578404ba53e1bcc0fc8a9d0cf62bf201fc03f0102012c049812500063d2408080650042120424e8793253e033c9f1836b01c207441a283c502aa087a070c1852c2e2e1c2b086770b7a0a9c4448b10819f120424e87910efa04043368381019e0d1412492a728a2096c2ad87c908ea2442067c18507ba0314b0b84df0bfa2e22049c03f0102012c0328003025a033c0b68347020619b404981d101c1024e1a3809b1f1652f4049409b862619b435485e108da403c2b7809a8127024c2408437093a1e4c94f8111054e30cc52887db185d04467018aa50fb6381a067c065025a0d1c081866d0006033c0e880e102d9033e032812d1f16243a049cabf022239e2025c12b02520194a618065098a019419d831306a2024c21b8481093a1e4c94f804b019e019435682a91142290c3ed8bc6819f2dd41fc8a32812704a40328003098a01360268a3d177614e45d44081807e019400180810126033c09294c3070a0a740c2cd2500c22daa067c093024a0082049c185019e120421b81d1068a12743c986f3253e06acb0b8413020605b410c81c900b2024c33a40cf830a120421b80cf093a1e443c9877d0de64a7c0d580c50392184435484770be6411c14e8da4835736344538aa4830b369c6ff8071157e06ac37886fb25361fbc2ea8b83068e041c0f0408181020612106c49f0f221e4c94d86f304964cf41ed4185825600fc03284c5000601940c2804b025206820fccdef114e2bfa0d0c437090212743c9929f0de6068410683b8809710dc240849d0f264a7c3c8929b00c2012a0c2c12b030a04a406f86ab0676041c40b844d016247548d780e522b506160268129008f2edc51e8b5f0bae011a026c4850981011e1068bba807f0194336804d048600fc1f692a90dda0404096403f809a0194001804706420eac2408437093a1e4c3ba810104860c4c0328341024a0f7401f87c9012e54042de850303f2099201fc12507ba06ec21b8065068219b4189824302020bcc0e983ad076200fc3da86d704c63e940c281a6807f0f642408003089a1ae48689175099e0efc01f9252876306ec1a0866d0626090c08082f303a63f4c0ac80b528de4c5c7d281850a3e069c7cd86a6875734fc0dd812518562e0c7a495b901721ed415e8e768643011c026806500060eac21b8481093a1e4c3ba86f30f22090c189806506820f543d983b102063f4c12083e104120c8456243e19cda0af4614424184860d0412043b1886e120424e87930eea1bcc3c883b104120f765c080611a790f5621b8481093a1e4c94f86f30f22090c18983d5076a21c41ee8ac70ac246cc33b43dd8eea1bcc1048e6f07af4a7c3798f5e87ab0eb41d887db1a8601845c343b58cda0c4c79281d302ae06640b643b194fe018451a43ad9a8e01845c543ab84860c4c1a08abf022239e43d98e77025a040c7e982bd1856090644e80530c5205ec98b41118a72399a023c12b009a011c21b8481093a1e4c94f824300ca000c07c84c5025204441d58241148229142b082bd0cee3ed451543ab886e120424e87930eea1bcc3c8831311ba0d7e1048bb0822310dc240849d0f26229403082c102220486547838b151504463798243062623749528d87012e098c0a582bd17f1011e0268065000603e409584c50252011c24f84850221011e0018793008e4a7c12182bd02422bb45788a570ac21dcc44e41218626237462f814b113a) (ReplayFast.packedGroup 6 0x10dc24e8791253657c415d82b7163a20a400f8341008d012ea6182bb0095023608481eb1bba06ec62d404b97723c146b98485080a0a8c17b8e2f056e012a040c02100ca020421b8481093a1e4494d95f10f264a7c1a486b925ca07141b640818042000c15d8f0b17720bf4242838b1e0900f618c803c809731740dd8dde807f00840328003007e012c040808d0d524b947e584550126120421b849d0f3a1b444a0894281270a8c556408d810200fc0108065000615c40468481086e12743c8879d25361df436895f112820a8c04989330e2e4d6405c85f309be53fc1458aaa81270aec5214081809600fc010806500060bec04086a925ca3f2c049848107fa1e4c3798895054632c42028c78812720241cc87428103008401f800301020ff43c986f32612225415d8cec8103204c44a80750dee1da405980810195012e01f802100ca000cad6809b019e03842408437093a1e443c9879d25364a7c36895f101260a8c23086191e721664025832312824cd41168a7281c30d240798a8705463cb455640cf807e0084ad6834900ca000c0678481086e0ff43c986f3253e225498482a301c208e47968cb1071632d2070c323266a08b467540cf869211ac06781171e5a0a8c404851d1c61033e1918399045a0fac67b409b807e00841a480650006026c0678481086e12743c9879d253e1b44151846101c23cb402540e1928215c2067c34901e61c2c543409b813612041fe87930de60aec44a83c11a11026e15d8114811b0aec577404bab92298a01fc02100ca000c01f80cf090210dc24e87910f264a6c37995f100961aa404d810725ca0d1c5a39309145d012e0678437090212743c9877501c20adc4648103068e530c08d804b151a023453d826f1509012ea6184370902127415b87930eea1bcc3c882090292012c4984149a98624f208dc2b7080a0ab415d82a305f62acc54f804714b903860678437090212743c8929b2be20bb40818347055a0adc15d82a318d637b40238e3c819f0d240678107068e04b2067d4c301660de4191822d05762bbc2e380a11dc9026e21b8481093a1e4494d95f10f261dd4379831b056e0ab4067840505460bec07083472a46026c54940e1947628c451983531455033e94d95f1019e0d1c04d8dd526122a72067ca4104122eb2046ca8d1496011c1528a7c808f0c6c023404b868e040c18d82431fa609045f8404784863f4c120403f80420194001803f019e120421b849d0f221e4c37987750096023402394c3086e120407040478626120421b82b7008e046c20282fb05462ad412183b501121b5c30c8fcf0bb6052479c411b862612743c986f315fe31b4945814b012e3efc445408d890210dc24e87930eea1bcc3c883490d724b9404680e1951e08246b5408d836a101417d82bb1605012e24e87930de60d240fc804b1e5a0232067cf0715e2530c6ba8323045a171c0508ee6807f019401082fd007e120421b838b093a1e4494d95f1019e12743c9929f2b22156c81885bd05460adc187837b01122c6a067c481086e12743c987910eea1bcc17e838b055a2a741048dd4807f000c0328021298600fc54385391ac500fea61803f019e1d1c379929f03b6192c57640cf86260adc0d283cf18b502ce15d8f04807f00fc3a380cf016634643f686cf114e2a1a067c1a5046d03361518b78811b023454786251541023617d840503610226081875d076a3e0202bc3131e49012e0258ab505322a82025c7930de6229c1518d9c808f120421b849d0f224a6caf887930eea1bcc1af8a44807f1bcc94f86d903b60332005c00b001223a201ec3531761008601f80650006011c0258021007a04942408437093a1e5c36687930de61e443be8089011a225456180cf154a031415495b50d5211dc02b8abc819f159444a8317068e040c33682432a463c94ada841514a205b40678a7f03ae4ed426c81990c52003a067c565044e4d6c55c408d890210dc24e87930eea1bcc3c88a69041232f2044c481086e12743c9929f0de6022444a878b158d02262408a692b42055201eccbf024a2afc06788948043012c0328089008e03849f18021011a20c403293e300064f44240849d0f224a6c06f80c31ace00f42268867239102360018065008e012c04480e127c600849e88481093a1e5c36687910efa00fc121815b011a2e245c38b810aca0f6420a8b1102362d0426c84090e9d046e5c38565044e4d6c5be408d890212743c8815b0f2e1b343be93e30186046c046856526b201c42f990471cda1054614408d8efa0234735411b914a0b3c240849d0f224a6c08d8061018603fc3c987750efa35141ee8d4307b2137c13885650e7e17ec1d9825d0876462a0adc77d1652030c0308c7b197a02367fd84de8043000c02580650112011c07093e327a2040418b803f170632fc73b8485004239d424e8341048615943cb86cd082a30ac0468d3f276a10b423e408d8aca121424e87970d9a54240468e4c81c3012c09640898096011c01f8065000604b418a8089090210dc24e8793253e0384121815b0f6a186436b81f500b24dec0b0826709b216f41d686770f161584661415b800601940448437090212743c9929f02b62ca40aa82c11149056e35c878b25ca0eb20aaccc70716330a044cb83197e39e4242880c809704a40328047007e012c0a7812b00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x356c30c82b709b2312a089ccdf19c2069415b8619059631fa083ce5f00be32ea079c243076a0c4c1eb40e38006007c00b8019006a0ff43c986f3114e1e74368929f1b463734ac88dc90262069415b827b2aba300a067c2bb0711033600c812c81272e94af88e62811f57c40308d3a81173984af88ba28103368caf8839e806b3b2472d8ad306de2e7401a8dc51d8a020476386191e72022466d9611064616646ab40898486040c044875d03aa3f3c2ed819281031f147644035855a396a00cc1290006007c01a83fd0f264a7c00c82430102022c56d8a3900be018453683ed1505022e121830b07fa1e4c379801f0f1a2e9445282c125fe3afa040c30b07fa1e4c76b878d15ad0066001801f006a0ff43c9929f0de60e7c4528061058209ec0458081114e373402f867d0fe60062040c017003e2b6c040805f15b203e4536408b883e2b5a01acec915a600d4032c129173900d6242809280631e8c7c28ec6802f005c00f803515ba000c76580311cca04940324035803e005c0018ecb006239941fe82fb006a1e4a032cba702262292018c003003e005c7658031086e04a445c40318006007c00b8065174e0abc00b801f000600c40328ba71d960ff43c986f30eea229c6e782431d8221741b1950119ca16f404e889d1dba0af462740659d9609dc1fe88a50f260b0401ac6f325fe3b02018c003003e005c7658edf07fa1e4c379929f11ee33940188ba7024e2b744498757114e16f404b87c31b9d00c618683fd0f264a7c3c8929b0d7e01841608d610cfa156c96286dd09c22b7200bc031002e007c0018021019e00d470d8dfb003e10dc01a8065024a2aa2032c3270906007c17d933524621044119857f1a52574c6544035886e0cb4302850a8043041c72d4017804200c400b8065024a10dc00f808b064e023c01a82830dc648c42f98585168a0adc26c8b14811f007c066801f055a2d6c06188ab270e3f9c94d85f30b0a1d1468a869d056e023cad48bdc819b0ab46e4408b886e2dfc07188aa80cb007c018801700063b1472d806500cf04945ce4065864e007c00182ad1b8a3adc21f83e92b561b8c2c280b90be6514c6ab401d819a396a00bc065011610dc0188021003e007419f8067062e090c04e801710ca14c43714067803e10dc1fe87910f264a5c379808d055a1b8c6e485f30c66060cad4827a803b03cc38e809700ce0a0c1fe801d16fd043e1568a9681e70a0c059c0b316fd022e018801f01e6043c1fe87910f264a5c3798633022a022c3c480171a7615fcae941159cc22b649848ebc821f23cc72f40f3806204b2032c0310042120c00f80031d8a396c56982fb06de0aec1568411173a3b1c6e28d570e2e0c5c1218864806304a400f800300620194067c01f05060ff41098b6e80cb120c5ce8e17267a4a6c3c88814806304ac010801f006200d4033828307fa1e443c992970de618cc1cf8b4507da10d201ac283174100c600f848300062e7456980652b3a3b1a010c0cf024a000c00f80cf00620ff43c892970e9a1e4c94f86f3086e043c01a80211bf603cc70d403595b6398c9848ebe80434a7c3798103004218cc02f80f31576023469d8cbb04864aa4189802707ad008672f8ad707fe0aec156803520623b546e48cdf0b7a0082087c129019d00c67628ec90252396c1938031055a101cb088dc51aae336c00281078546385a071d29b0f221282067c01f019e038c21b828307fa2e845d28793253e04ac5bf80f3864e043cac8859f2461038e00f80031d922e74762833301c6396c203810f2c220a8c6ab823519b6385caae8c4681c704ac067c01f019e019c14183fd17422e943c88793252e1bcc94f874d073e1e1c5b78b2d01c30c4c25240cf8906007c0018ad301263b22066c2bb1d8d032e67189411abd02ce1568b5a81370ab46e240319d9200c4763409389f23ada01ac32709064cd438880350f261bcc1de408d8a122aea040cadb0bce2a5a036c1291cb5019e56e82831471019619984472a1e1e8c28595ab1c2e019c6e2405da68609aa025c311279e038c2f8845d0bbe4eeca75403f890a02fa01ec605053500861898103067e090ca5d948104ca3f4c7e7825f00fe0eda00fc00300ca008401f801f007a012c3a3874b253e1dac1fe806d024a1d2c3b5809107fa0ce45dd404b807e04940018065004200fc00f803d009612041fe87910f264a6c94f95f100ba4f8c354809325ca3f2ca69405d869201740ed81671e5a0202025c109011a19cc35492e5009502361a4808d0546026c0598f2d051212145b840b38fa60e9a04dc941034a33ca049c2ad075102367838cf70d3a2eea036c1db00d9020659c89410311012e156804b27c632644a08d18809733dc4a08d74807b00fc092801f007e008403280030ee200f43b894c300961d1c3a5929f0ed60ce4040404b856e0ab4025808d093e12145dd81a516910236151808c80971e4c94f804b01032edc0ed8bba80971e4c94f879125361b94944808d0172076c6f087b51c6100f62408437093a1e4494d95f10f264a7c3ba8109056e0ab401e8289019900f601e81db16c606ec58d403d963e00f45b3401f807e049401f802100ca000c040804b0126120421b849d0f221e7494d86d12be20aec59b8941056e2d3c00f80711639024e15d8cf517723c1417c82332249012e080804b0902) (q (ReplayFast.packedGroup 6 0x1d1494b929b05f202d45e28bb516c2417c24382b116960a0458c40b58d7e049c0988dda812304cc46d80910d52059c15192e50169059e1518aae82b702d45574091812204ca0a0c6a90f6617c48888135855a2a6a099c141026a04cc01682bb15ee04945e041559c16180c757413386923e5c0a0813306921adc09a823308a240f491940219d5e00846a84127824e35ba0a4cd1b193637ac17c8020826704cc0a0c2bb1e2104ce2f78133026b0aec67e4133863a040415683250aca08ccb0a87450e8e1d2494d87250d9a1afc099941b0396525c09f8135117604dc7c0413585763bfa099c2330aca379c9ad8db882633c0c245869328e653942f980b90afe0ac495f8c58824f3c0c0108efc824308b41128cfa823703f43ba8735077e0fc41fa842929ed022e05e82310cd607bc04581f0822f1adc1054115805a0bec1938be1046a0d2c3a382b905560a843798cfd193632bc143928a82271614116923e8113044c08a8cfb01122bd208ad0230822122c599835d147d044e64280891511043e0ea8558820f1ca4164873a81e70d04abb40e386824c5ca3783df0d4d03560ac842b2799033e5608cc1011e22542b280cd8dee1da4727958f0795032e2c68137040607f42dd40c9846a08b45fa40c583a6533a05accaf06ba34ba059c35d1af5023e66080751581023609981350e75022e6d481cb062e05d2044c0891a8200b46bc408986ba0e6473e40818612121c2e8407b8a56169203bc5850d7901b606f91c680cf0cf40b9807f2acd01960a592b11112068c1b0404b83aa014a01fc0b50d4d00c61b3855b10160fda010c48b0821007eaea85e9037100760bd94bc8037222c17388d08033121c208401781f2012a001c0170036007401f80210032007c001806527c600c2032d3e300cd00fe01f8021003a005c00f806d090201dc06280650d5211dc2f983fd0f221df482382a31cb1019603b8021003e0a8c032407780da008400c801f1bf62aa417d83fd0f261bcc97f8e1480db0084036403f825a008600d801d029e005a00ec019003e000c00e807b024a008421b803f00ee0a8c4528b6e80f701ec00e801f010202241518e6281130ff43c9929f0036007c1518abb0b5e156c0838419054e309a040c01f0032007403d83fd0f264a7c379801b1c3e37ec5549031251616f404b82b704d2305c0a58ca90f0e386a03dc01d00db006400f80030041007600e801b002e018619d8120803b006400f8003003a01840338031824a00c2033ce171d8e111cb0b806680c304ac00ec019003e0074030855d00cb0aa47304061803e006400e841680630ff43c8929b086e022c15d803e803b04a4001801f0032007421b80312c2e0aa45d1403187fa1e4c94f8e1f16de2aa470e85af00c2156c69492cf195211cc70d401d9c2e3b1c223961700c9006e00c801f0006006c0928129006200742d88da2803b0f9c55482991575006e00d8019003e000c04780190006037c00b801f00da1aa400e808901624664040807a80db01b42408437031e023414e8aa90f463872046d6171b2101b65698b9d1b8a3b1c24287a28037006c092801b0032007c03683fd0f261bcc094808d05460eba036c003003e006400d8e17054601b200dc01b0032000c00f808f803a10dc09585b1007d022606280c316dd00fe06a8b7e803b385c14e8dc48037006400f8003003610dc1fe87930de60e7cb0b83ae80373b2470b8ad3173a00fc6e240198036049400c401b8166022400c8017003e000c00d93e30816232c00e808f0186121424e88a50f220c943be8e591ff6411a00dc0b30112006408080170cda007c001801b173a2dfc5d28ba107fa1e4c3ce929f0da2017c0d28b2d25522d1200dc0890486006418a80170006032430c87b50dae016406e937b00364f342ed816e819302cc00b801f00060074796808f811e4a6c3c883fc816704ac00c409b86821a9c6938296812717cc164408fabe256bc35f4089803e024c0598003003e005c00c8089012600c41fe87930eea1e4494d847b2be2023c04d86150281026e00b80c90127022400c8779002d0226001801f0032022409583fd0f224a6c049809b16b610c45cd409b87fa1e4494d8017003e3cb40474089825600c604d8e5a8033005c00f8003003200c4a91808901960334a9180cf07fa1e4c37980e3261212d2071c7930de6032c4b080cb2a4639840818341008e0af461340cf8196548c00e40cb8cda0c5c79286ab0fca11dc2ab8629016a014c48d84f51f01022600c80170062548c00f80030112032a066cad905762aea065d52301960ff43c986f3019e0232065c8071cb5022600b801f00061aac465844d016246bc0408a9701462b42040c09f0142370a018c019006204b400b80358d561e6a018c019002e007c001803115a628e454b82ad15761aac03092e5150500c600f8003006200d41fe87910f264a6c37988a7010100d672d836f173900c600c8017003e000c355803107fa1e4c379839f00c24b9413d4031973a12140188dc48033005c336801f0006006401a83fd0f221e4c3ce929b253e1b440448adb157657c451c8103021e2b5c02f81a514da4aa454140898006007c00b8019006a0ff43ce86d1019a038c0798e63056e31342e186190112136406540f38f264a7c079810705761e4c94f879d0da2044c3c389411daa) (ReplayFast.packedGroup 6 0x1343a980a30916045c30186ff0e061c14379872d0ff6033c5448227039a161434b82750429028e0518d7e809b004c04d812302560132091c011013638ec1548f18822b026c00980110166045471d829d1bd5013602680fb022f056c70c4115816a0a7437c40b5aa66365a04dc013066a218405a812b013653c492086f101ba0d8c77682bd18a5037657b82bd14b1026e009809b016a004406e400f84861d3c09584ab0b2e0764029800f26861f0a06eced3066a04ac57d830504860c443358565112a01d401486f70b3a4ed439381cb0b2e032e0f980531ffd02ee45593b3253202ea05ac013013602d4095833510c201341218335014e3f8c37987bd019e2a2411380ca819f0d8c44a8eb881972b542b2935b159501360268af6816b004c0088d7f0256028e57d835d1da5026e0098011006a028c04d80b51536032c6e940b5816a026a065c36324821bc205ad4f124821bc41588c49112a296204dcdeb2b3a026a051c013014602ce35780408147004c01a8041016602c405140b39b8e346c1ae8a9a8147028c15a8ece8147549405182272a89028e2b291a10cfe0ad48d1931b15ed026e15a8f18806b04ac009401798ca4ecc62c4013802200845c28e83002e00d470086030dfe1bcc04d80131581026e74186030dfe1dd43b3847b022a156c7348e4f024e397201ac017004200445c2812d04860c5c0108e83020211ec01a833d276a026c73980d10d6e05ac3168181262d026e9d980b51cfd00d623d81150ab60084741848b1226350200bc0211b52048401080111d062e1400b812d004236a474181170042187c01a8d412b520ac461640358666089c0e694e70b0a1fe47f3872d017214a200bcb851b5239cc45587050ff60ccc734829b0be60ac461695a929ce3502008c021002e00446608b330d560cec6748035195e026c6788221055233f204dc4d510c233f2045c2bd17c101360598ece802300440a780168023004400b80211cba008406793e31f2d0046262801080270d8c7344011804239742b2802100222b040478305112a0d7437b8d410e4e01c40458c2c8023124c010801704860d0418b810108f6004c2cc8071276a00442f29484802739a418b81012836090c3358d41044e004c45d8137019601342814013970a350419781cb09260d0473986bf05361c0c2f9872d0d4e026c2c686e10026037200bc021002e10cc66040178042005c09180a308660482051c0210146048e2198da8814710cc0848e5d0aca023c44a835d0dee3504393807103de30b200bc0210246005c051812b02430a7470040178042048c15a812115822bdc355801682430084339812b0241048e9438da8824339fc97091110be1028e2198ac080e714f4021402180e6008476640898de60d8c775407380e6008466e40738146048c010808904662b540398ed3064e04849ef4073aa4601ca091c089119104863a386f326123ae208ac3172bc213fa05dcf1920be35ea044c02119ba00840448125173d022604480211da60c9c17c847b0692122c34e82a308221d1470c8d5925364a5c35f94730f1e539476180b90be615fc25392bf016a060a044c089014700841518e1881130424010814100e70aec76740218042028c010813319f601cc57a808901763c5419388950de24a5c19f82ad1bca0c5c2f082430e3a200ca408efd2686121ca32946e8177548c051408999f62bd444a86f125360d245df83250d7e3bf405d8f150112180ca398e350172187ca2994f51bca0aac63140bb90b2028a039c02100e604945df4073804201cc051c2a31c6901ce0998021064a01cc78a831d08f633ec04885e12bc2090c05a855b04ca35e409f8121039a25040a1949681230ab46f240738d524f8ca6c87b11bca3bac074840f0b7a028c14a8efc804304cc0108073055a326c05d80910bc20c5c33582430e3a083c19f94810d164d0c09140bb80420d24099807314e202ec68082ad19362ccc04482a3022a081465740bb9192548c0484073804201cc048c2a3195d01ce01080731a0204cc04881251665024623d8091190a02d41568c9a816b090c2f082052909024624583270242539c2c284110ff23f9c161872d0172030c10a953b19e101ce09986a927c604943d8911119362ccc67485bd006e028c192829519e100860108073005a059a039c12501220084aa796150e8a1d1c94d92970ece02ec03980b4824f3fdc220838308b20972039d4e700e502ee1518e3a816b0a8c5b940738aca180ca39875512be02ec711807302a90086093833f004204cc33580b5062e090c2f0820f0d162194091c45d0245049e0108091046604cc1a49339016a0c5c12185e104ca04fc98d8afb147e0224b0a833d28ed02d601681348043049405a809126720c7423d81010466159417c81330cd658543a387250eea049c12185e12bc21c748bc80d104ca03a404b9485027e054ca4b8043039a154c5a580211ac9049e0938131855a2d82093c091267258543a486cd0e8e1d9c3a28133016a187c1198565024e081cad48131056215ec6dc4131a53615946348c53115a51cc3aa80bb187a01ce0398ff6824f024415681488043123423c850d004102d60489339063a0404119856505f204cc33596150e8a1d1c94d8725016a090c2f093c504ca0cf409f9497039a35fc5a588ab1add02d604893392c2a))) (q (ReplayFast.packedGroup 6 0x48616a94428237000c657860519e1045e0018cf1190a417c680411580062ed45e2905f169500c607f8030822320aca62955b1cd5043624394c881d30744189824d04a607ea003d29b000d037628c8292816703fc05940d78afe0b22067c2d72bf9033624b92e301e61ae2026c30b00990086a4f802080cf12ec03340cb9d3a40f2064c0031a3502ee05d916d03d245a205dd1f706fe48ba05ad2410fc502ce11f82d31acd001e3348333011a001a057c53f1a9d001ea3980070ea90276096833d03a20404237409b8c321362049d29d0d3902461218175004e099203dc0270489007eaea801f0bd20e6c2b6407782ee14f40e34047a76a04f201ec0470079018e39b8f7880bb0c2ca52405383a20c4c80940518a6a445a027c5850a6d012e2b1830700ed011e07880eb233100f688d80e7221900d630c80e280630bfc1978010803b1864ad44017828a086a008c1cd0ac6199c00b824f03be004200bc66729c609449c281ec801f4b8c79c864f0d7100361a086192ace05ba005c00b0252005c006800f006a002c04e9034802f409c006c00f006a052c00685e1110d003601a8017001e002c0068f970296040c18d866b04860cfc7928fd3113a014c0bd86350f9a4e9c0e0400da3fa052c092831b003a0d1c17792e32842035c439868304060034123805c802f003c00580351f2e040c19f80470d6d002e01a800f00160fb4007800b0256005c01a80310096013c0ae811112060b7c18f87bb012e01441538b1918d2314c01e8c5880a33df406f8aaf1a5e386471a8b731c4638ec60d8e2b0456122ca39866905360f648b386ff0be6046a027c00f006a002c018804b002e4ab2025c31b00c60d42018c00f0016005c01a86af0f5e4ab2005c017001640d200ed1fd02960c6c96d8685084a1b0422e84650bba3f4c35286a30a36010a005c00f006a0074096814b0f92002ca6c87b10152194c2b7805300a205f4a5e401d801e1ebc01a4017806a003c38980312b3a1e6c262801d002e024c5e04017806a003c18d871302561e6c00e804b0bca19fc2de959d0cd6037404881572912026c027801700f5013e15e8d7b04563c4200bc33518d2319462980a70886028400b86f30eea0fdc38a84cb0786013c11d409b866a02bc15e8f111e323bb405d80a101363bfa057c33518d2314c050801701373f0c38a823a812307fc007407b9d9a35641158c488097090c3e19481268602bc3af8641002a50a200ec243003a52b4025889c806300c40964075812201ea018c035001e01d42c08031170a0adc58c4031801e00d42f085030ab61ecc2c08031056e31a45fa8c630916128a018c0311d0502460648d790452318a03ac075025901ee6a08e7d045630b203ac035001e06ec813403580ea04a40598075001e01ec04880351b2e379c5b080fb1bd61aac2298ddb09aa374a01ac0350123024403dc075016601d4094809b00ea04ac05a8dc71a3637946f38deb15362d842c28fe729ca1fd43fb87f90de61d843668db9089214ac03d80e701d6126c08640b5813601d409582b51af62f047888f1915ee119ca7340a3801202b204dc43300eb01d404d8da90122048204dc07526da0246389800e811304ec10e407580ea54f403a936c8043008440b4075811201d40488e7d1a8236a45c281251582027cb0286f1252e1a2482f8e72812301d404480a30122026c1568a9b16c20bec34495570821028e092813080eb022408c8075025a00c672e8d411cfa1f2404b94e70fea1d9c3ba8e690062393a03ac0892a9a024404d83330916161420894e7055a3f9c16187f90172030c3968ddb2a7601d2044d54d0112236c741408991b60222018c127088200c204dc2ad1a35022e0cc942081130ab46f54075845a0852010c4391f45003e00780751e2a33ec0108e7d011638d4095812915ea2efc30180890dfd022e045800f00ea3c540108e7d19f604ac0948af5177e0224053408b801e008473e808b01663c42045c00f056a379203ac00f0042131473e404d84861cdc2a191e30a2a0b4201ac29d0169004611391da801f0084007801102523302008c00f02520042009cd7f1c7605a463440118042003c0928ac11cba159444a80750199003e0108011001e33045998d010622004c01a86af0ea633a4538959d195e180c37f87050de61fec26594a500423304ace8caf0182100c35780e919ba1d4c5388ce901421784680848b066619a41888c8526fe16144308697058a0b7c2f9837710ca046c8e583e523bd00d60098d01004233041888cfd283a00d4a78808a806b0cd467e82431fc61f6464285851fce02e4320875f0be633442958449103616f415e80eb04ca2f840de85048027326c0108cc101665652007c013006a0cdc04d80a3009a2f040658013009a00d404d8bc1001e024e15e8b18806b01340098b4b013600d43a98a3f06ba2e7a01ac011009a2f145a58585263a089c0098bc1006a54c451f809301970aa45b94093860a073419a80930de20d8c5d540938cd24a5c394873b01261a4204dc013016601345e082b516c101360098115009a0cdc04d80a38d5e240a04dc013009a045404d81230256028c30186ff0de603ec57b88951d9d028e19b83111c322abc71b8565060a225403a93b30de21bdc71595610e621c9c0e582e703b20e34065404d822a004404d958b0026) (q (ReplayFast.packedGroup 6 0xd7c10f834303a2086438b80c500b20a740748240849b04a41af821f02da564c15587170d3e09341208431059d0d7e0b68563005a0e341af81b72c220c9c05082c286bf0e34092802d02da0d7c0f6438d824a04a40f7816d02520b8e3c387ed0d9e1d6c167402d824a05b4094802c811f0ab4128402d80163cb4a61836b005a07bc137808f05c500b6151839b071a00b4187416d8252002c09983c1077205b49ac83bf29fd0ee61e08129001604cc1dc8233046a08a40f9955d07790ee6094800b0266049418d82fb02d20c9c1dc43c18252002c099812506360bec1908323075a0ee61a587470de60ee21dfc28b077b0a8c17743bb82660adc0f943b9a6120b121dbc1a126a20b2a017c309076600ba1cac58529ce3f9ca1c83950fe900be2458669005d055612f813303de09bc16785610a65026e04d8154807f0d0401f43b389161742035c1d300d60eec45743b180160c7a1d7c66d076a560402b435586aa08d4118821e84e709cc10f822d06710eb6099822d06410ea62b181b6874f0954156821e84e7089c11981a281c308ac113820a8137040c00080e10276026c09b812904d609cc16cc2a305ed09ce95482ad0281026e13980e102760b6417b8349074e0ab40a082b704ba026c0e243a7801605f40a7835f864e584216cc12905b10386094800b01c20bdc16cc2a304d503860be82d9024a07ac1398323034a58443a380e1026d0b660a0812905030ab41354273825209aa08dc157111503f615d8214805f03f42b0802e8213042408bc00b0451042608481f1024a089417e821d0916104408b827302360ce4102820a82370b04849822e822f0bf42458411064e1d1494d9297023a532405c85f30672514c08d410985e619cc10e83270212045c16084870502082c11a836b07f5045e34681168213042417e83270fea1ff425286d105b206941a58235067212ac1af409986661caa023c3370616090c023826480df13c413240078f0e0b8c0db87e300de026400340f5896e502a028c05101ee03d4883402785d6009c13143698452171410a435f839e253c105425d84ba0d7c00582bb07510d7e12e82bb04ee0eac005813302f60ad4120835f06d2097c1d3820501ce068ca7387f50de64a7c3ab81ef0376087c3c5826e87570da412e82bb056a09041af834100161ae47dd800b0d724cfc155843904be04cc22682cf21a6171493983ab03760c5410f941b0ac6155ca2f926e87574d440f743a9826604940f79351059d097612e82ad04760d7c1b4800b0d720eac1d48215030608cc89d43ab84ba0ab411d836906be03c4005831d03060eac13a82dd075208521d5c00b063a060c1d482150ac606dc09281da8753002c18e81bb00ca076a1d3c2bb056a09dc0bd825f048208147f3858503450e7e00586b886ab07e410582330391054e0a9835487370be4151826e8733007c0e3912d03890e3610f82f3854608ba129c31305e6094c1c2408d863607a40d8877f031d021e0c08277065a0a1c2b080030e0d00be18487db036e0b8c3f1802f2536023408e8087023d0e2e0c0828904e21f6c1434389835615840da438585ae42ca1c1c48901861dea001c0031f250e06001952480eb000c03a40138006004a005c0030015023e001808e86ff000c332437d80061eb21bcc00320d50dd60018f7c8083000c020437180064ce21b7c0032a610db6001958a86d7000c768436980063e5a1b1c00320690d8600190b686bf000c813435d80063d4a1a9c00311bd0ce60018c84865b000c5a54321800635f218fc0031e250c760018f168637000c57c431780063b3a188c0031a5d0c3e0018aae85ff000c6cb42f98006386217bc0031c150bd60018e0085e3000c71b42ef800638e2176c0031c750ba60018e9885cb000c5d542d38006388a167c0031cd10b2e0018d64858f000c77642c580063bba161c0031de10b060018cf0857f000c75042b980062baa157c0031d850aae0018e72854b000c77f42a180063bf214cc0031e010a5e0018f02852b000c5c84289800628fa143c003173d0a0e0018b7284f7000c5b0427780062e1213ac003178109c60018bbe84df000c72e426b8006393a12fc0031cf909760018e7e84b7000c49a42558006326a128c0031b8d093e0018dd28497000c6ed4241800636a211dc0031bcd08e60018de8846f000c6f5422f800632ba114c00319fd08960018b32843f000c660421d800633ea10dc00319d108560018cfc8427000c456421180063162107c003181108360018bf48417000c5f0420980062c620fec003183507e60018c2c83e7000c63341f1800629c20f7c003158107b60018afa83d7000c56541e980062b520f0c0031535077e0018ae083b7000c57b41d9800631a20ebc00318a5073e0018a588397000c62441c98006318a0e2c003187906e60018c64836b000c6ac41b180062a220d5c0031af1068e0018d408343000c6bd419980063b320c7c00315e906260018eea830b000c71a418380063c420c0c003178505f60018eac82f7000c741417780062f120bac0031e2905ae0018ed282d3000c78d416780063c620aec0031afd056e0018d0082ab000c754414f80063aba0a4c0031349050e0018eaa8283000c6dc413b8006354209bc00319a104d60018de48267000c740413189d25022093c66f0ce2010a091c169240d) (ReplayFast.packedGroup 6 0x60c0c48101054257c414d929b056e17cc3a281c90376136410e8941035504061d8809904be0bf4005809102ea187c06881ab0f32040433e821d0ab63cf40628121109251ba05ac00b0169040604c825f076203440d583910331024618a810104860d04a0d933f0c5622ec3e686b90522147c048855700b2062c476815304c900ae3c6802b0626087204cc00b023e1e6c35680990305047e0ba83b1025604a40c7835704e1016e1d88667001604d4181816704e203fc0bf83350256009404c818f0356060c453832f08021bc40ba805b25364a5c245861f023e1404148417f82c204d20b3c13502520586156825e828f060c0a2c00b013102d604c863704b90266095818f063e4d440c44071824e051a02dc18f02ea09c409a80990541011e10a856303050096012805b008e058415882b50371011e012812900b601c402385f30c32187c05a824b24ce08da05ac12b0562073c0ec8099042101c613d82b10411016e094812b00b600940b984e500e20a2413d8225114e1bec3f7878704e101c60388173066e011c01294f1046e0ad40b386130c3a0864aa3814480b7002c02380250472016c0f9812903020ad4a78831d0c3205a202dc00b004a0ac411c4047808e04ac0128129001605fc13d81e100b64dcc12a405b8472016c05a9359046d05fe0058129008e00940bf9373032d02d605a85ae832f53cc1bc94f3032e229c37886fb0fde4ad43c38225042a4904210815a832f0ac40f9417f808e53cc09582b1039d05c6a6281de82c3083c15882bd0475011e0238025008104f61128fe702b5016e0b88238808f0d3c005812b004a016c013813d02e6011a09ec33d01220862053c1f30416073c28e81ca8123085c3e6405b867a074416d8222808f016c005804680b708a40f895590435011e15881f3039e147415881ca804f08e412a81e10a3a0942012c3ed061604ac3cd800b004e025c02d82d109b2009410b80910b7a52249ee81af032d009602d82d102fe04a4013845b0c82002c3cd833d2a26125442486b100760094023405b804e025c005879b025204ac1f6805b0516029c11481f1044a3eb41ab815b0d5a0da410d409182e605fc12182650dce024202dc027001604a43cd824306160cf4894813d0d3205849fc937b04ca016c10c85570d621944327807f09f60e620b0c6990016187c358413d8252009c005879b288222cc9bd402786161e6c12180271076002c2d940278616090c1338027001604a43cd83ed067a0b4432084d902fe058401281f5276a167409e8217092a1ac20cbc1f31f5a073a053c2430e9e029c0cb40bd839e02de15e81da814f090c3a78641001604a4095830b014e082413882890ac602f40db809710764f3405b86b0814f090c320812b06160704356883b012e070c0538357253e017e02f818e838707b41d481748383090c3a7800b02560fb419e86b106b2070415282bd04210706005830b018607040c181b90462158c7f591c5276a51c20e0c2bd039e4d440eb41978c82002c09481f303020c7c118819702d21ab41ac831d009a0a6429680c32385065e2f9868d06661e3c35887fb0c3e1c1435f829882db531c162415782ae03bc07b910e82af46e407591208263090414e82f48247048c0d1833102f5048e193832302b90426140814081d3556402b408b8142093a042c2ad0471020615682a305fd015e14e830e8033003c09480190d120156151818480a70a8c176402d8ac609e433e401984be003e0948019001e04940f7400f803204a40b6800f05c6087a00cc16d0032014c1918129005a003c13993152c221d1c3799309043500660078019024a07c200cc16d00a60c8c00c4053805a014c09281b080a705b4016800f06721e1c3f686cf26120b2a00cc563025200b4007827307f5003e007816d024a04a4016808504de09040f785610a8d003e092812900160554092802d02da014c0b6802d024a01ec191800f02da0fec2ad8f3d02420152007c125001e00b40b6812900ae0bf403d805306460fac0b58019055d014e0d8838900a501ee11683890115015e0d1826f02f60aac04081ee80370c4c79e8157003607ea007c12502da003c016805706ba01ec2ad83fb011708b402981b080f705b4016800f010a015c7c5812904ba0d8c32281c280af003c1a3866d005a05b403d8125010a3cf402b81d30115021604280530ac2023a042c2ad03c101ee005800f005a05b42ad812500a606c4191808c801f00b40b68129001609bc2b0807b001e0334a04812509e207bc0db8097013e0ebc120400f80160bd47c5808503ee13d4a04800f01d24ac489681f881d30a7412040859f16002c04280e9001e0702074c08500161b24a0440859f16002c0fc8075010a04c40cb4085801e1f9a03dc1ff02da04a41378561005a04940f781a3036e027c1208419076a07e403a82f51f16048a029c2fd0cfa06dc02987ef012e1b440d282a3056e0c44290820c80a70bf433e81b70fde027c36881a5019100b60848125005a05b403d81ed02d6014c2b08547046d01ee0b680e902120494193807b03d20fac11a81cf05465574187407b81d205b40948109055a021412780538e2e0d0c0e8821900b2031408180530626094c03d8022810b02840db82b70ac202141cd410981d20d7c094802d05e6056cac98109074d03a6094824d05ea)))) (q (q (ReplayFast.packedGroup 6 0x4a7c0b8401181ae078400881f1061a50bc35682b503b5035e00881f1061a50bc19a81290512090c44e81490d5a148419780c50926035c34c859328de116c424947b02a1052601581ed0d6216147f386490fa9035e0ed828911761a9c15c85f3018610e40a4401182520a24197831b0056199c1b78335060e089c0e6801103c20c2c12180c125361ca47f1873b0d7e07b415c862b01ae22ea008c02b044e0c6c144832f06de0042060c5630e461f8c13f93d50cf100b6113802c801f003c074800b021a0304141808b05ca02847d681b70b7a156c2b1822506f6053a060c00f01d203040c480a105a50626060800f01d2002c0868183836e158417c410d8302030417740e9861e0304144407d87da003c005818105de0c84060807d070e152c0b4407d801601f206dc24501b5022e005810d0116060c074823903c2426c11d4183858e0b4c14f824e821b002c015818301d208e417f81e10eb61bc4007929b04f60434301824b00320df2074c00b030603a40c2c29d05dd060e169829d049d05fe15a80ca82cf489491580b32275031e356833b1206031a040c0810261048612385db00c5043613d8d6705fd039688f80e501ee47aa072c16723da447c086812123d2479c07291b7260612dc1b940e582ce47b488f812123ce4cb4072417d86c205d60dc82a903f90396072919a82cf114432d91ee82c306e40ec80fb03f905560cd820882a70a0c0a7c2a7041105260ef828908ae0ae20a3c7452b6d051610494e703b1049609290a682870c2418381f08097003c00582c504360b9402582c282831f5c1a9815b072a089209dc29702ee46740ae40018742000209cc52f000104861d18000823f1124000410d873a0002059c397000102ae295800081530cac05940a38d5a0432048c2432309023e00c83e2811b0c2c13140678992019a008c307002100c61138030810f049c12b4015802a028a03cc2ad04f50066a7d800b003218f403c81328033021c00c803501a6021c0018019005608b41f5808e810f006431e824100560b3c2e694c50fd21fac3bb876904de15849df800080f70ab412a40798032021201ac2ad019100660158019091e18f430b94fb006a1a9c16f82d504c601e4139814b00e901e630b803506ca123c35382d500320b7c90284cc80e7047c0154035803245e401a9017040500d6a7d848f0c7a00d41b1406b8612199c2d18786803353ec00c403780161c3200cc097001618f400c807b006e18f403586550002002c048932d00e622241b140738cb6002c25c836b00e501ae0158001001618f4996806b04e612e41b59223246a0e8c89c406b8c7a002c04b801900f602ac0548315265a00040358f8d00463f3c1c7888b029601d403c407b8056021c0aa8325011a4a2c17d86f30e8e0d2c139807b075901ce015863d04e645e424786170caa048435382df05aa0b8439b80631eda01ca090c3d1024100de8bc8617006e088416f82d504061cdc7b341378f9a0a3c16b8200826b0c3c14e81e0824b145427e405181ce0142077c89101ee571a073c0e701de03ac8854121a44648a41c9922e823f003c096411981be0dd48e2410d804a17c494a83df080104263cd8040820706a410540cb85e20a7411d40b1819611442bc80b106fe022c8d6401f803e000206cc3670001026e24580ff0b0a539c43e82270ff21cb41644001800209ac06c81eb001605f4081810d01360a5408482f7001605f406c81eb0d5a053c245878305d1043604d829502120bdc19580c1001605f4015814901b207ac086814f016a122c09d82cd066e240c0a0410d81360a5408482f7065603640f5800b02fa0cec0868221057e0e0c174410d82120bdc1548142821303640f5800b02fa026c14a802b0292009409d832f016a053c084933f057e1cac35f84db0281042601580d903d6052404d8295001605f4012813b016a053c356810382864d4417440d9800204ac13540018212053c005817d05b2026c14a832500020afc15d86bf02860adc94d81c50e8a00ac00e81a50275000616c8109029e22ec04d8295064a002c0be834900020ab40a081030f6a1b5c015809101b2147cb0881eb026e019416d948a8213026c005817d05fa0a5415182f709160d2408482b7048607147f9813b082200aa081c34904b9040608082b705620902080c1f9055a083a045c38101160782069c00f00550336185942a818f1ab402040b580960e5204cc2fd060e087a03ec2a90639016e00583bd026501560b482ef01f60c72015c05500560a740c24055826a015418583b1005606140a3812904e20cac095818f0612016c37f86030d7e05d431e82a080b70ec494f867d0de621bc0158185065603fc333878d047a1c840f1894f0439015612f802b00a9005e1a28139002d00ae015813502c2026413880b502ea122c01281ab065e00ac095818f076204d403e805a816b00ac095818f004a06ac04c8271026a05140c1863d0f960a8204cc167005700ac0c78101024a09c2015c02b020209c2015c3b10486040c05a818320820a8401581ab018e0462015c09904be090c191802b019a17cc30c810d02e9033604c825f0646081c19f83b100162f4c98b80d3023e01d47d288e72546147c2de80cd12d1047e1d880650233087428e819880570ec43fa92970055040604c8119025a026412f8325016a) (q (ReplayFast.packedGroup 6 0x37c48191bf223600f40ce81f281cb00a40238087004a04ac008802b001e037405282ed01ca195414e823707da056c2b181b7012e053410c40dd8256004406980dd01ea139411240f581a6002c0c0851d050d0376a308fe6810f04ac0088029010e4a54084864f052602e402680f505a204143e68047051e0d3c32d809f036e156c06e813702bd037617580dd099a00ec09a40dd8022040c06e41058056034c13d82370a960322026c02b01a6002c02681808207027c0db855b040103760c88011017e0374070c2cb2ab20322043c029008e034c04380190d5a014c1ba80df120646fc88d819d007a083c14e81fc807b1ab41c381350079021e01480470256004401580d300aa039432d808701ea04fc0a080e081eb06fc05e80d8810f0154008802b001e021c02a80d3129e1bfc07a832d28e6057207ac055129e1bfca5e80d90056034c11584cd012e06dc2b0815301ab51cc0b54087802200ac069800f01aa051c245854b010e032206cc02b01a6082410980d90419011e09580110056034c16f82d5066e0cec19a834d0336015402380dd01c30cb40ae8311067246a430140dd802200ac0698141027e04bc0df820901b302d40ec40558056034c0058181021a01360b4854b0641011e0cd8047041a0c44a5e829d0191011e0cd80110056034c020878d297a1fd40a24029825600a419b833b066a0d340268105037e04fc02394bd00810136069800b00aa0602023c0110056034c0a080d88053038409580d3009a02ec023802905a20a340604029808e04ac070804d01ea188c05d8103061a03740b78193021e0a142ad80291fa50376023812b01c2013405d80dc8207011c09580e1009a06fc07a80bb02ca0374069840d03e903d600586b1021103961a8830b0081011e023808b8256022a023c00b008e0c7415482ee808f04ac070804d037e052c00880e5008e06dc05082c681cb04ac008935105520b4a026c011001607cc0dc9503041e01340ba40e1801606440cd80bd069a1ac427790c3024a123c1b080d3009a0a4c0fa816281b3034c07040bf8056002c08b82270641005e00580f50c0e005a05ec0bf017a039205fc1b304f902f60ca81ad224d02b603f8200810f0b3405f832f062101e60698078810b002c04382aa80db01b415b81d880db016c017806d02ba034c056813b25361d14042894100e606ec0ad40ad805e021405e807280db02b4aae802b2c22056a017c02f06c5014e069837500d900be06c805b005e014c081822f0263584401541038546014e02d802f0132034c17a826f00a600aa017c02f001604c40a583130799014e0818d52805f00bc15182f8805f052402d80d300a60a8c0408283029600ac116802f06220924008414981b2016c1f5802a80b7002c034800b02d2034c0c0848b0266016c01583bb00e606ec102811707920c8206cc0d301b10416069819b02c20552029c05302f502b6069837080770414056803b0709051e11b829d05d9032e0bf80cb05520bfa09ac1bf038e00ec0b24001a4664894000913a82531ad4024805681bb04a406e85408253152405d92c8805f0ccc017411d864a024c08e41038fc64a6c151817b0c0609da07dc12b002103a606992d10259038618881a102ba03ec196407f83aa01fc3e640d986da0dc413b40d585060a7413d40b383ae03640e54087859e09042188132810b0ab411b40839f9e021a00fc44b2622007a034c085026501261aa802a808b48d48ae917701aa47ec3e09255001602cc9319189008a01a41e8802b24ee49ec07080830dd61c6c024921504b24b643d38025011e1ad206ac1e5020502ee05d84eb09de035429f825c81ab486402040bb81aa13bc275853f00160e7c09588bd017609a405840bb80160dac095801109de13a429f8097001606dc18e8229023e02ea06bc0470639035629f845081a357c417e929b028d03063cd812c817b0304095825d0c3e002c047831504860994a4080bd0d6a4c8c32e40c182560974068800b011e0c5412185e30d6a02a40dd80c520ee222c03a8849291243b2054c0a9005502f630f93db0f9a533c42440b786260352054c36b097209cc91d40a38642467414c405f876e0c8202bc4b906d648ea008c07300220c3c05b80a90362034c1448011061e015c0f0833700160c6c051814303e2240c35681ed237a1f8c02f40578022015a054c011061e02f40f080a303e20734005831b0286199c05481db02520dbca4387e30da600aa054c0bd03c2002c18d80a3028607c43338011061e02a40948288815308fc0e6832901fe02a4ac482b90dfe006430181ec817b00440948289017a076c06089030d5a00ac0f6800f0a95030619d81ed05be04a4144830b014607c40e6800b0636050c008830f06b6030401540bd80220aa418740a380220c3c05180b78552076a051c30d002204a414480e901460fb401581b10a9655a40f640a3826a00460058011004a06c2008c129063600ac14483350022028c0f88143016e0784185879b048602f406086ad1fc607b2051c129063600ac00881cf051207a42b0802901ae078418183b303da028c15981da81af0c34094802b00220a2419a82431fa602f407c8fcf03da01fc2c287d51fcd02de00881cf01ae028c05b40d782520c6c015814905110046094831b00560a2406b81e1002205260f694e70fea) (ReplayFast.packedGroup 6 0x4015812b000a029c09c8044800b00040a880af00ee071c02195cd22f2007a001c00b0972000c000802b01a604cc13b86b502f6026491d800524f50026003800301a6002c97293590972002405280190c3209b4328819f06ea474a004c39f000e009400584b900120c7410a83170a3a03ea004c001005602ac08f92690b1604ac00791d6800f002c003802d0022017c069802d06de004401480070062002c019831d04ea002404b809f001a08ea019c02b0062089c000800b06d612e40559234805b04ac014c007001600a2003c031000600ac00382730346022400180d304ee00ac00c8493039a0cbc07f800b0266158c04c8667097209bc08c8d530682186407987e30afe041a003c0310056034c005802d065a0c842b1803302ba03ec183802b0ac603fc003403380160c8419d86ad0256240c0088547019100b6063803102560044182802b01a6002c019818102ee158c3eb802d036e04fc1418097013e033413d4033806204ac0088305005600cc2b181b70142012a019c02b001601540b4804d066a030c04d861f053100c6001821f02560ce40698225065e0d4c0058229005600441ca815b0022034c112800b045200c437f86bf0582006410a9351043500c600582290286004437992ff0435000e00583490066000c014c39f0151000e0698033000600a400c8031026200ac069800b0302024c051403181a600cc0018031001608a411283390582236435f40338052002c1a48f2d0056034c00582f300660dd401b82dd023a122414c4037806200cc06982f30056002c0c0856309720462019c029069200da018c02b04660bcc0158233069209cc0248029003a014a014c3490056034c017806d005201241398233044a081403d402980160d2435a8056801b00ac197806b0fae08f409f808c800b168435e4001801a0014000808a801b000404080058002002c0148005001a12e4043400d80520972002c00d062600140de800b104500a60008005005604ac014801100ca01f2014c12b0022003400281bd01a6000418580db0056002c01980970062486401480ef0cb60024154818305dd00a6019809702560044005802906d606da014c00d000a06f4185803124325774019809702560044069800101b6002c1778117017e00a40958011060a000400582ef01a606040068005037a55a432d816902ae46f40f286f1021500c6019809700560004095800f0022003400281bd01a60c2c06d85bd1f5a00c402e80bf238d00c609580110066025c2de8fad0002002c01882ee8067003400281bd01a6000418580db0176002c046803904d200f49c740318caa00a6154800980160c7406b81b6800300140068009000206f4121830b04ca1e6c28c947a80030024002800d02e600ac0698029018200040dd827280530024121800d000a06f41cf8655252601ca000c0090486003400281bd00e6097418a809104ca19640004009800a00340b98009005200c400580a8806300140068173001200ac014827302f2034c005839f0cb61ad404784cd26f603ba014c005001a06f400580290632208a014c07300130024006851900510026002812b00220cd400681730a3202ec093802b01a6002c020865b0c9e1ab40048181047205a402683210602026c05c80e70452033c14882e700750026095801101a6002413d8017aab20b92004c0050256004402086ad001a05cc00480e0802b556416540098022001400681bd0056002c00492c30fea539c1be400981a600440158141025e02d40ad8031046d00160068519000a1524004802503163e940958017002a010428c8fa50079005e3cd864f0c8100262a48005001a146401580d328f24b640c683370012016400b944f0256014402789030cb6193c356842306ea00cc0ab80470b3e079c09e4051801613a40768574809f003428c818d00b215240028015008200f632d8050802f003428c818d001251e400283ed112d0016080800d0a32002c12e800528f209647d287b50d6a005a002c00b000a012401e86550d6a0064019824300e60c54031403d800a0124006851900e641ec18a83630242090c19e873700e1001600294c3005d00a62a480bb0a81005e006851900ea15142768166801b002c0148017007a0034027806702be1b5c094406780520034027800b077600ac06980bd0416082416e81f8809f003401480d3025a00f400b88bd00ce01d402786d71f96196c03f84cd098e194a027c00d0052019c069812d117a0c6401e8017015a048c03a800b0776149c2ad83fb0056034c0d18277009e05ea033c02901a604b41d28016801b005c033955d00ce00a4069812d0632005c01e80bb00fe0804a5e802b0016003435a851301ba068c13b817b0a961614075916281bb002c35a802b006a044c0364067802e00f40df802901a6002c0338089011e186436b829303ea0592044c00b0d6a02a2033c017007a02ec033808880a703f410f403d80520972010c39f037601d401095a4802f00a412e8029005e006400b802b006601d413994bd010100ce06980df00a6196c0774017805200bc0198011007a097404384e9002d021e069802f0032037c1ba800b06d6011e8ee91190cb603dc8e9403d801603a423183c5281100ce01480d3006500a601580d3001604ac0148047010e009400780dd01ca05a400c86ad00a6))) (q (ReplayFast.packedGroup 4 0x1600080cb00060e1c0408001801e00241b18001000e004c00780050006002c04780210f6a016436b4001801a0ddc0078005001201d4000802b00161ad491b9225027202ca003c0030026003c002800900ea001c00581a700361334011809504c2007c38a80210cae4694078913a803f003c069802f04ba006406f401380e6003e01680270006002c007879b04860cd4a3786b10c26187416d8082801f04ac0088027000a00ac0078055003e00cc00985af258200c200fc011000a00ac069800b0dfe1c1494f87fb0fb60e2c0da94e702d5004e013800500aa04ac00880030056003c03280d9005a061c014947302ba004c00f40338056034c2b080d5050d00b60138005000602e4004812b009a00444a787f50dfe00c4016800700060c4c0058243109202dc08d40318056034c08a9473027500b605c8005009a036400094e1225900a60698152804f0024030817d00120cec001800506261e6c121802705b600347e98159092600fa013c69b0d32038a00fc22b237500360018313001607fc1c2806f11150026001800116d9001e0628002800b000c1f680032986034c04e802e8007000c005836a8007001c0058009000a1ac4001805d008100160048003000a001c012800b02560044013809f036e0612002c0090006001c00584b90b22) (q (ReplayFast.packedGroup 3 0x1c0958011000a000400181dd00560034003812b0022001401588a72ab21bc494b94e70585003612d8395046d00260958007800a00bc02d80010006034c005800704ee05ec12080091fb21f8c0884009800a001c0bd805b01a609dc00082410606122c01581a30ba209ba003c00500b60004015806d05fa001c01a8411091601e2003c005005e0004001955d0201001600480070006001407c8001001601a2004c003000a001c07c800101a6002403c8276801300241568003000a001c07c801900020212004c0070032000c00280f9000200ac120824b01a208b4080801d0069001e0038001001602c2003c12b0755) (ReplayFast.packedGroup 2 0x1c09580110002034c005800304f6175c1c54003800e002401280010016000c0c282388007001c0048025000a00040019527028d0026000800b001a0c840648009002a0042006c00d01a6002c0c0802b000a05a4a7387f50de6000411c8007025605b4008400d801a0004069827b000e04ac00b8010801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40149 : (runProg 6 (evenMask 217) (s40149,get4 s40149 0) p40149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h72 h76 h80 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3950,Z6276,(R u1 Z3 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z4694 u112 112) u120 120),(R Z7565 u64 64),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2206,(R Z5342 u100 100),Z2206,Z2206⟩,⟨Z3012,(R Z5658 u112 112),Z3012,Z3012⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4236 u112 112),Z6534,(R (R Z322 u8 8) u39 39)⟩,⟨Z1400,(R Z5105 u100 100),Z7844,Z1400⟩,⟨(R u45 Z2383 45),(R Z5424 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3198,(R Z5745 u112 112),Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4382 u100 100),Z6704,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5189 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2577 49),(R Z5502 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3463,(R Z5855 u112 112),Z3463,Z3463⟩⟩,⟨⟨Z980,Z4529,(R (R Z7116 u71 71) u88 88),Z980⟩,⟨Z1774,(R Z5261 u106 106),Z1774,Z1774⟩,⟨Z2791,(R Z5581 u120 120),Z2791,Z2791⟩,⟨Z3719,(R Z6074 u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4146,Z6376,(R u65 Z32 65)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4724,(R Z7646 u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2238,Z5361,Z2238,Z2238⟩,⟨Z3037,(R Z5679 u102 102),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z472 12),Z4270,(R Z6566 u64 64),(R u12 Z472 12)⟩,⟨(R u28 Z1418 28),Z5125,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z5441,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3259,(R (R Z5774 u100 100) u112 112),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z757 80),Z4426,(R Z6799 u68 68),(R u80 Z757 80)⟩,⟨(R u29 Z1554 29),Z5207,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2615 113),Z5519,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3521,(R Z5871 u120 120),Z3521,Z3521⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z4564 u100 100) u106 106),(R Z7233 u88 88),(R u28 Z997 28)⟩,⟨Z1833,(R (R Z5281 u102 102) u120 120),Z1833,Z1833⟩,⟨Z2847,(R Z5598 u100 100),Z2847,Z2847⟩,⟨Z3767,(R Z6132 u71 71),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z4175 u120 120),Z6414,(R (R Z87 u68 68) u70 70)⟩,⟨Z1278,(R Z5069 u120 120),(R (R Z7686 u64 64) u88 88),Z1278⟩,⟨(R u12 Z2257 12),(R Z5379 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3066,(R Z5704 u120 120),Z3066,Z3066⟩⟩,⟨⟨(R u12 Z518 12),Z4314,(R Z6600 u64 64),(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),(R Z5143 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2511 113),(R Z5459 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,(R (R Z5801 u102 102) u106 106),Z3320,Z3320⟩⟩,⟨⟨Z894,Z4463,(R Z6842 u68 68),Z894⟩,⟨(R u93 Z1592 93),Z5224,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2675 u100 100) u120 120),(R Z5537 u112 112),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3596,(R (R Z5982 u68 68) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z4603 u102 102) u112 112),(R Z7336 u88 88),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1934,(R Z5304 u112 112),Z1934,Z1934⟩,⟨Z2952,(R Z5616 u100 100),Z2952,Z2952⟩,⟨Z3829,Z6184,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4204,(R Z6460 u88 88),(R u12 Z150 12)⟩,⟨Z1353,Z5087,(R Z7781 u64 64),Z1353⟩,⟨(R u109 Z2315 109),Z5407,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3102 u92 92),(R Z5722 u102 102),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4350 u112 112),Z6662,(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5173 u106 106) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),(R Z5478 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R (R Z5838 u106 106) u112 112),Z3373,Z3373⟩⟩,⟨⟨Z932,(R Z4495 u112 112),(R (R Z6877 u64 64) u68 68),Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5242 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2748,(R Z5558 u102 102),Z2748,Z2748⟩,⟨Z3654,(R Z6020 u68 68),Z3654,Z3654⟩⟩,⟨⟨Z1102,(R Z4663 u106 106),(R Z7489 u88 88),Z1102⟩,⟨(R u109 Z2122 109),(R Z5322 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2985,Z5641,Z2985,Z2985⟩,⟨Z3868,(R Z6232 u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4126,Z6288,(R u65 Z19 65)⟩,⟨Z1151,(R Z4700 u112 112),(R Z7576 u88 88),Z1151⟩,⟨Z2212,(R Z5347 u112 112),Z2212,Z2212⟩,⟨Z3021,Z5662,Z3021,Z3021⟩⟩,⟨⟨(R u1 Z420 1),Z4244,Z6544,(R u1 Z420 1)⟩,⟨Z1404,(R Z5110 u112 112),Z1404,Z1404⟩,⟨(R u45 Z2395 45),Z5428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3208,(R Z5749 u120 120),Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4388 u102 102),(R (R Z6752 u68 68) u88 88),Z671⟩,⟨(R u29 Z1510 29),Z5193,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2587 49),Z5506,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z5859 u120 120),Z3488,Z3488⟩⟩,⟨⟨Z984,(R Z4536 u112 112),(R Z7158 u71 71),Z984⟩,⟨Z1789,Z5265,Z1789,Z1789⟩,⟨Z2805,Z5585,Z2805,Z2805⟩,⟨Z3737,(R Z6082 u70 70),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4154 u102 102),Z6384,(R u1 Z37 1)⟩,⟨Z1206,Z4732,(R Z7655 u88 88),Z1206⟩,⟨Z2242,(R Z5366 u106 106),Z2242,Z2242⟩,⟨Z3043,(R Z5692 u106 106),Z3043,Z3043⟩⟩,⟨⟨Z491,Z4290,Z6576,Z491⟩,⟨(R u28 (R u12 Z1423 12) 28),(R Z5129 u102 102),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u49 Z2497 49),(R Z5445 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3291,(R (R (R Z5779 u100 100) u112 112) u120 120),Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4436 u102 102),(R Z6809 u68 68),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1564 29),Z5211,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2634,(R Z5523 u102 102),Z2634,Z2634⟩,⟨Z3536,(R (R Z5954 u68 68) u70 70),Z3536,Z3536⟩⟩,⟨⟨Z1001,(R (R Z4572 u100 100) u112 112),Z7253,Z1001⟩,⟨(R Z1840 u40 40),(R Z5292 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z5603 u112 112),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,⟨Z3793,(R Z6148 u71 71),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4182,Z6428,(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z5073,Z7736,(R u93 Z1292 93)⟩,⟨(R u12 Z2262 12),(R (R Z5385 u102 102) u112 112),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3079,(R (R Z5708 u100 100) u102 102),Z3079,Z3079⟩⟩,⟨⟨Z525,Z4319,Z6638,Z525⟩,⟨(R u29 Z1473 29),Z5147,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),Z5463,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,(R Z5805 u102 102),Z3331,Z3331⟩⟩,⟨⟨Z908,Z4469,(R Z6849 u68 68),Z908⟩,⟨Z1606,Z5229,Z1606,Z1606⟩,⟨(R (R Z2679 u100 100) u120 120),Z5541,(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3617,(R Z5994 u68 68),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4609 u102 102),Z7355,(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R Z1949 u46 46),(R Z5308 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2962,(R (R Z5621 u102 102) u120 120),Z2962,Z2962⟩,⟨Z3845,Z6196,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4209,(R Z6472 u88 88),(R u1 Z195 1)⟩,⟨(R Z1357 u92 92),Z5091,Z7818,(R Z1357 u92 92)⟩,⟨(R u109 Z2319 109),(R Z5411 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z5733 u106 106) u112 112),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4356 u120 120),(R Z6670 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1494 93),(R Z5177 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2549 113),(R (R Z5489 u106 106) u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,(R Z5842 u106 106),Z3385,Z3385⟩⟩,⟨⟨Z941,Z4504,(R Z6952 u70 70),Z941⟩,⟨Z1729,Z5246,Z1729,Z1729⟩,⟨Z2754,(R Z5569 u106 106),Z2754,Z2754⟩,⟨Z3675,(R (R Z6028 u64 64) u68 68),Z3675,Z3675⟩⟩,⟨⟨Z1111,(R Z4668 u106 106),(R Z7503 u88 88),Z1111⟩,⟨Z2151,Z5327,Z2151,Z2151⟩,⟨Z2994,(R Z5645 u112 112),Z2994,Z2994⟩,⟨Z3876,Z6244,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,Z6352,(R u65 Z23 65)⟩,⟨Z1164,(R Z4707 u112 112),Z7614,Z1164⟩,⟨Z2224,Z5351,Z2224,Z2224⟩,⟨Z3028,(R Z5670 u100 100),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z441 65),Z4252,Z6552,(R u65 Z441 65)⟩,⟨(R Z1409 u92 92),Z5114,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2421 109),Z5432,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3233 u64 64),(R (R (R Z5754 u100 100) u102 102) u106 106),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4404 u112 112),(R Z6766 u68 68),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1530 93),Z5197,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2591 49),Z5510,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,(R (R Z5863 u112 112) u120 120),Z3495,Z3495⟩⟩,⟨⟨Z989,Z4543,Z7178,Z989⟩,⟨(R Z1815 u100 100),(R (R Z5272 u100 100) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u103 Z2829 103),(R Z5589 u102 102),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3758,(R Z6094 u70 70),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4164 u106 106),Z6394,(R u1 Z41 1)⟩,⟨Z1214,Z5060,(R Z7669 u88 88),Z1214⟩,⟨(R u12 Z2246 12),Z5370,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3047,Z5696,Z3047,Z3047⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4295 u112 112),Z6584,(R (R Z508 u76 76) u106 106)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5134 u120 120),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2503 49),(R Z5450 u120 120),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R (R Z3311 u112 112) u120 120),(R (R Z5785 u100 100) u120 120),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4446,(R (R Z6819 u68 68) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2649,(R Z5528 u120 120),Z2649,Z2649⟩,⟨Z3547,(R Z5962 u68 68),Z3547,Z3547⟩⟩,⟨⟨Z1005,(R Z4584 u100 100),Z7284,Z1005⟩,⟨(R u45 Z1879 45),(R Z5296 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2895 49),Z5607,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3800,(R Z6158 u71 71),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4187,Z6436,(R u1 Z101 1)⟩,⟨(R u28 Z1311 28),Z5077,Z7752,(R u28 Z1311 28)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z5397 u106 106),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3084,(R (R Z5713 u100 100) u120 120),Z3084,Z3084⟩⟩,⟨⟨Z554,Z4326,(R Z6649 u64 64),Z554⟩,⟨(R u29 Z1477 29),(R (R Z5158 u102 102) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2520 113),(R (R Z5468 u100 100) u112 112),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3339,(R (R Z5809 u102 102) u112 112),Z3339,Z3339⟩⟩,⟨⟨Z923,(R Z4476 u100 100),(R Z6863 u68 68),Z923⟩,⟨(R (R Z1654 u88 88) u92 92),Z5233,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2708 113),(R (R Z5546 u100 100) u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,(R Z6004 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4651 u106 106),(R Z7369 u64 64),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5312,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2969,(R Z5632 u106 106),Z2969,Z2969⟩,⟨Z3854,Z6208,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z265,(R Z4216 u100 100),(R Z6480 u88 88),Z265⟩,⟨(R u28 Z1363 28),(R Z5097 u112 112),(R Z7829 u64 64),(R u28 Z1363 28)⟩,⟨(R u109 Z2323 109),Z5415,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5737 u106 106),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4369,Z6680,(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1498 93),Z5181,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),(R Z5494 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,(R (R Z5846 u106 106) u112 112),Z3451,Z3451⟩⟩,⟨⟨Z962,Z4511,(R Z6996 u70 70),Z962⟩,⟨Z1737,Z5252,Z1737,Z1737⟩,⟨Z2778,(R Z5573 u120 120),Z2778,Z2778⟩,⟨Z3706,(R Z6040 u70 70),Z3706,Z3706⟩⟩,⟨⟨Z1119,(R Z4676 u112 112),Z7524,Z1119⟩,⟨(R Z2158 u46 46),(R Z5333 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2998 u106 106),(R Z5649 u120 120),(R Z2998 u106 106),(R Z2998 u106 106)⟩,⟨Z3880,Z6256,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,Z6364,(R u65 Z27 65)⟩,⟨(R (R Z1195 u71 71) u88 88),(R Z4716 u120 120),(R Z7626 u64 64),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2232,Z5357,Z2232,Z2232⟩,⟨Z3032,(R (R Z5675 u102 102) u112 112),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z460 12),Z4258,Z6560,(R u12 Z460 12)⟩,⟨(R u28 Z1414 28),Z5121,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),Z5437,(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨Z3242,(R (R (R Z5769 u100 100) u106 106) u112 112),Z3242,Z3242⟩⟩,⟨⟨Z724,Z4417,(R Z6774 u68 68),Z724⟩,⟨(R u93 Z1534 93),(R Z5203 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2605 113),Z5515,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3503,(R Z5867 u112 112),Z3503,Z3503⟩⟩,⟨⟨Z993,Z4551,(R Z7187 u64 64),Z993⟩,⟨Z1826,(R Z5276 u100 100),Z1826,Z1826⟩,⟨(R u103 Z2833 103),(R Z5594 u120 120),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3762,(R Z6116 u71 71),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4170 u112 112),(R Z6402 u88 88),(R u1 Z45 1)⟩,⟨(R Z1224 u8 8),(R Z5064 u102 102),(R Z7680 u88 88),(R Z1224 u8 8)⟩,⟨(R u12 Z2252 12),(R (R Z5375 u100 100) u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3054,(R Z5700 u112 112),Z3054,Z3054⟩⟩,⟨⟨Z512,Z4306,Z6592,Z512⟩,⟨(R u28 Z1431 28),(R Z5138 u100 100),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u113 Z2507 113),(R Z5454 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R (R Z5797 u102 102) u106 106) u112 112),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4451 u112 112),(R (R Z6824 u68 68) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5220,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2653,(R Z5532 u100 100),Z2653,Z2653⟩,⟨Z3585,(R Z5974 u68 68),Z3585,Z3585⟩⟩,⟨⟨(R u28 Z1009 28),(R (R Z4596 u102 102) u106 106),Z7313,(R u28 Z1009 28)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5300,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),(R (R Z5612 u100 100) u112 112),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3823,Z6172,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R Z6448 u64 64),(R u65 Z128 65)⟩,⟨Z1327,(R Z5083 u112 112),(R Z7762 u64 64),Z1327⟩,⟨(R u45 Z2306 45),(R Z5403 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3092,(R (R Z5718 u102 102) u106 106),Z3092,Z3092⟩⟩,⟨⟨Z558,(R Z4334 u102 102),Z6654,Z558⟩,⟨(R u93 Z1486 93),(R Z5162 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2524 49),(R (R Z5474 u102 102) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z5813 u102 102) u120 120),Z3353,Z3353⟩⟩,⟨⟨Z927,(R Z4487 u106 106),(R Z6867 u68 68),Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5237 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,(R (R Z5554 u102 102) u112 112),Z2731,Z2731⟩,⟨Z3644,(R Z6012 u68 68),Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4656 u106 106) u112 112),(R Z7387 u64 64),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),Z5316,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2973,(R Z5637 u106 106),Z2973,Z2973⟩,⟨Z3858,Z6218,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4228 u106 106),(R Z6488 u88 88),(R Z270 u8 8)⟩,⟨Z1375,Z5101,Z7835,Z1375⟩,⟨(R u109 Z2328 109),Z5419,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3180 u64 64),Z5741,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4376,Z6690,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5185 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2557 113),Z5498,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R Z5850 u106 106),Z3456,Z3456⟩⟩,⟨⟨Z970,(R Z4516 u100 100),(R Z7029 u70 70),Z970⟩,⟨(R (R Z1762 u100 100) u106 106),Z5256,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z5577 u112 112) u120 120),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3712,(R (R Z6054 u70 70) u88 88),Z3712,Z3712⟩⟩,⟨⟨Z1139,Z4687,(R Z7551 u64 64),Z1139⟩,⟨Z2189,Z5338,Z2189,Z2189⟩,⟨Z3006,(R Z5653 u100 100),Z3006,Z3006⟩,⟨Z3884,Z6268,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4122,Z6278,(R u1 Z7 1)⟩,⟨(R Z1146 u70 70),(R (R Z4695 u112 112) u120 120),(R Z7571 u88 88),(R Z1146 u70 70)⟩,⟨Z2209,(R Z5343 u102 102),Z2209,Z2209⟩,⟨Z3017,(R Z5659 u120 120),Z3017,Z3017⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4239 u120 120),Z6536,(R (R Z323 u8 8) u39 39)⟩,⟨Z1401,(R Z5106 u102 102),(R Z7847 u64 64),Z1401⟩,⟨(R u45 Z2385 45),Z5425,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3201,(R Z5746 u112 112),Z3201,Z3201⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4383 u100 100),(R Z6708 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z5190,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2578 49),(R Z5503 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3464,(R Z5856 u112 112),Z3464,Z3464⟩⟩,⟨⟨Z981,Z4531,(R (R (R Z7117 u64 64) u71 71) u88 88),Z981⟩,⟨(R Z1786 u39 39),Z5262,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2794,(R Z5582 u120 120),Z2794,Z2794⟩,⟨Z3724,(R Z6076 u70 70),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4147,Z6378,(R u65 Z34 65)⟩,⟨(R Z1200 u71 71),Z4727,(R Z7647 u88 88),(R Z1200 u71 71)⟩,⟨Z2239,Z5362,Z2239,Z2239⟩,⟨Z3038,(R (R Z5688 u106 106) u112 112),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z475 12),(R Z4273 u100 100),(R Z6567 u64 64),(R u12 Z475 12)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5126,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2490 49),Z5442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,(R Z5776 u100 100),Z3260,Z3260⟩⟩,⟨⟨(R Z776 u71 71),Z4427,(R Z6800 u68 68),(R Z776 u71 71)⟩,⟨(R u29 Z1555 29),Z5208,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2616 113),Z5520,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3527,Z5872,Z3527,Z3527⟩⟩,⟨⟨(R u28 Z998 28),(R Z4568 u100 100),(R Z7235 u88 88),(R u28 Z998 28)⟩,⟨Z1834,(R Z5282 u102 102),Z1834,Z1834⟩,⟨Z2853,(R Z5599 u102 102),Z2853,Z2853⟩,⟨Z3771,(R Z6134 u71 71),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z88,(R Z4176 u120 120),Z6416,Z88⟩,⟨(R u93 Z1281 93),Z5070,(R (R Z7687 u64 64) u88 88),(R u93 Z1281 93)⟩,⟨(R u12 Z2258 12),(R Z5380 u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u28 Z3067 28),Z5705,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u12 Z519 12),Z4316,Z6630,(R u12 Z519 12)⟩,⟨(R u29 Z1470 29),(R Z5144 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2512 113),(R Z5460 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,(R (R Z5802 u102 102) u112 112),Z3321,Z3321⟩⟩,⟨⟨Z904,Z4466,(R Z6843 u68 68),Z904⟩,⟨(R u93 Z1593 93),(R Z5225 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2676 u120 120),(R Z5538 u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3613,(R (R Z5984 u68 68) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z4604 u102 102) u112 112),(R Z7337 u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1943,(R Z5305 u112 112),Z1943,Z1943⟩,⟨Z2953,(R (R Z5618 u102 102) u106 106),Z2953,Z2953⟩,⟨Z3830,(R Z6186 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4206,(R Z6466 u88 88),(R u12 Z156 12)⟩,⟨(R Z1354 u92 92),Z5088,Z7782,(R Z1354 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5408 u112 112) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3104 u92 92),(R Z5723 u102 102),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4351 u112 112),Z6664,(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5174 u106 106) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),(R Z5479 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R (R Z5839 u106 106) u120 120),Z3375,Z3375⟩⟩,⟨⟨Z933,(R Z4496 u112 112),(R (R Z6880 u64 64) u68 68),Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5243 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2749,(R Z5566 u106 106),Z2749,Z2749⟩,⟨Z3656,(R Z6022 u68 68),Z3656,Z3656⟩⟩,⟨⟨Z1105,(R Z4664 u106 106),Z7495,Z1105⟩,⟨(R Z2133 u106 106),(R Z5323 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2987,Z5642,Z2987,Z2987⟩,⟨Z3873,Z6238,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4130,(R Z6290 u64 64),(R u65 Z20 65)⟩,⟨Z1154,(R Z4702 u112 112),(R (R Z7577 u64 64) u88 88),Z1154⟩,⟨Z2217,(R Z5348 u120 120),Z2217,Z2217⟩,⟨Z3023,(R (R Z5667 u100 100) u112 112),Z3023,Z3023⟩⟩,⟨⟨(R u1 Z421 1),Z4247,Z6546,(R u1 Z421 1)⟩,⟨Z1406,(R Z5111 u120 120),Z1406,Z1406⟩,⟨(R u45 Z2398 45),Z5429,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,Z5750,Z3209,Z3209⟩⟩,⟨⟨(R Z692 u16 16),(R Z4396 u106 106),(R Z6757 u68 68),(R Z692 u16 16)⟩,⟨(R u93 Z1527 93),Z5194,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2588 49),Z5507,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,Z5860,Z3489,Z3489⟩⟩,⟨⟨Z985,(R Z4537 u120 120),(R Z7165 u71 71),Z985⟩,⟨(R Z1791 u39 39),Z5266,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2810 u39 39),Z5586,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3739,(R Z6086 u70 70),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4156 u102 102),Z6386,(R u1 Z38 1)⟩,⟨Z1208,Z5057,(R (R Z7659 u64 64) u88 88),Z1208⟩,⟨Z2243,Z5367,Z2243,Z2243⟩,⟨Z3044,(R Z5693 u112 112),Z3044,Z3044⟩⟩,⟨⟨Z502,Z4292,Z6578,Z502⟩,⟨(R u28 Z1424 28),(R Z5131 u106 106),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2498 49),(R Z5447 u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3294,(R (R Z5780 u100 100) u112 112),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4442 u106 106),(R Z6811 u68 68),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1565 29),(R Z5212 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2645,(R Z5525 u106 106),Z2645,Z2645⟩,⟨Z3538,(R (R Z5956 u68 68) u70 70),Z3538,Z3538⟩⟩,⟨⟨Z1002,(R (R Z4573 u100 100) u120 120),Z7258,Z1002⟩,⟨(R Z1843 u40 40),(R (R Z5293 u106 106) u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z5604 u120 120),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,⟨Z3794,(R Z6150 u71 71),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4183,Z6430,(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z5074,(R Z7740 u64 64),(R u93 Z1293 93)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R Z5386 u102 102) u120 120),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3080,(R (R Z5710 u100 100) u106 106),Z3080,Z3080⟩⟩,⟨⟨Z531,Z4320,Z6640,Z531⟩,⟨(R u29 Z1474 29),(R (R Z5152 u100 100) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2516 113),(R (R Z5464 u100 100) u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,(R Z5806 u102 102),Z3333,Z3333⟩⟩,⟨⟨Z920,Z4470,(R Z6850 u68 68),Z920⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5230 u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2680 u100 100) u120 120),(R (R Z5542 u100 100) u102 102),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3618,(R Z5996 u68 68),Z3618,Z3618⟩⟩,⟨⟨Z1042,(R Z4616 u102 102),Z7358,Z1042⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5309 u120 120),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2963,(R Z5622 u102 102),Z2963,Z2963⟩,⟨Z3847,Z6198,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4211,(R Z6474 u88 88),(R (R Z244 u70 70) u71 71)⟩,⟨Z1358,(R Z5092 u100 100),Z7824,Z1358⟩,⟨(R u109 Z2320 109),(R Z5412 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5734 u106 106) u120 120),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4364,(R Z6672 u64 64),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1495 93),(R Z5178 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),(R (R Z5490 u106 106) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3388,(R (R (R Z5843 u106 106) u112 112) u120 120),Z3388,Z3388⟩⟩,⟨⟨Z957,Z4507,(R Z6954 u70 70),Z957⟩,⟨Z1730,Z5247,Z1730,Z1730⟩,⟨Z2755,(R Z5570 u106 106),Z2755,Z2755⟩,⟨Z3677,(R (R Z6030 u70 70) u71 71),Z3677,Z3677⟩⟩,⟨⟨Z1114,(R Z4671 u106 106),(R Z7505 u88 88),Z1114⟩,⟨Z2152,Z5328,Z2152,Z2152⟩,⟨(R Z2995 u106 106),(R Z5646 u112 112),(R Z2995 u106 106),(R Z2995 u106 106)⟩,⟨Z3877,(R Z6246 u88 88),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4135,(R Z6354 u88 88),(R u65 Z24 65)⟩,⟨Z1167,(R Z4708 u112 112),(R Z7617 u64 64),Z1167⟩,⟨Z2225,Z5352,Z2225,Z2225⟩,⟨Z3029,(R Z5671 u100 100),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z446 65),Z4254,Z6554,(R u65 Z446 65)⟩,⟨(R Z1410 u92 92),Z5115,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5433 u100 100),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z5757 u100 100) u102 102) u120 120),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4408 u120 120),(R (R Z6767 u68 68) u88 88),(R u80 Z710 80)⟩,⟨(R u93 Z1531 93),(R Z5198 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2602 113),(R Z5511 u100 100),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R (R Z5864 u112 112) u120 120),Z3498,Z3498⟩⟩,⟨⟨Z990,Z4546,Z7179,Z990⟩,⟨Z1820,(R (R Z5273 u100 100) u120 120),Z1820,Z1820⟩,⟨(R u103 Z2830 103),(R Z5591 u106 106),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3759,(R (R Z6098 u64 64) u70 70),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4166,Z6396,(R u1 Z42 1)⟩,⟨Z1216,Z5061,(R (R Z7672 u64 64) u88 88),Z1216⟩,⟨Z2247,Z5371,Z2247,Z2247⟩,⟨Z3049,Z5697,Z3049,Z3049⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4296 u112 112),Z6586,(R (R Z509 u76 76) u106 106)⟩,⟨(R u28 Z1428 28),Z5135,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u49 Z2504 49),Z5451,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R Z3313 u112 112),(R Z5786 u100 100),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4447,(R (R Z6820 u68 68) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5217 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2650,Z5529,Z2650,Z2650⟩,⟨Z3555,(R Z5964 u68 68),Z3555,Z3555⟩⟩,⟨⟨(R u28 Z1006 28),(R Z4588 u100 100),Z7285,(R u28 Z1006 28)⟩,⟨(R u45 Z1880 45),(R Z5297 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2921 113),(R (R Z5608 u100 100) u102 102),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3811,(R Z6164 u71 71),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4188,Z6440,(R u1 Z102 1)⟩,⟨(R u28 Z1321 28),(R Z5078 u100 100),(R Z7753 u64 64),(R u28 Z1321 28)⟩,⟨(R u45 Z2302 45),(R (R Z5398 u106 106) u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3086,(R Z5714 u100 100),Z3086,Z3086⟩⟩,⟨⟨Z555,Z4328,(R Z6650 u64 64),Z555⟩,⟨(R u29 Z1483 29),(R Z5159 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2521 113),(R (R Z5469 u100 100) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,(R (R Z5810 u102 102) u112 112),Z3341,Z3341⟩⟩,⟨⟨Z924,(R Z4477 u102 102),(R Z6864 u68 68),Z924⟩,⟨Z1659,Z5234,Z1659,Z1659⟩,⟨(R u113 Z2713 113),(R (R Z5547 u100 100) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3635,(R Z6006 u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4652 u106 106),Z7378,(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5313,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2970,(R (R Z5633 u106 106) u112 112),Z2970,Z2970⟩,⟨Z3855,Z6210,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z266,(R Z4219 u102 102),(R Z6482 u88 88),Z266⟩,⟨(R u28 Z1368 28),(R Z5098 u120 120),(R Z7831 u64 64),(R u28 Z1368 28)⟩,⟨(R u109 Z2324 109),Z5416,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z5738 u112 112),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z580 12),Z4370,Z6682,(R u12 Z580 12)⟩,⟨(R u93 Z1499 93),Z5182,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),(R Z5495 u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R (R Z5847 u106 106) u120 120),Z3452,Z3452⟩⟩,⟨⟨Z967,Z4512,(R Z7017 u70 70),Z967⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5253 u112 112),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2781 u102 102) u120 120),Z5574,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3707,(R Z6046 u70 70),Z3707,Z3707⟩⟩,⟨⟨Z1120,(R Z4680 u120 120),(R Z7530 u64 64),Z1120⟩,⟨(R Z2159 u46 46),Z5334,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,Z5650,Z2999,Z2999⟩,⟨Z3881,Z6258,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,Z6366,(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),(R Z4720 u120 120),(R Z7629 u64 64),(R Z1196 u88 88)⟩,⟨Z2235,(R Z5358 u112 112),Z2235,Z2235⟩,⟨Z3033,(R (R Z5676 u102 102) u120 120),Z3033,Z3033⟩⟩,⟨⟨Z465,Z4262,Z6562,Z465⟩,⟨(R u28 Z1415 28),(R Z5122 u112 112),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),(R Z5438 u112 112),(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨Z3245,(R (R (R Z5770 u100 100) u106 106) u120 120),Z3245,Z3245⟩⟩,⟨⟨(R Z746 u16 16),Z4420,(R (R Z6778 u64 64) u68 68),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5204 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2612 113),(R Z5516 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3505,(R Z5868 u112 112),Z3505,Z3505⟩⟩,⟨⟨(R u28 Z994 28),Z4552,(R Z7203 u88 88),(R u28 Z994 28)⟩,⟨Z1827,(R (R Z5278 u102 102) u106 106),Z1827,Z1827⟩,⟨(R Z2835 u120 120),Z5595,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3763,(R Z6118 u71 71),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4171 u112 112),(R Z6404 u88 88),(R u65 Z69 65)⟩,⟨(R Z1227 u8 8),(R Z5066 u106 106),(R (R Z7681 u64 64) u88 88),(R Z1227 u8 8)⟩,⟨Z2253,(R Z5376 u100 100),Z2253,Z2253⟩,⟨(R u28 Z3056 28),(R Z5701 u112 112),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u12 Z513 12),Z4310,Z6596,(R u12 Z513 12)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R Z5139 u102 102),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u113 Z2508 113),(R Z5455 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R (R (R Z5798 u102 102) u106 106) u120 120),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4452 u112 112),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5221,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2654,(R Z5533 u102 102),Z2654,Z2654⟩,⟨Z3589,(R Z5976 u68 68),Z3589,Z3589⟩⟩,⟨⟨Z1012,(R Z4599 u102 102),(R Z7320 u88 88),Z1012⟩,⟨(R u109 Z1917 109),Z5301,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2942,(R (R Z5613 u100 100) u120 120),Z2942,Z2942⟩,⟨Z3825,Z6178,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4200,(R Z6454 u88 88),(R u65 Z129 65)⟩,⟨Z1341,(R Z5084 u120 120),Z7776,Z1341⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5404 u120 120),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3095,(R Z5719 u102 102),Z3095,Z3095⟩⟩,⟨⟨(R Z559 u76 76),(R Z4336 u102 102),Z6656,(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5163 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2525 49),(R Z5475 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R Z5814 u102 102),Z3357,Z3357⟩⟩,⟨⟨Z928,(R Z4488 u106 106),(R (R Z6868 u64 64) u68 68),Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5238 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,(R (R Z5555 u102 102) u120 120),Z2734,Z2734⟩,⟨Z3645,(R Z6014 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z1091,(R (R Z4659 u106 106) u120 120),Z7390,Z1091⟩,⟨(R u45 Z2090 45),(R Z5317 u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2976,(R Z5638 u112 112),Z2976,Z2976⟩,⟨Z3860,Z6222,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z314,Z4231,(R (R Z6490 u64 64) u88 88),Z314⟩,⟨Z1376,Z5102,(R Z7836 u64 64),Z1376⟩,⟨(R u109 Z2365 109),Z5420,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z5742,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z618,Z4377,Z6694,Z618⟩,⟨(R u29 Z1503 29),(R Z5186 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2558 113),(R (R Z5499 u112 112) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,(R Z5852 u106 106),Z3458,Z3458⟩⟩,⟨⟨Z971,(R Z4526 u106 106),(R Z7100 u71 71),Z971⟩,⟨(R (R Z1763 u102 102) u106 106),Z5257,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2785 u102 102),(R Z5578 u112 112),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3715,(R Z6062 u70 70),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z4688,Z7552,(R (R Z1142 u70 70) u88 88)⟩,⟨Z2197,Z5339,Z2197,Z2197⟩,⟨Z3007,(R Z5654 u102 102),Z3007,Z3007⟩,⟨Z3885,Z6270,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4123,Z6280,(R u1 Z14 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z4696 u112 112) u120 120),(R Z7572 u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2210,(R Z5345 u106 106),Z2210,Z2210⟩,⟨Z3018,Z5660,Z3018,Z3018⟩⟩,⟨⟨Z406,(R Z4240 u120 120),Z6541,Z406⟩,⟨Z1402,(R Z5108 u106 106),(R Z7852 u64 64),Z1402⟩,⟨(R u45 Z2386 45),(R Z5426 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3206,(R Z5747 u120 120),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4384 u100 100),(R Z6712 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z5191,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2579 49),(R Z5504 u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R Z5857 u120 120),Z3465,Z3465⟩⟩,⟨⟨Z982,Z4532,(R Z7154 u71 71),Z982⟩,⟨(R Z1787 u39 39),(R Z5263 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2796,(R Z5583 u120 120),Z2796,Z2796⟩,⟨Z3733,(R Z6078 u70 70),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,Z4148,Z6380,Z35⟩,⟨Z1203,Z4728,(R (R Z7651 u64 64) u88 88),Z1203⟩,⟨Z2240,(R Z5363 u100 100),Z2240,Z2240⟩,⟨Z3041,(R (R Z5689 u106 106) u120 120),Z3041,Z3041⟩⟩,⟨⟨Z476,(R Z4276 u100 100),(R Z6568 u64 64),Z476⟩,⟨(R u28 Z1420 28),Z5127,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u49 Z2492 49),Z5443,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3261,(R Z5777 u100 100),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4432 u100 100),(R (R Z6805 u64 64) u68 68),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1556 29),Z5209,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2617 113),Z5521,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3528,(R Z5875 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z999,(R (R Z4569 u100 100) u112 112),(R (R Z7237 u64 64) u88 88),Z999⟩,⟨Z1838,(R Z5283 u102 102),Z1838,Z1838⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z5601 u106 106),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3773,(R Z6142 u71 71),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4178,Z6424,(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z5071,Z7734,(R u93 Z1286 93)⟩,⟨(R u12 Z2260 12),(R Z5381 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u28 Z3072 28),Z5706,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u12 Z522 12),Z4317,Z6632,(R u12 Z522 12)⟩,⟨(R u29 Z1471 29),Z5145,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2513 113),Z5461,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R (R Z5803 u102 102) u120 120),Z3325,Z3325⟩⟩,⟨⟨Z906,Z4467,(R Z6846 u68 68),Z906⟩,⟨(R u93 Z1594 93),(R Z5226 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2677 u100 100) u120 120),Z5539,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3614,(R Z5990 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z4605 u102 102) u120 120),(R Z7338 u88 88),(R (R Z1039 u68 68) u92 92)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5306 u112 112),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2958,(R Z5619 u102 102),Z2958,Z2958⟩,⟨Z3842,Z6193,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4207,(R Z6468 u88 88),(R u12 Z161 12)⟩,⟨(R Z1355 u92 92),Z5089,Z7789,(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),(R Z5409 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R Z5724 u102 102),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z567 12),(R Z4352 u112 112),Z6666,(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),(R Z5175 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),(R Z5480 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,(R Z5840 u106 106),Z3382,Z3382⟩⟩,⟨⟨Z934,(R Z4498 u120 120),(R (R Z6882 u64 64) u68 68),Z934⟩,⟨Z1712,Z5244,Z1712,Z1712⟩,⟨Z2750,(R (R Z5567 u106 106) u112 112),Z2750,Z2750⟩,⟨Z3661,(R Z6024 u68 68),Z3661,Z3661⟩⟩,⟨⟨Z1107,(R Z4666 u106 106),(R Z7500 u64 64),Z1107⟩,⟨Z2144,Z5325,Z2144,Z2144⟩,⟨Z2990,(R (R Z5643 u112 112) u120 120),Z2990,Z2990⟩,⟨Z3874,Z6240,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R Z6292 u64 64),(R u65 Z21 65)⟩,⟨Z1155,(R Z4703 u112 112),Z7590,Z1155⟩,⟨Z2220,Z5349,Z2220,Z2220⟩,⟨Z3025,(R (R Z5668 u100 100) u120 120),Z3025,Z3025⟩⟩,⟨⟨(R u65 Z434 65),Z4248,Z6548,(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),Z5112,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5430,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3211,Z5751,Z3211,Z3211⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4400,(R (R Z6763 u64 64) u68 68),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1528 93),Z5195,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2589 49),Z5508,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3491,Z5861,Z3491,Z3491⟩⟩,⟨⟨Z986,(R Z4539 u120 120),(R (R Z7169 u64 64) u71 71),Z986⟩,⟨(R u103 Z1808 103),Z5267,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2827 103),Z5587,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3741,(R Z6090 u70 70),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u106 106),Z6388,(R u1 Z39 1)⟩,⟨Z1210,Z5058,(R Z7667 u88 88),Z1210⟩,⟨Z2244,(R Z5368 u112 112),Z2244,Z2244⟩,⟨Z3045,(R Z5694 u120 120),Z3045,Z3045⟩⟩,⟨⟨(R Z506 u76 76),(R Z4293 u112 112),Z6580,(R Z506 u76 76)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5132,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2500 49),Z5448,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3297,(R (R Z5781 u100 100) u112 112),Z3297,Z3297⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4443 u106 106),(R Z6812 u68 68),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1566 29),(R Z5213 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2646,Z5526,Z2646,Z2646⟩,⟨Z3540,(R (R Z5958 u68 68) u71 71),Z3540,Z3540⟩⟩,⟨⟨(R u28 Z1003 28),(R (R Z4576 u100 100) u120 120),Z7275,(R u28 Z1003 28)⟩,⟨(R Z1844 u40 40),(R (R Z5294 u106 106) u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2866 u40 40) u64 64),Z5605,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,⟨Z3797,(R Z6154 u71 71),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4184,Z6432,(R u1 Z99 1)⟩,⟨Z1307,Z5075,Z7748,Z1307⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5388 u102 102),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3081,(R Z5711 u100 100),Z3081,Z3081⟩⟩,⟨⟨Z550,Z4321,Z6644,Z550⟩,⟨(R u29 Z1475 29),(R (R Z5153 u100 100) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2517 113),(R (R Z5466 u100 100) u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,(R (R (R Z5807 u102 102) u112 112) u120 120),Z3335,Z3335⟩⟩,⟨⟨Z921,Z4471,(R Z6853 u68 68),Z921⟩,⟨(R u80 Z1642 80),(R Z5231 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2682 49),(R (R Z5544 u100 100) u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,(R Z6001 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4619 u102 102),(R Z7361 u64 64),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5310,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2965,(R Z5623 u102 102),Z2965,Z2965⟩,⟨Z3850,Z6200,Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z256,Z4212,(R Z6476 u88 88),Z256⟩,⟨(R Z1359 u92 92),(R Z5093 u102 102),Z7825,(R Z1359 u92 92)⟩,⟨(R u109 Z2321 109),(R Z5413 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5735 u106 106),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),Z4366,Z6674,(R u12 Z574 12)⟩,⟨(R u93 Z1496 93),(R Z5179 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),(R Z5491 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3390,(R (R Z5844 u106 106) u112 112),Z3390,Z3390⟩⟩,⟨⟨Z959,Z4508,(R (R Z6975 u70 70) u88 88),Z959⟩,⟨Z1735,(R Z5248 u100 100),Z1735,Z1735⟩,⟨Z2757,(R Z5571 u106 106),Z2757,Z2757⟩,⟨Z3679,(R Z6034 u70 70),Z3679,Z3679⟩⟩,⟨⟨Z1117,(R Z4672 u106 106),(R Z7506 u88 88),Z1117⟩,⟨Z2156,Z5329,Z2156,Z2156⟩,⟨(R Z2996 u106 106),(R Z5647 u120 120),(R Z2996 u106 106),(R Z2996 u106 106)⟩,⟨Z3878,(R Z6248 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R Z6356 u88 88),(R u65 Z25 65)⟩,⟨Z1170,(R Z4712 u120 120),Z7618,Z1170⟩,⟨Z2229,(R Z5353 u100 100),Z2229,Z2229⟩,⟨Z3030,(R (R Z5673 u102 102) u106 106),Z3030,Z3030⟩⟩,⟨⟨Z455,Z4255,Z6556,Z455⟩,⟨(R Z1411 u92 92),Z5116,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5434 u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3235 u64 64),(R (R Z5759 u100 100) u102 102),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z713 80),Z4415,(R Z6770 u68 68),(R u80 Z713 80)⟩,⟨(R u93 Z1532 93),(R Z5199 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2603 113),(R Z5512 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,(R (R Z5865 u112 112) u120 120),Z3500,Z3500⟩⟩,⟨⟨(R u28 Z991 28),Z4547,Z7181,(R u28 Z991 28)⟩,⟨Z1821,(R Z5274 u100 100),Z1821,Z1821⟩,⟨Z2831,Z5592,Z2831,Z2831⟩,⟨Z3760,(R Z6106 u71 71),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4167,(R Z6398 u64 64),(R u1 Z43 1)⟩,⟨Z1219,Z5062,(R Z7673 u88 88),Z1219⟩,⟨Z2248,Z5372,Z2248,Z2248⟩,⟨Z3051,(R (R Z5698 u112 112) u120 120),Z3051,Z3051⟩⟩,⟨⟨(R Z510 u106 106),(R Z4298 u120 120),Z6588,(R Z510 u106 106)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5136,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u49 Z2505 49),Z5452,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z5787 u100 100),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4449 u112 112),(R (R Z6822 u68 68) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5218 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2651,Z5530,Z2651,Z2651⟩,⟨Z3561,(R Z5966 u68 68),Z3561,Z3561⟩⟩,⟨⟨(R u28 Z1007 28),(R (R Z4593 u102 102) u106 106),(R Z7286 u64 64),(R u28 Z1007 28)⟩,⟨(R Z1894 u39 39),(R Z5298 u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2927 113),(R (R Z5610 u100 100) u106 106),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3816,(R (R Z6166 u64 64) u71 71),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4190,Z6444,(R u1 Z103 1)⟩,⟨(R u28 Z1322 28),(R Z5081 u106 106),Z7754,(R u28 Z1322 28)⟩,⟨(R u45 Z2303 45),(R (R Z5399 u106 106) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3089,(R Z5715 u100 100),Z3089,Z3089⟩⟩,⟨⟨Z556,(R Z4332 u100 100),(R Z6651 u64 64),Z556⟩,⟨(R u93 Z1484 93),(R (R Z5160 u102 102) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2522,(R Z5470 u100 100),Z2522,Z2522⟩,⟨Z3351,(R (R Z5811 u102 102) u120 120),Z3351,Z3351⟩⟩,⟨⟨Z925,(R Z4480 u102 102),(R Z6865 u68 68),Z925⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5235,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2714 113),(R (R Z5552 u102 102) u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3639,(R Z6008 u68 68),Z3639,Z3639⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4654 u106 106) u112 112),(R Z7382 u64 64),(R u93 Z1077 93)⟩,⟨(R u103 (R Z2029 u71 71) 103),Z5314,(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2971,(R (R Z5634 u106 106) u120 120),Z2971,Z2971⟩,⟨Z3856,Z6212,Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z267,(R Z4220 u102 102),(R Z6484 u88 88),Z267⟩,⟨(R u28 Z1369 28),Z5099,(R Z7832 u64 64),(R u28 Z1369 28)⟩,⟨(R u109 Z2325 109),Z5417,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3176,(R Z5739 u120 120),Z3176,Z3176⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4373,Z6684,(R u28 (R u12 Z581 12) 28)⟩,⟨Z1500,(R (R Z5183 u112 112) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2555 113),Z5496,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,(R (R Z5848 u106 106) u120 120),Z3454,Z3454⟩⟩,⟨⟨Z968,(R Z4513 u100 100),(R (R Z7021 u64 64) u70 70),Z968⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5254 u120 120),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2782 u120 120),Z5575,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3708,(R Z6050 u70 70),Z3708,Z3708⟩⟩,⟨⟨Z1121,Z4683,Z7532,Z1121⟩,⟨(R Z2161 u46 46),(R Z5335 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3000,Z5651,Z3000,Z3000⟩,⟨Z3882,Z6260,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4143,Z6368,(R u65 Z30 65)⟩,⟨(R (R Z1197 u71 71) u88 88),Z4722,(R Z7643 u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2236,(R Z5359 u120 120),Z2236,Z2236⟩,⟨Z3034,(R Z5677 u102 102),Z3034,Z3034⟩⟩,⟨⟨Z466,Z4265,Z6564,Z466⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5123 u120 120),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z5439 u120 120),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3254,(R (R Z5771 u100 100) u106 106),Z3254,Z3254⟩⟩,⟨⟨(R Z747 u16 16),Z4422,(R Z6793 u68 68),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z5205,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2613 113),(R Z5517 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3506,(R Z5869 u120 120),Z3506,Z3506⟩⟩,⟨⟨Z995,(R (R Z4556 u100 100) u102 102),Z7217,Z995⟩,⟨Z1828,(R Z5279 u102 102),Z1828,Z1828⟩,⟨Z2841,Z5596,Z2841,Z2841⟩,⟨Z3764,(R (R Z6122 u71 71) u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4172 u112 112),Z6410,(R u65 Z70 65)⟩,⟨Z1254,Z5067,(R Z7683 u88 88),Z1254⟩,⟨Z2254,(R (R Z5377 u100 100) u112 112),Z2254,Z2254⟩,⟨Z3060,(R Z5702 u120 120),Z3060,Z3060⟩⟩,⟨⟨(R u12 Z515 12),Z4312,(R Z6598 u64 64),(R u12 Z515 12)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R Z5141 u106 106),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u113 Z2509 113),(R Z5457 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,(R (R Z5799 u102 102) u106 106),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4458,(R Z6839 u68 68),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5222,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2663,(R Z5535 u106 106),Z2663,Z2663⟩,⟨Z3591,(R Z5978 u68 68),Z3591,Z3591⟩⟩,⟨⟨Z1019,(R Z4600 u102 102),Z7323,Z1019⟩,⟨Z1930,Z5302,Z1930,Z1930⟩,⟨Z2946,(R Z5614 u100 100),Z2946,Z2946⟩,⟨Z3826,Z6180,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4202,(R Z6456 u88 88),(R u65 Z130 65)⟩,⟨Z1342,Z5085,Z7779,Z1342⟩,⟨(R u109 Z2313 109),Z5405,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3100 u92 92),(R (R Z5720 u102 102) u112 112),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4342 u106 106),Z6658,(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5164 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),(R (R Z5476 u102 102) u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R Z5815 u102 102),Z3359,Z3359⟩⟩,⟨⟨Z929,Z4492,(R Z6869 u68 68),Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5240 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2737,(R Z5556 u102 102),Z2737,Z2737⟩,⟨Z3649,(R Z6016 u68 68),Z3649,Z3649⟩⟩,⟨⟨Z1095,(R (R Z4660 u106 106) u120 120),(R Z7391 u64 64),Z1095⟩,⟨Z2107,(R Z5318 u102 102),Z2107,Z2107⟩,⟨Z2979,(R Z5639 u120 120),Z2979,Z2979⟩,⟨Z3861,Z6224,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z317,Z4232,(R (R Z6492 u64 64) u88 88),Z317⟩,⟨Z1380,Z5103,(R Z7841 u64 64),Z1380⟩,⟨(R (R (R Z2381 u102 102) u106 106) u112 112),(R Z5421 u100 100),(R (R (R Z2381 u102 102) u106 106) u112 112),(R (R (R Z2381 u102 102) u106 106) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z5743 u112 112) u120 120),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4380,Z6696,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5187 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2575,(R Z5500 u112 112),Z2575,Z2575⟩,⟨Z3460,(R (R Z5853 u112 112) u120 120),Z3460,Z3460⟩⟩,⟨⟨Z972,(R Z4527 u106 106),(R (R Z7106 u64 64) u71 71),Z972⟩,⟨Z1765,(R Z5258 u100 100),Z1765,Z1765⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z5579 u112 112),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3716,(R Z6066 u70 70),Z3716,Z3716⟩⟩,⟨⟨(R Z1143 u88 88),Z4691,Z7559,(R Z1143 u88 88)⟩,⟨Z2198,Z5340,Z2198,Z2198⟩,⟨Z3009,(R Z5656 u106 106),Z3009,Z3009⟩,⟨Z3886,Z6272,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4124,Z6284,(R u1 Z18 1)⟩,⟨Z1148,(R Z4699 u112 112),(R Z7573 u88 88),Z1148⟩,⟨Z2211,Z5346,Z2211,Z2211⟩,⟨Z3020,Z5661,Z3020,Z3020⟩⟩,⟨⟨(R u1 Z408 1),Z4243,Z6542,(R u1 Z408 1)⟩,⟨Z1403,Z5109,Z1403,Z1403⟩,⟨(R u45 Z2394 45),(R Z5427 u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3207,(R Z5748 u120 120),Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4385 u102 102),(R Z6748 u68 68),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5192,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2586 49),(R Z5505 u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,(R Z5858 u120 120),Z3467,Z3467⟩⟩,⟨⟨Z983,(R Z4535 u112 112),(R (R Z7157 u64 64) u71 71),Z983⟩,⟨(R Z1788 u39 39),(R Z5264 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2802,Z5584,Z2802,Z2802⟩,⟨Z3735,(R Z6080 u70 70),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4152 u100 100),Z6382,(R u1 Z36 1)⟩,⟨Z1205,Z4731,(R Z7654 u88 88),Z1205⟩,⟨Z2241,(R Z5364 u102 102),Z2241,Z2241⟩,⟨Z3042,(R Z5691 u106 106),Z3042,Z3042⟩⟩,⟨⟨Z478,(R Z4288 u106 106),Z6574,Z478⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z5128 u100 100),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2493 49),(R Z5444 u100 100),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,(R Z5778 u100 100),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z806 80),(R Z4433 u102 102),(R (R Z6806 u68 68) u88 88),(R u80 Z806 80)⟩,⟨(R u29 Z1557 29),Z5210,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2628,(R Z5522 u100 100),Z2628,Z2628⟩,⟨Z3531,Z5926,Z3531,Z3531⟩⟩,⟨⟨(R u28 Z1000 28),(R (R Z4571 u100 100) u112 112),Z7250,(R u28 Z1000 28)⟩,⟨(R Z1839 u40 40),(R Z5284 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2862 u64 64),Z5602,(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3774,(R Z6146 u71 71),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4180,Z6426,(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z5072,Z7735,(R u93 Z1287 93)⟩,⟨(R u12 Z2261 12),(R Z5384 u102 102),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3073 u64 64),Z5707,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z524,Z4318,Z6636,Z524⟩,⟨(R u29 Z1472 29),Z5146,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2514 113),Z5462,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,(R Z5804 u102 102),Z3327,Z3327⟩⟩,⟨⟨Z907,Z4468,(R (R Z6847 u64 64) u68 68),Z907⟩,⟨(R u93 Z1595 93),(R Z5228 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2678 u100 100),Z5540,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3615,(R Z5992 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z4608 u102 102) u120 120),(R (R Z7342 u64 64) u88 88),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5307 u120 120),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2959,(R (R Z5620 u102 102) u112 112),Z2959,Z2959⟩,⟨Z3843,Z6194,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4208,(R Z6470 u88 88),(R Z164 u8 8)⟩,⟨(R Z1356 u92 92),Z5090,(R Z7790 u64 64),(R Z1356 u92 92)⟩,⟨(R u109 Z2318 109),(R Z5410 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5732 u106 106),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4354 u120 120),Z6668,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1493 93),(R Z5176 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),(R Z5488 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3384,(R Z5841 u106 106),Z3384,Z3384⟩⟩,⟨⟨Z936,(R Z4500 u120 120),(R (R Z6920 u70 70) u88 88),Z936⟩,⟨Z1723,Z5245,Z1723,Z1723⟩,⟨Z2751,(R (R Z5568 u106 106) u120 120),Z2751,Z2751⟩,⟨Z3672,(R (R Z6026 u64 64) u68 68),Z3672,Z3672⟩⟩,⟨⟨Z1108,(R Z4667 u106 106),(R Z7502 u88 88),Z1108⟩,⟨Z2150,Z5326,Z2150,Z2150⟩,⟨(R Z2993 u106 106),(R Z5644 u112 112),(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨Z3875,Z6242,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4133,Z6350,(R u65 Z22 65)⟩,⟨Z1158,(R Z4704 u112 112),Z7598,Z1158⟩,⟨Z2223,Z5350,Z2223,Z2223⟩,⟨Z3026,(R Z5669 u100 100),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z440 65),Z4251,Z6550,(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),Z5113,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2420 109),Z5431,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3232 u64 64),Z5752,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4403 u112 112),(R Z6765 u68 68),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1529 93),Z5196,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2590 49),Z5509,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3493,Z5862,Z3493,Z3493⟩⟩,⟨⟨Z988,(R Z4540 u120 120),Z7175,Z988⟩,⟨(R u103 Z1809 103),(R (R Z5270 u100 100) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2828,(R Z5588 u100 100),Z2828,Z2828⟩,⟨Z3756,(R Z6092 u70 70),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4163 u106 106),Z6392,(R u1 Z40 1)⟩,⟨Z1212,Z5059,(R Z7668 u88 88),Z1212⟩,⟨Z2245,(R Z5369 u120 120),Z2245,Z2245⟩,⟨Z3046,Z5695,Z3046,Z3046⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4294 u112 112),Z6582,(R (R Z507 u76 76) u106 106)⟩,⟨(R u28 Z1426 28),(R Z5133 u112 112),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u49 Z2502 49),(R Z5449 u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3303,(R (R Z5782 u100 100) u112 112),Z3303,Z3303⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4445,(R (R Z6817 u64 64) u68 68),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5215 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2647,(R Z5527 u112 112),Z2647,Z2647⟩,⟨Z3546,(R (R Z5960 u68 68) u71 71),Z3546,Z3546⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4580 u100 100),(R Z7277 u64 64),(R u28 Z1004 28)⟩,⟨Z1871,(R Z5295 u106 106),Z1871,Z1871⟩,⟨Z2893,Z5606,Z2893,Z2893⟩,⟨Z3799,(R Z6156 u71 71),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4186,Z6434,(R u1 Z100 1)⟩,⟨(R u28 Z1309 28),Z5076,Z7751,(R u28 Z1309 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5389 u102 102),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3083,(R (R Z5712 u100 100) u112 112),Z3083,Z3083⟩⟩,⟨⟨Z551,Z4322,Z6648,Z551⟩,⟨(R u29 Z1476 29),(R Z5155 u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2518 113),(R Z5467 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R (R Z5808 u102 102) u112 112),Z3337,Z3337⟩⟩,⟨⟨Z922,Z4472,(R (R Z6855 u64 64) u68 68),Z922⟩,⟨(R u80 Z1648 80),Z5232,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2687 49),(R Z5545 u100 100),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3620,(R Z6002 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z1065,(R Z4620 u102 102),Z7363,Z1065⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5311,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2968,(R Z5624 u102 102),Z2968,Z2968⟩,⟨Z3852,Z6206,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z264,(R Z4213 u100 100),(R Z6478 u88 88),Z264⟩,⟨Z1360,Z5096,(R Z7826 u64 64),Z1360⟩,⟨(R u109 Z2322 109),(R Z5414 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5736 u106 106),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4368,Z6676,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1497 93),Z5180,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),(R Z5493 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,(R (R Z5845 u106 106) u112 112),Z3434,Z3434⟩⟩,⟨⟨Z960,Z4510,(R Z6994 u70 70),Z960⟩,⟨Z1736,(R Z5249 u102 102),Z1736,Z1736⟩,⟨Z2769,(R Z5572 u112 112),Z2769,Z2769⟩,⟨Z3701,(R Z6038 u70 70),Z3701,Z3701⟩⟩,⟨⟨Z1118,(R Z4675 u112 112),(R (R Z7511 u64 64) u88 88),Z1118⟩,⟨(R Z2157 u46 46),(R Z5330 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2997 u106 106),(R Z5648 u120 120),(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨Z3879,Z6253,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,Z6362,(R u65 Z26 65)⟩,⟨Z1187,(R Z4715 u120 120),Z7625,Z1187⟩,⟨Z2230,(R Z5354 u102 102),Z2230,Z2230⟩,⟨Z3031,(R Z5674 u102 102),Z3031,Z3031⟩⟩,⟨⟨Z459,Z4257,Z6558,Z459⟩,⟨Z1412,(R Z5118 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2424 109),(R Z5436 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,(R (R Z5760 u100 100) u102 102),Z3237,Z3237⟩⟩,⟨⟨(R Z722 u70 70),Z4416,(R Z6772 u68 68),(R Z722 u70 70)⟩,⟨(R u93 Z1533 93),Z5202,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2604 113),(R Z5514 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R Z5866 u112 112),Z3501,Z3501⟩⟩,⟨⟨Z992,Z4548,Z7182,Z992⟩,⟨Z1822,(R Z5275 u100 100),Z1822,Z1822⟩,⟨(R u103 Z2832 103),(R Z5593 u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3761,(R Z6114 u71 71),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4168,(R Z6400 u64 64),(R u1 Z44 1)⟩,⟨(R Z1222 u8 8),(R Z5063 u100 100),(R (R Z7677 u64 64) u88 88),(R Z1222 u8 8)⟩,⟨(R u12 Z2249 12),(R (R Z5373 u100 100) u102 102),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3052,(R Z5699 u112 112),Z3052,Z3052⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4302,Z6590,(R (R Z511 u76 76) u106 106)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5137,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2506 113),Z5453,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3315 u112 112) u120 120),(R (R Z5796 u102 102) u106 106),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4450 u112 112),(R (R Z6823 u68 68) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5219,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2652,Z5531,Z2652,Z2652⟩,⟨Z3575,(R Z5968 u68 68),Z3575,Z3575⟩⟩,⟨⟨Z1008,(R (R Z4595 u102 102) u106 106),(R Z7308 u88 88),Z1008⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5299 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2928 113),(R Z5611 u100 100),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3818,(R (R Z6168 u64 64) u71 71),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4194,(R Z6446 u64 64),(R u1 Z104 1)⟩,⟨(R u28 Z1323 28),Z5082,Z7761,(R u28 Z1323 28)⟩,⟨(R u45 Z2305 45),(R Z5400 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3090,(R Z5716 u100 100),Z3090,Z3090⟩⟩,⟨⟨Z557,(R Z4333 u102 102),(R Z6652 u64 64),Z557⟩,⟨(R u93 Z1485 93),(R (R Z5161 u102 102) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2523 49),(R Z5471 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R (R Z5812 u102 102) u120 120),Z3352,Z3352⟩⟩,⟨⟨Z926,(R Z4486 u106 106),(R Z6866 u68 68),Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2720 113),(R Z5553 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3642,(R Z6010 u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4655 u106 106) u112 112),Z7383,(R u93 Z1082 93)⟩,⟨Z2083,Z5315,Z2083,Z2083⟩,⟨Z2972,(R Z5636 u106 106),Z2972,Z2972⟩,⟨Z3857,Z6214,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4227 u106 106),(R Z6486 u88 88),(R Z268 u8 8)⟩,⟨(R u28 Z1370 28),Z5100,Z7833,(R u28 Z1370 28)⟩,⟨(R u109 Z2326 109),Z5418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z5740,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4374,(R Z6688 u64 64),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1501 29),(R Z5184 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2556 113),Z5497,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R (R Z5849 u106 106) u120 120),Z3455,Z3455⟩⟩,⟨⟨Z969,(R Z4515 u100 100),(R Z7022 u70 70),Z969⟩,⟨(R (R Z1761 u100 100) u102 102),Z5255,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),Z5576,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3710,(R Z6052 u70 70),Z3710,Z3710⟩⟩,⟨⟨Z1128,Z4684,Z7547,Z1128⟩,⟨(R Z2162 u46 46),(R Z5336 u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3005,Z5652,Z3005,Z3005⟩,⟨Z3883,Z6266,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,Z6374,(R u65 Z31 65)⟩,⟨(R (R Z1198 u71 71) u88 88),Z4723,(R Z7645 u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2237,Z5360,Z2237,Z2237⟩,⟨Z3035,(R Z5678 u102 102),Z3035,Z3035⟩⟩,⟨⟨(R u12 Z471 12),Z4266,(R Z6565 u64 64),(R u12 Z471 12)⟩,⟨(R u28 Z1417 28),Z5124,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z5440,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3258,(R (R Z5773 u100 100) u106 106),Z3258,Z3258⟩⟩,⟨⟨(R Z748 u16 16),Z4425,(R (R Z6794 u68 68) u88 88),(R Z748 u16 16)⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨(R u113 Z2614 113),Z5518,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3512,(R Z5870 u120 120),Z3512,Z3512⟩⟩,⟨⟨Z996,(R (R Z4563 u100 100) u106 106),(R Z7231 u88 88),Z996⟩,⟨Z1832,(R (R Z5280 u102 102) u112 112),Z1832,Z1832⟩,⟨Z2844,Z5597,Z2844,Z2844⟩,⟨Z3765,(R Z6130 u71 71),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4174 u120 120),Z6412,(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),(R Z5068 u112 112),(R (R Z7684 u64 64) u88 88),(R u29 Z1255 29)⟩,⟨(R u12 Z2255 12),(R (R Z5378 u100 100) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u28 Z3061 28),(R Z5703 u120 120),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u12 Z517 12),Z4313,(R Z6599 u64 64),(R u12 Z517 12)⟩,⟨(R u28 Z1435 28),Z5142,(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u113 Z2510 113),Z5458,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,(R (R Z5800 u102 102) u106 106),Z3319,Z3319⟩⟩,⟨⟨Z883,Z4462,(R Z6841 u68 68),Z883⟩,⟨(R u93 Z1591 93),Z5223,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2669,Z5536,Z2669,Z2669⟩,⟨Z3595,(R Z5980 u68 68),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R Z4602 u102 102) u112 112),(R Z7331 u64 64),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1931,(R (R Z5303 u112 112) u120 120),Z1931,Z1931⟩,⟨Z2947,(R Z5615 u100 100),Z2947,Z2947⟩,⟨Z3827,Z6182,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4203,(R Z6458 u88 88),(R (R Z139 u68 68) u71 71)⟩,⟨Z1350,Z5086,Z7780,Z1350⟩,⟨(R u109 Z2314 109),Z5406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3101 u92 92),(R (R Z5721 u102 102) u120 120),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4349 u112 112),Z6660,(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5172 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),(R (R Z5477 u102 102) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,(R Z5816 u102 102),Z3372,Z3372⟩⟩,⟨⟨Z931,(R Z4493 u112 112),(R Z6876 u68 68),Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5241,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2742,(R Z5557 u102 102),Z2742,Z2742⟩,⟨Z3651,(R Z6018 u68 68),Z3651,Z3651⟩⟩,⟨⟨Z1101,(R Z4662 u106 106),Z7392,Z1101⟩,⟨(R u109 Z2121 109),Z5321,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,Z5640,Z2983,Z2983⟩,⟨Z3866,Z6228,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4235 u112 112),Z6533,(R Z321 u8 8)⟩,⟨Z1386,Z5104,(R Z7842 u64 64),Z1386⟩,⟨Z2382,(R Z5422 u102 102),Z2382,Z2382⟩,⟨Z3195,(R Z5744 u112 112),Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4381 u100 100),(R Z6700 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5188 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2576 49),(R Z5501 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R Z5854 u112 112),Z3462,Z3462⟩⟩,⟨⟨Z979,(R Z4528 u106 106),(R (R Z7111 u71 71) u88 88),Z979⟩,⟨Z1773,(R Z5259 u102 102),Z1773,Z1773⟩,⟨Z2787,(R Z5580 u112 112),Z2787,Z2787⟩,⟨Z3718,(R Z6068 u70 70),Z3718,Z3718⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z4692,(R Z7560 u64 64),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2205,Z5341,Z2205,Z2205⟩,⟨Z3011,Z5657,Z3011,Z3011⟩,⟨Z3922,Z6274,Z3922,Z3922⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40149 ok40149)
