import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s36732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641205973) (lf 1044949471014486096) (lf 57349)) (node (lf 15101075613) (lf 3375457) (lf 15101075613) (lf 15101075613)) (node (lf 8523341879) (lf 1144031966183538774) (lf 8523341879) (lf 8523341879)) (node (lf 66526963769417) (lf 7527172400960118521908) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 13355901063) (lf 66527500640313) (lf 8707610875103090622472) (lf 13355901063)) (node (lf 11068532857727317475340) (lf 900799095143686160) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166964805) (lf 9372080975723843518480) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523620447) (lf 9298167937122211463254) (lf 8523620447) (lf 8523620447))) (node (node (lf 9731956875) (lf 3293443) (lf 6125057704176870785044) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 783715955829489692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827939109294114947140) (lf 117659958689846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547813) (lf 1062934733606715404) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3473717) (lf 7969930289725995352120) (lf 117110136348821)) (node (lf 4362543159) (lf 954863182198366262) (lf 4362543159) (lf 4362543159)) (node (lf 64327403610181) (lf 9371954881531346681884) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980484301) (lf 936838887815544859) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1204359) (lf 69826975260759) (lf 1130533264412213352) (lf 1204359)) (node (lf 1351717) (lf 3260781) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 1144052852273938499) (lf 12953575609) (lf 12953575609)) (node (lf 1117015867454570708) (lf 7527172407557188288576) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 109960827576452) (lf 1121530463204868280) (lf 8560181037701221892104) (lf 109960827576452)) (node (lf 1433647) (lf 13087506460) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 95668115193886) (lf 48933703852041) (lf 48933703852041)) (node (lf 6510288977) (lf 698140414741495816) (lf 6510288977) (lf 6510288977))) (node (node (lf 44531361898505) (lf 3162383) (lf 9076861015148939018260) (lf 44531361898505)) (node (lf 103915996881045) (lf 810734798842003486) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707854109071898132620) (lf 123158724870216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257831) (lf 1130531059349127182) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532435) (lf 3522881) (lf 8707836088069808390212) (lf 118208171532435)) (node (lf 499755) (lf 1008911876090257472) (lf 499755) (lf 499755)) (node (lf 134704470204565) (lf 9298122870339612098590) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040943791) (lf 1044926383417786406) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630683653) (lf 136905775308983) (lf 6789032397843495747592) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 3162487) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 139647641436176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827019) (lf 9298167925027583557696) (lf 1827019) (lf 1827019))) (node (node (lf 42333143965709) (lf 1139548161054703804) (lf 9076842994153359736840) (lf 42333143965709)) (node (lf 96218744414351) (lf 13087801408) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 109962706092076) (lf 114912455598217) (lf 114912455598217)) (node (lf 942115) (lf 1130517864806744072) (lf 942115) (lf 942115))) (node (node (lf 114908697043081) (lf 3326231) (lf 9002758795676143108132) (lf 114908697043081)) (node (lf 65424633159703) (lf 783720904101576748) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 136353804124246) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712016101) (lf 1130522263658627092) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302683) (lf 3375437) (lf 9003074066341757288518) (lf 1302683)) (node (lf 2056371) (lf 1117002671837872200) (lf 2056371) (lf 2056371)) (node (lf 103367511432038939215151174) (lf 9150548925446248644652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941737) (lf 1130531062167699512) (lf 1941737) (lf 1941737)))) (node (node (node (lf 2617319431) (lf 66528440393785) (lf 7674521149379438624776) (lf 2617319431)) (node (lf 7046897701) (lf 3408255) (lf 7046897701) (lf 7046897701)) (node (lf 12027664485213765386246) (lf 7379562399781945344016) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6241820701) (lf 9372081006510169096264) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479093893) (lf 8523849793) (lf 7674728317161321299980) (lf 112710479093893)) (node (lf 7717953587) (lf 16643981347) (lf 7717953587) (lf 7717953587)) (node (lf 5167996939) (lf 136351119769646) (lf 5167996939) (lf 5167996939)) (node (lf 1876069) (lf 698139315498287116) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3260711) (lf 9076861023945032040484) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 864786796906020910) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556937) (lf 7822230220953321111580) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792429645) (lf 1130511268676403222) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 34636696838159) (lf 3408215) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559221) (lf 1144026468625399884) (lf 12953559221) (lf 12953559221)) (node (lf 135804116066455) (lf 9371846805035894243374) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305913909) (lf 1130534361507938372) (lf 66528305913909) (lf 66528305913909))))) (node (node (node (node (lf 155655) (lf 139104664461493) (lf 1130534362313244752) (lf 155655)) (node (lf 123158188507292) (lf 3514795) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575607) (lf 1135030262339436640) (lf 12953575607) (lf 12953575607)) (node (lf 12691900407449987481672) (lf 9150539922645040398388) (lf 12691900407449987481672) (lf 12691900407449987481672))) (node (node (lf 1140924423) (lf 136905775456473) (lf 7674674271766769500168) (lf 1140924423)) (node (lf 11611234469) (lf 963849490866397200) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874311) (lf 98966515908636) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523603999) (lf 9372081014206750490710) (lf 8523603999) (lf 8523603999))) (node (node (lf 11745239183) (lf 3449251) (lf 6789149498030877360148) (lf 11745239183)) (node (lf 101716973740197) (lf 918823944650850332) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827939107644646129676) (lf 139650191573046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986815079) (lf 1130538755796418572) (lf 7986815079) (lf 7986815079))) (node (node (lf 954862087519248530) (lf 3522871) (lf 7674737355146901635140) (lf 954862087519248530)) (node (lf 66524816023605) (lf 1135007172595253302) (lf 66524816023605) (lf 66524816023605)) (node (lf 102762974726248130400632900) (lf 7527055295275178770462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127590573) (lf 972867689868099620) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1335435) (lf 113039213253971786519593014) (lf 1108013062084804712) (lf 1335435)) (node (lf 125906229502117) (lf 3244399) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581241) (lf 94567664025616) (lf 1581241) (lf 1581241)) (node (lf 761939) (lf 7822338327135587500096) (lf 761939) (lf 761939))) (node (node (lf 5033287691) (lf 2072827) (lf 9076689871766028861448) (lf 5033287691)) (node (lf 61026049777679) (lf 11543273516) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 109961766567966) (lf 114912455614661) (lf 114912455614661)) (node (lf 15101305041) (lf 747682759421771784) (lf 15101305041) (lf 15101305041))) (node (node (lf 1225023080250851336) (lf 3408145) (lf 7674728322658879438870) (lf 1225023080250851336)) (node (lf 9002857885867424759972) (lf 900827138461597726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027382927) (lf 116561923440716) (lf 14027382927) (lf 14027382927)) (node (lf 16577781959) (lf 698140415546802196) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782210711) (lf 3227973) (lf 9076861041537218084932) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 1135012670153392192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9002984002601856041108) (lf 9372062969021915398174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089199) (lf 1130534359494672422) (lf 2089199) (lf 2089199)))) (node (node (node (lf 11074084997) (lf 140204310323383) (lf 6789041405042750504968) (lf 11074084997)) (node (lf 819750800901554310) (lf 3277175) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747322053) (lf 7822122127965194256400) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056403) (lf 9372081002112122585152) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 2089087) (lf 7231790286609372577804) (lf 81000834017446539126980612)) (node (lf 12953444525) (lf 13423370312) (lf 12953444525) (lf 12953444525)) (node (lf 128107668971721) (lf 123156845821996) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990885) (lf 1044920334828765192) (lf 1990885) (lf 1990885))) (node (node (lf 1187977) (lf 3473693) (lf 7969876235535350530084) (lf 1187977)) (node (lf 93696104703966975552176150) (lf 900827139401121836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1513254010118275088) (lf 138553498501216) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1117020816129425608) (lf 1130533258775068692) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10478020865789331144716) (lf 3490125) (lf 9076770976141740277840) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 1144024269602144328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441748167) (lf 9298276000423524368428) (lf 119311441748167) (lf 119311441748167)) (node (lf 1990771) (lf 1130534360702631992) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764852231) (lf 66528440295513) (lf 7305649318299359805448) (lf 4764852231)) (node (lf 1333122668064702472) (lf 9664225296) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 14430052551) (lf 9150449830861283524624) (lf 14430052551) (lf 14430052551)) (node (lf 15101305045) (lf 9298113888429124780108) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046280383705464964) (lf 8389599329) (lf 9076734909961325903884) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 16912449571) (lf 12282388627) (lf 12282388627)) (node (lf 1925323) (lf 105565196386356) (lf 1925323) (lf 1925323)) (node (lf 7852630117) (lf 1130493675819008012) (lf 7852630117) (lf 7852630117))) (node (node (lf 29139004465157) (lf 3506473) (lf 7674737338654227218470) (lf 29139004465157)) (node (lf 135802505322647) (lf 1008913530592428078) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027432081) (lf 9150449837458353291292) (lf 14027432081) (lf 14027432081)) (node (lf 13429788191944845590572) (lf 1044920335768289302) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546511) (lf 3178841) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 1117009268907638868) (lf 12685058205) (lf 12685058205)) (node (lf 9076770979996205891734) (lf 8265105211006091182126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 112434676557187077582258228) (lf 1107993270875504708) (lf 112434676557187077582258228) (lf 112434676557187077582258228))))) (node (node (node (node (lf 548883) (lf 9298276040563618513076) (lf 1130531064315183192) (lf 548883)) (node (lf 303139) (lf 3309923) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 1144037463741677664) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509769) (lf 9372080995515052818484) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9740205138888510980100) (lf 136905641238713) (lf 7969876220142187741192) (lf 9740205138888510980100)) (node (lf 12684992677) (lf 1116999919636250640) (lf 12684992677) (lf 12684992677)) (node (lf 57729259986953) (lf 112160655638556) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321375) (lf 9372081032898448162936) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911367) (lf 3178761) (lf 7674674278363839266836) (lf 96217938911367)) (node (lf 134702322573477) (lf 1008895937198424092) (lf 134702322573477) (lf 134702322573477)) (node (lf 130306155323589) (lf 117660629778496) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927751) (lf 882790748645785614) (lf 7449927751) (lf 7449927751))) (node (node (lf 1237015) (lf 3473723) (lf 9002902928456405270596) (lf 1237015)) (node (lf 136901614297269) (lf 900827140743299136) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311307530437) (lf 7896071241543333707806) (lf 119311307530437) (lf 119311307530437)) (node (lf 1648386740300103782) (lf 828753601303609382) (lf 1648386740300103782) (lf 1648386740300103782)))) (node (node (node (lf 7158066364012550996100) (lf 140204444672243) (lf 1099008061853302892) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 3342703) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 105562780467216) (lf 680003) (lf 680003)) (node (lf 614427) (lf 9150539929242110165056) (lf 614427) (lf 614427))) (node (node (lf 13624270987) (lf 2072701) (lf 8781587002582412951560) (lf 13624270987)) (node (lf 11745452199) (lf 11677491246) (lf 11745452199) (lf 11745452199)) (node (lf 119311039013063) (lf 123155906297886) (lf 119311039013063) (lf 119311039013063)) (node (lf 876645) (lf 882780298318929928) (lf 876645) (lf 876645))) (node (node (lf 9731956877) (lf 3195157) (lf 8560226081394077073430) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 963857187447791646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040648847) (lf 138552156323916) (lf 16040648847) (lf 16040648847)) (node (lf 1908841) (lf 747682760227078164) (lf 1908841) (lf 1908841))) (node (node (lf 963870386419851410) (lf 3162439) (lf 9002947965552190685254) (lf 963870386419851410)) (node (lf 1548443) (lf 1144019866924638272) (lf 1548443) (lf 1548443)) (node (lf 48934106587159) (lf 8264961094718503436332) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114718439) (lf 882806692436803640) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 13221601413) (lf 9372063017957968232630) (lf 7231790284410349322248) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 3187075) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 7084261372214724771856) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224371956932425629850) (lf 9150539933640156676168) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95118293049483) (lf 115457101795695841518534718) (lf 7674584201973245181964) (lf 95118293049483)) (node (lf 1433745) (lf 14227767331) (lf 1433745) (lf 1433745)) (node (lf 8560262142083443769540) (lf 98967723868206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3408159) (lf 8560226089090658467876) (lf 1204243)) (node (lf 135802102669491) (lf 963864884028997667) (lf 135802102669491) (lf 135802102669491)) (node (lf 1712333) (lf 139654889193596) (lf 1712333) (lf 1712333)) (node (lf 16040960235) (lf 1107970730417373204) (lf 16040960235) (lf 16040960235))) (node (node (lf 85837127663780156267462668) (lf 3244369) (lf 9076843033735778336848) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1008918477656555596) (lf 4362575901) (lf 4362575901)) (node (lf 135804653084887) (lf 8264961095818015064110) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662515) (lf 1130517868833275972) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9597689991) (lf 8121131097) (lf 8707601867903835865096) (lf 9597689991)) (node (lf 11611234443) (lf 878287698908119056) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 9150485859658302554128) (lf 118210990497927) (lf 118210990497927)) (node (lf 14832804045) (lf 9371909871923351961676) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 1729451534465302624) (lf 6789140487533087719438) (lf 1171471)) (node (lf 31339638579237) (lf 17046683683) (lf 31339638579237) (lf 31339638579237)) (node (lf 59928820162635) (lf 117659824472116) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906709733) (lf 1130511268005314572) (lf 15906709733) (lf 15906709733))) (node (node (lf 10182981059645553156114) (lf 3457325) (lf 8707908129171172032550) (lf 10182981059645553156114)) (node (lf 9076653869361651925142) (lf 864790095440904244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167571) (lf 7822338307344378200092) (lf 5839167571) (lf 5839167571)) (node (lf 16980484331) (lf 1098963531296833558) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671595665) (lf 3342681) (lf 10671595665) (lf 10671595665)) (node (lf 16980091037) (lf 1008923975214694486) (lf 16980091037) (lf 16980091037)) (node (lf 53332287348821) (lf 9371954891426951331886) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320661) (lf 1130531063107223622) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 1204357) (lf 2023543) (lf 1098997066737025112) (lf 1204357)) (node (lf 1351843) (lf 3228009) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 1144050655733727352) (lf 17114325167) (lf 17114325167)) (node (lf 136904298930389) (lf 9150548930943806783542) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 900799099506311300) (lf 1121531563521933496) (lf 9002893888271801679880) (lf 900799099506311300)) (node (lf 15906218125) (lf 1143993478645571600) (lf 15906218125) (lf 15906218125)) (node (lf 57730333745221) (lf 136349911810076) (lf 57730333745221) (lf 57730333745221)) (node (lf 2089183) (lf 698136016694919176) (lf 2089183) (lf 2089183))) (node (node (lf 6420178585566483398790) (lf 3293449) (lf 7674728321559367811092) (lf 6420178585566483398790)) (node (lf 134702859493557) (lf 1144003926019784732) (lf 134702859493557) (lf 134702859493557)) (node (lf 130305886822541) (lf 139650862661696) (lf 130305886822541) (lf 130305886822541)) (node (lf 6912794663) (lf 1130517865209397262) (lf 6912794663) (lf 6912794663))) (node (node (lf 10256777031044682629126) (lf 3375425) (lf 8781587035567761784900) (lf 10256777031044682629126)) (node (lf 1116998273120780468) (lf 954868679756505152) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510599237781) (lf 8265042151815214858270) (lf 121510599237781) (lf 121510599237781)) (node (lf 1648386740300070958) (lf 1130512369261789222) (lf 1648386740300070958) (lf 1648386740300070958)))) (node (node (node (lf 2483101701) (lf 140204444672215) (lf 1130537662861443182) (lf 2483101701)) (node (lf 3691372583) (lf 3228021) (lf 3691372583) (lf 3691372583)) (node (lf 1728707) (lf 117657408552976) (lf 1728707) (lf 1728707)) (node (lf 1810635) (lf 9150548936441364922432) (lf 1810635) (lf 1810635))) (node (node (lf 24740152582155) (lf 68727329366077) (lf 8707836055084459556872) (lf 24740152582155)) (node (lf 11745419407) (lf 12214362166) (lf 11745419407) (lf 11745419407)) (node (lf 119310502125705) (lf 95669054717996) (lf 119310502125705) (lf 119310502125705)) (node (lf 876647) (lf 1130512367248523272) (lf 876647) (lf 876647))) (node (node (lf 1187983) (lf 3162391) (lf 7674593222366639472676) (lf 1187983)) (node (lf 65424767508519) (lf 1134996726899245086) (lf 65424767508519) (lf 65424767508519)) (node (lf 1071978771065159822) (lf 136353669906516) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13282196222757368004680) (lf 882790749048438804) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1269787) (lf 3293511) (lf 8707908146763358076998) (lf 1269787)) (node (lf 1564827) (lf 918844288233209928) (lf 1564827) (lf 1564827)) (node (lf 65426915254295) (lf 7822320301741961707564) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040927441) (lf 1130517868027969592) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 7231862348606289805445) (lf 2039929) (lf 8559955857719852957704) (lf 7231862348606289805445)) (node (lf 3825524745) (lf 3473789) (lf 3825524745) (lf 3825524745)) (node (lf 8412670170696942895236) (lf 7379508356586416799760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389402717) (lf 9371909869724328706120) (lf 8389402717) (lf 8389402717))) (node (node (lf 95118293082253) (lf 1148555359906676926) (lf 7674593209172499939340) (lf 95118293082253)) (node (lf 105564794618000) (lf 14362001475) (lf 105564794618000) (lf 105564794618000)) (node (lf 8560262142083443769480) (lf 112161863598126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925283) (lf 1107970729612066824) (lf 1925283) (lf 1925283))) (node (node (lf 12013707411) (lf 3522847) (lf 9076734923155465437220) (lf 12013707411)) (node (lf 101717107859607) (lf 1144008874291871788) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 9150359765465805717532) (lf 14027399313) (lf 14027399313)) (node (lf 9224444023324234301610) (lf 1130494776001740822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14832345229) (lf 3424597) (lf 9076861061328427384936) (lf 14832345229)) (node (lf 8389107765) (lf 1135019264605519939) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415255) (lf 9298023799943902789678) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1044942876092203076) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 66528305946681) (lf 7305658325498614562824) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 864780748316999696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503777927) (lf 9150593946049359642640) (lf 15503777927) (lf 15503777927)) (node (lf 14832738461) (lf 9372062994310682837068) (lf 14832738461) (lf 14832738461))) (node (node (lf 25840603750411) (lf 3195139) (lf 7674674275065304383502) (lf 25840603750411)) (node (lf 64325255864357) (lf 711654507528044572) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388872717) (lf 139650057355316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443613413) (lf 972862741059141644) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 3506479) (lf 7674728341350577111096) (lf 117108525670547)) (node (lf 1515577) (lf 1008905283517022260) (lf 1515577) (lf 1515577)) (node (lf 16309215443) (lf 7896161312436369653788) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639725) (lf 828752501791981604) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15100797073) (lf 3473755) (lf 15100797073) (lf 15100797073)) (node (lf 4362592287) (lf 1135024764781297750) (lf 4362592287) (lf 4362592287)) (node (lf 66526963769431) (lf 7822239241346715402292) (lf 66526963769431) (lf 66526963769431)) (node (lf 134706483601589) (lf 1130537660177088582) (lf 134706483601589) (lf 134706483601589)))))) (node (node (node (node (node (lf 90117) (lf 136905641205941) (lf 1130531063778312272) (lf 90117)) (node (lf 15101075601) (lf 3408225) (lf 15101075601) (lf 15101075601)) (node (lf 4228243487) (lf 1117015863829921888) (lf 4228243487) (lf 4228243487)) (node (lf 103972048137830297584173128) (lf 9371846808334429126708) (lf 103972048137830297584173128) (lf 103972048137830297584173128))) (node (node (lf 13356032135) (lf 136905775554793) (lf 9002758780282980319240) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 900827137522073616) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 86871887822876) (lf 57729259987013) (lf 57729259987013)) (node (lf 6510338079) (lf 9371954913417183887446) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731956871) (lf 3318163) (lf 7674584206371291693076) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 819740898585133084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344237589254090412032012) (lf 123157516910646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15369543845) (lf 1130533258238197772) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3359031) (lf 8560226100085774745656) (lf 117110136283269)) (node (lf 66524816023607) (lf 1008906383028650038) (lf 66524816023607) (lf 66524816023607)) (node (lf 48933972254741) (lf 8264916051025648255006) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980484269) (lf 936838892849070116) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1335431) (lf 69826975162455) (lf 1130534363923857512) (lf 1335431)) (node (lf 3557138469) (lf 3309933) (lf 3557138469) (lf 3557138469)) (node (lf 1581247) (lf 1144052856904466556) (lf 1581247) (lf 1581247)) (node (lf 1117012018962530504) (lf 9150485886046581620800) (lf 1117012018962530504) (lf 1117012018962530504))) (node (node (lf 1138699) (lf 2056315) (lf 8707754990291166740488) (lf 1138699)) (node (lf 25841409253391) (lf 10940039198) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 98966650126366) (lf 57729796874249) (lf 57729796874249)) (node (lf 12986944728738600517712) (lf 1130485978969063432) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361882121) (lf 3244303) (lf 7674584207470803320854) (lf 44531361882121)) (node (lf 134702859460773) (lf 864780749256523806) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707854107422429315212) (lf 136352864600136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577847527) (lf 1062934733740933134) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145171) (lf 3547567) (lf 8707908145663846449220) (lf 118209782145171)) (node (lf 516147) (lf 1116998271643877440) (lf 516147) (lf 516147)) (node (lf 9003002018649834406084) (lf 9371909846634584522782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718439) (lf 1130531060959739942) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630814725) (lf 140204310421719) (lf 7674476113383164837896) (lf 4630814725)) (node (lf 100617059360903) (lf 3211639) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 7084252365015470014480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056415) (lf 9371954901322555981888) (lf 2056415) (lf 2056415))) (node (node (lf 42334217707533) (lf 1139548161054572732) (lf 9076861008551869251592) (lf 42334217707533)) (node (lf 131403384971431) (lf 13422362659) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906181) (lf 112161729380396) (lf 128107668906181) (lf 128107668906181)) (node (lf 106994141370981130044981282) (lf 972862740790706184) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187981) (lf 3375389) (lf 7674674287159932289060) (lf 1187981)) (node (lf 93694038668630720082395158) (lf 810742495423397932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535388905489) (lf 138552827412566) (lf 44535388905489) (lf 44535388905489)) (node (lf 15638241481) (lf 1044920335634071572) (lf 15638241481) (lf 15638241481))) (node (node (lf 1269907) (lf 3391821) (lf 9076861042636729712710) (lf 1269907)) (node (lf 1400987) (lf 1135017065582231619) (lf 1400987) (lf 1400987)) (node (lf 103366625961301253300994070) (lf 9371909854331165917228) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1941713) (lf 1062950677531951160) (lf 1941713) (lf 1941713)))) (node (node (node (lf 4764803079) (lf 8121147497) (lf 8559964864919107715080) (lf 4764803079)) (node (lf 7046733833) (lf 3506559) (lf 7046733833) (lf 7046733833)) (node (lf 12027736542807803314182) (lf 7527136352371890192400) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8389369933) (lf 7896161338824648720460) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552966797) (lf 8523817057) (lf 8707754992490189996044) (lf 112711552966797)) (node (lf 12282405043) (lf 16644333688) (lf 12282405043) (lf 12282405043)) (node (lf 1679563) (lf 138550143057966) (lf 1679563) (lf 1679563)) (node (lf 7315726437) (lf 1130484879725854732) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3309863) (lf 7674674288259443916838) (lf 1220629)) (node (lf 135801968418967) (lf 864786790463569966) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027432137) (lf 7896017197248293535772) (lf 14027432137) (lf 14027432137)) (node (lf 68726792429613) (lf 1130517865746268182) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10551816850382935736334) (lf 3424599) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 963886874261880867) (lf 12953559197) (lf 12953559197)) (node (lf 9076798002144061571270) (lf 8265060175009817395246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329169461) (lf 1098986071620747332) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 548871) (lf 139104664330421) (lf 1130537660848177232) (lf 548871)) (node (lf 1008911880251736208) (lf 3162467) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12953575599) (lf 1135030259721961539) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509781) (lf 9150593965840568942644) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 4899020807) (lf 136905775456441) (lf 8560117987306438590472) (lf 4899020807)) (node (lf 11611234445) (lf 1008895936393117712) (lf 11611234445) (lf 11611234445)) (node (lf 44535120453641) (lf 100066027552796) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101321431) (lf 9298276029010826690656) (lf 15101321431) (lf 15101321431))) (node (node (lf 96217938911371) (lf 3482023) (lf 7969741118750436147220) (lf 96217938911371)) (node (lf 101716973740181) (lf 918820090991370268) (lf 101716973740181) (lf 101716973740181)) (node (lf 100344827939109294114897932) (lf 109964048269376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274567) (lf 698139315632504846) (lf 7047274567) (lf 7047274567))) (node (node (lf 954862087049461892) (lf 3359035) (lf 7969885260326791331908) (lf 954862087049461892)) (node (lf 8120639541) (lf 1135007169977540662) (lf 8120639541) (lf 8120639541)) (node (lf 102762089264516544363790356) (lf 8264925058224903012382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127393965) (lf 1044925283906158628) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1597579) (lf 113039213253971786519461942) (lf 1130538761970434152) (lf 1597579)) (node (lf 125906229436549) (lf 3260783) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 95667175669776) (lf 565315) (lf 565315)) (node (lf 761931) (lf 9150503900445091135552) (lf 761931) (lf 761931))) (node (node (lf 9597722763) (lf 2089211) (lf 7969930263337716285448) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 13087637548) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119310502125765) (lf 112160789856286) (lf 119310502125765) (lf 119310502125765)) (node (lf 15101272273) (lf 1130494775062216712) (lf 15101272273) (lf 15101272273))) (node (node (lf 1225023080250834952) (lf 3457297) (lf 8560172038198548529174) (lf 1225023080250834952)) (node (lf 9002857885867424759956) (lf 918821190502998046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040681671) (lf 117661435084876) (lf 16040681671) (lf 16040681671)) (node (lf 16577781927) (lf 1130485979774369812) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145159) (lf 3260741) (lf 7969930297422576746566) (lf 118209782145159)) (node (lf 1564861) (lf 1135012667535679552) (lf 1564861) (lf 1564861)) (node (lf 9003002017000365523092) (lf 9372080983420424912926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114718383) (lf 1098969578946330662) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13221568645) (lf 140204310192311) (lf 8559928836122088685576) (lf 13221568645)) (node (lf 1035927981531652258) (lf 3309943) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840344261) (lf 9150287701274697891856) (lf 125907840344261) (lf 125907840344261)) (node (lf 1728667) (lf 7822338331533634011208) (lf 1728667) (lf 1728667))) (node (node (lf 81000834017453136196747268) (lf 8523800687) (lf 7674512144379207122956) (lf 81000834017453136196747268)) (node (lf 11745468561) (lf 13691543628) (lf 11745468561) (lf 11745468561)) (node (lf 119311039013001) (lf 136350985551916) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876163) (lf 1044909888595886088) (lf 1876163) (lf 1876163))) (node (node (lf 14026940553) (lf 3490077) (lf 7674737337554715590692) (lf 14026940553)) (node (lf 93696104730989123407757334) (lf 918828892922937388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1513262256791060496) (lf 139653010145376) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1925227) (lf 1130534358286712852) (lf 1925227) (lf 1925227))) (node (node (lf 10478164980977407000588) (lf 3539277) (lf 8707908152260916215888) (lf 10478164980977407000588)) (node (lf 1548349) (lf 954875276826345507) (lf 1548349) (lf 1548349)) (node (lf 135804250415315) (lf 9372062976718496792620) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913395) (lf 1130537659237564472) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617434119) (lf 66528440295481) (lf 7674584199774221926408) (lf 2617434119)) (node (lf 1400875) (lf 13087408144) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 9298023783451228373008) (lf 15503794375) (lf 15503794375)) (node (lf 15101305037) (lf 9371900864724097204300) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980976582794) (lf 8389599297) (lf 9076861010750892507148) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 16912769148) (lf 16308953267) (lf 16308953267)) (node (lf 1663115) (lf 109963242962996) (lf 1663115) (lf 1663115)) (node (lf 7315693637) (lf 1130494775330652172) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801187861) (lf 3522857) (lf 8560181054193896308774) (lf 46732801187861)) (node (lf 135801968320663) (lf 1135002774548742190) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206729) (lf 9298023790048298139676) (lf 15101206729) (lf 15101206729)) (node (lf 13429720636300764741676) (lf 1130531059885998102) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14966579351) (lf 3211609) (lf 14966579351) (lf 14966579351)) (node (lf 16980091061) (lf 1135023662652096579) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061472918) (lf 9150548926545760272430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 112434528969722038816768052) (lf 1130538759554515012) (lf 112434528969722038816768052) (lf 112434528969722038816768052))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298276040563618382004) (lf 1062968269717995608) (lf 77978150488493595035746308)) (node (lf 319523) (lf 3342691) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 1135043456478969976) (lf 12819292319) (lf 12819292319)) (node (lf 136904298930391) (lf 7896107283534492270646) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 110510650499207) (lf 136905641107641) (lf 8560172030501967134728) (lf 110510650499207)) (node (lf 11611185293) (lf 1134996725959720976) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852101) (lf 116558702215196) (lf 48933703852101) (lf 48933703852101)) (node (lf 1827031) (lf 138002668584987) (lf 1827031) (lf 1827031))) (node (node (lf 10671480967) (lf 3211529) (lf 8560117993903508357140) (lf 10671480967)) (node (lf 134702322573461) (lf 1116978477548462108) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724033677) (lf 123158187999296) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927719) (lf 1130511268139532302) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650327059) (lf 3506491) (lf 7969930296323065118788) (lf 30238650327059)) (node (lf 136902151184567) (lf 918839888039215168) (lf 136902151184567) (lf 136902151184567)) (node (lf 134704738771155) (lf 9150449838557864919070) (lf 134704738771155) (lf 134704738771155)) (node (lf 13503584176538450182190) (lf 1130504672680280102) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1089541) (lf 136905775538391) (lf 1130537662727225452) (lf 1089541)) (node (lf 1026919682161262724) (lf 3482023) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 109960827043856) (lf 1614019) (lf 1614019)) (node (lf 104576584825608356753915930) (lf 9298113881832055013440) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624500363) (lf 8389566573) (lf 9002947931467330224136) (lf 13624500363)) (node (lf 11745452175) (lf 12080930868) (lf 11745452175) (lf 11745452175)) (node (lf 128107132035271) (lf 136350046027806) (lf 128107132035271) (lf 128107132035271)) (node (lf 942181) (lf 882790748243132424) (lf 942181) (lf 942181))) (node (node (lf 9731956873) (lf 3277077) (lf 9076861016248450646038) (lf 9731956873)) (node (lf 1499191) (lf 1008895937332641822) (lf 1499191) (lf 1499191)) (node (lf 1071978771065159878) (lf 139651667968076) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7047274569) (lf 1130494775867523092) (lf 7047274569) (lf 7047274569))) (node (node (lf 963870385950048390) (lf 3211591) (lf 9076734941847163109446) (lf 963870385950048390)) (node (lf 2056381) (lf 1144021520621748288) (lf 2056381) (lf 2056381)) (node (lf 52232775720983) (lf 8265006130714777223212) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718383) (lf 1130511270958104632) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 11074183301) (lf 9150697582724241866934) (lf 7305577260705321746440) (lf 11074183301)) (node (lf 3825524773) (lf 3219847) (lf 3825524773) (lf 3825524773)) (node (lf 8412670172896167502018) (lf 9371657637358869921808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810525) (lf 9298113886230101524552) (lf 1810525) (lf 1810525))) (node (node (lf 112710479093899) (lf 1148555360443678942) (lf 8707601870102859120652) (lf 112710479093899)) (node (lf 1581229) (lf 14228414548) (lf 1581229) (lf 1581229)) (node (lf 7969930299079227113608) (lf 100067235512366) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892547) (lf 1130534357481406472) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3440927) (lf 8707800041680603316260) (lf 1543675923)) (node (lf 105015777091751) (lf 1008900885470511148) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027432081) (lf 8264852999531353325596) (lf 14027432081) (lf 14027432081)) (node (lf 15906726091) (lf 1130538756333289492) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537312397) (lf 3342673) (lf 9076861048134287851600) (lf 10537312397)) (node (lf 8389140541) (lf 1008918473160097859) (lf 8389140541) (lf 8389140541)) (node (lf 122610110881943) (lf 9371765740242601426990) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880275) (lf 972885282054144068) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10134560903) (lf 8121131065) (lf 9002749773083725561864) (lf 10134560903)) (node (lf 15772000427) (lf 711647910458277904) (lf 15772000427) (lf 15772000427)) (node (lf 127007083520135) (lf 9298059812248247402512) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980353237) (lf 9150593979034708475980) (lf 16980353237) (lf 16980353237))) (node (node (lf 17043571204107) (lf 1729451534196670528) (lf 7674584203072756809742) (lf 17043571204107)) (node (lf 31339638579221) (lf 17046986878) (lf 31339638579221) (lf 31339638579221)) (node (lf 59928551710789) (lf 123157382692916) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443580645) (lf 1130512367516958732) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182981059645083369476) (lf 3506477) (lf 9003056034351061729318) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 918833285130903604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150867) (lf 7896125283639350624284) (lf 14430150867) (lf 14430150867)) (node (lf 15906726093) (lf 1130537656955863062) (lf 15906726093) (lf 15906726093))) (node (node (lf 12953313437) (lf 3359067) (lf 12953313437) (lf 12953313437)) (node (lf 1564735) (lf 1008923970718318659) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 9298276001523035996206) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641320629) (lf 1062958374113345606) (lf 136905641320629) (lf 136905641320629))))) (node (node (node (node (lf 1335429) (lf 69827109511255) (lf 1130537661385048152) (lf 1335429)) (node (lf 1368227) (lf 3309929) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 1144050653250650179) (lf 17114325151) (lf 17114325151)) (node (lf 136903762026697) (lf 9371909859828724056118) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 900799099506311300) (lf 1121531563521802424) (lf 9076680864566774104072) (lf 900799099506311300)) (node (lf 103915460010125) (lf 1144021517400522768) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 138548935098396) (lf 48933166948361) (lf 48933166948361)) (node (lf 1826975) (lf 1130481580922486792) (lf 1826975) (lf 1826975))) (node (node (lf 1187857) (lf 3326217) (lf 7674737328758622568468) (lf 1187857)) (node (lf 101716973625493) (lf 1144000075715338268) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898132676) (lf 112163608428616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927463) (lf 972862741193359374) (lf 16040927463) (lf 16040927463))) (node (node (lf 10256777044238822162438) (lf 3408193) (lf 9002947964452679057476) (lf 10256777044238822162438)) (node (lf 136351858475188) (lf 963875884313002048) (lf 136351858475188) (lf 136351858475188)) (node (lf 134704738771141) (lf 8265060166213724373022) (lf 134704738771141) (lf 134704738771141)) (node (lf 13503584176538450182190) (lf 1130517866820010022) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 4630585349) (lf 140204444672183) (lf 1130538762373087342) (lf 4630585349)) (node (lf 3154436103) (lf 3277173) (lf 3154436103) (lf 3154436103)) (node (lf 1613893) (lf 123154966773776) (lf 1613893) (lf 1613893)) (node (lf 2056413) (lf 9298122889031309770816) (lf 2056413) (lf 2056413))) (node (node (lf 42333143932939) (lf 114852565098911132447113276) (lf 8707908112678497615880) (lf 42333143932939)) (node (lf 16040452263) (lf 12885426211) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147913) (lf 98967589650476) (lf 128106595147913) (lf 128106595147913)) (node (lf 942183) (lf 936823494652682248) (lf 942183) (lf 942183))) (node (node (lf 14026940559) (lf 3211543) (lf 7969741127546529169444) (lf 14026940559)) (node (lf 65424767508503) (lf 1134993975838007326) (lf 65424767508503) (lf 65424767508503)) (node (lf 1071978771065127054) (lf 138552693194836) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16712016103) (lf 1130512368053829652) (lf 16712016103) (lf 16712016103))) (node (node (lf 237595) (lf 3342663) (lf 8781695123058330501190) (lf 237595)) (node (lf 2056383) (lf 963880277192015939) (lf 2056383) (lf 2056383)) (node (lf 65426781003799) (lf 7822338316140471222316) (lf 65426781003799) (lf 65426781003799)) (node (lf 1958121) (lf 972878684984377400) (lf 1958121) (lf 1958121)))) (node (node (node (lf 1105927) (lf 8121147509) (lf 6124994647185017716744) (lf 1105927)) (node (lf 7046897703) (lf 3539325) (lf 7046897703) (lf 7046897703)) (node (lf 8412670172895966150788) (lf 7822230214356251344912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321693) (lf 9150593976835685220424) (lf 6510321693) (lf 6510321693))) (node (node (lf 112710479126669) (lf 9408965512754617893054) (lf 8707610877302113878028) (lf 112710479126669)) (node (lf 1466419) (lf 15033720928) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443753096) (lf 116559910174766) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851))) (node (node (lf 14161191059) (lf 3309861) (lf 8560262117887677497380) (lf 14161191059)) (node (lf 135802102669479) (lf 1144008871808360492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843409) (lf 9297933718055750565916) (lf 1843409) (lf 1843409)) (node (lf 1941613) (lf 828747553654112278) (lf 1941613) (lf 1941613))) (node (node (lf 103914386137229) (lf 3473749) (lf 9076870070726705397868) (lf 103914386137229)) (node (lf 4094009373) (lf 1135019269370642508) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 9371810776238875213870) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 1130531062973005892) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 11208351879) (lf 8121032793) (lf 7674593206973476683784) (lf 11208351879)) (node (lf 1417261) (lf 864770297789153296) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9371954874934276915216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980353181) (lf 9372081008709192351820) (lf 16980353181) (lf 16980353181))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 8560117990604973473806) (lf 9961448974183116652550)) (node (lf 64325255864341) (lf 774708756574732316) (lf 64325255864341) (lf 64325255864341)) (node (lf 59928820162573) (lf 105565330604086) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676933) (lf 1130522263121756172) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3375413) (lf 8560172056890246201400) (lf 117110136283283)) (node (lf 35737953558581) (lf 1144013272338382900) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 8265096193911231774748) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 1130504672546062372) (lf 16980484325) (lf 16980484325))) (node (node (lf 15101075615) (lf 3490139) (lf 15101075615) (lf 15101075615)) (node (lf 8523358271) (lf 1135024762163740739) (lf 8523358271) (lf 8523358271)) (node (lf 66526426882121) (lf 7822284277342989189172) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028069) (lf 1130538759688732742) (lf 139104933028069) (lf 139104933028069)))))) (node (node (node (node (node (lf 155653) (lf 136905641074869) (lf 1062963871671484496) (lf 155653)) (node (lf 105563720745104) (lf 3473761) (lf 105563720745104) (lf 105563720745104)) (node (lf 8523341871) (lf 1117015860944044099) (lf 8523341871) (lf 8523341871)) (node (lf 12691900403601495457864) (lf 7822338320538517733428) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 7305658333200028598407) (lf 136905775554777) (lf 7231952413996934955016) (lf 7305658333200028598407)) (node (lf 90673421238057828838834188) (lf 918841536031588368) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 94568469331996) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604055) (lf 9298276023513268551766) (lf 8523604055) (lf 8523604055))) (node (node (lf 96217938927759) (lf 3326211) (lf 7969732111551181389844) (lf 96217938927759)) (node (lf 93091568007182266614972436) (lf 864780749122306076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 100344827885064449117683724) (lf 136351656640566) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1892455) (lf 1098963530625744908) (lf 1892455) (lf 1892455))) (node (node (lf 810733704834072708) (lf 3408183) (lf 9076734934150581715000) (lf 810733704834072708)) (node (lf 8120639543) (lf 1008906378532118582) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610133) (lf 9150359766565317345310) (lf 64327403610133) (lf 64327403610133)) (node (lf 15906480301) (lf 936838890701586468) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597575) (lf 69826975031351) (lf 1099005862830047336) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 3162479) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 85771570872336) (lf 12953559225) (lf 12953559225)) (node (lf 1117015867454570696) (lf 9298059838636526469184) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 1006739467) (lf 1024123) (lf 8781541966586139164680) (lf 1006739467)) (node (lf 61026049810471) (lf 10603749406) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745161) (lf 100066161770526) (lf 57730333745161) (lf 57730333745161)) (node (lf 15101321433) (lf 738675560167014408) (lf 15101321433) (lf 15101321433))) (node (node (lf 1224988445433233416) (lf 3260687) (lf 6789149499130388987926) (lf 1224988445433233416)) (node (lf 134702322458773) (lf 864777994370547742) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898083468) (lf 138551887888456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911047) (lf 1098963530759962638) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488007) (lf 3178821) (lf 8781695121958818873412) (lf 100615985488007)) (node (lf 516139) (lf 1116998268757762112) (lf 516139) (lf 516139)) (node (lf 8117540287063797563540) (lf 9371954882630858309662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1958119) (lf 1062940781927301158) (lf 1958119) (lf 1958119)))) (node (node (node (lf 9463472261) (lf 140204310421687) (lf 8707493781512778776584) (lf 9463472261)) (node (lf 127005875364007) (lf 3228023) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 7379400270195359711248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826971) (lf 9298276011418640646208) (lf 1826971) (lf 1826971))) (node (node (lf 42334217805837) (lf 1139548160517701820) (lf 6789041407241773760524) (lf 42334217805837)) (node (lf 131403384938639) (lf 13423108168) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 116559775957036) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892581) (lf 1130522262853320712) (lf 1892581) (lf 1892581))) (node (node (lf 14026940557) (lf 3391773) (lf 8560118002699601379364) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 864785697394393132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750395921) (lf 139652339056726) (lf 53331750395921) (lf 53331750395921)) (node (lf 136904835899593) (lf 1130531059751780372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269899) (lf 3440973) (lf 8560262142076933308496) (lf 1269899)) (node (lf 2056363) (lf 1135017070347386952) (lf 2056363) (lf 2056363)) (node (lf 103367511432038939215151126) (lf 9150593961442522431532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1908945) (lf 1130533261190987832) (lf 1908945) (lf 1908945)))) (node (node (node (lf 1543626759) (lf 8121147481) (lf 6125057697579801018376) (lf 1543626759)) (node (lf 7046897673) (lf 3244417) (lf 7046897673) (lf 7046897673)) (node (lf 98531217821732469624815622) (lf 7822284257551779889168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6241755165) (lf 8265096220299510841420) (lf 6241755165) (lf 6241755165))) (node (node (lf 6346382602072256233604) (lf 8523817025) (lf 8781587004781436207116) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 16643981379) (lf 12148170899) (lf 12148170899)) (node (lf 15772262603) (lf 139649654702126) (lf 15772262603) (lf 15772262603)) (node (lf 7852597349) (lf 1130485979237498892) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004465171) (lf 3326247) (lf 8560118003799113007142) (lf 29139004465171)) (node (lf 105015642742935) (lf 900827139535339566) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206733) (lf 7822284264148849655836) (lf 15101206733) (lf 15101206733)) (node (lf 68726792233005) (lf 972862741730230294) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10551960982613777399830) (lf 3490135) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980123837) (lf 963886874261880899) (lf 16980123837) (lf 16980123837)) (node (lf 8191327264458147414166) (lf 7896161322331974303790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676557187077582389332) (lf 1130537660042870852) (lf 112434676557187077582389332) (lf 112434676557187077582389332))))) (node (node (node (node (lf 286731) (lf 134705544077493) (lf 1130538760359821392) (lf 286731)) (node (lf 123158188507280) (lf 3195235) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575583) (lf 1144037461594194016) (lf 12953575583) (lf 12953575583)) (node (lf 119311441764553) (lf 9298276004821570879540) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1140924421) (lf 136905775325369) (lf 7305793433487435923464) (lf 1140924421)) (node (lf 15906218155) (lf 1116982327450206224) (lf 15906218155) (lf 15906218155)) (node (lf 57730333745223) (lf 105563585773596) (lf 57730333745223) (lf 57730333745223)) (node (lf 1843423) (lf 9372063005305799114848) (lf 1843423) (lf 1843423))) (node (node (lf 10671480971) (lf 3514795) (lf 8560036929110215540756) (lf 10671480971)) (node (lf 134702591025331) (lf 918841536836894748) (lf 134702591025331) (lf 134702591025331)) (node (lf 130305886871749) (lf 112163071557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274535) (lf 1130494775464869902) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957683957892) (lf 3391803) (lf 8560181070686570725444) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 900825489529700416) (lf 8120705081) (lf 8120705081)) (node (lf 102762974726248130400632852) (lf 9371729702649489375262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298226494919463764140) (lf 1062939682415673380) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1335443) (lf 113038991888536552793096246) (lf 1071986464089030764) (lf 1335443)) (node (lf 810742502000967812) (lf 3285391) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 98965710602256) (lf 581699) (lf 581699)) (node (lf 778315) (lf 9298077853035035983936) (lf 778315) (lf 778315))) (node (node (lf 11476770955) (lf 2056435) (lf 8560226073697495678984) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 11677319203) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147973) (lf 116558836432926) (lf 128106595147973) (lf 128106595147973)) (node (lf 1013431976714764496) (lf 828747552714588168) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 79724190736521) (lf 3490065) (lf 7674737329858134196246) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 954849988058832926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 13624729743) (lf 123158993305676) (lf 13624729743) (lf 13624729743)) (node (lf 15503777959) (lf 738675560972320788) (lf 15503777959) (lf 15503777959))) (node (node (lf 819742003734659206) (lf 3293509) (lf 8560226107782356140102) (lf 819742003734659206)) (node (lf 1548467) (lf 1135014321366990912) (lf 1548467) (lf 1548467)) (node (lf 9003002018649834291348) (lf 8264925065921484406828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1958063) (lf 1130537658029604902) (lf 1958063) (lf 1958063)))) (node (node (node (lf 10000375941) (lf 9372063017957968363734) (lf 6051198663690790535176) (lf 10000375941)) (node (lf 1035923583015338118) (lf 3342711) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377215173) (lf 9297861653864642740240) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056395) (lf 9298077857433082495048) (lf 2056395) (lf 2056395))) (node (node (lf 95117487743115) (lf 69826975227999) (lf 9002677717688710758412) (lf 95117487743115)) (node (lf 1433773) (lf 13690830915) (lf 1433773) (lf 1433773)) (node (lf 128107132035209) (lf 138550008840236) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131))) (node (node (lf 14026940553) (lf 3522845) (lf 8560181053094384680996) (lf 14026940553)) (node (lf 93696104730988573316399126) (lf 918841537910636588) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14027432137) (lf 138555109113976) (lf 14027432137) (lf 14027432137)) (node (lf 7449976939) (lf 1098963531162615828) (lf 7449976939) (lf 7449976939))) (node (node (lf 10478164998020038606868) (lf 3178833) (lf 8781695128555888640080) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 954875276826345539) (lf 4362575925) (lf 4362575925)) (node (lf 119311441748119) (lf 9372080991117006307372) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 1130538758749208632) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764917767) (lf 66528440164409) (lf 7969732104954111623176) (lf 4764917767)) (node (lf 3154485291) (lf 734172510832263184) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 9371810759746200797200) (lf 13490512007) (lf 13490512007)) (node (lf 16980386013) (lf 9150548943038434689100) (lf 16980386013) (lf 16980386013))) (node (node (lf 7527046286980775231620) (lf 8389402689) (lf 6124994650483552600078) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 16912449603) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679437) (lf 112162266251316) (lf 1679437) (lf 1679437)) (node (lf 7852564549) (lf 1130504670935449612) (lf 7852564549) (lf 7852564549))) (node (node (lf 10182836931262867980292) (lf 3375405) (lf 8560226090190170095654) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 1144009973803499566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027399313) (lf 7822320292945868685340) (lf 14027399313) (lf 14027399313)) (node (lf 13429788191944845393964) (lf 1062934734277804054) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 12819095695) (lf 3277145) (lf 12819095695) (lf 12819095695)) (node (lf 12684992669) (lf 1135023667417153620) (lf 12684992669) (lf 12684992669)) (node (lf 9076798001593970114710) (lf 9371909855430677545006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187076642734132) (lf 1130517868967493702) (lf 112434676557187076642734132) (lf 112434676557187076642734132))))) (node (node (node (node (lf 1106053) (lf 9150688575524852891828) (lf 1130533263338471512) (lf 1106053)) (node (lf 352291) (lf 3178857) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 1135043453861691459) (lf 17114325175) (lf 17114325175)) (node (lf 136903762043081) (lf 9150485880549023481910) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 110510650499205) (lf 136904835801273) (lf 8707745983091911983112) (lf 110510650499205)) (node (lf 15906218149) (lf 1135014318145765392) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874309) (lf 117658213859356) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114587351) (lf 698134917183275016) (lf 17114587351) (lf 17114587351))) (node (node (lf 11745222791) (lf 3227913) (lf 9076626827968315326484) (lf 11745222791)) (node (lf 103916265447589) (lf 1134992876326379548) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306960629957) (lf 136352327729216) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986798663) (lf 1130512367651176462) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447049751) (lf 3522875) (lf 8560226106682844512324) (lf 47832447049751)) (node (lf 136902151184565) (lf 918839882200670272) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311307530389) (lf 9298023791147809767454) (lf 119311307530389) (lf 119311307530389)) (node (lf 1648378493627318318) (lf 882796796832153638) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 872488965) (lf 136905775538359) (lf 1108015261108060268) (lf 872488965)) (node (lf 8412526040113556504708) (lf 3178869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 112159850332176) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 9371900858127027437632) (lf 1827037) (lf 1827037))) (node (node (lf 7453250302387237781643) (lf 8389566557) (lf 9076734907762302648328) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 12080144436) (lf 16040452267) (lf 16040452267)) (node (lf 114912455614601) (lf 138549069316126) (lf 114912455614601) (lf 114912455614601)) (node (lf 827459) (lf 882780302010253320) (lf 827459) (lf 827459))) (node (node (lf 9731956873) (lf 3293461) (lf 6789149506826970382372) (lf 9731956873)) (node (lf 31339772796951) (lf 1008913529518686238) (lf 31339772796951) (lf 31339772796951)) (node (lf 999913480043151502) (lf 117661971955796) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7047258185) (lf 828747553519894548) (lf 7047258185) (lf 7047258185))) (node (node (lf 963870386419851398) (lf 3227975) (lf 8560262136579375169606) (lf 963870386419851398)) (node (lf 1564851) (lf 918844280247222307) (lf 1564851) (lf 1564851)) (node (lf 65426915254343) (lf 9150449846254446313516) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040960233) (lf 891813891691561016) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 13221666949) (lf 9372063017957162926262) (lf 7674512142180183867400) (lf 13221666949)) (node (lf 2617548809) (lf 3391869) (lf 2617548809) (lf 2617548809)) (node (lf 7822338331541218279556) (lf 7379472327789397770256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321749) (lf 8265105225299742343240) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743109) (lf 1148555360443678910) (lf 8781388846397831544844) (lf 95117487743109)) (node (lf 1417361) (lf 14227767363) (lf 1417361) (lf 1417361)) (node (lf 8560226109437932765320) (lf 105564793733166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892515) (lf 1098963530357309448) (lf 1892515) (lf 1892515))) (node (node (lf 3422740499) (lf 3473695) (lf 8781587017975575740452) (lf 3422740499)) (node (lf 105015777091735) (lf 1008900880973979692) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206729) (lf 7895981168451274506268) (lf 15101206729) (lf 15101206729)) (node (lf 15906726059) (lf 738675561106538518) (lf 15906726059) (lf 15906726059))) (node (node (lf 12684861589) (lf 3375445) (lf 8707908156658962727000) (lf 12684861589)) (node (lf 4094074925) (lf 1117004865827602499) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 7896071250339426730030) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 972885279906660420) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208302727) (lf 66528306077785) (lf 6789149491433807593480) (lf 11208302727)) (node (lf 11745452171) (lf 878296495001272336) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 9371846788543219826704) (lf 15503909063) (lf 15503909063)) (node (lf 14832803997) (lf 9371954907919625748556) (lf 14832803997) (lf 14832803997))) (node (node (lf 25839664226311) (lf 3162371) (lf 8560027918612425900046) (lf 25839664226311)) (node (lf 64324987412517) (lf 17046683715) (lf 64324987412517) (lf 64324987412517)) (node (lf 59928551710733) (lf 136351522422836) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241477) (lf 936833944040112140) (lf 15638241477) (lf 15638241477))) (node (node (lf 10182981059645553156100) (lf 3359023) (lf 9076861025044543668262) (lf 10182981059645553156100)) (node (lf 9076653869361651826838) (lf 954862082686738484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309199059) (lf 8265060165114212745244) (lf 16309199059) (lf 16309199059)) (node (lf 15906726061) (lf 1107970730551590934) (lf 15906726061) (lf 15906726061))) (node (node (lf 15100797085) (lf 3391835) (lf 15100797085) (lf 15100797085)) (node (lf 4362592311) (lf 1117010363385823267) (lf 4362592311) (lf 4362592311)) (node (lf 66526426882133) (lf 9372062977818008420398) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664576213) (lf 1130533262130511942) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1597573) (lf 69827109511223) (lf 1130538760896692312) (lf 1597573)) (node (lf 1400995) (lf 3195245) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1144050657881211000) (lf 1581121) (lf 1581121)) (node (lf 136904298930377) (lf 9371954895824997842998) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 109960357789828) (lf 9187586568371679461560) (lf 7674737322161552801800) (lf 109960357789828)) (node (lf 130303739076749) (lf 10940022812) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 139648446742556) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587295) (lf 698139315229851656) (lf 17114587295) (lf 17114587295))) (node (node (lf 9346855575561) (lf 3195149) (lf 8560181044298291658772) (lf 9346855575561)) (node (lf 134702591025317) (lf 1144021518205829148) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117504253868195217548) (lf 116561655005256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577798375) (lf 1130522263255973902) (lf 16577798375) (lf 16577798375))) (node (node (lf 10256777044239291965446) (lf 3473729) (lf 9076734940747651481668) (lf 10256777044239291965446)) (node (lf 136352328261814) (lf 963875879145463872) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311307415701) (lf 7896161313535881281566) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718443) (lf 972868789379727398) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1409392645) (lf 136905775440087) (lf 1130538762775740532) (lf 1409392645)) (node (lf 6912598055) (lf 3309941) (lf 6912598055) (lf 6912598055)) (node (lf 46734412161093) (lf 136349106503696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810587) (lf 9371909865326282195008) (lf 1810587) (lf 1810587))) (node (node (lf 24740152582149) (lf 139104664527037) (lf 8781695088973470040072) (lf 24740152582149)) (node (lf 12819226767) (lf 12886237248) (lf 12819226767) (lf 12819226767)) (node (lf 119311039013061) (lf 100067101294636) (lf 119311039013061) (lf 119311039013061)) (node (lf 876611) (lf 936833943771676680) (lf 876611) (lf 876611))) (node (node (lf 9731940489) (lf 3227927) (lf 8560036937906308562980) (lf 9731940489)) (node (lf 30239992635415) (lf 1144001175226966046) (lf 30239992635415) (lf 30239992635415)) (node (lf 1071978770662473870) (lf 139652204838996) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15638257865) (lf 1130517865612050452) (lf 15638257865) (lf 15638257865))) (node (node (lf 253979) (lf 3490121) (lf 9003056051943247773766) (lf 253979)) (node (lf 1466539) (lf 1117002666804314147) (lf 1466539) (lf 1466539)) (node (lf 65427317907479) (lf 7896125292435443646508) (lf 65427317907479) (lf 65427317907479)) (node (lf 1958097) (lf 1130522266074546232) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1006706695) (lf 66528440393833) (lf 7231799291609604079624) (lf 1006706695)) (node (lf 7046750217) (lf 3359103) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 9371756716550672252944) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 9298276015816687157320) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552868493) (lf 8523849849) (lf 9076545758776975998988) (lf 112711552868493)) (node (lf 3691421747) (lf 15033172035) (lf 3691421747) (lf 3691421747)) (node (lf 1663051) (lf 117659421818926) (lf 1663051) (lf 1663051)) (node (lf 1990819) (lf 698136016963354636) (lf 1990819) (lf 1990819))) (node (node (lf 12013723795) (lf 3211559) (lf 8707908128071660404772) (lf 12013723795)) (node (lf 135802102669463) (lf 1144021519279570988) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206673) (lf 7895990175650529263644) (lf 15101206673) (lf 15101206673)) (node (lf 68726792478797) (lf 1130504671606538262) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 8117414155484147122316) (lf 3539285) (lf 9076897092324469669996) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 1144026466477916236) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068487) (lf 7896107279136445759534) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867093) (lf 1062957274601717828) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13355835527) (lf 8121032761) (lf 7969741112153366380552) (lf 13355835527)) (node (lf 11068316684945203691532) (lf 900799095143424016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1646665) (lf 9298275985030361579536) (lf 1646665) (lf 1646665)) (node (lf 1826911) (lf 9371909876321398472788) (lf 1826911) (lf 1826911))) (node (node (lf 9961448981879765196806) (lf 3260675) (lf 9076861011850404134926) (lf 9961448981879765196806)) (node (lf 64324987297813) (lf 774704902311346204) (lf 64324987297813) (lf 64324987297813)) (node (lf 59929625468997) (lf 109963377180726) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906676901) (lf 1044920335097200652) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 3391797) (lf 7674737348549831868472) (lf 99516339626117)) (node (lf 3825655861) (lf 1144013269854871604) (lf 3825655861) (lf 3825655861)) (node (lf 8929188018558074372242) (lf 9150548916650155622428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906676941) (lf 882795697320525860) (lf 15906676941) (lf 15906676941))) (node (node (lf 12953297041) (lf 3539291) (lf 12953297041) (lf 12953297041)) (node (lf 4228309039) (lf 1144031961552699427) (lf 4228309039) (lf 4228309039)) (node (lf 53332287332425) (lf 9150449850652492824628) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028053) (lf 1130522267685158992) (lf 139104933028053) (lf 139104933028053)))))) (node (node (node (node (node (lf 286725) (lf 139104664461525) (lf 1130533262801600592) (lf 286725)) (node (lf 123155906789520) (lf 3490145) (lf 123155906789520) (lf 123155906789520)) (node (lf 8523341855) (lf 1117015865977405536) (lf 8523341855) (lf 8523341855)) (node (lf 12691900407449987498056) (lf 7896125296833490157620) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 1122313) (lf 136905775554745) (lf 7305739390291907379208) (lf 1122313)) (node (lf 11068532865973856010252) (lf 954842291477438480) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852103) (lf 95667980976156) (lf 48933703852103) (lf 48933703852103)) (node (lf 6376054815) (lf 9372062999808240975958) (lf 6376054815) (lf 6376054815))) (node (node (lf 10671497359) (lf 3350935) (lf 8560027921910960783380) (lf 10671497359)) (node (lf 93091568025198314593222676) (lf 900805692213452828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939109294114947084) (lf 138550679928886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944167) (lf 1107970729880502284) (lf 7449944167) (lf 7449944167))) (node (node (lf 954848892909928580) (lf 3424567) (lf 9076861034940148318264) (lf 954848892909928580)) (node (lf 4362543157) (lf 1116992771199623222) (lf 4362543157) (lf 4362543157)) (node (lf 64327135043605) (lf 7379481342685233922078) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590605) (lf 1130517866685792292) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1204363) (lf 113039213253971786519593046) (lf 1130537662458789992) (lf 1204363)) (node (lf 99517413499013) (lf 3211631) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581245) (lf 86871082516496) (lf 1581245) (lf 1581245)) (node (lf 1117015867454554312) (lf 9371846814931498893376) (lf 1117015867454554312) (lf 1117015867454554312))) (node (node (lf 2885804043) (lf 1040507) (lf 9002902895471056437256) (lf 2885804043)) (node (lf 61027123585063) (lf 11544059948) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135754527527676485877768) (lf 105563719991326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15101305049) (lf 1130493675550572552) (lf 15101305049) (lf 15101305049))) (node (node (lf 1225023080250851340) (lf 3326223) (lf 7305658333195195957270) (lf 1225023080250851340)) (node (lf 6936804533563976614036) (lf 900806791725080606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040730823) (lf 139651399532616) (lf 16040730823) (lf 16040730823)) (node (lf 16040911015) (lf 1130537656418992142) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532423) (lf 3195205) (lf 9076843027138708570180) (lf 118208171532423)) (node (lf 417835) (lf 1116999922857476160) (lf 417835) (lf 417835)) (node (lf 9003002018649834406036) (lf 9298275992726942973982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16040911023) (lf 1130533259983028262) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000343173) (lf 140204310323415) (lf 6051171642093026263048) (lf 10000343173)) (node (lf 127005875298439) (lf 3252619) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 7526974222785304559632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1728715) (lf 9372062987713613070400) (lf 1728715) (lf 1728715))) (node (node (lf 81000833945388945089052676) (lf 9335178535360133824700) (lf 6051198665889813790732) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 13422362691) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 117659287601196) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925349) (lf 1044909887320186888) (lf 1925349) (lf 1925349))) (node (node (lf 14026940557) (lf 3440925) (lf 7674728330355460833316) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 864785690951942188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750363153) (lf 136354475212896) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712016073) (lf 1062934734143586324) (lf 16712016073) (lf 16712016073))) (node (node (lf 1286173) (lf 3457357) (lf 8707836094666878156880) (lf 1286173)) (node (lf 2056347) (lf 1144024264971190339) (lf 2056347) (lf 2056347)) (node (lf 103367511432038389123694614) (lf 9371954890327439704108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 130857723298000) (lf 1071957876786708536) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 2617368583) (lf 8121147449) (lf 6789140484234552836104) (lf 2617368583)) (node (lf 10920940896786177097736) (lf 10939924496) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 12027736550504384708614) (lf 8265006115321614434320) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389369885) (lf 9150539935839179931724) (lf 8389369885) (lf 8389369885))) (node (node (lf 7526974222789667537028) (lf 8523620417) (lf 9002947933666353479692) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 16644595832) (lf 16308936883) (lf 16308936883)) (node (lf 13758980235) (lf 100067638165556) (lf 13758980235) (lf 13758980235)) (node (lf 7047258181) (lf 738667307118845964) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190509587) (lf 3457321) (lf 7674728331454972461094) (lf 46731190509587)) (node (lf 135802505322663) (lf 1008901984982138926) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556881) (lf 7896071240443822080028) (lf 123709085556881) (lf 123709085556881)) (node (lf 13429788191944845590604) (lf 1130522263792844822) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10551960982613777399822) (lf 3539287) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 1008922871206674499) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571222) (lf 8265096203806836424750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434676557187077582389300) (lf 1107993268392067099) (lf 112434676557187077582389300) (lf 112434676557187077582389300))))) (node (node (node (node (lf 286739) (lf 9298276040563618513108) (lf 1044953871208480856) (lf 286739)) (node (lf 123158188490896) (lf 3228003) (lf 123158188490896) (lf 123158188490896)) (node (lf 17114341567) (lf 1144037459110920259) (lf 17114341567) (lf 17114341567)) (node (lf 136903762043093) (lf 9372062981116543303732) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 4899086345) (lf 136905641238745) (lf 7674728314962298044424) (lf 4899086345)) (node (lf 130303739125901) (lf 1116971880478695440) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964745) (lf 109961632350236) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114603743) (lf 9372081019704308629600) (lf 17114603743) (lf 17114603743))) (node (node (lf 11745222795) (lf 3547567) (lf 7305739396888977145876) (lf 11745222795)) (node (lf 99517816152213) (lf 963856087935901724) (lf 99517816152213) (lf 99517816152213)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986864231) (lf 828747553117241358) (lf 7986864231) (lf 7986864231))) (node (node (lf 954862087519248516) (lf 3440955) (lf 8707755023276515573828) (lf 954862087519248516)) (node (lf 106115288719541) (lf 900825483422752832) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726246480931749908) (lf 9150395795362336374814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1957999) (lf 1130537657895387172) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 113039213253971785714155574) (lf 1130534364192292972) (lf 1597587)) (node (lf 1026919682631049378) (lf 3309935) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 100065222246416) (lf 614467) (lf 614467)) (node (lf 680011) (lf 9371864829330008408128) (lf 680011) (lf 680011))) (node (node (lf 11476787339) (lf 2056427) (lf 8707800026287440527368) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 11678277678) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 110514274869385) (lf 117658348077086) (lf 110514274869385) (lf 110514274869385)) (node (lf 843877) (lf 1130504670667014152) (lf 843877) (lf 843877))) (node (node (lf 9731956877) (lf 3178773) (lf 8560181045397803286550) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 963857187447529502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966907023) (lf 136353133035596) (lf 14966907023) (lf 14966907023)) (node (lf 9076870068535266164902) (lf 1130493676355878932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 963857191810515078) (lf 3342661) (lf 8707800060372300988486) (lf 963857191810515078)) (node (lf 1548459) (lf 1144019869408149568) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 7527082324569524437036) (lf 1761367) (lf 1761367)) (node (lf 17114718443) (lf 1130538757541249062) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 11074117765) (lf 9372063017957968363702) (lf 6124985639985762959368) (lf 11074117765)) (node (lf 1035927981061849222) (lf 3449251) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 9371648630159615164432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1663131) (lf 9371864833728054919240) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787531) (lf 69826975227967) (lf 6789140486433576091660) (lf 112709673787531)) (node (lf 1581231) (lf 13691805772) (lf 1581231) (lf 1581231)) (node (lf 128107668906121) (lf 139649520484396) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925351) (lf 1062934733338279944) (lf 1925351) (lf 1925351))) (node (node (lf 1712273) (lf 3359007) (lf 7969930278730879074340) (lf 1712273)) (node (lf 101717107957927) (lf 954857684640227372) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206733) (lf 139654620758136) (lf 15101206733) (lf 15101206733)) (node (lf 7449960523) (lf 1130537656821645332) (lf 7449960523) (lf 7449960523))) (node (node (lf 10478164998020038606860) (lf 3211601) (lf 9003056057440805912656) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 963882476215304259) (lf 4362575917) (lf 4362575917)) (node (lf 122610110881991) (lf 7084369475098456277038) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 1130512371275055172) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4765048839) (lf 8121131113) (lf 8560027915313891016712) (lf 4765048839)) (node (lf 11745468587) (lf 702640711203520528) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 7527172381168909221904) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101304989) (lf 9298122895628379537484) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980976582788) (lf 8120967233) (lf 6789077437138304417806) (lf 7527046286980976582788)) (node (lf 1482805) (lf 16913031292) (lf 1482805) (lf 1482805)) (node (lf 44535388921925) (lf 116560312827956) (lf 44535388921925) (lf 44535388921925)) (node (lf 6778560549) (lf 882790748511567884) (lf 6778560549) (lf 6778560549))) (node (node (lf 10182981046450943836164) (lf 3391789) (lf 8560262118987189125158) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 819754092724666420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206673) (lf 7896107269240841109532) (lf 15101206673) (lf 15101206673)) (node (lf 13429788191944442740780) (lf 1130533258909286422) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 8191210140077751713934) (lf 3293529) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 1144030862041055299) (lf 16980091053) (lf 16980091053)) (node (lf 1777753) (lf 9150593962542034059310) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 1130522267014070342) (lf 139104933028083) (lf 139104933028083))))) (node (node (node (node (lf 1138821) (lf 9298262528114529304756) (lf 1130534362850115672) (lf 1138821)) (node (lf 417827) (lf 3211625) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 1135043458626453624) (lf 12819226783) (lf 12819226783)) (node (lf 123709622493385) (lf 9298059833138968330294) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 79174032212100) (lf 1121531563521933528) (lf 8781532959386884407304) (lf 79174032212100)) (node (lf 12684992653) (lf 1144003925214478352) (lf 12684992653) (lf 12684992653)) (node (lf 44535120437257) (lf 123155772080156) (lf 44535120437257) (lf 44535120437257)) (node (lf 14967038111) (lf 1130480481410842632) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745353871) (lf 3260681) (lf 7305793440084505690132) (lf 11745353871)) (node (lf 103916265447573) (lf 1135014318951071772) (lf 103916265447573) (lf 103916265447573)) (node (lf 121509793800333) (lf 138551351017536) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798631) (lf 936833944174329870) (lf 7986798631) (lf 7986798631))) (node (node (lf 10256632915856606773254) (lf 3350935) (lf 8707800059272789360708) (lf 10256632915856606773254)) (node (lf 105565532897460) (lf 954868685058244672) (lf 105565532897460) (lf 105565532897460)) (node (lf 134705007239381) (lf 9371810767442782191646) (lf 134705007239381) (lf 134705007239381)) (node (lf 1648386740300103726) (lf 1130511269750145062) (lf 1648386740300103726) (lf 1648386740300103726)))) (node (node (node (lf 1409359877) (lf 140204444672231) (lf 1130538762238869612) (lf 1409359877)) (node (lf 1368103) (lf 3195253) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 116557896908816) (lf 1663171) (lf 1663171)) (node (lf 1810643) (lf 8265105220901695832128) (lf 1810643) (lf 1810643))) (node (node (lf 1155085) (lf 8389566525) (lf 8560262102494514708488) (lf 1155085)) (node (lf 12819226791) (lf 12215148598) (lf 12819226791) (lf 12819226791)) (node (lf 128107668906183) (lf 139648580960286) (lf 128107668906183) (lf 128107668906183)) (node (lf 827427) (lf 1130511267736879112) (lf 827427) (lf 827427))) (node (node (lf 114908697059465) (lf 3326229) (lf 7305658340891777351716) (lf 114908697059465)) (node (lf 31339772698647) (lf 1116979577060089886) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071971074081079438) (lf 123159530176596) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8121032777) (lf 1130504671472320532) (lf 8121032777) (lf 8121032777))) (node (node (lf 7896026205551422750854) (lf 3260743) (lf 8707836089169320017990) (lf 7896026205551422750854)) (node (lf 1564843) (lf 918844286085726280) (lf 1564843) (lf 1564843)) (node (lf 48934106488855) (lf 9298023798844391161900) (lf 48934106488855) (lf 48934106488855)) (node (lf 1958125) (lf 1130512370469748792) (lf 1958125) (lf 1958125)))) (node (node (node (lf 13221798021) (lf 9372058511608756486326) (lf 7969660047360073564168) (lf 13221798021)) (node (lf 7046750245) (lf 3416479) (lf 7046750245) (lf 7046750245)) (node (lf 8412634141899923931268) (lf 7379481334988652527632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321741) (lf 9298122893429356281928) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787525) (lf 1148555360443547838) (lf 9076536751577721241612) (lf 112709673787525)) (node (lf 1581201) (lf 14362632278) (lf 1581201) (lf 1581201)) (node (lf 8560262138234951729288) (lf 109962840309806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315))) (node (node (lf 10134659219) (lf 3490079) (lf 9002947946860493013028) (lf 10134659219)) (node (lf 135802505339063) (lf 1116987273641484332) (lf 135802505339063) (lf 135802505339063)) (node (lf 1712329) (lf 8264916049926136627228) (lf 1712329) (lf 1712329)) (node (lf 16040943787) (lf 747682760361295894) (lf 16040943787) (lf 16040943787))) (node (node (lf 12684861581) (lf 3391829) (lf 9076861052532334362712) (lf 12684861581)) (node (lf 4094074909) (lf 1117004870861127756) (lf 4094074909) (lf 4094074909)) (node (lf 119311441649815) (lf 9150449847353957941294) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 1130522266879852612) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 66528306077753) (lf 7231871349203642138632) (lf 13355786375)) (node (lf 15772016811) (lf 783715955024183312) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 9371900831738748370960) (lf 14430036103) (lf 14430036103)) (node (lf 16980353229) (lf 9298276018015710412876) (lf 16980353229) (lf 16980353229))) (node (node (lf 25840603766799) (lf 3187075) (lf 6789149494732342476814) (lf 25840603766799)) (node (lf 31339638464533) (lf 17047249022) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928820162629) (lf 138550545711156) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241445) (lf 1130517865075179532) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626131) (lf 3457327) (lf 7305793459875714990136) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 963869282075697204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916691) (lf 9298077833243826683932) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639757) (lf 747687708499165220) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12953313425) (lf 3440987) (lf 12953313425) (lf 12953313425)) (node (lf 4362592303) (lf 1117010363385823299) (lf 4362592303) (lf 4362592303)) (node (lf 53332287348809) (lf 9372080992216517935150) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 1130534361642156102) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1138823) (lf 66528440148023) (lf 1062977065811017832) (lf 1138823)) (node (lf 1466531) (lf 3244397) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1144052854756982908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1008925627905638600) (lf 9298276005921082507318) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 109960827576454) (lf 1121531562716496056) (lf 7969885227341442498568) (lf 109960827576454)) (node (lf 8707709974640019669132) (lf 10469531676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 94568603549726) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843297) (lf 1130484879457419272) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898509) (lf 3244301) (lf 8560226080294565445652) (lf 44531361898509)) (node (lf 134702591025301) (lf 774706001822973982) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707800064226900869260) (lf 117661166649416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257863) (lf 1044920335231418382) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488019) (lf 3506497) (lf 8560262135479863541828) (lf 100615985488019)) (node (lf 136352328261812) (lf 1008911880586788928) (lf 136352328261812) (lf 136352328261812)) (node (lf 134704738771093) (lf 9150548917749667250206) (lf 134704738771093) (lf 134704738771093)) (node (lf 1958123) (lf 1130522264866586662) (lf 1958123) (lf 1958123)))) (node (node (node (lf 4630618117) (lf 136905775440055) (lf 6051162634893771505672) (lf 4630618117)) (node (lf 3691307015) (lf 3342709) (lf 3691307015) (lf 3691307015)) (node (lf 97926681115943860034904130) (lf 138548129792016) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827027) (lf 9150593972437638709312) (lf 1827027) (lf 1827027))) (node (node (lf 24740957921293) (lf 1139548161054703836) (lf 9003056017858387312648) (lf 24740957921293)) (node (lf 16040452239) (lf 12885450816) (lf 16040452239) (lf 16040452239)) (node (lf 128107132035269) (lf 105564659515436) (lf 128107132035269) (lf 128107132035269)) (node (lf 942147) (lf 936823497538797576) (lf 942147) (lf 942147))) (node (node (lf 9731940489) (lf 3277079) (lf 8707610890496253411364) (lf 9731940489)) (node (lf 34638307581975) (lf 1144021518340046878) (lf 34638307581975) (lf 34638307581975)) (node (lf 1712209) (lf 123159664394326) (lf 1712209) (lf 1712209)) (node (lf 136904835915977) (lf 972862741596012564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1286299) (lf 3539273) (lf 9076843028238220197958) (lf 1286299)) (node (lf 1466523) (lf 1117002666804314179) (lf 1466523) (lf 1466523)) (node (lf 65426780905495) (lf 8265060173910305767468) (lf 65426780905495) (lf 65426780905495)) (node (lf 15906709713) (lf 1044936279022436408) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1543577607) (lf 66528440393817) (lf 7305586267904576503816) (lf 1543577607)) (node (lf 3825508361) (lf 3383707) (lf 3825508361) (lf 3825508361)) (node (lf 12027736550504451858498) (lf 7379517363785671557136) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8389369941) (lf 9372062992111659581512) (lf 8389369941) (lf 8389369941))) (node (node (lf 95118293049477) (lf 8523849825) (lf 7674674273965792755724) (lf 95118293049477)) (node (lf 3557187603) (lf 15033983072) (lf 3557187603) (lf 3557187603)) (node (lf 7181279307) (lf 123156980039726) (lf 7181279307) (lf 7181279307)) (node (lf 8929278100447367282850) (lf 1130481581190922252) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161207443) (lf 3227943) (lf 9003056033251550101540) (lf 14161207443)) (node (lf 100617327796375) (lf 819750800632234030) (lf 100617327796375) (lf 100617327796375)) (node (lf 1712273) (lf 8264925057125391384604) (lf 1712273) (lf 1712273)) (node (lf 68726792478765) (lf 882790749182656534) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 1144026463994478659) (lf 8389107741) (lf 8389107741)) (node (lf 122609976533143) (lf 8265042160611307880494) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727597867061) (lf 1130533261996294212) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11208417415) (lf 8120901689) (lf 8560036922513145774088) (lf 11208417415)) (node (lf 11068532865973856059428) (lf 900809545336029200) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453701) (lf 9372062961325334003728) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338135) (lf 9372081013107238862932) (lf 6510338135) (lf 6510338135))) (node (node (lf 96216999387275) (lf 3285391) (lf 6789077440436839301140) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 878296495806578716) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 59928551661581) (lf 112162400469046) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547845) (lf 1130531059214909452) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 3424565) (lf 8707755016679445807160) (lf 117108525670533)) (node (lf 66524279136309) (lf 864791188510081078) (lf 66524279136309) (lf 66524279136309)) (node (lf 1744981) (lf 9371909845535072895004) (lf 1744981) (lf 1744981)) (node (lf 15906676909) (lf 891802896575283236) (lf 15906676909) (lf 15906676909))) (node (node (lf 15100780689) (lf 3318163) (lf 15100780689) (lf 15100780689)) (node (lf 4228309023) (lf 1144031961552699459) (lf 4228309023) (lf 4228309023)) (node (lf 66526963769429) (lf 9298023803242437673012) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028021) (lf 1044949469739221019) (lf 139104933028021) (lf 139104933028021)))))))
set_option maxRecDepth 524288 in
private def p36732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75c1e4828b05b20ad43e3533780ea451c03b914b090601cc89191690856016c99b933da2b24c4499dc9b9267327fc50d8738a66f01dc39880a109a210a40388073228e005400f8f871f0622341cf839d05c60d5c99b81d9841e08340ec81d703de0f24320828b0a3603a299bc0772296120c03a916900e201cc2158015003e3e1c7c186a503de081439c81d7142e0f24529828b134e03a42768442a66b0a6407484ed0a32451c01d8442a667005400f86e322a61b9c14c91470a3203a22e9c5d30b9a1942998d2bb265f4a6c50a532d86ba4562995c42b0dda4a8e2c0844488c310b423045eb886a12bc95145e98bd218fc2f553298ae6179a993c7cd0dfe1b7a992c58308894c8e215806d090616fc990d311263f4c540cd531d8dfe166c95249a18866268298dc42904094c66440887522860c7c8ab5317807200d48684199885a11940cc9315a5f226da989c5b71a3d4c4638a85bf08c924664ff8918a61f01cc04e43758e5201dc23d437386e60ed41ba530d8de6223c3a4412d808a04b4967530b8de622443a4530980ca02940095307809201dc04e5305948e248a981c6db0da24c062eb847aa5ff006400a81aca5fb00540d752fb8f9a221c42952f9945a24fa198c4cf01410cb619883ad06594bde34984690bc548460419210a5eb1b0c4138a0d14a6290a979c6990f52234a913c419244d4bc631d8635082a235a0dac045012e007c07441b1836a00840d852ef907649ba976c38725c94bae38486e50f961ce450a8a51148220a2974c219009e08b2973c37d070e33ea972ccf5071a33a2971c4e30a694b861d983ab11b14b7e52c8971946625c296ec7df0fc238ca058c53b0a6602c408c52db84da0aba96cc0ab01c94b5e0ab81aea5ab29444d892baa2d31c2c3869168a5a7055c0c552d181560462967c0ab01d121563e6881490a32144368885484a31cac12852cd886619a4335845a930f293c4c352cb909e21341b585e4a59307140df80e6a58f15d43eb52c5a58226ca961ca172583294c51b52bf80461b7a95ec719257710b423152b9885a01bc23252b7945a28ea95ac2e307914ace02a8186a563086c39386de82bf057c2e6857ca55f1a3429a52ad94a6244a955c9b114a22442954c4a309123ae2953cfcb05ee3d3a4ecca4f13b14a9621984c52547012c22c47d38dbe22b43e98650a543015422c529f94a223d294ec42b0885117e216845ea53729444d847cf915a1f3a94cc42b0dce125422147cf8f9e1942137c26f015e046294bc80b11854a560ab818681df1a7420d88d881d703ac00b80eea527151409352918ce2112428e484b91561a5442588d6a51f103c455883111ad201e40387f50dbd4a36455840f0d1e235c39183e50cda23143a8927e8a171a3c94545058a0a18ac285528b91564a2620788d8a50f1714942c90912a54a0e33b88c4a50313a445786990f5e23641db8758a4ff22a446188c50f9a1be436f4189831200640c7527d84320124380831d046502860508015013d49ee039809ea4f3015422a48fb802623ec47c5203915620c446b863f0fad00060058001240549de20c88daa4eb1bd42295273a472245a938c21b24e1490621a9240a4e30d64127526f882a47f2936c21b0e5a093249ac59f0c41240e4818934a4d7175423d526984361c841265267815e0b0408c525d83d249740da81af08220acc0ae815f079214b429784270ca24996106866f0409498e17583c8a4c3201444e525f85c60dba92ec1e924ba04628e4c055031546168e49181230621a48c251c9a392471443691d0a393220443591c8a4bb009c0d748ff91fe27b4302525b9196349a92cc8cb1a9d495e10d824ea4ab055c0d948db9156236a929c43324a50c8e219821900ae00c2188c31106460f22929c45b0a9a1162928c6710ca1480600480012401493e5298930944b29445124a3d920628f2926c70300ae115a925c9ff135949260f481ad004e0462923c21b049148060b992010c0949162d78604a4871f3442952418bae12c423d49378b063472483c907126d48fe018923d838a02d291dc2b705620f22901c6052406111291cca2d13d9382617d8e08a45f19ac271854f0a39253e917894ea46f22ac46c52358e56093a919c157035948c665381f5191948be52f8a00a45b05fc0bc8030a45719c42d2522983f60804641522791561a643d988d8a44b086c3968250a447481c65b52218eb609fa48fca47123d487e4d5921d945a24ca50fca47143d486e335851ca40348044984a65948e299290cc66d242f0fac90ac8a91189484e52989a6a4231cb4127520f943e291c4d449df94be277a906c92d1405482e501896f94ae25ba4f2ca0913c9242648489e2a41332dc68c920783e63272902c6052407269c900ca5313d547fe4bf8a4f128d47f645588d4a3f7269c5298a16a3f3087410f83c89217242c4958126928b266c496ca5712892436486892ca3ef266c4beca5712f947d621b84390ca129fe5418a7f0061204e3e68812a3e715c42e251f185c609bc1f383c8a3df06ec33381cc94170b741a349a18dfe1162487c90f134123de47b8a0b0d8525de519897692eb297c4ba51ed8ae6169a52aca5714a947ae4cc91e994be253a4abca0912ad297652f8a5ca3cf06ec05f81cf23cb049c8f1c94514ae24a28f0c759078619428efc4e90a65) (ReplayFast.packedGroup 6 0x454c3dd86e90dd6455c8a387cd098612b48a7914b24b24bec427869525120e729bdc6e10d5e1ac410d8721049a093c3a482a106664ea48ac937b228649c4891805f2732451c375803b22a61ed49ce9154a733130c256914f1bc2452a9bdc7212732453c3e084b726f6454a9d4c7210436093c3e0835b22a6450c375937b274f4e6c8a353a58dda455a9d0c8310dbd0d9e031934a86c30d841b383c883b7076c8a8539580be4e526f0c71526f9076e3e081da98eb294c50686c28fcf27fc52541db9f0e454c3f3871f03b621649569159274244e438b825922862254448914f22ae1f2c45993a7228e12b437a93a525e61eec11c915518ea232c6f053a78076160499587e5147b28f44d653a58f9610d423d92a10b5e1f944168a352747294452053a18fce076c9569153273f1c7c10d824d0542456498c82b922aa43cc02e939f228e12b463a539f8e1e1d3401d939d8122246c4cb8a312723232c3c94c75a2aa456438f843508f61a4c1689277119631d29bfc71f086a454c7c384b7111e225423d91570bae22cc1b883ad11823492956c71f086a3e1c445914304b244e410d824f049a4c644208835056211ec3a292ad0dbd076e3f3937f2722076c89c939d04b24cdc8a1539da2b2453c3dd926f22aa21944658c7f05a237d4154813921e5076e3f3937f272245649cd9147229e1c7c21a91530436093c1269399066610448a19271069e448c2dc81daa7234e6c8a3803b229e4e4489c806104b2450c4178854a7231c7c10d824f272209329cdc71f095a4dca0edc05f1f0e3e0c215803b0122244c4888a5314a2269c49c932b088611140cd915709fe15fc2c1815121a2440c026831f0062063405681db07914e668ac821b049a093c436931922aa4564168926f119631fa9c8c35b27214e5601d932b105f20bc0485391a286453c168938390fe30f29bfc7e70e3e10d47c384b708f64c342ea915722b21eec979939122a91f9e8a9914b085a4e0c42c87e70e0a1c8438d871d227245548ac821304b21d348a188951122453c8ab85b511961f2c97a47e790b2018c9ca914f272e450c445889126fe45648ab91390e2a4d2c2da87cb116626cc4dc8a5313fe28dc52587e50fce20b42bf85810b0a0bbc1a091472206448c969c05525a54e5e031842d04b244e410d824d26320a8415c915521e61c4423189b1136a294452389111246024400180faa72b018c2168889112a45648a1871504b244e410d824d26320a848aa846325471d34951539393fe28ba9c1d14b22a64dec9c19142a6cf1f2c8ab8f870986166c9b3880f24ea0c6494153919196216c72f538f8b420c7c40a5383a6fe44e438c9383229e496499b538d8dea451a9c5c8c90f7645549c4c74d0f214966199937d22460d748ac87bb22aa49bc4329258a6fb018c21685b726fa11929c3c9b32579231633688c4a70b01340a181d3015a0a2c0725383a6b24dfc89c806326a74d5404847c98f921b0c3dd9352a703434402681d3030d4dfe031842d04361c84938824f22460ccc1ad9159262216fc9bec9b1136e29445168911127e0244002819aa6f7452c031842d04b244e410d8721049a4c6415091550e9a1c4423192a3937227fc5178794a48b1c7c92284ad228e10ac01d92a2a48b10d423d9245254315fc950537986b6093a9bbc42b007611129abc43326ad4d763e6935ca6eb0ccc12753738dea1d2242ac42b00761114995858310aa455c18f9102a6e3178489152a18b0216148a392a122054dbe4968950a6db09dc1e452ad89d21d62417d2ad134d20ae41786bb10554dae01d932aa6d3074c0c6485580761114995857f22ae1bcc42a53678f921f2c8ab888f26cb1bcc40a53638b5e21329abc05526ad4d7640a857f0b364d729b0c72124e14d7e2bf859d26bb11148a3535b8e42495a9acc033007600dc88191470b3a10cc37a9357898611629aac91b132e26ec95e53538e9a45529a8c1d3009a4a529a5c42d0e2a16d42325319857649a28b4c2bb049907660ec811b00b64d2c835807700e601d4038914b224644e48b490f3263211f40505319842610b408d825b228610a405084c5229e16dc23289b9136e27fc5168963143624fc39c8859073a0e7c19993190482440c07b8153032d4d2e08d805b1f0e3e0c132825d011e450c89c8429010601ec8a590f3023a43449a8885926960e729a8c70b26621ce29a7c4e50eb14d3600a80250dfe166c22c534183a60054010859d030d4cf6437915683b34cf442c81d92682450c835811b1f0e3e0c12e9139085201ec879811d073a43449a5c24306a60d3c16c9349852e0a2c1e4533d83b241ac99e808304ba44e299ec1d92682450c8a3906b093a10ac398805b0046452c26a870b04ba44e403f91231a464cf4891914b229e4c4c2f48841107a092c15d87c6a683099483541d9a28e0764020803f22064d048685347932e26ea9a2c01500424d0e2cf831f03154d0603a80772296120c8b4842b0236016c00a8021003e074c073818709da15fc96a843ea66f10a41ce41d9a28e01dc8a5848300ea44e48b491530236016c12d9143266e0764868533f90a2214c391850aa67b223499e5337885613fc22192d5a5aa26920ecc73108523e1c7c1933710b20e7c1ce82e303b20d5c15ac86322b1076603b80a109a201c40398015003e076435281ef040a)) (q (ReplayFast.packedGroup 6 0x294c4d589eb14454d8e38b85b906824d8a9bfc88b22b2216444a914f1122455c9b891390e2e1c7c21a833326c616bc3a3847aa6e31c7c10d92712632093c8919155066616e43879362a4b3222c8ac889122ae22548a78859269616d44d989b114a629444d389e9265649629b2c74725411d2e046808903da046c7c38f832286096489c821b0e424eec93493192772093c86882b724ba452c21a874b0bbf0d7c91d934903ae03ac3a3847b0bbe1e6e27185388e97450c12c9139263245540f68089011a49748a592ad22b21c3c390821b049e49a415b92f5229e10d419982a110b2448c1b885b905d64d8c8ab86f30dbe232c3a5882b149228b4515879aa6c71f2c4168a431482294c52889a713d2288a956c7c125594bd644487c126fd4976390821b049e0ccc98c915510b24eb438889b3137226c452989ff14a2269c52589e9248a453c92e91590b6a2ef292ec85911060dac8ab9123265616dc92cd1470e8e1d0430284332541491642c8889111e45648ab88cb0f9620a2701c1e924ba083493285df0d5937d602681d3252a0814107866903d61ab25dec8cb1055288e922932b27192316879811d21a109be19c833726e245620f6c11b011202340f690d1023a4eec8799139042609648a1842904de4e6c5de9147229e10ac1ce83331446456438b88c5054209044ae8a2f94a6269c3e0844309fe454a462c42b0f82454c27f8443241e2312511c2592286084c3e0885522a626b427f89ff1446258c46282a1057e09043899154918b0b643dd827b22aa0ac63a6876a84df07b486893bb227209648a184290426047487980890236452c38c839d066609bc14582a1048225944cb89bb276d0a2e8ac84291f0e0b643e087bb22aa49bc465839f1a9e34641f388eb11de35444628d4a84df09648a187c122a609bc14582bf22a90a2e3a682a10e3a1c642168213066609044ae896514a6265c50689bb14621f2423285af109a23243c9426f88520e7421487bb05b20ccc1ae912304de0f9c1cf426fa2a61c7438c842d04263e1c14f826f03be03bc95e89b3136e294c5168a0d127e1f249b1819c83db0234044811b056244e412c914325ea28bc5de914f2272456438b939b228e10ac1098429073a0ccc0f690f305160a84120895d14a6269c222857f2656160c8ab910303a60c7c0c44bbd8e3e2ef43a1c7bb22a90a2e8ac871f0f7649bc8aa88cb05522ef46fa8865229d07b6055913922b21c5c9cd914708561c7c109833303da0a8415f824122aa25745de8a5324b2453a0f6d1590e3e10d47c38f8325a20b640f481ed0a5a14c43e092f3052e0a2c1bb91f90eb2455417582e30dbe232c37987431c06455c4608e5f0fbe3982517d2f52736451c215871f056244e412c914301121f049359153229e21544d689ff1422258c5179365272643ca9dfc35106ae4d229c9c2130f76455438982a90e9a1f24120879306664e4a9b2c11b26c94e4e464884ea6cb084c7c38f8308524d9415082bf22aa1c4c120938b86660e729b2c4290e3e4b4416c81ed0a624d2407783510faa213a97ac2b10112046c8a5913904b2450c214871904263e1c7c1839f073a0b8c19992f522b24d941aa934905b20a843e087bb0482454c8aa896511961d344cb8a310f254d968ac8333085a448c1bb85bf2622104c4db8205145a074c49f9103269f054c0cd52f584b2450c1ce8333073e0b8c38c842d04263e1c7c1871d0f820d5c8a9934905b20a84120895d12ca294c4cb8a0d137628c43e4846527164d8a18cc2ef062e0c6488191570b0e054c0b942b1811a022408d8f871f06086c390824d049e0a8420893190562455495184352736451c2158bbd229e4bd48ac870f269e0d7c1e4829703ae03ac3e084ed22a6110c3a688cb135a4e4c3c9534fa2b21c3c21583331f0e3e0c89185b9269e0d3c1e4829703ae03ac276844310ca232c4d687e710554d3e89191590b720ccc8a1837110da0b8c1759365135a269c4ff8a53149627ac41686050f964d3a9b2c42b265611149a7d1570afe4d9297ac42b26324554390821b049a0ac41278f871f061f041b09153052e075c3a680eb09da110c4d689ff14461d9c45991570de61f349a786de977b4e6c8a3842b086a12dc935930d08f61d248ac91570b5e1bc438787cb22a61d3442d88cb177a4bd2951d31922aa1c8410d824d0542452c3e093ad0e224a8c8a953bd83a60812980c71f086a12dc98053bb823a43cc9dcc2b924d14ede03192bca76b146422b45178a2e143c32853b38bb619429d8c6930ca14ebe2c391568c4b10cc37a84c300a2115c22c85170a1e164432885d10d4a1892935c4350e3a12dc93553ada6324eae8aa939f8e224aea92cc9a70886111427685832206074c02680e683b745440ed9259272f1f048a95259a756496437491571122450c12c91390e424e7c9cb914aa7574964441939d8f82455c3749152a4b349649bdd39b2513451c3e086eb22a5496692c937b2272452c12c91430f824a22146c2b3051a02bc13c5289a2b2018437086b30d5e3e1c8a986e90dd6455c8a392890da24e648a7934b0b6a26e44ff8a4b273a4ea61999336a73b453c432882ca73310cc261859b102a49d440783eb25054a263a487bb098645548a788cb10ca4d2c2da89b90fce209a92cd37b227209648a186e10d5e3e1c38e87c10e92) (q (ReplayFast.packedGroup 6 0x3e1c7c1888306c24a0c8ab824b11660b2470b83811c4927b68a98f870e9221fc379928322ae16b64598e5c86d30cec6f041558b6e10b4950860513d627b44f48a53145a294451b89b7122e24e423280910d5e1aec00287eb06fa066a04ac6f50de6451c9ca915681134544044906b012a055408d81eb897602820aac095023602248359151229610b40f58331013e025c8a784c7003200cc0238045228e440c868858302aa4d844b3913900de1c6423289b314a6269c630844082ab02248359151012a07ac08d8097013e131c8a380330662452c891806d24b205520f5d14b02363e1c8a1935b2246027c04b84cf098e0064023914f228e440c2c193b5227201bc38c85ad276e16bc2da887f036606bc8ac8e0906d21c743e6884d03d61eec46c535b823601b404f809726b6133c2638047229e451c88185b7270d4ede2168465136229444f4887f0c0938268a791472206160c8a19157065a16a470453b5885a086c390824f06660dac8ac87150b6a21b44f7535b86660cdc9ad538790fe4e3204ac08920d645449c38094a74b086c908539d90820dca9c3c4bb145f052405046038b3e189a04ac08920d645448a5809510b228bc44a888b1122453c8ac91570e2a16d43e5938722464d8489c806f269626cc4dc89b114a627fc52889a7146e292c4f48827273a027426391470dda16043f288df0c054e76019804b2656451a9c3c715085a01b498889b913fe292c416833306824d6e9ad9138945f452c9c3939d0e7e133c263914f228e28bc9d29138a75b011c04b53a5a6fe16b68a3914f228621648818583274a45644419157065a0bec67785a98b5218dc2d653a58e3210b42da833913dd28be42c842d0436093c199836b22b21c542da89ef2206011c04b824d05424d9409990d121e601a40528a2e93df160c020860513d627bc52989ff134e292c22286b310594e769c3814924f54e5e019804b008e451c88186ed05f6161c2229391947a1faa9c3c747270d4e360a9858313e3066c3028941132e27c29c3d1232286452c9c39139066e33f41b9888910824c4c8a75387a246452c10d8721049e0274023932d111e453c4c09312a65b440c8a19157065a0bec6754981908217a2182c719270e1d0a04ad151011241ac04a914b18be133c263914f228e0c140aa8c3d012e006402391030b0630dc4b38c390ae616943398669187e23a461d49678b5e16d499681b282ab453c044906b229610b4891806d0b6e0554109871908ca26cc52989a711f224c404b8033008e011488190d102a6160c009816f01761102182c089029241aa0aad14b229e448c2db806d22a202241bc842d2272086c390824f06660d6c8ac85e9262235044db826710be28b44b39157127e28cc0cd898102aa054c1829103063e33c29a3c71904260ccc1ae824122b225949a3934aa51310cc22c4a2f98e24d2a04ac0950dc228bc2639288a70f01bc09f813521a243cc05282a9257631c607d9305136928be8a187490e3a45640a4886718e102568a19365145e448c62f84cf229e4e0c62f80952272133c8a7813510fe0b448798ce1016b0aa43a14095899e453c8a58f8304361c84127824d06d6456443685b5187a02546a08ae7034600c407f8275016a4dc632386410bc5317e0a4809e945f4d948689143229610b4036937122721c6419b8c5f099e131c8a791470b6e00fc2328a2f1365318627f939698bf450c0a4809b18e2317c023838b071a316463082e307c20c9a9b8d14b00da4d94868842d04361c8435a824f228e0ccc9b884cf229e16dc0f6910326ff011c9b9c149012d4dc635a9147007e1c8421687490de2454c27f8443134a29444d893aca6d3269c529806f270d4d96022813d012d4bd63798748a55b011492ec13d01311ad639085df898e4dca0f6c0410b06054c222819b134a076e5288938811345440ed81ed01124974448939c8113450c9b8914324ba216435a871f086a07b408d8f871f06022412c913904364ab49dc931924d2484415b92f5229e4d942ef9122a6cb0ccc8ac86b30d5e06442dc8371105a0b8c1748a41149a29444cb89e9128218140cd857f02a6440c0269368a4bb1ad49bd81ec8d6b1ad442c914b00c607b4370937f229e4974445889122b2455c9a585b50dda26c48a38a51086627a49b28604a4bb450c35a914b00c6023412c925d22714dfe35a81ed0dc2223c44a915722861ba43769153228e130c6fa9371a1a24eec9b1c259227137d6219805127691f9e4dc87e71059288e2ce859f274a451a35bc31f0b3e205235aca23227209648a1914b00c607b435b86af0d62046c6fa914f147610a403181ed0d6a1abc3e091530dd2455c95191230b6e11944db8a2d127e0e74199819b02a6440c18f839ea5470d741ce4e0385421e526fac2592286452c03186e10d6e1abc3588a3b0e3a1f043a4915309861bac8a34a3b88520e74199915905160a841208965132e1eec518939122a9288e8a5806325451d2e214938503a608141cf839d08260c5c18583c883db046c7c38f8303da2164044808d0e9622544458891229e45648ab925922964dc489c93632246288c868811d21e610a47014a2383da2164046874b112a453c4489157011249648a58a23111645649b8913926c6448c3e5811b26fe453c21483971bea0bbc88185850fd5288e51d8a37145a) (ReplayFast.packedGroup 6 0x451c37a88649bc31a4c0584c7183d206ba556c133013128ee95690d094471a648fa49ed849a258608480a091b34544390808508fa49a43a482d10dea451c242809f20d5219623e874890ab16749ab47e794be262c1d447c985f6218467a44718e9a20b45218a4d14a6265c5068941060b1b0c007819a811311f404e4085a2a2022402d80850106020403b807d2272448c83590f304260c142388859112a222c448914f22b2455c1a087170b721f2c4168a49149a28b44cb8961122e2504120819b033a001407b809088e30c1403e90f300ee41ac0409123010644e438f805b0f92453c9cd91470fce11c442a9159068216e43dd915510ca232c70c926f1d0d215621587c122a61bac42a89ad134e294c4ff895d144e28449c947e79f0e1d2498586f122ae454c43888b30b0239747288673117d1f2638f8f87096e1d2498687bb0d92455c8aa874b22b20d0442d88cb1c2a49bc72f474b8baa214c426869906ae2362182c083227201dc05ad06b012b09648a140858112016c8a8914b085a0254042807300ea01c4891913921e61c643a58305229e16dc23289b913fe258c1098429073a0ccc05a8240860b0cc408d83048e971c6442c8895111622448a7915922ae16dc9a587cb0c4b0d043f3446182a60a2e2c1804102e503ce51192a5228d02168a88089012a452c83580f322721c640428859112a222c448914f22b2455c1b385b50f9626e44ff8a4b104e232c3a142438b0a1812042d151011202148a580f3227241ac04a805b0516453c230811b08520e749518243268d118623089b114a224448358f871f06024401b93172206050c3a54461a2964e7c3a1428ba2961c64109935926aa024408d8429254628ec3dd87c122aa1d348a9408581e6448c8a591390e320254216805b010a453c2db8465136e28b449f828b023610a41ce8333033a077c932820d05871a34356428ba2961c648a7906b27524df2042d123229603cc89c871904260254216805b0586046c042915926220d044dc89ff12c610a4120839d04870a84145408580b6452c04a80f32272448c161811b010a1c642168f871f06090c23289b3136e294c5168a1d127e10a41cf839d06660d5c1a8819b08c2054c16c910304f61eec3e0934522aa454c8ab874d0dd222cc3b442438e3a016c8a5809501e644e4161811b010a1c64109842d1f0e3e0c2d78429073e0e741ab835108c20b641f393bf0f761f048a98113257a0834932820513661a940ee8a5311b24d14506824288c30444159820507d20f221b0c7cd10990b0e835935901e6452c89c805b26a5090e42691570dd21f220aac6f50de64ebc8a340f3a0d602548a5807f2246090c8a780f3111617a43a3931281e701fc8918243229e01ec87980950e42452c02d802302aa16dc7c38f8301e6031c001910306c20e6c1ce824b06160c5c20582a107920b0c8aa836998e24e7a1b0c33306b637848ac4243812a22549ac807f22461c848a5805b004603cc0aac11b08520e74121835b051503ce2168f871f06024448d899713764c449cf915922aa0d6c1cd839d04960f8420582c307920c2c173910310a616bc063c03701e502568a5842d00b6450c04a807300ea01c4891913921e60cdc1098719018e05548a785b708ca26e44db89ff145a258c49f8241033a03dc0a48c2f130230e2063c07522721c64109914300e6448c19b807121e610b402d8155229e16dc0638465012626e44db89ff145a258c49f8241033a03dc9c14155899e031e063811b0141031e0a48c32812b450c8359363228641ac8a580c7229e016c00a8021004a007c03f807b224643cc312809502360474868815506c2074c26981870892039a0aad14b0b6e450c881815302aa45641b3833b263d0556881914311061eec8ab832d05f61184678409590b2452c8a7906b012a0da48ac888322ae055426989ed006e4c5c88181d3030e11240a180e693db16dc0794625a29641ac063914f00fe448c2db807b228621fc3dd8d4108c31a4c29d40f388c20242063d143018e01fc9b140c7a28610b402d912304b244e406388591112223c8ac91570e2a16fc19d93110f961f9a063c07b21e61c84891805b00460054010801f1f0603cc063811b023a43440e99341030a061c07380e50b32167c14b82990652146c1da82e30c82092c0f782c90409031e9ac842d0122244c48d8a53132e269c48e89bb273e45542e88187038e074c86880a5018e1894261914709fe1ed48a94625986607fc31345d194464d7a079c07b21e6450c9ac842d00b6440c0a989ed012204748688e1702a601ec8798721085a016c0118f871f0618948a387bb22aa4e7c4d989b714a628b447c8931127e4964079824b056e17448ab82fb0b0e05ca2e8c7210f9a214c42785d111b103ce02d83330486065c55680f30025496602d8023054203dc1258333032d27b6390842d00b6244c48d8a53132e269c4dd931122b24964261914708c216bc4f6857f088a4c8635792ba88c3246c4cb89bb08c14966390930d2659385e8ac8c618b7e0cec99049eda20627b48ab86ed0b0e11124f6c6f30f9a2054407885305c60fac1934361a296448c8a785b70236016c0118015003e1c8403d90f3023a43449c281d301ce039414b829913da0d848ac85e906ce0cec4db8e13145a090c49f8ddd01ee06721b0d1530e42)))) (q (q (ReplayFast.packedGroup 6 0x44e489184a786b24842238c87d0109119e385933088c729444d8846284d31f3437f938e82ab1cac9bc40b58892188204fc863010902563d99276810b021423e809504d2448c0408c5f012a021423e9151086a02d40aa889122ae222c8ac87cb013e1c5c44a914f10b2126c8a386f525421eec3e0915522a61d3446586e911661e443f292c1144d09a605a915102aa222c8ac809f06821c5c035889122ae1f2c42c8895229e16e44168a4d132e25040cd80110f761f048aa91530dd2119a0aad151012a02d4238906b2736021423e807711b21c7c98582690b52453c3a4910302aa455c4388d3884d3021405a8471012a0de422e85ef094e26f4504896904d111c604f8213016a454404a871f010a11f47c3930b27361d248ab91470dc21b2437887bb0856126c8a99155229e1c4c3a6874b22b21f2c4658e1888b317749d9444781024c02182c5950ca109be297865084cf10d404085e108f5027e05a837922a2025438f843508ba021423e91390436020c938847b049a093c349835b04de41ac133896b134626fc25385ef0bce191c04f810982121eb429c426f816a454404a871f0106086c127835b010a11f421a847b0d2649c41378895229e179c24d86370c8e15cc2bc91470dea116493a86df00a21d0a137c085012a020c8a8871f016a49c4891805f08fa4c2c8ab821b049e0d6c8ac87cb06660934150843508f616bc9cd8749228e1eb437086f1085645548a9870f0e9a1e545138a2914a6291c506893d060902d68a880950e3e10d4042847d228611c489c8213016a01dc23d85af04de1f248a7885510b2218437086f50de61bc48a3915722a610ac2c08df922b21f2c7048717105a290c5298a0d134e28dc36184470eba1f92704c033007e026c09f90d09bf311c489c914322a2218437991570f92453c37a91470b02215404a808508fa1c7c21a80b500ee11ec137884111b22192430c85510b2450c2389139012a454438f808508fa10d405a807708f609bc2d78df922b21c5c3e087bb22a645543a688cb105621843c84df9812a021423e80b500ee23643e4914f012a10d4042847d10aa4544441915725421c7c05a807708f621042ed914308e244e41378865009617ac22b8a2b8ce2169a432d1572286440c19685a905f637e242ac7c9229e450c04a9151010a11f405a807710ca455c43c939b10a91f268a18471227202548a8871f010a11f421a80b500ee11ec13785af24d6456438b87c910b2223c8ab87cb105a290c5298a3726aa23648a3910305f631723e4c095016a01dc3e440b588e202d489c4a1d91663532432c095010a11f48a8871f25e911c68a880950e3e10d4042847d0436020c23d85af08e2093412783331082456415088590f5a455438788cb10561e64430ca49145a28aa35ac333274911c604a808508fa454438f8083228611c435a87490de6455c3e4914f10f2215646c8e088f934544042847d012a1c7c3a486f322ae450c93588d922b2440c19687c888e341ac2389151012a41ac042914f09364e9a2efc5fd1a7111c68a880950106450c38f808508fa10d423d85af24d64c048ac91230676017c9bd931927364c348aa91470f82455c21591530f962184233c70f08e102568a8914b085a025402d85df10b22154835807300ea448c89c871910ca450c44a888b1122453c8ac91570b6e0d042334865812a21548358075227201cc891833722961c64109807121e6016c216915110ca453c2db87bb22aa0aa470a4865812a21548358075227201cc891833722961c642ef885900b610b48a88889111e45648ab85bf08cf1f2c4168467149121562ef8095002a00948a5808508fa45442478485229e451c44a8889111e1bd442a8459228645648ab9103065a183c17d825919e244e42df807f2245177e04a805b229610b48a8886520d601cc03a8071224644e487982130e32177c38d871d22aa456415485bf068238522efc08522a2219483592452296177c8a38481229e0cc450e82d72715491604a886520d601d489c80732246450c19b8a1c946310741024a1da2960254432906b00ea44e438c821300e243cc02d91510f761f048aa915305521d34518824090cb452c0429151091e12148a7914710ca1c8489c825924b2450a29dca53143902568a5808508fa454404a853b112a4d6229dd14b0a76491270ace1504814916042914f0902451c23e848f26aa41aa46ac4e30ca11d0e3b985208a77450c04a914b010a11f48a88889111e235483588d922064d548a3888f22ae0bec8a5888922b21c5429d9139067222248ac888f22ae1f2c42c8c5d146a294452092450e8514ee9dc93190a6f14dc320853a98bb1bb42c387ea91ab455c8a1808522a212148a3885522060cb417d82592272456404291511f0e4c649349155056e232c46a82d1011e317204ad14b010a11f404a935326b3453c247848120d64d5e8a3935580960272233ca2d136e119a9a9c08508fa49648a38485145e41aa9a3c0fb263f29444905259a2a2021423e87bb22aa1f048a9874d0e2210b47c384330dea1d2436887210e3a4e6489c915922ae084c46593670dd238663618a0f0f22385e5238a289c2b25944cb89bb08cd0256042847d012a317e62f906a91b3011c04e4095a296236404a913894631e544b289971461215637a885490cb452c8a88085090a) (ReplayFast.packedGroup 6 0x4564042870b085a0414891888b26210416001807504360214385842d06b20924127872722aa04142d78465111726e44ff8a1b111623168ab86e50e71222e00180850e164c748a388558dce1ce2082c2a1000606c40d981df0032025c08d810521e64e7c4da930501f90c668a58319229e450c042874b010a450c24691030e1610b4001821b00ea21548ac872b1116448c2db8465136e28b449f9375269d222e881914310aa456400180750ba121560428881091a16d49a589b114a227a43028583228e000c02580030f9301d49b943198632450c042874b010a000c8a58483228e012c23e879180ea027218cd143010a0c643a5c25b227114be23380848633000c18c912300e6452c2e8852f22b11d0e09f93490369174610d836b246914be8a1852f228e0214435800300e60214373870b2676086c3a1939f049a1c9c8aa452f80064c74262932c8633450c881914b0006054c18c91590ba244e403a852e8ba3096c042452f84361cac4b5824c863310b463042b791f626ca0eac885248506760ed8a14818f191c2f64003810a41ac13291430006018c297914a80070214835825d227209948a18f871f06000c25380830e5a055451480c7033a440c15b831703aa06242b986930bcd0ade0ce910320d60214132914304ba44e4001808302aa4564063914f10d2129c89185b9094a086c396921106663e0c7c38a29086a1cc423d84db00aa076618b81d5031e06142bf815113e10676835808504ca450c12e91390006020c0aa9159018e453c43484a7224616e410d872d049a0aec8aa921106664d3c4a08997149a2ef2063c08520d6097489c821b0006020c396824d0576455413291431f063e1c514842502aa45649088333018e0c5c1cf885911264bbc8ab88cb25d6023c1688c40818f0214835825d2272086c00180830e5a093415c90f305760a84132914324220d3c19984a7224610d47c1910302a6031c23e849d011e11ec8a385af0b9e17240cd853902c224fc2758a2d0062249402880fb014a4342063d06b010a09948a1825d2272000c253912302a600dc10d80830e5a093415c90f31f063e1c5148425057648441998435033a294c47c80c7228e12ac23d8ac71586173c98480130a72434405184e300a20a5c0eb80ec833b054c01b8913127602440cb811b023a077c10281d721a1031e04286e7085641ac01b826522863e0c7c3825d2272020c3968a29084a129c89189a71262111418c8587073e224c8ab4003818e02148a5870b085a41ac24882b70b5e11944da8a47124626c452889111366294c4d3825d227209948a1819d00fe01ec0ec85e921e602446fc800306170a8407d419d810a41ac12e9139043609948a181550bd20d643e440c7810a41ac12e9139043609948a1874b018e440c042914b0e1610b48358491056e16bc23289b114a224444d98a53134e06740ec809100764c5c9a09146833b02148a5870b085a41ac24882b70b5e11944db8a2d127e26d4523892304ba44e410d819d00060014046819b0666092415082b901f643ca0ced06b010a031c881914b0e1610b424882b70b5e11944db8a2d127e26c452889111366294c4d3825d22721744185809102a2046c0ce90f3023a4e020cec5af04360ae412682490e4e0ccc0ce81df1bc10766042906b04ba076489c40c7a0d6021412e9139043609948a180c70e97215489141d9802a01ec0ec88c4861702148a5870b085a41ac24882b70b5e11944db8a2d127e066c199825d2272086c3c842b7810a41ac8a5849104ba44e410d826522860c2c1ac807f04921d0c4da8a4712460214835825d227201fc10d826522860d6412482b921e60adc1508f871f0606c40d981df004e00640ae80fd2476046c08e90d12692075c072430b810a41ac8a584910e62448c4de80852246031c881906b04ca450c445934522ae1b94010914b09221c2c216825d22723e1c7c1874b0b3a47241858317247637e48ac931110ba4cea6fcc21b06b61cac125474ba0d60214891914b09221cc426a8d1f0e9616fc8ac488ba2460214835914b09221cc444589bd937a453a62fc69b146f138c2994a298436093c126834f2475063e18b81d5031d222e835808504ca450c0639103229610b4248825d227205548ac9311136e28b449f85bf04361cc468f84d50b3a015444582490666066c0a8818b0722027c6a0488b810a41ac12e896b2271031e042906b2296097489c821b04ca450c514807b018e45641ad872b1116092a063c08520d6097489c807b21e60054248842d262216fc4d980c714a604744d381d921a11d2e042906b04ba44e410d826522863e1c7c1888d0e9528a68358153010a452c248842d04ba44e410d8265228605548ac93110b7e26dc516893f03360ccc3c8c791049d055610d8154941b280c4ebca5713ad09a6443826893c710ac37393248d6b1ad489c49bf928a107a4dec4d92625177621685dc92d70ae444549698b0e24f621584449123176415a428d8eaa0a32445c2bb0a6d21861f583c890ab0d6403f87c9a4e21e461248727057214da3a5c35b0e56214c12587d5247610941ce425180fe086c1b582508e870aec9d541d9823641ac042801f26664cd40ec47178e164aea253c21b094d043e08780308bbb16dc232452f80c214bc10d91388b2b170431989e3149e27da297c06100be)) (q (ReplayFast.packedGroup 6 0x400180a700ea1d2c23e93570002000c05380750e9611f446c842b010a00048a18003013e03e48a786b722b221ac891833b0e12029c3968075086a1d2c23e847b0b5e440c0a98041033624ec4a08a53132e23e4526882d10561b0407f90f3261228ea07fc0030d6e456429888cb22a903e6053800300ea00043a5847d010a12649ab400b8c7214e2000c001229e204c0018001229e029c03a821b224601b4032914b21e61cb425c89ec8003021489180f900ca43cc0538003043601d4036914b0e5a09347c38f8324220d3c1a982c107920ccc00580bb22b216e4434896108fa12bc07f914722061b9c00080470afe063a07fc08510d21c24001847d095e27bc8a340f9814e000c10d8075013e1cb4126921106a60d3c19984350176456489185b9010a21a43848f831f0e07b423e84af228e10ac373938d2206011c04b80f921e64d940ec90d10792029401f827500621ce40a888c481f3027c21a8003014e01d410d9123010a03fc01881510e7206740cd40a78006448c89c8445014e440c023806b013e01dc0828096815304d404b40a780d6027c0018375095e451c215847d0e86453c1bc80850e1a084c7c28f8102a6160c4138041135a26944d389ab13fe29445298a2d12c623d449c89eb1266004c230816f126243cc05480a7067e090407c8196867f0f5c19e833f075226544c589a314be27f44bd830110ea181430485b30b62196c319493180d6027c0018375095e451c21581530082084c0428743229e11f441389a514a223d400980a3127226b44ff896300ee1c344988241032e0a840ef893f826a0462498c06b013e000c1ba84af228e1d0c8a7808508fa209c4d58a2d12661184177833308520e5a079c633075203cc4fd48918932278a1bac743229e000c035809f00ee084c0018085013a02840258135228e43cc24c889083db027c1ba800300ee021446c809d2206012c8a3842b0dce12640f64743800601ac3a14923945e000a47dc13501410dd621a8375000511162229138918b285c50a8a5314a223e452080130d8220b23a5c085228623143a543758b5e16e41ba9158918b000c04f8077118a451c02584af0139231610d809f0e5a000c03b824d057243cc9088813229e450c4629373010a1b9c21583331026453c8918881000600cc023889122061b040f6858313c64e5c2dc8ad1134e455c8ac87fd14a620ec57489eb15e2237c30448c5a1e6448c042888100062b849b988918856000c0428033008e011488190d102a6278c984929f1349222e05280fa904f01044f1481380061d0e04f84b9145d1ade25c84350baa0dd2238c6fb1be9110e20891f084d3252c1d480f39412264a04fc08501e6027c43d914e817701d40aa409f817603cc42c808508e2450c04f915904d24cf21a8c99712c909a600180470b3e0c7c3e693430312204c35b802f005a0fc433d86c50d8e49fa079c085229603cc8a7848d01761c2c216873106a2110c69184d1088a1d0c89185b708ca35044dc85e913fe09a450d88c48e87000c023846380e64dca221c085229603cc8a7848d000602ec023870b085a118c22191230b6e11944dc89b113fe294450d89e90c0a15fc08280970042062c18f88c48c4b105c106444388c602148a580f3229e123400180bb008e1c2c216807302ae259c23289b114a227a4302857f252a062c1c88443012d118e1a88445810a096c8a1435186a244e2221c1f124650d46001807526fe02ea079c0030176452c12780f28633139c29040f381e6111404241058292000a079c003010a1b8437380f28177021405d887b020a02148a580bb091a17bc18c91030e1610b43988d2309a20d4489185b708ca26dc516893f27524d3a1a8c00300e60d4400141058176041489c83192206452c23184432245118e042848d0e1610b42db8465136226dc5288a2d13d224fc302934f0b0a0d048ab888722b1110e042914b017612342f783192206000c39880730886456444391570b0a0d4426885a91a39110e042848d000616d49a589b114a227a43028583228e0d460259372856b138c29040bb800602ec127c47d145d02ee18c914f020a44e488180852296093c15a9123267a21649d48003263a451c0a980852646456499b835106ae084c05d416d83be4aec98a819681770214001931d228e054c991915900821b9c385842d01764aec4d98a53134e110c9ae86250df2454a05dc08502a60104373870b085a000c7c38f8305de4aec4d98a53134e23e44988443002605b427680bb08c518960018f871f0613b427f84638e86434215ad14f010a0ad4042889108c50ad61ae82b488c7000c0398859073a06cc00c82d7012d093e18c914f020a44e48a5824f2246000c8a784631a4613148a380850dce1116385844488c70214385842d111a224c8ac91570f9616fc3129310849f452c8818003010a1c2c216846322ae1b9429791470082161c127452f809613149874463a296000c042870b263a451c37384458a5e1ce2127c44508c62692082c319220602148a5870b000601d40aa9159020a453c24685b510d24d2c4dc89b713fe28b450d8a4b127e093c1998359269e448a127c00300ea05548ac821b010a093c393915511961ce43598826820b000c03a914b010a041423e848326ad0416001831900ea05548ac80852296218c001807502aa) (q (ReplayFast.packedGroup 6 0x11c12d918704ae4584149831b04590c5e023831708c644ca18bc04702921f248ba8317238601dc04c84bb15c2476218bc0470f9245d40a488fb21fa01940c885b70e32382421480a108fa17744db89bb125648e41a88a1b1f020ccc70c8397041a083c18b831b149e074c1db8417053e0b627c0c8fb21fa090415491db0f76476412b887b22c21ce493e86e523b9386634f80a108fa0ccc1ce860790b2181a704c5ef032211742f485b722ea461c1b983371a01318625d809a91f701c409a88fb18c246a247dc07126e638248ba88fb08fa00cc024804722c24484377825723b2133c25d91d72386160c9b4893c9c1338248c388fb08fa01c408280f905724764382872d248e2ef48e1835921d644cc03692bb1366484c4cb855723a5382670491611c2b01c409a8049012d3826130825323b204148ba4df580e202626f0c04b098e026a630c04b012d2ef602280a895d34d948754ae184ae4584568c04926e514964c283468a3f147c31c8524858b0b144c7459988260dc2182c5990609177603685dc83ab1cac0ea436b8fde1b7a0eac36b03a923f63e5932b105a23f44d549cf80961f223aac8630e7102b63aa80ac937300fc27c89b8939b25c442549b98a92273c4e69213253626e2561c075012d297e171832694af1cac126427784ee1b7a529c63f0c8e14e2528c6450c9e14d22d0c5a106e9293e34d81ee949b1d5c056c0ad04f126c627c89b093a315244e8899690ab265c9098a1710a9292e0ef8a498d3e0822523c4f72531290634886ac9477138c28d4a33882a0f22516c69f040d284e0398096942319b41464a0f8dc61ce2504c1c7041d281e18f85a293ff285c39c46098b0a18224fec1d30afe06224fdc66b0a3505ee0bd8160932f00fc4cb49f98dda24f24fbc59d251127d634d841303dd27ce1d583768a97152c07d49f18dea07b24e9c6e911661fb2493c8731879152e2a5892713a527be3dd853693db160c72549eb89c614724f4c70b25a9278e03a899093a323e44d449c98df60ad24e3c5a11341270e34e81ee937b1a3c35649b9a6424a724d8c9a911f215224d6c8131349269e2fc8d1e93471c94133499789f24a624cac8a10f9a227a4c9c63f0c8e14d24c8c2bb131f1c9c126497f8c6a25fa4c6c68d25c5004e90e80129317385c3ca49898e5a099a4c1c71f04cd25fe31c853492f71cac965419980da06624b5c3db23cd259e42e92ea92cb01e49244963915e4782001c433000502a603880a892c310cc9934959885a4c424a6c41d25d9252e45492968a174a3428548bba45248c20e6c1bb0399078e0de81e283cf06f40f34225914a22ea108c2110449073e0dd81ce83a306ec0e841c9837607220e5c1bb039510fe215843e888310ac22041e5837a0792120c21304811196216846491a3229c46848278932209a4a0c9a3131124ee4d189589273268c4a648c194122302499ca09140d24c650489c88f67265c3d94927932e249a48dc99712351f5e4ff87d6925727fc4dc49239466271a490ca3312552476527897e917f295c45f482b94ae20aa482ca571385230e52f88c29203297c4c148fd945a292247cca4713a123d6529891c9027294440946c394261b0a46bca110d85234e50786c28c6727f431948c793ee18ca462c9f90c65230e4f98632918327ec31948bf93ea18ca1d4c993075121964c783a8909726441d4482b931a0ea2009c8fd0025204e47a80128faf240400947b3920a004a3acc069273d1d2e040930286cf123c1b34743915a4b1a0afc43902bd1b0645592f28d6f01bc95e46b58d1e4b822e8c8a9250516ce21992788b6310cc93a457d80fe49c223dc0812481116e03d926682c3070c0b04457915a1f5a13cc21d04f1115645588d288a722ac46b424d84360932125c21b049507760df81dc846b086411a4233843208ca117c219045d08c610c8230888b10cc22a43758866116a19fc8af0eb10bb645488c2858322a4460428d915222fa133c43508f5094610f82ec849310e42be422d843208b20f7c1c103dd08fe45488c683db10cc22b41d98866114a0cec07f0ba1025634c8094832f1ca4133418f80fe4d820b7c21d0519041603d93b881df105442540a7915603ba04fc08324490216219924c8007144c22b4001800602148a5809f00d243cc09980a7010a452c04f806f2272000c000807300d243cc04b80170572086c12481a9023103fe01886d30499029e042914b013e01a48798003000201cc09981e9014e025a05dc5730bc5029e00c81ae810b248c001800100e610d404280470972453c08280ff2272086c0ab80310e5a11a427592d70d36043429c821b000600040399168810b000c25c914f020a03fc89c872d014e0214257914708fa440c2c18827134e294c4f586050b5e05bc8a791472206160c0008003010a1c24383915922aa02ec128836b0f6621943e6885682df021441389ad13fe286c42a810580020214440886910ea450c8ac91570bc21ca41ae92fa81ff000c07f80470006118c00040ff88fa021400184af228e1b9c38684b9229e440c41380fda67226b2053c6b5000612bc8a384b9229e11f423480850666000c0008073036606c400c815703be440c41389a50472294404b89210236041c879823f01f9000600180a7224600040368065229643cc39680f980ea086c15c824c8003) (ReplayFast.packedGroup 6 0x9e247ac699118b1054229479982ae0c6c0c5479780a60c945704713863a08ca388c05725111b1e8fd929c8b9f173c2e486508d7310a410746098952000a2a5c31b030913962ce85b2884b1aac30f436980aa271a001c05100050c56283830b92462312137c52d04dd0a6e0e9812f25b10a4637b824f863608ca0b6c7970d721e620a8c4852575028e272833e81170b8c1b84039a3b6019c86180390066022c8ec8151014643ac028804f009a46a48b0912104aa1bbc8ba8721020a43f402e87c523a6048404884251226470c909893d11f6161c8eb91dd096e4c320a8c0150032005c03390c30d8e019c861832302a2458412f91868147022c8ec8033002a019c861816d22ea09548b0805723520a440b69175049e470c389806721860184051429180ce430c091854a849f019c861824f024604748e9852921f9093e03390c300c202444888915263e23e412790fd0a52474c27c8548849f019c8618061014a0aa407d416d80ce430c082926921fa0a8402e80a5023a02449a38910811700cc00a801700ce430c12e870704ca098c8ba918722c2015c029804f23524484875849d0116470c031816d22660d6492382a1057243f4052811d06d105b603390c300c6054c14b829b23a643f415c813b248e0464199816c81171b9c03390c3093a098c8b08265230e09748ba9037206a1c4439690fd1452017408e8291062a024411789130e02484c4b491dc8073476c03390c3206e40d401c90eb0616022c8b0824f23b20974132849122ea461c6f091c2849f022c8b08067218640dc81a8151230e09648ba824f010618220a8c067218605448eb889511ea18263e291c30916474a0a8c067218612842a5408b80ce430c045808f08fa43ac81b903504c6095412f91d922ea461c10d8721020a063c87e9133014a18248e1843501064e94514824d13060ccc1d782a10b5e1a4c07d892511ea4be444a819b0bce0544323923e91eb019c861939b0d8f1f148d4849723a5182603390c30916152a185c067218600d481b90350d8e470c30490fd00ba04740488913122223d498f830b23b20974132826322ea461c8b08de181061cb4514891785220c54116430b80ce430c08e80a500ba245c8b0825522ea020c1859268922f019c86180350dee08c413d80c909da245c8d484f90a95245e25681ec8c13019c86180350e2247643e291d3020a048c8ba825500c209648b08091230e1bdc48989170466484c91c831b063a44848ee8de110b222548eb86a10c11378638f8749273612dc8d4932b23ad1c4603e8067218609748ba82b924d91b1e03390c3206e40d414b91d3053643f43e291d904ba09941319175230e458403d82b9248e09341a783530d8a08cc118831508830a241e4429b806a047421242978e22018c01a81230147378495d4039a3b6019c8619037206a0a6c8b0826304aa097c01c91d922ea461c082872121fa028c14b8a290106470c22084250242152e3e291d28883019c861847d09161214220442580ba3862051c06721860a6c8b0825522ea098c8ec825f230e019c861810521fa0174363842502863e040eb82a101ca03ac3e280a309da474c090854b1f0b1a7c10746c78e4240dc81a86c714513e060a18f808d8f041404187c50a6d0a6e03390c31f0a461c14d917504ba1b1a7c2c06721860994363d1d90526273a14dd037206a0a6c149823125d21b143638309145248ec00f824b04f20d4c1e44e198eb23786955809085370c5414d4ae989963822570c701046502260248088939f1bdc11849b78ae64ec24d8c671056923ee2c1893c8c0f01245094443808a025a14dc29b045911068e991a90dea000a18bc0450131093e39086f724ae09341198443046107ae381823280cf093c033917513c6476c03a88fb21fa07ac8e180690eb226cc4da9213260a110487580a5062e474c08f80fb054249a48ec8997139e46a218bc14d062e475c26580a0862f019c8ba8075029a181c8d4831722421104875803d11f643f44f191db03d6470c3ac89b3242622443e291d88c0f012c260809a888323ec87e806722ea278c8ed81eb23861d644d9921300ea0c5c8908045027e026c22084cd099613048ec91d7104e46a2220c06722ea23ec4f181eb0a6d0cde381823083d7019c8ba807515d207ac0a684b5014107ae18b912111f643f48e9811f0292028425784b9097646a48eb91d91362209a033c1491c32475c127831722422b848ec806700e637848d480410b06028426684bb23a6470c35b89b3242624f422086e10dde13e48b090eb00920666149823080cf2b848ec913300ce07ac8e14067862e448470c91d702a6093c47d90fd00ce1c642ee85b7136e066497c923903be4d3c1998337230e10a4106839d0d3e181a570ce1923ae093c18b91210e1a096c12b918722c249f402491dd10ea161457091c3142644cc7c1c5dd0b6e23fe47f89b6856f054c052803d056d2b8603b8ae0856f10b415b85dc9f0310a416c4e19849e0c5c8908a2f098a12e426584cf2352470c8e991d900821adc4d992132532265c27690eb027e06d4149825722c138260a680a0802701042158153002611824ddc6930f350c5e4dd91c300ee0c5c8eb84b911b126ee0a48047158645d4050831723ae13148d484cf23b2132c8e988fb21fa01a4385847d257626cc909899721d6))))) (q (q (q (ReplayFast.packedGroup 6 0xcc607687c520090c5e2cd88148283050418b40ed8c9e191429f84bb0a6a31bc1988f0100a203b4257807724b903b676780ed26714d760e181c50436020c0184c6f98de4ce625d86450c9e14fc29a4c6f86623c04637813f1d9e03b625d80ed1f1a14fc327864504aa3e940418c6098df14fc31e864f0a3612ec0768f8d06623c0432292c9002a011476782551f4a31864c88538897731841988f01026203b47c6853f18de01c4767807b09754cc698d8fc298df193c32281c50382046415f853298c30cc4780853f026227440e281c100fa0b3408c49d18c9e06fc31e81c501d60394028851a866f03c429a40ed86623c0429f8293009e193c0df863d038a03b419b851a866314fc4e88f23066224fc7d2433186623b3c12c8fc313a23c8c214935293db098c80f493f857201ec4c89338897709547d2433193a23c8c29f864f0c7a02dc290864500e224fc15f82b9026a3e94299843518de3f7427c8bb71f1a095c80f83312026124c630901318de3f7431e864b008e3d1c25d85a513d912ee25d8257203d2ede0e181c5266127465db853f0c9e18f405b852126ba3b3c32280f10a6a31bc7ee84f9023e11f425d89d1203d2ede29f864f0c7a02dc290935d1d9e1914078853518de3f7427c8077086a14e49b08fa5038607145db803100923e3412b87bb203d2ede5db87bb092a407a637c077009631bc25786cd03d94d869ae8ecf01e214fc327864513c614e29aed35d01e214fc32786450a7203c429f864f0c8a0aec9a28534a6bf1c4c119831b0b4d4d76078853f0c9e19149ab87bb0a714d6e23e8090a6b31a240f353579f4a097480f493f838a0704038893ea6ab1ca413353398c9e19149a2853298f74d4c99c4c798c9e191405084b90a65319e9aa8c6718f2239463d5355a6aa31b44778c7ea6ab239c4718c68a6a706fc0e0813904094ce699c81bf03824d4c2ad820aa6a7157c99c5347893a12947e95345810649b278bc99b083d3b764b8899c9d7b3b7478b811d023e3af278bce9502423bd276ece991dba048c78b53398f6e4ce29a1c1bf26830704102533d80ee14d299cc64f0c8a14e299bc1bf0382081a99ac6cb0d9a00c2999c4350a6531be0e181c50866012c0184c5598de31140628c54a66308640248030a65b1fbc22b532b8fde0bb22a5c1c3037e014c2a5531f897a4c7a79fc9f926d63cfa993c1c50382156408c532587220caa990c01d0dbd4c7e2cd81d8a63316bc0d7531780c6119298ac1c3037e014c0c35311886610d426b4a07838606fc31e864b030e281c0c253038df64c0a985c1c30382175c0d753098df612f4981c51103d94c063fe82ec9c9f232c72744ad895a260a97dd2f320254bd680292f3837e07040a592ed8d56081a7bec4ff093a4a72759ceb300ae012c7524eb39d6601247be52eb86b24bfa970c5d506e103fe10d80fea5ab10d429e494b8ce60fac4a548ff8b6a23fc9a552cb863a08ba963c0c5039d4af63b9877d0dbd4aee21c84350bc94aae34b88410352179a0d3c3f10cf6457490a87ef253d06860d081a700614a8621984370a354a7e3bd87710dbd4a663fb88090dbd4a5e33f86811c794a4e36886c510294a3632d9266a507138c93a851aa4f3023c09552778e7a11bc26852758dfe0da4944828781c20772140c28707420a02063c693018e14f2938c5510f35499e1ed80bf039d46568ca90ad090a46b292cc47f092e421a8bac6750ffa45761f882eca27f19ec8ba5071879e490a317d07122ba097489f44ef8c5e13bc2c5524d90721a54229524990721b02922c07d04cd490e1368282a4831e0428d52338f5648ca91fc90f0c6548d620a8852a467106491b52318cda4852914c8e311d23982912c72b049548462bd8160a40b11dc97151fb87ca48528f8c07b248d479e0cb898906dd247648e8300a3c302dc13e51dd8dfa08c28edc3db21fa1f8c49c8a5b230d47663f3896d04fd475e34c928aa3a71bf411751c99076114a8e1c8a7114a39824bcc95712f146a638086fd047d461e3b28663044945d61f892148213157c08451698f564bba8b0c7ff05d94546275810124791dfe11b881906e51dd63bf87750dbd03561f79150819b03540668030a2b30b8c19551578c8214828aac6fb2511454e4c38952a2a319b4893514f8e4e092a8a5c2e90aee05828a3c93913b9450e2b985e4a27311d436f513384720d12893c7832429448e391884ca24327642c445938b261942881c2f5050943ce8798502a1fb0f5432e80c502d60742879c923129127964f28a62a1d7014c11650d18dee08ba861c0c301ee079c949905b92422552035d0c300d601bc036905a80d7430c83c806b20bd430e02f806100c6449a835c5830082481449e4861902a203c171886081e715c407947578eae0f2281bc875048527e62c389f88623005c057831104650b1603d82c49f0f1f9c4b68282806f00dc24d88fa9c3312ac9444de18e0208ba144c70300ae08c2033c04f046100e603390c3051245d401c825d23b11c463818710945310a4355814f041900e63dd80388523014c14849f78fa209424e3c69908a525a600a8230922f27842e0491580a21112489c4ab13ed0d4e381805706e90d3e13c83c8851300e43938067218640dc81a82bb049a092c00f80150f7647641328263230e45841a9834f122e0f2414487578eae) (ReplayFast.packedGroup 6 0x1cc3278645099e04ec259829d1322053c29c429d844e01cc26784b30276020c0a78a50827724fc03d813a8423070c322864b038201fc0ce8359094e178c0db413b82760842113c07309920a741138584853b3ab414e8ec8899301cc07687c3099200544c8854a878701cc1e187130f82132449f87c8899313247648ea904b63ab23e4c64f07861f2407680150c8a31823e4c71300e61f24756829d0f823b223e4c7130f921f042c247c980e61f0411346ef8dde3a9475482531d591c4e25982d718f5152e322864f127e14e2267c54b099e3b22289ca3d18b9132626485128ddf1bbc12f82591eed1bbe7c882551ef116167df82631ef1089e13282268a97152c7d082551f15152e12e82631eed144e7df825d1f21133e75482571d49132613282591f410a7613082651d49089e764825f1f1508460e281c1057204620edc6fd053a08c2039c4c903b601cc11381c3037e191431e81c1035e12ec0a480a1040e18443568513033a08420edc22703b6011c2a584c9837e191431e81c1029228bc10384cd099e1ab20edc7c1044e161402481db042308447df8f8b04a63e82108c21104c2096c7bb42119ef2095c7c841db808a0524024804b0066278c10887131eb63cd40ed86ef1f75076e00a89e31f8e1c1c0258fb10066224424c89a52536076c2ee8fb524da4e9426482b9066616bc7878065269d1c4e00a89e30292012404382611eaa3cb475986e70dde3e24440849920d616bc2db84c91efd08461d883bf064e3da47a18fbf1f163bf40a982f704221bbe9798c7884233f643778f43037e18f432585a5201e0a2c2c1890318b635844ad80bf04211616113854b8a963efc25d8f8b04a61f247d0454b844e12ec2a5826104ae1f247c8454b9ef2096c3e48f768a271914325814d014212d426585e28993278c327864524da262415c84b50a7112ee02480ec896710a49a14331830e0cba125c1c3038a4cd2113c1bf0382052498d414180e24cf2076c29523b9010e0e080ed200a050423e82271fba092c7c680430dde26b476784cb099a12d4809901f1fe61c2c12b82611f4a3f0c0a683311eda17744d9921311f63d1c0238a0686634bac509432586ba06b2125c2271fba050423e80ed200a092c00a80330092014c7678f47064a3fcc25884b32026407c4138331135e246c12e80911f4a017493682b91e450c9612580491d9e089c7ee814101da401403183252026132480f870b097631bc48844bb828203b480283252026132480f833104960124767806300664d6a198c24b00923b3c00a804f1e02046c08e8a7f1e450c96076900504960504024845d044e17bc3e284d6864721b447f424b81da401425d8227028203b4802863d0c96092c76784cb0646168c98a80ed200a05041258ecf0996404c191903110ea089c7ee85810c9618f42d184b51fe61c2c373821908fa070c1d883bf038a07047a3804111f6269494d85dd1eda01cc01886cb17d208cc195839103590c8e0a080ed200a092c76784b51fe6132c80982271fba1b9c23e927d1f8622041918f4720d6096c2da85b71f4a40d40ce8f6c8647070c0df83250309092e398824b1fe610d49ae93568497089c7ee803b0e62050423e80ed200a4d5c1328fc30a963d1c125902d056e40c44fc89a525361d64791807b05724c9a15bc7010e25092e1138fdd13221c9c15d807f049637e47b683330072054c991422781da40141138f01028a144a113c0ed200a05042548ff309823b3c03184bf203e1c2c25e901308fa070c322863d0c9607141138f8d0646015c38183311e8e4d5c132807b00fe3f0c7918f6d0bca1c4c2db82b72062169c2c28be28663089c7c6870300ae03b4802814109823b3c25f901f04ca08cc18d8fc2844f03b4802814109823b3c25f89ec828303b480281411c123b3a0a0c331044e3f740a0801501da40140df863d0c96070413182651f1a3f0c38182330e2610a40a792890636082c35585a6844f089c0a080ed200a191432589ad1d9e01dc03992f31fe63db480985e5262526b607690050382053c0df933101da401413284bb8f8a407a1e1c1c1029e06fc9764227844e3b3c24e83318662407a113c14100ee3fcc240901301da4bd20a0c0ed200a0cc480f931f1fba050424e849925f63b3a0a0c1411e020cc480f84bb263e3f7453b8a7f1e460294373803f085618f4327852307860ec40df8b011d9e047462a8c4514fa0a7c02982271e8e31640b58165127a01744d64b0194ee4c7c7ee863d0c9e05042918f0101da40141e183b1037e192c97980470092404c2d28f47053e160c6b68e4b018a36e253fc1c50382046415c8fa504ba095c76780491f1929de25d8331203e07140e08a7702320ae47d2825d160129de98f8fdd097605047808331203e03b480283c303860ec40e28f2314fe120c24e8ff31d9e10d42938031176e0a7c53b4a7f8976050478081c3038a29fc08e8b0181323b3a53bcf2304363e941e181bf077240b416382a914ee2c0405f8b40a63f0cc480f81c503860c8c7c68433263e00c410d82571f494c7e0e281c306463e34198901f0096098c76752c98dfe4c7a0a0c0ed200a0514198901f01da40140df81c5259203941498f8d04c60502964c045009e3b3c1318f8c8a27014428992c8a4bb018c4d28c6fa536054225dc0ed029e40120a0c1411d9d)) (q (ReplayFast.packedGroup 6 0x239474550198e8e1362809c78f25dd403e3ff8c6e8f27029c3ce8792a00b150c93c4edd988a3b748384ff38f0644fa7f4c46909a53f8e8fa927e9fbb20643604fd38d3249c27e3c7810ba13f0e1e888909f7f1a643d4882e9f7711a429b41758a8610f428241718a6e4e94163400582ea00140b84fb58d361eb408b92709f63087c79a4fab8c6a455a7d2c8af04e60f227d0c3e70452200c194433d837a47a44ba833d0fcd3e7634992709e231a247884f2581c63c927cacd5301ee357a485c90b12a92436093890d12e50436089810c9f1324044ba823907023e221a6c3a7054a0d1208ac40303cd043e08a810e82230aac1d3834c821704440854f919db2352a143c17d050d3b5607b84031da93e368388f8b92e225227c4d133074e0aaa7bfd2d1002a4b3a7bbca071a953dd633a91f49ee310547b6c6991ed31ea491b4f6580fe09327afc80f06553d6e907876a9e7f05dc0be80309e63105417187471e7e4bbc41d8f3101de1e743d18a5106de0dc414e92b1005e06ba7abcd470706340a77cc6711df13d5662291eb03cd043608680309d2b185474a4f519a7e0654658410b821600c27a6c43725a93d1e17384568a27144c4fc4f4386520cac02982309e7f0b9c3f992029e7313a419f4f3585ca00c2798c80311310cf6155833d03c53cb632f8a5504493ca648289289e4b19e40ee4ee190923b824e8c6470a65193e31e864f13a2148213bd1f904ee0f22739cdef1b8a39cc1368ea89e47013c4e74f1f87ee0fd46e84f1b85ce0f22788c0f703cd39960ca81e29af735ec4488e649e1f0f248fc82730dbd3c2e21b9332802300440b94759942a4a6c3ac4441a3d6107a184c3e706121102783c05106e93c1601381b29e0303c40c88a4e9dfb25d41564efb874e0ab277cc4490a3502be057827891b71a7420d88da9ddf06040ee4ee1908a1b7a76cca0704193aa63b28ea89dab1a1c0f34ecf88260f22746c8eb1d19066602781989d93065434381e49d87191c28d4eb387ce060407181dc9d5b199c9334835906a20fc36f4ea981860a0a752c2830a0e24c44b94ea184fe20ac11082db06513a763cf87a50dbd166617185989d331a4c29c4e9588d217a23d0c7a10f4e1b7a188c1c5062129fe20190c2937311fc4dc49378d1a29fa07ec4a501f918ae24d893689df18ac2774c5b900a316a5fec6ff17f9272627189c894ef19fc53b4db98e0e283a0a8c06302a10a5e245829698e301e463848fb808223ea4d3c601134d31861ed8c6098ab1a3462a4d9d8d1a2c3a51ec3eb147927de1ef89f693db1a644f649c38cd6270a6b6c7012595358624d936a93f301044fc4c7b87ba461a0eac5d903a9244e02a891292b301b44ac4be38d362f8a2d0c3130b41161637f858498f30f949184c6f8cf645724c4c0831311318633292c698bb19944df92c682ff05fc0ee4c5b85c606049924c59906a20fc95e48c58d1e231262ac4e30a9e14e2622c3cf083d2ff60ec867924e92fa63309266912319944484be3882e045c0f74bb78e52176c13349c9939214725a8c63b03b91eae3d580a696833bec77c8650965f06a44fa4b0f8cd6153c3564b01a50e0792094c1e720b604a253fc55b14fb14e431c86ac94ef17c48f94a518d3a106c2294a3d8ffe0b02503c7a9014d27de33381ce93db1ec441b84549387138c2a78520935b156c356495b881e342a417c82f0a7124fe3c585d0925f1ebc36f49118d3e0832481c5510569224606081ce905f4b4403e8532902738944748e228f9320dc9d0479388361a7405384530f464e82389c41b13850d2e28685150ca10d261a583a30691192e3a687928b4305644fb40fd8dce4dac43a80fc8b0b01542d0454b8ce2138c4db44c98e3a22243a4446181024c2a192c0710a690a7601292be848719141dc9236844f30b40b58c24842319141dc845283b71b9c94e41b989524c0a0c9c4a902ab1444042413b872206c201bc04f03b5004e02187c1002500ce02b80ec8027010c1e1807303860704113829d04421bf4076829500a6013c96580150066015c11782ef002600dc7598ec91d863a7476a86e7093223ec43a89ab243a4adc2308c5d1d421f2c1928ed8806f16a40aa813b03263e847a18efd204a3f6403085830dda126c01b89ab135e487448d8175012202fc66241938386070412e93471e623eac7ab8f9526d621d44d592392632090a0aad00f04ba3e7209dc13b1e8640947ec86ed037104ee12e93471e623eac0c98f948027010c14e86fd052a08bc177822725960f0c076805700a616a40198015009e088403986450772192c108813b02aa264446d85e70992152c0098f1f1e363c2c7928f11268e064e0c9936a8a973da47af8f291eca3dd47b888690dce00dc2c187cb2721078695b87ea80270174009900f1fa63be480c9347023a20bc79f4013802616e48148fe91ea21b9c0dcc0370327487c2304013837206fc0e08013042a085c5a88b0f165e2ff41ed81e1114e4762009c1931ea2004c783419380ba16a40e0854b1e863d3479c8ee1268e1c24434936b0b0223f421580a5135e36740c987b28a97004c77e8f051dde4d1c434936b0f96144a009c05d023a02940098fd91fc64d1c81b927301211326322864b0bce00cc7598ec31d3a3a547508e991db210ac230858302a6029403285b9125e2f8c409429d844e) (q (ReplayFast.packedGroup 6 0x337c6a9913f1f223f1c65881f319924dec3ad80f704da352c6968f11018625444aa896f124225dc1408d8b024935d60c08dc49aa74de46a943a992ae0ea26a9c31103e632c46cc875b1aa60c446ba81f31be1387619486fd1e8537c60de831107d2352466f8d4b114a0f74136937b1e2225444b78ea09b33354c1888d7503e636626f7c0c30eca0a026ccc31107d2352466f8d4b196222941ee826d26f63c440de895112de20ac75482db1a5a0ca433c822123c2240a6bad3791aea1d6c1888cdf03e6354c9bd87d91a92352c6588d7b07ba3c4440289511e5a34da6bad3791af63e441888cdf0fb235d46cc4de98f1e36fe3a387c69b331f646cc4d758cf235246648d2d04da35d26bdcd7b1a9136667c88d4915be2b6c664826d1aea366469640ad815a0f226ccc80507d236642a887c70e8e4a0a188c311192d18c61418f8712e618c4498850696cf18e431a87290a650c466df83eb0622252c1608fc70eb6337c6a983db017e09b45b38de79f160a0a6f1c23706dd36fe6df8c96936315444d84dbf823636fc1074ddf80f206b26e8c0bf1b8f09b413e4dc58c1e47b26dfccdf07c20c446df82e306520cac11081631aa60f6c05f826d26fe07226dfc3e119be4bd420683111a9206ec45283df1aa602fc1368ead128625244b8827d04420ca416d87e71eda2cd26d9c2b50a3636c602892d89b5b36cc6e38d8391ca3712188c3112061355e968801525b10c46188811b1aae4cdc45483e1081e47e456f8d5e8623325c6ab831110121fdc40583e11f22337c6c18cc9017e0f6c1368fc712d22d9c4ba8949124225c4092827d1b17352c2028d8a9b070f847c880f1199209b405f83db115210340e091f91f8e2d9c4a4892112e20a0c3ad92150c6a18e456f8d2d200a3a746c18d209b3719c428d4d57a5ea10347b68d57192d366640187f31d3935d61ee8c7b25be3aa26abccdf25ea354c6ab8d49017e0f6c136840d1d5a487c4a1894912ea25c4754827d1af635d40f4937d166a362e12a82aa9af74bac6a54d7590061fcc6ba4d57a5ea337c6a9826d1f2203c46bd8805101a1fe46a483db1d5a25244b88ea91b1623746038e731806355a6c5cc0d1822355c73a4d818d3649c26bacadf1ae935ee6a48cdf1af610146a54d7ba5ea337c6a983db017e09b4756894912e209f411082830eb63aa44a188a501e206ec20683e10fce0b6c1938d7b1cea293c2a8929526a2015428f4d7b91ba351c99c80f110061fcc6bacadb1a5a355e34d8e9d24e1354e7c88cc8966b0ff42028e1c92d325b44a183db017e2d9c141875b0ba1171620191e912ea079c157867d23e50c466ab85c510121fdc40583e11f224dec13688a902363f1c0758423166a36046a98f951aea3c440618955124225dc09282ab04b2095486290cf12d20c4259acfc726f609b445483db017e2d9c4a1894912ea24844b8828304fa1d6c90a86350c7218f48fc8d7b166a366c8028d9916d203c474e8d838aae14e26bdc0f716d30aac12a812496cf0f6c5f48d7a8b8b355c40487f710161ffc5b38b691bce17146afd33123ad17166af8be9128647a46c58df1080e1a240f2819126b203c44a4892113be02fc6f78b6916ce0f8474e8fc71bc6108c8028ddf0aae14dc9a2846925da37a46e8881f0ae217d40ca85c49aaf3e446ab83e102363f1c07593791f220f847e38dbf1b5a360c2018dc71e2225444968891074225544bb892101823e446d68d83080603dc40488a9023604941559025046e08e412a90c51b62433c21192ed00f20c429bfcf8b04f9296e49c8a5aa6fb0b8c976927306e14dee20184051b494de62078f6ca6eb25e415550198aae406283ac6f90de61f1a832d07520ca098483f536b8aa214e43d286df257a1bfc28d501f8f3a407a9b3c26d04d14d8e324863b0b491b1e27f86c6a093048c8245361928610148f48f10a6b709b44b8827c9f233e447f9935aa6bb1d6c89f535b85a640c29abc81f269f15c4580c68716014cc63d79330a68f095486c4a19943e2862780d2990062091c0d292ec86933c041a453438aae4c7a99ec8a914a2029c34e87231fc540b68168d12a04b224406083a120494ce600e802f030d4cd63ff8c6f040d4cce34c923708a61ebc77053318f624a62993c3e710121e2416041cb8182072a992c3df112147be1ef91eea6471d1c450531f88d614da98cc73b113d4c562bc88330fe63d1a989c7751e721b7a985c64303dd4c0e395889ea5f7045c16352f58236081a979c48321394bb6171836ca5d723746a352d59a8e23747b68d4a94b7296c11252cb821a293a963c6350c7214f295fc4e30a790c461888118a50f11a45a8c6930a650c261f3830905260c6c5a84eb38cea3aca7c8c2d31f21412e823904904c2412a93ac3c90c9a48f2939c72b00f60932936c071012e005c08c52318492194290fc9f723c60492497c69913da24bc91b430f861e0f22907c4dd0a0d38fe46e8e3e9f233e4468951f38f1e48da8f5c07f13213e4620e8f90a3bb20ec5285187823608328aed2ff14253e467c88d489db3046c76c4eef8cea3bba861c7a925dd3e464708f90818f01fc063505b81c640de33c82b4a06b264c2f24f9182363e42818c11b041d40b61c68d46a05325c44aa5025824a0964155476f87d63f1a3b6c78314791ac63b786b10ed9407e3b980a29d17) (ReplayFast.packedGroup 6 0x34e29d0c2670da209222edc5db04dd3cd61f481bf23f23cd41e4505b8f0a154482d539f8472458a9ccc6390a65036606c820ca72f0774018863702c14a0666585f9198d269e323853c8bef269c6a085f71a453d7e1888f5e9e0b10f48484da58cfe17023f8c01f1e091fa6608936f180d078e20181bd03c51dfe3f887e88eef19cc34c9281051a485440383ab0f6248da17bc67305ed0dae4f6869906d61ddc94042ad8d1247a452e897503ca234415681910efd24761fd83f91b490dae1b5891d0756114a9cac1fd187543e613682ac90c318f487c8012868719cc40382ec85471f8443041e3a3d224043f381e305460d0a9c9c2dd26d54e460df93909ea33d4468153918cf63f8a9c7c40f138d20463808810a097138c2a6851a9bbf4ce482586de92d344cc6ef4757804e0ba43ab4363883606fc45583f112d105761b1815ca6431a5491b5133804e008408c504b853a00ac08c4ec9a096099476450fba1e243ec131904a9e4b0adc38093208f131e2477dc7fb058109461d582ec82bb05743ea8250868f0b74179c3ff068d074677d913282d306ec0b482f303a105fe1f68f2481bf19d41f680df02fd4e3612b90ac9b3310046cc412981ee04a2788c4051e214ca634b932886030c041d38170a3a737848e982c0808f4eb4023938b8042062a9c3c841035d4e1616e8860a7070f9495f5381822e08322a5c1bf0a954df62bc8650a6f720cc2bc85e2a6db19d44db47d38e521f4a9b5c26d07aa20aa112c3d904494d6606f81dc85eb25bc41582f504fd378e4a88955105625dc16d8de305554cae1f7932aa67b0dec220486187ae218460853398052008c08c51ff907247fa005c63500154c0626e86509b331a146cc493f87de24fa4a2c94518213cb67968c08a57f19cc980486182d621828ffc60f265147263c0828c923b1e1c3e44865923a21923c3c6770f0d3b3e27182bb257e3b3c29c51538f9a213a87cc75b23f543d61f282ec8f0f1e1c7cac7fb05190dae33b85d105da1ddc3c3836a9f231c7c36f4db38cee1e0448149cd8cee1e042718db28f6715c42c542f78ffa0a32179c2f705e6273413e416987aa05a2178c3f5188905a64a189490fce25c41d382f104f905960b281690f653c0617587f10e853b2612f90f49ba344e432392909b5b088c6e84801900222826bdc7bb014d30461eb866102d60732603c3ff1d9107ae02b81ea868f0654343834722a6079252dc0b70a3d21868ff83028fdb006401080968fd3200436f46b38cce0f7c52d89f68627013c570430d8052006c0734275a6de31820bec7ed0d661fa20bbd0df2112047487c4171879e09fa085c3cf050502b699e8f95267244fc63787f7037e0fac45480ad02364724106841723f23e44404894b0ffe042c430867b02e20c7c0ee80b704d640b43ad830d1b5a0f3c141896f133631141fd8d4a82e302b47ca88a9267231bc0df88091296046c8e4820d082e1fdc3ff810b10c209d41f582e31af63e448fc830d0cf64c2c99e81dd02fa05dc7808c1111ca301a085d1c91f2a4ce463787ff073a3e44056811b041a0fac637913f037e22a420b91f90cf6045c5f1869b0f5a47d40b881dd062605f40bb810b0f86020429b41718f5a05c4985533da392344a0b8c3bd076a1f0c0b85339a39240c299bc015030d4cc6195805306514c2e0e98e8ca5eb007c00a80e8a5d700ac00e80e4a5bf1a2420381e4a5ab0fac4058673047d4a0e078931ea4eb101c9ac52718aae1cf423584d49eaf3d5c689523b8f5a49c2915c1c108220d6415c930b2475487e76b88b31da13e567ca8d48a3e714e495f854d032d478607481dc9f2b02b408d91c9041a1eac7ca51c9859e02b281ac4690d2640d289cc4492455042e018810b04ea49d2796cb9f11c2303278dc4e9136d3bf61f48eef03023a32747d153068538fe19383110461366641288d09af722bc9b64b35834a067c0184443915a3c6a1a4c3eb22c104966cc8e3e808b110c022801f01c902b608d8d7b11520fac0568125037e08341a4841b12d347e418645e18e26178429b4349869202b46898d47084323946a543499af6403c092430d8cf606fc89f933d0ea2029a092d031015b35ec1f588a9024a3e4408d8421266e0d2433d913f18de0c7c18680ad03b90d266bd81251296046c1f58f91071e081c66f8349014e33243c7826d192e340c4b483fd04723bf21a4cf91024a0de41ca8d7b1296337c08d820708420e3c1f58b35192e33246a58d471a0609b440e823912d225d4480834905553a2e3ed88f6850f19e41f482869c83138c3d485389af73cb46bd88c91eed38fe7478e8b1c8136666cc88e11c7d35ee6bd8d48a04b4eb422181dc9af735ec79681f31f2b344c7c3c8e11a953cb66a48125023608341ca811b041a108496a4d7b8236081c50381250236083c1ca8d7a93cb27942e04ed98af61942767c54d13113a8629c853709d244e26bac8050cea35d2746c31100ce0c9a739c41523910c461938701065504960928ed9062137c634c87a909c6154441743119a960c447398df118de1ffc73ac8e51a8d39ce6a58df11c8723846a44df1824a344a6e2c081036536667468e428f3f138c2a885390f3e4daa6c5c75b1205357e1718ece9aa70ea4788412586220fa40df8d53115219ec6378125081e47e44548a231abd049618883e903e6)))) (q (q (ReplayFast.packedGroup 6 0x1c9438286430c7619341e387d3279a003c24a8499093a1b9c215847d019a3b147608eab1db63b4c2948e9b0552084c3e18ed10e9a1e545138c750f963b5c12d88111d5d033610c8435078a0f04324804920fa08c498788d902c200c4066915080cb003c24a8499093a11f402d93071d81016e38086fd0dce10ac1dd83c10a52019402d8081010601dc7518eab1d8a3b4476b8e9b0e1a149c769874d055203ec76d943102cb0db4a0a40fb84261f2c1a086c306a20902032c6c50a521c0437e86e7085610ec32683b30c761924133852701f60124029804f04563b147688ed71d363b4c74f85ab03ba3a5c29193e50baa1c1c3a6858709fe02947518edb1ae238145e580650f96059436140fb8d8a14a421d8435078a193432183bb0432027476293e503de157c07d923d0ab608341038fb105a608b207dc6c50a524f941dd864303de1c0421a855b076618ec1e086490432083410381d302c216ac018862701a208b41ca8e8c801f017c0078ecd08fa4c1a02fc2190dee3e42007c49b092e10ac23e9003202250ec40890270dda01840068f6b286240ac9d28fa306820f141dd85270a52408c1638f210552334a006d43107760f041998377268a26245f185290a4e16bc006811b001d00368118219279a1bf4810874d286240ac3878f21268a0a847b5805f1022409c3e5800d11a64c1407d80a51dfe0514007c6ab08520832006cf21268a0a847b5805f001a003c07d892525f2066a030d4312056204481387cb0dda10ac21d808108f6175c25389a30e0a14a47d190231e42084c03082a924aa0ccc120895d12be31d4982874d204200dc77f811d1115495631d864924aa16ac212543b88fa3f04970847b0e5a50e2970cfc107760f04970943984b23e8aa0ac8ad11561ca4a0a52e1a74a4b844c44a478076291a9e6c8af115a10d49e6445f8b6a117aa1bc75d000e31d29ecc7110b3a4f62a1ac8ad11561cac426543380a61e62a18c8ad11562234a16542f890627e2a12c8ad11525092a16c7290baa2132a15c6e7093a4ddaa14cff910ba3feaa13c6e30dca40cc80581931ff1204645688a9063a224c4085425863a2042a11ccfd0706342a7c8c8af115a10d47c85421809e0a4c967c131259d507e21a87d2a83b096c7d34f7d806a1b8c7be541b89fe4a72a0ccf9b1f2e3e640c98fa6a80f1c949fe9406a82f149c76954158baa215aa09c491093a3f3aa08d01109223b12a07c57f0c3d50363818912a81721f44318fcca813167c44c54078a4e3f42a02c86911023f32556c0711559500e7db806f1f2550067cd806f1fd94ffe43588691f794ff645788ad043210cc38186dea7f71ba42c084f7087d4fe67f88fdb090a3b3204dc6e70dca3f9203ac07501354fde37f8c48a7eb0c6c97441e387f20f3416e841f03c626628b0c3eb0cda45829f9c40f08a549462719250a7e3013c14982310d8a3d92189c31d06254fbe1df83b906d94fb642081aca5730a4c1444f2385263c8a38cc719257125164a2841ea7d7094c83d53e98c7e1ab29f3c54100014cde33885a2a4e7008499b51ed829e050c28f51e7a41a1a8a626c3e50581312e33781dc989319a430591ec988f1e0417b4a6d87ca3f1a2e8cc47189a1e04626865b14da310c1f285d1188d29b632d8a6d11de312a536c65b0caa31246268a6d14e2311c9c18c4306d6239c62750fb87ae073203dc07b24d13a6674c8536849b49cc1264ec99d9243ea0e5c66503953cc61c88f308f130fbc3c44e6587fe399262dc3e918b523f642f88fc9b9f02048f344018802373a9f2c5d727a1374e1fd83f707ea374a2efc6010bbd4f8e1948369064d4f861ed81cea7bf161419353b98dea4ee29eec6810d0619fc6d153db8dfe0dd29ecc59b06554f5e340868318a54f564c48536822b03dc08a53d38c86193429c49a78c7e269a9e8c08104cd4f3e00f801501c94f3639686de9d333a641334f078a323c1a9cbd39718654eee131825522d91d663ac8db8a65f36e49978150a6271b7c1399312a16f42449dd90b6949f1b14133424d833a27d491241a5a29e093420981a5149d4f2e013801901d14f2633d823ea78f10d49e2c6430c9a14ca626c6590cb63132777c3e91ddd05ee2bb817a988f196c32b8c46a2b70b9c8ad4d5f8382357a9e1c65b12d54f0638882930a3d4efe21c86db0da6213c2f153b980a24a228dac3d1039d467e9dc919f090a46d29ddc483213d4ee6248849d231538a632b86551c514ede37e878ca72f17f461b4fb187d23cfc7d8939693a327442f653b5810a07642d986ff06594ece37a9288a75f196432a8e32a757343c2f88d10a75334ec2f88d42a74f196c32b86551ae131761ed8c5ca73318d49cc516f8cee146a172c2e522dd48c63bd878106e945be1e082e72461459606b803082f70b940bd4d778cb2196c32b8d76a2b71fe43a14597802e005408c45938b2e164a710c5451c413c3e1f38f0ea28b275c2c4513d8df60762783c6fb1e0d44ee1da83ab065d356e1e883cf07a6356a83ec0770137012404d506fa74e17e42ff8d34946722ac1718a32a0cb41bc89a907d04ae098c8325135a0de099412d9064a0fb419c12e9134a0df41bc83e825304be419283ed16504aa422a837d145227a0964837506da2b641b412b826320f941b6836825d2275456e8ad90b704aa45ba9d3cd410be2) (q (ReplayFast.packedGroup 6 0x3f847ef82a11196192a0a8c0110e2a1f14007863b0c920544408833b1fb603ec7f2809b0e721f2c50b8a1525824a6c4ac8f610e6a3adc98b84250afe16ac3f2824f0dfa22cc7ef433b90221c543e2800f06761cd41e286e70c0e15fca19870f1dae1ccc50a929b0d711cce00787330e711ae638a86b88e1f15fc373871510ba161c39c8a1525363a7c35cd317084b16bc2124607878a1f1419d873510221c54216800f0c76192421f824f0b56347221fc00f0d8a1bf42be843f0d723b5a21fc6e70f96217439c8a1724264b04a15893d087e1f94a1b8ed0878b1f1419d87351022003c31d8649204e3b3437687cb078a26ac95b86071a3a16ac12786fd20421af445987e48c0f15fc2c394331e890f16376800f13f24ddc7a2857f28650cee40c845d001e190c45488ab0c9217b419d8f6b0b7e1aac72b8e5911be395219dc643001e2064324845d0bda1c5437387330e72285c50a92132536256419d86ab281e50aa19dce091d45054638a87c5001e40447eb86e702a23d9c4ac892b14361d520a8cfd70f8a404400887951d8a00ec373800f04ba05447cf929d0afa1f0c3de92130d8a405480b8a170e1e36e20a8c64d0c8618ec324825d1f3e15f43e186c500eb40540cc83c480231c543e2845d001e216c00890111f7a4ffc373825b0e723e7c50a929b12b23d9c0a8826500ea3b120a8c56d0c0e135a008c01110b61f143de90230f8a3f0438a88cb06761cd4766825902a23e8a19dcfc11032117432183bb11560f043248f6b0bda0dc42df833b1c3505463e287c320421bac01d800f02a226cc4da92131c2e4a7432584ff05424fc477f401190b61c543e2800f0dce00443cc87330e72285c50a9213253628944ac8f5d0e6a3abc01d825d0f861ef40ed8f931f8a3f2427f864b1dda0a849f847998e2a003c435825b04ca1ce450a929b144a25643cc87910f7a4e2476940118dce1c54007886310d6096c1328739142a4a6c4ac87990f7a0042431c8cb0f7a3f223ccc7350f31216e3e28fdb1fae3ecc132825b1d6e1afc7cb4075829a01d23ccc6bf1eb11e560248fd70dce1c54007863b0c9249f42d1901b10ba1ce450b8a1524264a6ca1789591e821e647b34035806a3e8a3c8c7c31da11dae37386e301991cd602484cb261d1cce40c86bd1022502a127c053049d1c3e42c885d0a42406a361cfc504ca3b4235fc04909961e4235ec86310b6409a35cc25d1f5914a692e8d608a4322b4454879726c6203a1e2c4ff168102267f5803909fe3c22008c8cb1da5003e008847d078a021400780890f8a148424584851fa11486760847f1d6d003e008847d078a021400780891d723f3c24b87c51fd9146e253864d0c761f0c7918522894f193431d851d006e146a1e2c0891e460d46326863b06a20a2428e87bf0a450d46326863b0f0a1f14290408981120044007847d07660f049fc8ecd1fe20a240f580850e22123c2458eb32822400c2cd859d06560ade355814f0d7102260078011048211f4042822b01120adc75c848d0d563b1215bc491094a1aac7f74241a8263ae42418eb681130224007801108fa0ecc1e082b71d7212342418ec504823ada15bc00f011211f41d983c1093a12442528fcf1fde090614481eb0e223acc2cd859d041e08b6214832a84574aa476084911fd90226007801125520224248814f1d81022600780112552053c7f64011811201c4321800f0c9a004429a406583260212008c47d1c11003e23e800f260e0192007c00f00be11f410c822b1fb61c0c0f58085279a3e8c019819320420044374822d204d064e326863b00664ae429040118456017c0078fdb04321c0c9e68fa308fa1c4404281eb002208b40c99026845b0c7401a41938c921f64515831b006b09647e040118456017c0078fdb0e0611f40018eff006a4ff43929023032640843a68219279a3e8c1098643086a18ec457864d078e1f4c81587110afe1c140f582ef281a166c7a290270f9608b43f58a35147e23dc4838010845b216c815422b801e11f425184a50e6a066c399826504ba07847e88fd71f663e5c3e1943110224d149d289891fbe3fac7f282a105760ccc2d787cb1fc220b43a6898b1489078621a845d115e19341e386430c76086402b82890e0607ac9fe80850e2209ec9e687d305de1c94276857f28323e4c7d78fa9056e0ac47d68a210f9607820cdc19b0e22218c3218435043218ec457864d078e1c0c3e9901d0b3621bc81e419b90b222b44558fd701f650b47f540fb90b221ac42e8fb3284a3f92066c7c31fbd019602f8ecd0e6a003c75b8643086a086431d88af0c9a0f1c38187d31db611f4388857f010a13b40f582ef051209ec02f8ecd01f61af435f80651d82127c762859b1dae21743f58a39143e1dac066406581f61afc0078eb704321c0c9e68eab08fa1c442bf81eb05de017c766806514424adc39b825b0fd63abc18e8ed681f708640078eb70e064f34755821327fa1c947698643086a18ec457864d078e1f4c76d870508fa015c02f8ecd01f63b040c980651da2287c3a688d30f963b5c15b816184b63aba07dc21308fa1c442bf93fd0e0a07ac177849f1d8a166c76b885d0f961fac51a88f70e9a03360198ed080cb4ff43928ed3010a13b4144827b03260ac4768400f886a22bc456821900ca1b7c23c8219115a22bc21a80650dbe) (ReplayFast.packedGroup 6 0x49f47ef8fe510de283a0eac01108ba385475b825d1f2e0b149e241b580d21c5a0cec2c50a6904fe38d93c481f30a4c09f81b4813700fca0d4041a6ca3c0a008c0110bde1f1422e804109ae026c7ed8ecd01f21e5c9b1862b1e8903e63e2809b1fb6010400885ef08ba135c007863b115219242d190270b021094729409b808200442f7845d115a190c45586490136216443a8869019a3b5c81e825d12f63eb2066c7010a41026e38580410022003c04d8eb704ba3e5c3de87c31fc23f7c6dc8a1525360d9c2ee8feb033a3d8204dc09b0e161f1400885ef08ba010426b88ad1152033407c87010f2e054618e9363102d03e63e180110e16010407c90330a523b4207cc041002217bc324863b0b461f1422e84d7001e22a43de80f91dae160490f8e5281f31c2c00780f9265e40e207cc70b01f9033675787c30d86033407e8fca819b17bc007864d0c761c043cb819926c63cdc29180cd1dd9026e38587c5002217bc22e804109ae003c326863b04ca096c4408eb71d561e443e1809b0e021e5c0cc93631d3e148c74b80cd8b0613fc725409b9d6e0de42f7845d09ae18ec32485a31dae16047c18e511d46067444e4041802217bc3e2800f0092010438087970a4249f411888590136033437380f91e6e096c79987c313c60a4c7a48f4b1dc636e401f86c6819b003c3e28011009201043cb87010bde148493e809b0e1621647d980cd04b63e5c4f18fe11b72285494d85dd1ec2067422f8fea81f3003c3e28011009201043cb87010bde148457082ef0136209c4d2929b1356487414580090e2d026e42c8fdb1e8a160c0a58a131ed616dc7c186af20d501ae2da92010645010600885ef0f8a18ec32485a300823f6c813806b03aa3daa035c5810bde11743218649032216dc2f28d34808300442f786490c76168c024800f0e16026c0208fe501f217740358f7281f3003c4d9892b2426286c47d8f4f00de3f2c12d88811f5a1f0c4f190331b7240e2037c14d02a1010604d870b0022003c43a804126761772020c041002217bc324863b0b460124037806b1eb2096c7ae406f8092004400780f903aa3d64037814d02a23cac4f4882683ab012403540f99ec201ae0a68a12808301240a68ac28023003c008806b00820cec0ea8fbd203a21dc132825b1d8a3e7c39587c313c603e480a90170eb23c721aec8a91f8a21bc2d6433b8f8a40440eac00f0aae22a445586ab1a4e349446f8d2080eb3b34036c72b2871010603580110f8a003c45683bb115222ac1e0806d1fb640447e0902720561c043cb88851e8a203c020857f0f864084375893d134a4a6c03a8fa304b21c6476685af08cd01d64548701115a2214407800f115e0864395835c80db1dac03581d5142e484c036800f1fae406c38087971e82010494e864d0c8618ec32487c300e90756385800f03aa406c380852110b21ce20eac06b00db0cec3cb87010e1601ac008800f115a22a421f8fcd1f663cdc4428041101e15fc49e89a52536192c0ea94351eba16bc03684648c971c2c22e800f077622ac1e094031f26119412e85af1d5e119e428873506d910fe132825b087e2ba4755443f8e02003c45788ad1152086435f8edb110a1cac407835da86a1b7c3068ac886773f2c132825b1dae1afc7d6406b80221f14233881100d6409c81e888d0c0e3eb4044c25d15d23b5a035c467002201ac3e2902b0e163fac408863b115222ac32486ab01123d4c2d585871a7a34ec46f8d3681132ba476d88110136003c127831b21d61bf413d80391fd621bc4598739142e14ec90986b126ee27f4044406b88ce1f14007888d06760d740358f4486bb0d747ed433b911a181c408800f0e16026c19d8f9700d610fc7994607915a22ac395835b109d0cee408809b0e16003c035825d0c0e192c19d942e8c972ba475b460795d23a7a1aec9f9134a4a6c1ae872b0d6e3e8a1aec8ad1156213442785af06b61c647d1406b911a1f1400788ad1156093c18d90eb0dc21b1437e839b109a0d741ad85af15d201ac7ed8ecd20423e8c01d87191366484c149929d09fe3bfa035c70b115622b442685af08ba01ac232892b14360a82233c0110f8a1174808901d0e161c3c80d8fd72022003c23386070c963d0435c8ec48e1f221ca1246b9863643ac12e8f9f059a37e2325cfd7001e18ec324804924fa168c80d86071e82236418d938a8c0f1b9c21f44679fae4044373800f0c7619242b684d724fa168c80d81511e8210fe4fc833ba426285c150c86f0e710546024831b0fda062a008c7c508ba00440a882a120221e5426b42a182a2004438a87c5085a003c40884cb05420cec7668ed70dce217439c8a17142a484c94d942f12b23a7c751824f286615fc21f433b8022054415087150f8a003c19d824f06361b8437e84670e66285c50a921325364ddc4ac857f286606247b78f7d03a63b92233c24f0dfa1b8418d803b001e40842338f6b12b226cc9099377253a15fc27f818903a63bfa233c31b21d650cc30d82d3073d0cee0088151054220442b587150f8a003c31d86490b560cec8138f450dda1f2c4fc8587134a26ac94d92b7262e16bc31088590fca109645983c58f86408219dc0630e2a003c37384670e650a8626588110e2a1f140078fdb01f63adc04d8739142a4a6c51289591ec209747cb857d06b201fc39387c3248e))) (q (ReplayFast.packedGroup 6 0x347e082591f461cb4037805f268a0ae4790805d04324f3438090271f8200ec00783b3078235842c08879135626bc91c891b0c0a02442d7811b023a262477f854d01e50036003806900be00fc02d90230e9a3f6c37580f9204e00348088d610b0226a44d58a1f256e22cc43887670ed205f427f827b05de4ba477f400d8856017c00784b1286201848158f6b001a4e947d1834119f901be80884b108f64b8202dc527000d00fe008805b007e3f3ca038fe0807f016c003806f0022026c01f941680df016c003801100de026e3de8ff680df016c0038069001e01bc07c852720721b8c04d825d1f51026e9d2833306b640ec384885d0f961ce407e8a15202e4e8c258882d0b5e2622037c05b000e149c1328fc880b7001c034814b042a1c1c037805b042e484c13280690dc6003c1d983c11f6600ec04d81db028e3bb210bc7070e9a289c12e8265066e3e4a02dc0690dc6003c757805b142e1ce443b886b11023b5c21f8ec480b73adc03486e30eb6003c90992c101363a5c149819925d21c0402d82ef1dae22042c0921f02f908560a5806f0e0e01a43a686e3001e085450b8a152426289407c833706263adc76b809b13f23a5c10b8e9e866f380c9a2431381f2484c03486e3001e09747cb8fad013627e47758f33042f0a4c9fa40f9915a22a4380879701f1085603486e3001e1ce442c942502a221bc76b903d04ba181c7d6415190b2509439886bc829701bc38380690dc600440078fcf1d72052c0a89213142e097439c8f9910b2181ca12942882a3003c04d8ef305260c4c9748ff9063627e479d414b84ca3eda0a3c4ed028e03ce14980eb26164ba2037c0690dc60044007803f1f9e053406484cb1fde01bc7db88811b72285c90992c10136209c7798f3b05261e5c9748ff905de16044e9406f80d20044007927d00de3fe49098875142e36e2064c0490f1e19343218df50a79016e76284b100b501be0088fcf001e18ec324927d1ff227e479d806f15d2168a034c01100d21f0c7fa406980be01a41e240a5807e3b32034c5270f863f7c81787070f8600fc768803b001e22bc45683b307820864361825d1f4e4d1439693a50afa3c94199922b06b63dbc819803900d212c480a85b911f901a6396857d0c8619244c48a290bcd00fe25a814b20f9001e25380070676401a003c0691fa200447f6805f20061b9c00780c9201600fc0039009014a36e2003c0071f7200447f6805f066e400a003c0111fda017c80180c9201600fc034827b1fa23a4c00788a302a23e6c9d2808306660d6c806800713224022003c7090f961b9c215874d1b72259c50b8a15119e233429d921318ea4e8c1588769042a001c10b882d09e613f445c80f3127905460088fed00be400c064900b007e01a47e8805f20061b9c0078151014b285c909809b014905463868738819300447f6805f200622b445482190e021e5c9e680c901f320440a840c99f36096c7dc406980223fb402f9003094e003c0348ef701f6401c0648521201503267e884ff01f23ee445980c8866f099412d8ec113c63e6a064c8a91c9a032413284b91d8103ee45788a9276d03e601f8fd10dce13fc04d9213142e22cc0649431201a1c2439c40c98fb23f4431d88a90c923ff42d185811cd101a60088fed00be400c7e8800f009e4ba411882ef0e02402c01f80c9063601a479e40c980223fb402f9003094e0322065c75d11ed01a637389f90a26484c35d89fe807f217443b8875201a3ee4a188ffc802300442538069007e3bdc22e864d0c861192064cfb904ca03e4760403f8022129c07d8069066e400c22e84bb20160cec01f90070dce1c2c216800f0c9a190c04d9213142e0324875831b1f72096c43b8f9b1b72067480440c98dce026c9098a17249613fc805863b1152192479e85ab0b0e36ec5e58e690ebe235c3ed8738807f09ec07d801100d20cdc80186e7001e401c01f90090e9a0a4c77b84ff1eb6026a01fc069002200fc052c2931ded00fe0348011200e09ec07d833720061b9c22e800f0c9a190c1dd803f09fe026c4d4819d123e3e6c12e825b1d823ee40248e151e32029406480cb0236071c50981ef263512ee373800f0c9a190c380833b0332401c77b84ff013626a450f852104f60ac4804819d1f36097412d84ba8a431c041188d6d00923ee427dc2651d8112ee760927d1f710cde008845d0f764f120dac8b317d901a60da87bb00d206d400884a708ba1934321819d09760cdc27d94211dd6097470a8e9689f73c3476f825d01f23a6a19bc45d0c9a190c19b44bb88ba19343218eff08cb013c14992cf0a6901a60da80fb00221174007864d0c8612ec0ce806920423e8c3759369013501a6321864d08ba00440da819d01f601a4007899708ca2694909929b142e216400788ad11560a2c38c85af09f6448ca0544fb8516097442c80fb0dce1c2c007942509f638541508ed689f721bc79344bb8022119e253833a88cb1c2c42a428b90b23e8c437887d1f5a50947c9406980d2047c4dc41d597722f845ed874711ba2f5a07dc0fb036b117400893c481f703ec3dd8fda81f700447e884a7001e1c2c0ea8f13036a26d449588f914360cec7ef8a0f10b203ec7f584251de206643808fe510ee3ecc14586071d6e117e12e8f96884b13ec08f8548867722bc45486fd052a1e32145c00f0976) (q (ReplayFast.packedGroup 6 0x3c00384bd1156496a01fc00727fa004439080408023001c0f5831d0092010400884bd010a13b401f8e0900c3001c9fe8705051209ec00787911dae22cc37182a114321ac201fc00703d60c7401f80490082004425e83790bde00349fe843b00c21cbc22e819b284e09740f04061809201043de80108093001c26187c500c9010600381eb078e0eec1448309001a0adc801403f800e07ac00693fd05121c7495c803f200612f404287110aca010201fc007111a4ff438e800f115222ac00884bd010a01241458e5f007e3972024c007097a02140f5831d001e22ac030803f0092397a030c007097a07ac18e800f11523974024c86f011100fe46e88df0aca396a008c007001a3e6c03284c504ba3b02006c00700ae1934321853f002200342628141013900d69ff94052039003600380110a7e003403284af2789003601f8035001a001c9fe872700663e9c12d8fc4807f00fc00880070e0618ec324927d00c100fe29f80070e0600442f593c5000e1c0c21988ad04323a7201dc7cb26964b143f540358022001c01f84c7001a00cc8104011800e0044006803500663fd201ac0350a7e001c0328193095601a41a94035802200340038703043200cc7fa8fc500be4f34a0e90208023003400393fd00663b440088fc50d86096481087211f4d00460068007006614fc0c9835300ca4ff403484c3204200448178727009100460038033001a4ae414b8f02801b14fc00393fd001a017c09f400d800e07ac95c853f03260d4c777806505120b54169800d0c2e083a006c00705120b54006853f00ca015c26c8ac30a7e001c3ad93fd00221c8c3e34011800e00349fe8703086622b410c8e9d0e5d0036003853f03260d4c032800d0e0608649e684ab095e3aac03481611d99003600680070a7e064c1a9806900ca00ec9fe8703043200d402f871b002100d604384d9279a00d201dc00d010e14fc00393fd0e6200ec23584d880d3001c38180570c7619249af4061849e169a006c007007e14fc006861700b50036003803f0a7e003430d805b83260d4a006c007007e003405a8007051207ac1a992b900833bbc16a82d3041d00fe29f803b80ca001a008c53f27890036003800d0a7e064a006c0850c1a0d4a003c0070a7e0044006934501060322006c0410022017c01f8007001e00347ed803b0dd613dc94e89a911f21524008805f007e001c29f84a70242048c79094211dfd003601f845f000e0104008803f0a7e129c00784f7148e484c50b825d04ca3e4c07c8fad001a283c04d885d1f3e50c47d7400d8e123ebca18800c8083004402f803f01fa4084020804984ba3e9a020c0fd00220104037902e808303f4003801100823e9c9a2878f0a7e0292020c0fd0022017c810825d007d0046003853f094e0044020833b1fe901060088fcf00823fc437380070a7e00fc04384d50856129c007864d0c8622a427b8a471c9a2ed44d2921304ca097450b8fb71f3203e40ce8ff91fee1d343838e8b1b71010601f80111f9e00ec003853f094e003c10c86f700823fd437584f7253a26a450f805b04f60ac40248ff680b700447e7800700823fd427b803f0076003c375929d134a1bdc21588af115a086486889cf003a1b7c39080611f323fe412c831d1f6d00fe003853f094e00440078219007e1bdc02f8fcf00823fd427b93c5009322bc456871b0dbe22a445581d48083004402f8fcf0dee001c29f84a7001e22bc45688a91156086401b87b51de63fdc27c81d50dbe1c7439e8e4f1ff500fe008803f1d7201249b980070a7e19343218324807f001c29f84a7007e016c020833b1da1010603b80fd008203cc07d806901fa40bc06686e7000e265c9098a17001e1ce4386806f1f4d03f6003853f08cd03ee21a88af115a08647ef8fe10dfa1c9436f40f3800e14fc25380f306763f7a079c00f0e0e001c3738069019a1ce450b9213132e01dc29f84a706760102066c435000e14fc25388ad0432216406680f310ea21a4819903d01f61ca43ba40f3886a22bc32683c70c8618ec10c901520361bf442e87d3203901a603b804900d1016e01f80070a7e129c19d9020807f00fc02d40c99322029615c93d281374fec43a9213142e283a034c4b9013900367d6863b115219242d1800d1f3d016e02d8435000e003c45788ad04323b347698eb70e4a1b7c3808ed700d2029474b809b141e285c90989f91d3e01bc755829325d20c6c0b0409b81363b32052c6e3132e484c50b873901371c34755806f81062642034c85d10ea21dc76d8ec528623aba02dc007001e1d3401f8ecd1d6e1b8c38384f700b63a5c4cb89a51352484c50f88f9142e1d9c50784251d3601a475582b9268901a675b842b0426096c47b8eaf0fb603e476b405b800e1e3c29f84a728424f4a01fc07715a100362c088b31cd1001e0088007007e003402d80a51fe1016e02f8eb9099a1ee40a680c91fed003601f800700d2004400788af115a18ec4548649043200347e78ff108561bac37b805b052203e479d85ab1ff227e42c389a500c206d436f40618e0a1c6c38e87211fee3fec7cc874d0f96084c47b405b80223edc02d80111f6e01a410c88ad115e1bdc36f801d139e00bc015829d00223f3c12c8f990a3604140cc80ff1e2a3bcc16584ff023a2a1202ecfb700b71c8412c8f98801b00fc003805f1fb6) (ReplayFast.packedGroup 6 0xcaa043c2e3071e0126204836c807f00fc024820315810126024809a807f026c043868f007d021e04d856b010e1d1c05280ca819b0fe462e40cb819630744758c22819723844728c1681932c5c06a8afe816b10dc2199240814b19b4161409b810e1f141618009086a009421b802b0c6a19b45e286a90a6a016c3d687a9179223845c8820303f60462031c66d115210dc21c8062812319b44de4089837e19bc0064087886a10cc03a855509a101d60048ac880c70704031406f95be1804573406d91be2eb2031c6910ca10026004847d004a007404e4009886a10cc00480630f8a467c24784a509364632032c6950ca1018e00480630f8a0192031c0090f8a10d4219806309021234849406191be2bda004c00900c1019621a8433216d018e84684992141018621a843300c2424484f847f2155018621a843300c2122c24b918a80c310d42199193090a46aa02fc66b2541016e3468f0a8013002421a843300b5017624e92f280b7016c8468487211d016e24984812139002624d800880af00f49924049886a009400e84330ad6025c26940418266134a01fc435086e155c00740118022300201ec0c121e500ee0b191ee806b10d421b869b006900e64a389d90b1500d6083853480234aec21a93bf03522cfa007c7a90a650036455868f23e9002621a84330942123c8c44007a42a44fc3368208800b19b487a4003800e000c0208003001a00ec7dc80111ffa001c9fe800f000a400c02f871d0e420022002c003001a00ec7dc80111ffa001c9fe800f000a402439287270e4600267f6940106464032002c00d000600e43cb8f3d006a001c0f582ef051209ec02b800f257200cc77b9007007a1b8c6dc8a17143614ec9278919056200140b980c10012054c0488f6308c63b0201cc003001a00d40088ffd000e4ff40f582ef001e402c3728039201200fc6dc8033200d00fe0068003000e4ff40f582ef006a402c372803b1f72285c96087eb0f964034395825b1f3500ee0088003000e07ac381863b0c920c7412785a700b500e639287270e463fb4a00803b201900d6008800d00063ff400393fd03d600e47dc831d201621d442f8034807321b44408035a01a1c748014003800e07ac3818035063a00e401f8049010a000c1a880648093001c01a803f007207ac18e84bf00c900fe003805d0952018c01f80490072001c0f580350f2e4ff43818057001e0184929406b907a178a030c2ef0afe099412d8e9f1d723aac035872b1db5017603a8035000e07ac00788a911561c44402806e807f001c0308049000e07ac01a831d27fa1c0c10c806d00ba017c9e6803e80bb3ae402e8ff080db012400381eb006a0c743cb801127fa22b41d988a9078201b43888f5f097e021c9818fa2810f0964766406d809200e400381eb006a1e5c9fe82ef001e15fc4028087097e3d14766806b00d9021e03a800f115222ac03740498072001c0f58035063a4ff400780631d5e01247e0805f0e3a1c8425f805d1f9a500c388857f11fd018e003806189823822024c00703d600d418e870304323abc0308fb7279a0122030c035000e07ac18e8eaf00721c0c219800f115e22b403180611f9a0d9c47f892b0afe286c1a9825d0a223e4c36192b11b723f22030c035000e07ac18e806127f901d6003854f0ad60212036c06d2055019643f887b1f8100e603285650071019601a800703d601944028011063a3ef49fe800f00ea00e601a8011000e07ac18e8fbd0072021203ac8a911561124037886710fa407438e901080df396c034ce5f11be3972032c011000e07ac01a831d1f7a1c4401cc4c1097e3b141329010806b001c00880350e06093c31d86490b4e015c9294035800e00d402b870324a500d6008800727fa07ac177800f0afe00e426084bf095200d47578fc11f7a3f2c7db88750dca018c01d8fcd00c31cac024c25d1f2500d60038039097e13049fe80350e560124132825b1d550126003807527f900fea1c8ecc806b001c01c84a9097e07ac0089261006a190c32485e3204e40447f8902b10f216d46a040358022001c0f58039097e498422484a9098215fc01a82650c86004432485e3000e4ff438281eb05de22a43c88ed71db63b1475c86e30f9610b42da87eb1cda2fd474280cb146900e600381eb00224ff400781551c1200fc01c8049000e382404284ed04ca0182024ce0900723f2c450835c807f001c0aa8e090afe00449fe8705001e017c38d871d0e4200fc7578fb71f8a3ef47e48fcd1f2610b43a68367042626cc7e586e90f9631d201fc3c107761c74390836f007e190c32485e31d563b6c75c8ec5067216d4709403f8e421c7402e825900c63e7c1918fae8073409c7e090111d9a21e4691806d24c1004600381eb07660f040088039097a4f6201cc049001a400c006803f0072402a01fc011001a3ee4003931d09f500e6008800703d60ecc1e087d90656167402d4011801a001c0f5831d0072402c01f93fd00221cac806885d0dca1f2c38282ef001e1ce450b92c10fd601062bf805a807300fc00393fd00221cac4578433115a1c0c95881eb063a1c141778057001e4c2425e87110afe00e4817903b20721b8c45981510e724b0c0be4039800e12f404284ed00ae4c2401f93fd00221cac0f5831d0e0a0a2413d800f008200e481e86e3056221bc50c87388083)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4405243439076231219dc61d0e8e225a19cd2bf05ee0eb41d5920323fa1e8c0ed4337878222a41d98003064e205a05dc68b01750c964298a33109908fe0288f0706ea1bfc11f400980123c3a191c00926250c6e0048f34862700241a1430580123cfa17ec00906d50bee004877685f300243bf42b780122cd2158c0090f3d0a860048ea0853b002474e429b801224ba14bc00925950a460049332821f0024087410d8012043213bc00904ed0a2e004879284cb0024770425980121f22127c00918b109060048774846300243d0422b801220d20d0c0090341069e00481a683b7002494f419d80124af20a5c0092531051e004922c81ff002440340cf8012142a052c00924fd01d600486de80630024018406f8d2a20e422a406d8b3a4b4a026c04d0535018600180611ef63e3c17d8f2e80c34a9c17c82fd1e6d010611590031d9a122c7f840358d8a2132017c223050100ae00480cf22c900969d58d12803b006497e4011802238bc4778e788023238c4738e2a801f156426d400d93b22712004c00900562b7c007801100da01bc10783f100123f1c1894009803a004401a802b15be08240df8675028e00340048041054100362af802b15be009401a80110412007433a83f1001a10d429b812f00ea0772012c035003a004434f8061041222ac34c824e803b00440158adf001e01b400e802b002200d4104401d805e00741f8867b014a403c0c581dd025e0092020c00d086a10cc2ac80410a6d03ce3478454806b157c01a40758b3e31ba037c00f0561018e20a923680bf1024148405b871e497a012c00d086a157c29b401185a603fc55080ff00562b7c1458a6d033a003c14e805f0a7e003421a8025003a10dc008809700b6018c33e8681056e14f454d80f112d5018e0ce86a3140624b414b8aaa80b717bc0a58074802300ac02f806300562b7c02f853f01fe0a741458a6d033a016c00882590d46280c49692671555004656f800f0cfa1a04341867f04ca090400881c101e6076a031cadf001e01bc031823084b3096454842b780562b7c006867d0d024a2c5ae429d8abe017a14bcc61159d01d62f7807485230e3c04540ff81fe0a2e015829715bd03fe01580fe84b3003c4718a9a8483003c15b42318aae2f0209bc747113d039e0de88a7080e354a064c40f23f902d63ad87c6814b00ac56f8ae711c60a2a02fc05f086a0034044c1390a6d018e4718af680bf10d40068537086e14cc34d86d70da61b2c36d82cf1bbd016e02f855100b5017e02f805b11521b5c3658435003a10cc3c680630f8a02942ab8df5011102964548435086604dc2b6808984822ee45a487651789018e3e284331fbe10d47fa88a9115600ac56f90210906155c14e405f8c8600347a6405b801a4f1a01fc48909464232015c00d00c6016a006c29115be00341008ac100560a4456f800d0112238457b402b801a0a4456f803f15de1a94052400d819200ac1488adf0aca017c05a866b0eb6004c0068aef15ee238456040c985222b7c015866b0aca017c3c28433086e147410192ea80571b2c012801d00561eec16b82d3132208c404b842920c9018e355803e80572b04015829115be00fc352856f086a10dc12c402b85222b7c00e802b01ce032403183050f522f8458e80c11535018e064831b064a23ac0318322864b0c945f08333940e0812192c29115be00fc192861d0f523072192c5430f522f22191c7a91845018e1488adf00c6081218dc7a9153503260648a6b05222b7c01f8acf0a862b2430e88e515cd0c2627788c2819300ac00e80e705222b7c470830501922a145388a95018a035453a40c985222b7c0648b0d17b602fc06a8b4c81930a4456f80c101860322182c03f0d5600fc77a8ef70d4e1a948fa4291860a0c247c28309060a0a4418d4313805e007401583128637003c017801d005601b4158831387e219ec8078ff3257e062c8f0430985a61b2c012801d0f764dcc4c8842904624192182c28b11ce0b5c56042cb8cf61ff40c581dc856f155c5e442b185622ecc4718ba68563239c4778c1c85432e444738bc885231544148429d978a237c5e44297801e0182148c00f016a0182145c00f15ed01b60368c2311da2eca036c8e700d901860308aee81e710dc2198439060a164c079424184824fe2132c6810d062cfa12dc90b03cd096609c8534849f06fc7ba4217a3ce304210ac491211d07ae35181e1924628120edc47d0c4e00220eac41b2499003e0ea855f001d075621a8025086e00ac34c87a90a7a281c9138118836b253c351400f886a10dc34c800e833b196c32b8b0c8253100c09440ff98de44fc3c183f10cf607f407f81dd03e629b401282cf036a07549d6819c83ab31bc0fe83f10cf603fc0ee80a5005e00742cf818b201e1a4c31041b5814a19f456f802f003a06d4004859f0c06403c0c541b595062d245dc8b2914fe2d920cec4350866134c3df9310833710f43d941938f0244fa0bec43d219105ce1f78783058105861f79126816b19dc05a415387563db20a8cc11029b451c2c6414b8e8e4c420a3c8ab144505164cd8c448283036c777413f8ce604763c191fa820b103c92640ff803a00ac5368ff301d103f633d814501f70fc40ee409b87c2026a07cc677069103ce33985aa81970b741bf881f05e5029645481bf0cf647d204dc2e3071e) (ReplayFast.packedGroup 6 0x4332260c4c10756160c08d830d00e60c5c5c980d50ada102c3368ba30daa1b742ad8f6d0176144c5d7884d171a2e6c40d854321d113062c18b0502360c340398317172603545a28c611292248c332840b0ada19b445486cd0dba4854176875b102a4d04346855b01761ab45c685930a86483a039c583043e08641f5894b098201cc19344c1803600b40c3440b8816131a18bc56d0cda1b3436e87810aca130428f83170519160e20e856d0236081450382ca8b030fec1fb8b6c85970b2c571457d84360864832456da2c2010204ec1c1115202722a4c46501ee242a205c0bf01822d2a198c6d50dba06e636092351ed90466575811911d62b8a08cc0410afa0eac198840b0976008c01485490ada04640dc457d9eda102a2b6c40b02a615bc020868f003600b410f8219097e0cc43568669030e0cbc44386c0866312fc00d802d043e086430c8893066115661978893064d1526503840a8a7b15c40a8453b8a76307c4758c188a7723944708c128a531ab42b782048a4f095c75545218a42300a27fc8ef09fd13362668ba289030654240452392863182290c8e51819147633b91c88a370fdc62e45138d16182c356451191be2ea2285c8ed11ce307a27fc8e7183113f61f48c4a896312c460188eb181101260248ad289f3107c4778f1e899b2e7c4718bae81f719ec07d42cb91ca2bca152c01b005a0b2a0bec26921f902ee30b81cc813b10341f291f88133086c10c8099209a413c82b825709f1026610d8219013a4404882825d0131027612a8263013901260248ab2813b443444a910a81332254883404982d62a72020c17d14ce01241bc817d017602741e982a509fe0fe420f8a9d0cde06fc27f81bd0daa006c011802d0dba266c34684cd0c32184c30e86ab112a2b4c1248ad7158a026413385710d0e0104980847c899b2a74161c66f09f50a96559809d058602ea04ec09d15d502ee024807388522af2024c049099a006c01682010309012626681fb04022acc04e86cd004600b436e8427084601cc8fc8061102e02ec0d78049054a2ada266c09d15d6133455e42f3904a0bca266c17d14ce2acc27e84cd09ff2a8c0fa8a9c899b0f6426683f906862adc1bd841f133247a4603924915ad13f655982c391c22bcc347834324660b0c1fa83f716bd0b0e1ec868f06860b0c496899b083e0dec55b42c3a64a304456582c3161d12a60ef820483731ea449b40498436087c02440bb8c3219a4345857301761ab40dc85a48177184c3458023005a450c9f680ba83731b3400d81b9095218244e181ec89f71a344d6417d83fe080c0be8203013a2b4c334861909a61a3c2b786ac89a7102c55e44cd91c22bca261c6690c321ab20bec09d15662bac54e8abd0fc6124c4708ab706862bca04ec6d50d9a006c011802d02fa1864309861d03164a2413384c309a62b1455981ff0d562a740b5809d099913e644a905889a705f430e801b0046026426186d50c26099c30c86cd251200b40c5821b04321aac5598ac5099a05ac54e8c6f1126223c83244cd899a134c88d8497222d134e242848b22311336829905108fe4152261c17d05871864569417d82fa45d41f8866d003600b40c581ff03ba006c01480d51f8e03a20becab3003600b40c284c3153a2b4c26182c3061a05ac3368a670d9a006c6ce81cd06ea2b2c56280c102f90b0e336855d0585130e33687fd0b4e130c9f444c795f6030c58444c38986131a265c5610d59131e33686cd00361ff42d385a90c7e07b4262c56b0d59130e17b87fd0a2216a2186c01b0052039449f830c898319b458785650f02455a152c4bf054a2aca1b6c82b1e2d0a9603982a5157a0db48fc88ab1152102e57988e115d50db61528abd153a0db4016801b097e0614011840b15e6106c20c81ad15462abc2608ad3257e2bac45284c315ae06540f144c38d2a47fa260c21b02d61fa488490ff15ae0d0441c911488170a9455e83f5153a0f5c1b688e115d64afc4a28ad2854b2a741eb82dd06da00b400d84bf030a086c01184c107e61034205840f035a2abc57982a509862bac9c18ad302d608e488444c391be080c56d42a595461a24557821b14ce4ce4073811501ee255c87b90ef14c60a941a088d0898301cc8fc801b153a00a416982d701ca2a9c53380bf1dd90db61be84bf156501ce0df84bf06da2adc559821b04321bbc039821d00460df47bc8223154e4d9414f436d8772070410d8023005a087c1b644bf803600b410f821906520c9c4028186897b06fc45483f123f112ee347923286db0db49c3836e896b12c45d488e9174512c647688ef182512be41b883103b60bda1a3c37b068d0cfe3b884af246e18d43209215075e0cfa257c3ab076e485431c833e894f09949374499908e10d2249c37b270912361c3841e890706541bf881f07fe282a240c5f526ad11f6452865f117d11ee2a982b488cf0d4422942f5908e210c03a422585ea0892232c6830229118e05f8de72519117e41c87ef078a10d221fc5f10ae21a8c506858c8873138c8f944378d1e4fca21ac69508a910ce33681cd8aaa0b0a0a6c14d039910961f582ec878f1a3c336845306a248da0a8c66102d605421e2c7b10f5e01d21b5c71d0faa01d21b3c699251d0d7617686350c7a114c8fc825886b7264c97b435387de4cac3c492150ef201d21a8c723242a)) (q (ReplayFast.packedGroup 6 0x6c0f68375023219cc039c2d700e5046600d80410d9a0dd40f68029029e012416882d505ae01cc89f831f242a0c344a583cb057901ce12984b50f5236fa024c04100521b3400d855d259a050c15a81b703d90106014804905aa0b5c10f83f308161a7c014821b043205240a181ff023201cc5d48b4500821d9486990db04aa4112205c21f0052157c16b80490daa008c12984b50f5249243e3874704ce02221f9c029009247b218fc6d50d9a1ea47b686c10f8e0eac160921511064e6419884690e910c3689f82cb147a0262165c4ff0a41087e024913f00520b5c16a82d10daa1b3436e814923da087c1d583cb07d63db415e80990d1a15b4336839f051a2054262857c857b2e4c5828b4500822d845b88c6104da088c9bf40998b0202644738bdd16322d645bd82a5870e317204ccb79070e026210fc049005247b409c8143029244fc2af82d705aa086c10c82c1242a19b4005863b0f521eec1f9821f054a239c2d18098854b086c10c8bdd16322d642d18c5c843f086c10c8b9f00822ebc2c6906511c61a845d1889320d90126014814f00520b5401481430052052401481390eb600a436c86cd0436086410f87c10f1a0b4416b9065054a01245a28b93160a2d840208c6107b606161368de680931b643e086cd0f6e002c529853700520b5c024878c81332c445a98c5d17a1012610c821b20ca133c454802900920fac1a491f9073a105416540498432086c83284cf11521b5400d8023005a06141cb839f0ada08242098b2f23f2099c45e800f0b5617bc0248098854b00a416b8c6f07e203ec18f82a5073d09de0628f8d18c1087e4f587b7001508769488248836f02ec1ba40e58aa6036c81b4073972604645e84041968a2c140628b92805303943d681b7061a0b3c03986d50046094c25f855b005214dc13b8936805301cc07282cf036e0c3425f82530082156c10f8baf059a2d1453c87ad08162c8c36a801b043a008c01480f1057a49d44a8892d1d5a2c1418d8609278a09de30e861304cd087e07287ad036e0b3c03986d50d9a008c36e821f04a614ec08c866f0ab613ec02081bf0c3a184c1f48267278a14dc15e82768817086c10e841725f50d1e3458613161d0c360398aea836f489c072c30d1ee20c34039840b0962281c07285e715250396258807301ca102c169830d084e1b6436a86cd0436008c01686dd1bbe1b049248819036e0d1c4768b6b16722e245fc80f7047206548764347815a2ccc5c18bf1068e2de2258c01b004603942058073012e1b7436686d90daa1aec6ef82d3061a109c10d82190f521ae449b86c10f822234832442780e6086c00d8023043212c408c866f012e0e74832868f0daa1b3436e87bb0f8a1d2422a86b70d59102e07282d315790c3607282d300e6134a129c50b1e59039636c86d50d9a086c00d80230dba086416c84290846109c07281bf03e647e46ef86430c9a025c83287bb0f8a14e2072c01b05b2109c21184290436008c10c80e523f2025c37740e585b2006c01480e50846109c31d8429061a086c011821904a61f0404b906484a7086c481840b1dd617ac1298eec8c7718ec31e91f8897f14ec5d188dd175d0c360398a93061a29e447688e115162a5c35d86bc861b01cc54984290846109c25f8a97061a19147b444bf91be23745458a8d040212fc02046bd8dba1b3436c86d51bbe008c358878d0d711aee0fa81188d731a643d4855b126e02c4360926b0f8d1ade30888528d631ea47e946af82be19422f3c8ed151514462b9860b0bcd01ce0398a66896b12d42588b9e8a17142c2888bae80d715cc307869308ea01aa354c66909f5192e4738c808a53453c912845486cb1a2c294435f86ca0d7c1e446498fa20dc2174c2e92421190633987fd05ee1dec3b882ed112e0eb439d874300e918ae2ba92508c4f1d04400462592fe25942f24609a4ca13ea303c6910409180e33986028c0b0fc49e446038de61bc414644c58cd21d2430b84c48367006400a81b2895f239c46f8d16867312bc3fe83388c030ff47c44337915a0cda240c3ff0901017624a805c834b0b140d245138cd2144a05dc66901750dae10f836a80b7102402d45f580063a9a2f5c0031dd10ab620282ac82d30f6c0b4433d87fa0cf22f1c8a91fc51776454939082230ff408845b983861d5a1dfc3e926150a8634982a0834b1c9c0d24323853a0c8a172c3bf05c90a5614a93c08b6f0ae476745b587ba3aa22d6c0c320090d361fe834c8b470de489a4291882a0a422a5c69505ea114a25ec69508cf0f9420784672515124e454854a86b74d141b9430d843a087c455840f07910a7e1fc933d180d075e3ec8492813b0dec62e407380e60fbc08d821d04321e0c14f913f061901ce08d801b005201cc07480e503ae3f1a039c11b11520d6c03983e5013a108c8fc863d23f61f0c16793391d7901ce039811b097a083a2c6c21b0432410c9a38000897b046c16c80730c4a12f22c1c3d504460e1c13e83a518b9131e3418a7e89830f5c448435b8036008c9b9407382360354039841d0ada0b2c18bc4bb05b10636234835a80e701cc1008abc80e7046c18688a900360874011821f00e607ec1f28c79059e4ce43e18423012e3af41e4407381aa046c1868073062e102c2c1856d0d9a006c01686dd160a2e8c5b884c1102a06345cb816b0fc2) (q (ReplayFast.packedGroup 6 0x150c537400788662bd420e842b085e1a3c29d855501aa0a2c2908a6903f22aa454f8665018a31844a489230a121d6c0038a110756221422945218b1a2a7a145c5810aaa035429080b50c462aa4332842b085e03146308949124614243ad828a8b1b02d42b68ac68b0314ec54f45558a7614842f780b5086210b45638ad915da2a7c2b688a50cc606ec53481f9154a1a1c2aa83c5118a278440c85c08afb0f1448b455587f215522b6c543007914ee29d85210ada02d43118aed18de051c44287a301e515b63478663114a14ec29080b50c4639cc0fa8aa507f22b642aacab90d0e0654258453b8a761a3c2768555246607fc35581f511d62bb406a8c6f227e167c3fa80fb026a1ea497a86c10e5202c22aac8590a4202d43114521886602d4309852115ea2b1c5728a690a8623ac01e8aed0a972a7c291cc6f227e1be43b882f50d8114863058613086617bc56a865d0a42148c0ff8b1a8a4710ac21880ef03fe2c0c58983f5070623ac576866d01aa2bf41e7841f1336275c2c487d90f521ad417645218c2610cc57288eb15ea2bb407780d515722aa41fa838318b910962128aec8a3311140ec8015149d129e0ec913d0dfe0a32219c4a711c2239429085230a96184c2aa851903f210ca2aac8a7086210bc0dd866518c229a44a181f911861a14598454b95da29a406a81f9163d148e2538523016a150c5634523807a148a290c0b5166e2efc0fc8a8f0a8600f429044a7914e1a2447288e1094e2b5429dc61915c9129e0de85ef085610c4217865d1186250c4ea85890fb22bb406a8c6f1552318454f400d8a0200342c4443383fe2be2164c0c521e6318205ac0b503f2129a05ac555016a2bb4164843289ff181c35642c9816a13fc2f7861d0c2e14ec57288e5059210c45768af515aa2a9420d82b107d62ad43f081508a331464539453b8592148e55281f5153d02d605a861d0a7502d627f88e10a4614ec534854b0cce13fc164842b085e2bd45038b2b01823f0c3a3894912461ea405a85088a970b2433589bd14822cf2291c54b09fe0b2429181f511c22cf2291c54b0a462c6a2a5c68f0d5a19bc54f453b89fe0b2429d88eb166d14ee27f852311d6281c60d452391c213fa290c1f5162514660fa8a6e8a2b248c28444ff89fe2afa285c667085610c42c487dd15c913fe0fd84a785922a920a5c4eb09a21364025814a807b10ac2178fc30cca00f2164c2c90cda129a26dcfc707e20812266c431085e131433280d51186148c55444c5953e07fc534430b8616140a258c1bd086210bc319893b03c911f641c92f685932bb416484c507f206f4218842f099a11f44a881e511d62b9425884d391c22bd2258c34309622ae40ca8ad8899b1a243438af515b212c4212c8eb15c90b2621284c5157e080c1008a69153e0b2433e86890d0e2bd456c84690aaa073491380ef0c6e1892164c65f114a06f4218842f08fa230c4a88943022a499c55882c91551132e33584ca898b02ec56a44bf837a10c42178633127624e40f3811f039d12f63338663161512d69bc8af48963109441c92f70c6e0732253c4250399119e218842d08bf06542e189e71276301a213c81f07fe06545804425837a17bc30e86110c2e2b645728ad50d0e120455c842515da197c21344258d0e06f4218842d08be17044f084250cba19845668193153d117e40c881b118a2bd222cc7dd0cbe1622213c42b086210bc45287dd2242231a212c42f086211f4576866d13ae10ac2c487d90fc2109455a44178d2e450a205c3e125690496092840b11da23bc4738e90881704942058e4511c63922205c8df11d2391a1f9cc6911d231aa033c2e300ce0cba1b6c3fb114e09b41e7836c86cb184c1b243c787fa08e415543c5885e10c445f43538a9e26321a8c7470ac6136a19cc07d13050cc6061826d121a16d2191c68d0a9e28da18fcceb191e05ac68e43138df21d4c024401b80361902186c01b06710c1e00d8466860b006c25e42fd8036152a17dc01b094d0be600d83c485eb006c17a42cb80360d4215ec01b06a50ade00d845e8563006c1e3402b803600aa150c01b1f210a7e00d8322853b006c189429b80360c1214bc01b0bb90a4600d82fc8517006c17d426580360be212cc01b283d094e00d82b6849f006c158424180360a82118c01b053908ae00d829a843f006c14b421d80360a42087c01b021d043600d810c8437006c1454219803609920edc01b0bc506de00d8258834f006c12741a1803609020cec01b0461053e00d822a8297006c0d041478036069a09ac01b03b5046600d819c81ff006c0a540cf8036051a052c01b12c1026600d80fe80eb006c067407380360292024c01b00e900c600d803080831d1c944402d8c5e00b48b88255217500b61318257210100a6111830680470f3414f401b8092010401486cd0036157c3e087b700461e0491881ed0ce600b47b683ab257e0bb4198859b08d214dc09a84d8805b006c0248041004648c4366878103da02ec4a5802905ae0b54168807322ea4afc1e580990579008e02487b70052157c16b82d500821b64366878d0a2a1464011825302723152011c4e3004600b436e88ab0d323db436086b10a660ee41378459043a2eda039c2cb0999012600d80410d9a0464014814308f619c49448677029e012403941198052053c02480410d9a) (ReplayFast.packedGroup 6 0xa2c02b8c150a46306a02bc28b153e136c28588ef0a96015c2be857e80af19d46108bb1227e31bc0f98a6d023a1d6c59e8bdf16b606f4341805703fa2a6202bc657085610c421785450186015c18a859f0b0a3f522a5c8ef153e136c285842b086210bc2a58c2117622fbc89f8c6f0caa29b43ad87d917be16244ed89230a0207f42a28a988a9723bc26d850b0a9615fe9bc8baa8a97152c145457da27e31bc3b880990adb1e8c24c45558cf615cc40581810c1a169a145c45f09b6142c5ff8bfb17ee0a2c4778b9c85172a7c33d828a8a17142c2aa88e91835155628588ed11d24de45d2450b800e303c0038c0526f223ac5d044db953e117c26d8af50a1649249bc8b9c8a17142c29dd24917f5142e003924911da2fca26dc4db227e142c3c08bde8a17136c2858193179d142e637913f0df20ada26dc4ed000e10ac218842f227e45d463781470eb607ac26287d90a1616244ed89230a02136c5f9806f181d142e5f2806f17dd136e29f854109b627b45ff44db80de2f1c30a927680df1e8c03740578cae10ac217805701f5134e0de88c2898b001c2628be70cba2f4a262c6550cae2f3225fc6ff1c31120e3ec914488bf001c56e8a9f08be195c32c8acd03262bb222fc00715ba19fc218842d085e117c40c8da513c2120c57688a5117e06f425ecaa511da07cc55f448387e212f457a800715ba10b4218845f103236944f3894113c2275c2158363227e31bc55287d90f9a162456a92bf12962b9455a84831572212409a44bd800e2b74216843108be20646d289e10cfe10bc45388e7117e2afc0de81f31549117e0038add0cfe10ac218842d085e12f46d289e108be2bd445388e311ce22fc57288df157e3f9c5768a6d270607aa22fc00715ba10b421884bd1b4a278433f842f08be2bb445288bf037a294455244bd897a2bb40038add085644fc22f8af511ce238c4658abf15ca29b49c181fd159a07ac3db87c314d215148cc445f800e2b7433f8431085a0d8c55289c7082a117c55c44bd800e2b7446f86c115e90c1e183925088b323b44738c2086172cac5368b24860f15dc086428b8d320c1a11fc26d078d07ae1f8867b047e03ec02a858506ea1bec30240b583e607f45394057816e07ac281400d93be20646d24007861608040038057153d001e003857f001a02d429d8ac680af0a2c003866103761164185800d085610c421788a70c66230c49c89d51822162c2c481630fb22b6455a809b00ad0a2e1458af488b30a2c00684590d121a1c5ff445985160c2c0fd800d16621a1459e428b861608040fd828b1549015e45381bb08b2209455c4007800e2afc02b84b488b310c4216857c851701d4576800d15b222940de843710321a3c05a8431085a10bc3438ac7153e199c31983c51276278460385c1157239cc2624057800e2afc2b6830b05162b9456a93830c32071c0fd820300ae367425e405789a606ec4538431085e015c342863312722bb49928a6885170c2c1458acd11ba29b4576428b8376199425f828b08b206ec33281fb097d0a2e05a828b0bf62b1a25fc00d000e02d45c78b9d0bf60a2a22cc20300ad0a2e4538431085a10bc342881b0b29015e453800d016a2eec598828b151100360068a6904060c2a006c4db159a015c3058ad50aaa0c2c02b86130bde003432e858d13b6080422c850b097d116658a8459162516362aa830b085610bc4918503018215b61008a9e801b197418580570bde10ac218842f18f200143ad87d90019155605a8ac709b6150c56645118f0a270a26dc30b00ae184c26d8ae511ba12d226dcaed14da0c2a25fc6610616015c2f7842b086216243ec800515d91166215843108b10c2e0038abe80af001c02b8abe8517150c34486650615015e269868b016a4de410080570a7e1ab410186530cda07ec1458a690a862c9c5e18bc723861a2420383df097d0a2e1458b0680af015c1018a6880af4de4269868b03f6015a185c42b086210bc0dd80c10615015e27684db097a144458d80571841144627684bd085610c421788a7153e06ec06085031382272c46189390d1227dc59d44db8cda26b202bc42b085e015a25ec4bd162a19945ec44d39b3a2b32161c68b0a21001e00382c3159910ce271854f0cd6489c3588fbf0b2e48bc4e49288884b31bc1f88bfc8587138c335868d0586216405a88eb161e10cc3058aed11521092219c0b50aaa2bb2212c62315da3f1c3c083b10b260a32161cae5000e2b3433582c30bde13ea161c2c3000e2b342b3866b086210b40fc8aa5084a2bd41a189bd1572184c56c868708bd10960038acd0cd602d427d86190aaa10ca161c007159a10941618ae50c32136c5768a0709a5136e05a855485871094161841d09b62bb42128ae50c3215b22c0c7a90d6227b492283228adb229456a8aa515b2197c1fc8687096206544708ab906862bd22aac4e30aca19ac3c08db322de0a34266c051134110966ce800715990b0e3098ae4800f0b0c003855b099a02449248424899b0b0c00380b5099914ee56a85f315b114862d989151895133634787a90d82156c53e86ad27321ca492244c58bf62b92161c2c3000e107405a81f503f213145e38a81160e00f429f84ff0cda23845e144c594d215b454f42c395ea131400382c2898b28c408d8aa50d1213140dd88a7099a10ce4708aec8517)))) (q (q (ReplayFast.packedGroup 6 0x10ae4e1842b245d115613685b488a31fcc4018230888719ac2b0861d137910e68f289f688631874304442b8b2e455220cc73d048e1cba0e6c61d03990d46224861b06a10d9e2158e8106ce106471b88e1140e3a0a217c8ed1a2110b61fb8dec885710ac1b38419140e0f12215c41906ce38ec4738a071d110c96221832488330d9c10643c591be23b471e436786ce0ee69bc8d4486cf34fc46f8d42862719ec08e430d8eb609da181c55b0341003e3ec875b0606003c838428584420a12183c01904910c1630c8b0e85fb05cc3c193270fee08c414f873d0f8d0be619c87c685d71d1c4c141a18d821ea441889ed03420a7c3a087c682f305e489c42c98c321aa2115c6f505f103f61f7893f03b244f437f82c0801b1ebc17e4007800e4de4006830515ea238c5724007801a0c1400380fd174a238c7b68bb081fb001c006830511de239c7b68c1a807b19cc04c828c800f003418283ab01fa23bc47688e7182a306c7e3841b082a2f5459b8b870d06001c29f86a10a82119c5df82eb17ed001e006830511de001c32d842b085e00f454782d505922d5a07ec3bb07720eac0068305174a238c4748bb11756106c20a8419164a2dfc5b1822b01fa17e43398b9d05da48544db87a90fea1264189422b860a1a0c7e38b9508ce2e74115853f0a822e3c175c7a90d8211a424c833f273201ca115c007060a1a0c32d86a31402280c8f4892d08ca318453d82d5168d015e402809a801b0034182805711be2bb202bc05715e9003602b800d12722bd400383050cb606ec218842f114e1a04319400d801a4e0c56a805715ea001c182865b085e10c434081bb114e230c4e08c11001a10ac536822b0d422b34280875b147a2ad2115ca6d000e0c1432d842f08621a040dd88a71186275421585890fb205cc566800718c22aa2006c00d157d086e20783670c4e08aa02bc21b001a281c92493790d822e745928819060a19fc218842d00ad086e861821a84cb099444c87411e02012210dc00d26f22dfa0adc83b1ce618fc0ad92f125de1e8c3ce81351f2a01220adc2eb2659003618288e715ea492418288ed060e003422c8beb17f617c433f90c31716119c5038b3a801b0c1c18288e7061a00340ad835d060a10e433f8451078a2d0c0b087890c6a086c7398b2108ce2dba228c3050cfe2d3c0b087890c6a086c7398b2d08ce2e0221ccbe5078a2dda006c35d08a2056c21c8b7706ba00343608007060a196c2158431085a206441888371b4a04d44f0848305190036182867f000e10c421686350cee39cc5b98b6f18c2119c4a1800d16410d764548349147a0fac3ff86370c6a1dec3b8835d036e0ed422b84550f4604d221cc15b000e2f9421c8b7512860d2463086771799056e0ad830488a32b6400383d1060a056c182867f000e196c1e28439128628040e78c610d4602dc5e6853f1f8e1e1c3c083ab075e3eac80f81b708a510e61828431085a277c7ee8da4878b0c140038c1102d6251c4ec84da861b0c14003843117de2ffc2f8843916b60c345ef86770f020d241e2828c8873001c21881730eda0f163ec815116f90c3600383050cb610ac21780c518c225244a3892313b2142426d875b02d628f45be4307860a239c47680070cb610ac217830d184219cc17b8c4702c21d6c5ef8b5b018a0c1c630430d861a0c144768aec860f14544a4400d801a294200dc2f70c1e006c3bd8771059720f4419804884a309447b641db915648dc12183ab03b619443a99214857b0b741bf82a2856f1e7419f4291889e114417c8307043e10e446d423f88d2138c2a68b5081c303dc11f400f816e058c07d4007800e003c56e4057832a301c94285c6801f2a7c02b84b50926003c57683f10cf6038455281f308bd038656a85fd158e19540ad8681114e17bc0de840709620f140c8895124ea1a4c23480f10bca03844d3415b897a2b52007c00f15e904f60c987470aae07ac268400f80ae12d4249800f09a5038616585e881a7034c0708030801f17bc007850a81fb2e942ff8b98801f1a6433d88a9037e0a44637913f13da0af40f587ef0ff60c4c17c82b70ca211541248883004e0064010815b01f603a407e812f027a003c74c44d398422fac2ff85f10a763052249c493096a45d45764493896a015c291849311c63052249c057096a152c29185550d02229c2158431085e124c5ea865711ce1a8489f8ba50eb607cc2808b3709a627022aac057096a238c291454b95ca17e456c452395da2bd457285f90afa2b62285cad50bfe2b9225ec5f115b112d646f84bd11da12d453481fd157d12d60ef8007023612d410644c588d6046205ad37b09a2112c118405780ae0c1446f80b4861729b410640b580ae0c1454f84c515da07cc28580b5165a4e0c4718b36816b1074340842b0862195463787d90b12275c50186a30616151405a450b94da2b340de8681114e10ac218842f0cae230c47189d5140231bc35187d90a8a16240fe8a8727062a3a27cc0db1b65136e21584310caa162a262c057060a117e4738abe862b15cc33a855510164b540c08eef08e216aa182c00715b90a2e13785ec80af2a7c22f800709b6142c02b8c0b17e6303c0038c05000e19ec1828ba10d2a0fc421584311f8e3fcc2be9233098a2d5463780ef17ce0f3c3ec8b850b120e0c4ee890f09f1015e54f84db0a16) (q (ReplayFast.packedGroup 6 0x17ee26c88a089af457497f84d689b313442fd84d884bf000412f908904aa458a12fc25f27d517ee02593da8bf3196432b8d30818f0b4c03f409f813e47c48a79247244a031a2fbc683036a11922f9cd0711be34222f6cce50bd7237c67145e79a4e237c6924597a2aa27aa0c5d1330b2e062a1f9c3f311de23b463e45e5a49206da2f1ce2d11d238aa2eecd9311d236522e3c2b705ea01243d1843480ff01fc3c1913f1f0901fe03f869f024a170e5038910841737644748dd680ff082c0b0863d1152160403f42178cb617f410b420ba492082c2d045b59c5a237c71745a1895e3462105c69f0b2a3fcc10585810b2b23b492485948b3f23b42cac8e71aa115862b08e268b1b134402584d88b171a5491945898c6e3b0a2c3c23108ea0d7a2c2c8030e82228225ec80d0979116e32c865b1ad50fbe32d86551ac90d7e27185510a6506b63c182f680ff1a4c166816107de1e240b986370fde08c414f883d0e7611d439792c70bda01fc22d913306be06b205ac61501691606166869302c21e240b986370fde0a7c118883d0e7611d439785ed00fe06a4923457f9a6633e42608c9c816b154434984690e8e02d411f457d91be38ca2b0c8df1c49155629585ce8a9b070c76c4227844e30da115c469250e3fa411584d88a9315246fe8e450fc638c22a4d2dd1bfe1f746fd44d786ea135a273c2e306ed0c3e27380ce8007000c1874215a32a017410a918888031014200453b9a120dec67c450b8e7e1d140244417a652105c394829c897b113c99b44838a8e388222bc57908ad10b600b818b01f50e8e6a785ff1a790d3e32a834e86e7238c6a6434f8cae39aa199cd9711be365218bccb711be32d2163c8df11c631f2117c22f1b5223a46d5422f91be238c6d341b7836e23b432541b798da237c635415985a6073a013c027067a073c1008c391a7e29b42a28d2a804f073c167822f039e009c05b8201187234fc657854919b9009e0e782cf004d047610c8094804f0cf401380fa819306dc3d180c8804f073c19e8a6d18de161433d91fb023a08041178c3908521f0c3e08159004e24d469f850b230a1f34426872909a217dc8c0887d2389009e19e88a9039e0f940df867b23f61dc408e8423004e29b43e087c3085231bc2c2877b040208bc9c1900f0316011c00b801d04f20f242d0814f113e0dcc30f934509a905669bc81ce804f009c0ac834e845f07cc0e7c33d039e19b406a822f0f02064c14685650c9e1a34481824f054736c451d422f862e08140e7833d0d1a19b42ad86ad066630e406a8317090603ac68883a30aaa12f42a6822f242a0eac1d782a3022e1eb42be82c68547153425e842d198e31746be88e51afd08be19e81cf1872035418b80eb0666156c346866d0d5a34441d185550eb60a8c05d877b097a120c2b08be3022e1eb429b8989088e08bc1cf84da854712f429d84830c4615f466385611c0e398c73682a31ae515f608b87ad0a6e12e41cf90df218a048482045618a7610b4663841f18ba266c6ae896f20e115560e7831706660cf406a8d1107461a34336855b0d5a0fac4a582ed242a188c40487f7026a08c498f811705b1153673888e51cd90e8e19e868d0cda156c35680d522c20b2430e83a3142214163fd87ef111e08c43e343a3987234ac24180eb067a1d6c3bd913d1872331c0c4833d074622143f78893111e08c428281170a6e08bc050898920c914166a2854d21ca232c87443a385da0eac1d783a3022e1eb4163d3d5058d0e8e1d185050a9b150c6b782771bb9141687390e10b0e432a1d1cd7904ee3792199c333062f34441d181cf067a0c5c6a288e51a81140640581eb025a188a18bc0d5062d0e8e19e917503d6051c0e78c6f0cda30e42ad84fb067e07343d288851a8a34ac69a8d1f0a8610f48ce88cb233104b63fb80ff046249c498f846b025a01c429980fb09d60a6a151c38917d20a8c49683a31e2d12f66a0838919e112b60108266839f073c69f425ba0523c420e7c25b067a3f1c1d883cb075619dc3c0828d032624fc61c855112063db451d80b7279e014496c824f0d36073c3d68537095a1f1a0e7c1cf11ce35fc6d18ded0cb612f48da41cf9ace36446ea865b039e12f69b78464849f138c3e7824e867f1ea47b686c113da0cfc1d58831036e04d477d425b841e0cf461c8d1111de239c2a6913f0eb619ec0b085010f5a489c7388dc327ba12f46d18e870a8a030c8ba81471cfa096c0f0854b1cb1078632b85fd087a1a8c0f085048a0319ec0b0850b028e27b4280454d867a0d8c6a2454b8aae4a0a29dc3d1079a358a0bcc57702f1148e1b1820c885b0fec216429191561a7492885770c56106c14845158962001a285cdeb1b82367c2638e6c8a134d8499245019b4637b473884c71b85120e24180c301823552241cdbd017e35ca19ecd4306ce30e4241833d1a5623ac4708d411a8a110e221858089b70284832433d87a6229426d8caf11d623846a08d45068612ec6808cdd01ee0c0c663845504da0cf44b644db91c2281c6a244d3915a498a25ec3fb07f2368a183c3072511001e00388d6896b001c63a44b1800e1f5a249c41f0c022662138c27104a5120e24182cf1a21120e688836719ba30e40fd8caf01ee080464a93791a8a49d44a8892d1d5a0b4c66344678b22494222fc9c322aa48ba22cc61d2645) (ReplayFast.packedGroup 6 0x2324008831705ae031c61f84c71999025e2a082168037004400d81f30036238c00885af012e0c4c0fe8241187a32cc2a284c705d217da120d13f0eb60c4c45483150642137461e85450482131c66542419b0a363c13680c307aa3a9204bc8df11c6025c21f81fd058d057620288a72725025e0fe81588037238c34088df002210642a28241086a32646a68ccb04da3184263814b278624b4659875b01e2280c04b91fb0d46006c04cc5570c09025e1f288a9081a07044a586730c4a025c90a82ed0c6613741e4875b0132141c23a890514061a8c2f7841702ba4dc221fcda7098e372221ac0c30182356220cc8e300220b5c61e40978ce6189431980968817088c13e435b86b635da099c557026504de420813686b74e0c9d34137872604da174cccb0bfe3312123c84107260d6c4c040b18e761a4c23a8607013e091c3e180b0843f06a4174821e87e7349c2fe8d3c8153349c21e8d3c80ff155c054401b8bbe348c2ff8d1c8023006c03f801111de239c4768e77249239ea008c07f0036004492488e71a650dd6239841885fb155c17e422b8cfe08aa00dc4ed00350c860df936c801b00348eb40038642000a148c1c10521032636780c885971024205428b915a18aa120c11b018d0566063815883c70dec0f1422b8caa10fa0c6c68d14f9052e1ed8462827b196c351401180361a7c09e801082030fdc1fc8d888037006c2a0807f0d3e239c47788ed0202052c9248d268297397c72e813d940e0a2a080c01b0a8a14fc23481010c2a02a480c81490bc9040603f88ed11de353403f810111de239c34f828b1a9d040603f801b027a1aa207fca071a9d02a630a84690e8e1344165858d06ea1bec26c9019051a02a430240b387ee0fec1fc8d8c812f02cc13c4093856e0fac10580ff0c6e0b043bd813505ea3d1a03fc07f0126178c92485b48127006c049807f0a8238940809249012d04062a08812812f237c71340938d3e052c8c381010c2a11a480c801b0a7e1d1c2c6807f012e06dc04993728297052c080c07f0d3e049403f801b0a7e1ea47dd85e30a8a04e41f940978d2611a430a937b107211f474a9371031a15ec943822b00f21ebc285858d0062040404b414b803604f629f81338c2a11a43a3901902961634054407f80fe04f400d853f086a04cc2418c6314920904008413380fe1a7c099820c886b01fc34f820d0036150409e853f086a04cc71385230483051c36886c50f4a04e4120452391c6388a099c435003614fc099813d0801113689f87710ef619ec0b08c6f0d260c540f5812c886b01fc524414b8d2e11a430a87470a6a052c81a42978376194a105c3eb01fe0bb2099c61508d231bc8ba81eb09b23fa44418133031904f650382968037006c21a88e711de23b409e8df3249237da09ec43511ce006c672820b052d006e105843511ce23b400d8d51003623b447792491a99006e4738297196e239c318801b069e0fdc69e844d0bde17f4693874708d2155c09e85fb09b20de40b986b8889b006c69e86830bee1a8c6208a01140647a449681e701e2157c2918cf9182214ec64e4435841610d2165c5730d2611a42ab874725ee4dec268844d059608c48ef457d8afa38d229dcc6f028e1e943204435886a12bc68b8d1911d2492468a44358d3e0a5c2008a4918de051c10687a50abe04e432043319fe6082214bc69f05171ea415b8695086a4c8424c83ab052e0822105c69f0516281c09286430516281c33e828b140e14ec0db820b165e03c406383308a770a2c34f853b024a190c14585a10a77106c083853a8b03157c005453b8f52157c2f089c68663343468b8c31066232fa145c07f140e0a2c4738ce48517281c03f88a90d2e070434f88e70d6e14ec2c081a9165e2104107867b227e31bc14586f90fde191c118813508ea1f0c5a845818416310229dc8e7020e07c459785810abe148c29d86b987ee32746998c5d199d1ade03f86a9940e18c20eac6570caa34a203fccd500fe0b6403f810703e22cbc0ea84010abe006c2918d0d1a3232fc6468cfb1a1e33a4453840504da05f2200c4011a3107560f881d5191901fe16a807e8d4332e46308c868cfb376446f8dda8ceb0a0c32fd20b0d45194e1eb82dd26cd192e1f58809058107560ea8d1501de29440538cfb108e210c3ce8135007a343c15e8ce907d603fc160464391ce23b40ea8d508a4728f498a83490ef608c4005417d87b606ec16e817c846b1b0442185c68417148c11a820b0803238c68a420b818e148c11a8cbf08021a7c10580531a31170e32b89291242241450285070c5a1a8a105c69f024a082c50384c70bb9100611a85c3002108d629186430c8a229c46f84010d3e345c50482348c8b492468c4643818e32fa11acd0d19f633546468657018609b4807913f19d21d6c11a45238a46170c318c8ef11ce353a291c0c72492239c47685230d3e34cc66780c31ba63394107900f227e14ec3ad8edc8a4749246a8423585ba0f5431840538a46083a027c23500a6013c07d46418fde1fec120463f9882238c61e463d987e18ee46f8c408c6722bc78d462f801616aa303c83d0e5d01a6914806886e70dcc303424d8d2609349a289d0801b103c006462787460dce46f83728c4b22a433989b680cb22ac032460d8cae195473346079aa223a46a7460588d225fa174c1a305d1))) (q (ReplayFast.packedGroup 6 0x2746a588a7066209b41e783f706f60b740b4841b192e266c89f8c6f12de25f4007409d86c60d7464b809d19e5094668982511fe60b54107425182b6352c45383f704e2332467983cf04da05a464b913f03e21d6c61d80c3021625bc4cd848c82d31994062816918b904760658d131a5a32c408e8d0304a20db6664876d1fe606b40b98cf3192e075e0eb8d3684a306f419f8d4b04a20cc6679900f147a0c3464b425186f60b741b6411d819634b4689833107ee09c46648cf3079e09b41c3822318ba106c64b899b227e25bc91040cb84a2344c6a3811d1a5a032c10642519a26351c2bd8d2d019630ec0568cf31a260f3466f83f71a8e0e2420f899b125a130464b899923d2094465883630841094678882511a95032e6a38d130af6344c29f8d47019604763d584208197344c29f8d471962047468184210b16032c69f411d8a7e08246898d4707e219ec08e84208a7f14fc16a8cc88b032394689453f9a26351c29f857b91d6352229fccdf1a260fdc73a8d4b1ee23d5c62e8089192d032e065848119e6252c69b44d79e22135a29dc0012162098c8e64535991a343c0b58ce88a470e346a7450b929a4b94281c38b1a2913b60fe8c9689b3136406180c11909136661280c51851135e0fd8caa89a707ec65a44839f8624b44cd847288fb301c8f4899908e70e0420f409f9a2e341c6a6838319c6027c1ce939e88df20e407940df83fe3102067c0df019e452c018429da27e1dec7f9867b056e0fc40df88ab082a0bec08e829c88d31d0402440af94a202bc42942fb856e082c36282fa826b211410c81350c950bee3d182fa885b0b5c99a425186c6094220dc3cf07ee107a1d3c76507ba085a057c0a70f3a1eac528841b038222ac3e687d502e60f2413c80af074d0a7617d87a30b720a7409a84d3149a10b413c409585c6105441d92ef1e620e4404a879d0f46099430f833288c7088c9ad443f9ad623a46b44435820e1602138c3eb0ffe28f41c882e31c39000e1f381c108260e44171915926620ca47d28fa10006053c13844199c7a238c71c440d92ae298c6cc4251841a02261f8867b0f5209442af92150d821f3409a87290111047615b811d0ef6485206cc0d91ddd0ef61f38d5e874f1fc438943a3871e297a064d13f0cf643d437c80c9028d0dc6391832486df0ef41d7832a84e309c42cc42ff879a088c0b883a705fd0cce44f837106de1cec7b242e9879e0f346d740118746004434f858b05d2045c3d68333081a083c637913f08321f0c32044198b16100420c88ef01fd106647188e71a2910361b984af0c863462205c8df19350e8e174869f041a0cce167801085d30b440084297999a321465d9383052d0b1e6658c6119310a5e6088cc4848f314c4738c50816302c446f88e31b9109064738c42826f104495a40978666239c4768daa80370ff411c90f88023006c9bc801080ff483409e401b8036336400d8ce50022091c16382412706006c3408097018e01fc6158cb919b6030c14b81f3227e051c3ad877b0e7620f40f0813719ad0a5e9c18cdb19a232e41f280eb0312321c8e9816b052d04de30a846f026e102a03fc5410a8a01fc62b40978d02004412382c704824e0c00d807f03fa335c6438cd1012e336a163c01b0bd9091e00d809999c2238c672401b80224de400d86550cae004404c8247270634a2123c01b0cae091c4718d32848f195c69740998bf2006e0089379003634cc12382c700360044174840d098e488c17480c304da31841ed814b12921d6c4b891fb04fa19cc04c8241044633e204ccc61125a280c4a489230a8a4f0c07880c307461a8c3168503013202a2206c01b058e3102174c0c7199d091e00d8d33058e031c00d8011048e0c5c6a88ccf0eca0f741368217240d091e16380c70036333c2638c40842f31840628de6834b0f743b288a518c203144a189490d661f9c4b89102830b318406281848163372c4748dcc80370b1c00d8011042e0ba412080b1034a091c0f98caa848f004400d82c7042e0ba412080b1048e09b420288a7186a33fc6768c9105ba0f541344247818e330a0d2c0c7198606f461a8cff19da103478840b18022085c174824127060f9416380c70036474c0588cab03e606a40758189048e185405081a48163085c17482c70d3e077c103913f0162051a20bc8df1a6109a60dd826924cd10360ae895085d3006c10fc8e31a5d085e46f8d310037006c10b82e9028e44fc00881f3043e02c2205c4d70bd102c63d280b0862b237c66642e9843e004410b81f311be031c6668c3f119209362638316843f00440fe82178036004410b83e504820b1c06380eb00fe474c050821f184a32146448c8f0186088c047903e843f031c00893830d02087c0628c6107b62524496892112e2280c0089383049a15043519279272d0b1e16b8010849b0b1c675421f9976331404b8cc0834b103442081a9165e0e4c10f939d048e044c02c81a5049a49a49648898858f09b420542418ffe4c5451e839504810a5e11190c6848304d43e0883d1131085e00d84050d02237c46488a70022085c0fb80c7048204cc14b8c9b199a34ec2f38c610bfa479a14bc5410a8a31ca120c1f7018e15cc30792ab048233dc64d8ccd187e341c14b84c0848301ac307931507c20e5440285851e8622841188049077a1f0479c421791be) (q (ReplayFast.packedGroup 6 0x512059c0b3097604de09b815d91ca23846a641379a9e23ac6a840b389760574105866d05a202cc12884a907f622a44728cb31932070462e894d07020fac6829215026e05bc597425185a2082c059913f0d1619b43e186ad0a2618440f580a104a2239469c8d23087a0aa62a1808f211d09464728c3c8167082c33682d10976310406180b3018612ec1e781f5227e32dc3ad83f90a46051420f8cf9133a24842d68d270ab61132105c4bb02ba0b440e7866d0416094425483fb079e22a44728cb31932070462e894d07020fac6829215026e1d6c135821684a30b440e7913f0ee21dec3ad8c6f04160fec33687c311ca30f4061868d09f605142808cf4828b00bc1c3896f0289082e33684bb1882030c10580b3993a31844a48971079e148c62e83a50216032c3ad82230165082e06188a9097606fc0fa83f1227e32dc3ad83f90a4631144cc899b23d225bc603802f0216342467c826b026d078e25d8d331a1a239469741a585ba0bca037c06f05b1066e4708d3082fb34ec69293b50a8610f487041698c22073a059d21719f101be00780b300de05a4686817191c234ca0b4c00f016601bc0b8806f02d20f743b2826d02fa07fc10b8c8c82fb1d9413b88e103fe32720b8ccd511c233920b4ccbf023b2384667410191ba3462037c1f900de34346618cd9195603241a18cff0202301c9248d2a82030d0c08e8cfe819323ac697406f83fe03241a1810119721a846508c8719a61d944a180c523d21acc60387d919ba11bc309924d107201bc3ce83b5112e115c234410183fe04041a181ff02d2327c65e81712492331a0b8c3d307ee11f20b4c76504ee320c645811d180e492464a40c9819233540a4c8eb19c103260648101997e3234079c3db04da1d9410b40c9819223ac66540c98eca09dc4758c988167003c0fc800f0ade03240598d17199a338c6988cb507f20f3c13681bd01e6354445381ff193609dc63080c518ba1d6c4a1837923d21f9c96f9275066a03c468382ad0f1e0aa4465800b0f8e14dc49b8365039a050c444898921b903ce1a181ff1a0e326c1c08c5c8167458419f81ff0166343408082e919da32441648d29019b30441c389be816745840668ca7193e32dc6418ca1194602cc1368168819b45840668cd51972321c66883f9054903368b0866d0ade03346748cbb191209dc3ad8a110a0a13ea066c66d06ca033465f8c8d1a221994630894713b20b240e684fb1a1e342c2f7816b033503363368365079a100c0668c85070e107c4cd892d18220b2466240cd82a609b41e68403037a327464a88a70d12088c1c3841f0592266c4cf8c9312de19742b8817104fa13d446040c9801e03246988d0d198634bc0808cab079e03344728d32819b19b46978d0d056e3dc467f8383083e26648f48c071a561ea436086b5093201ca064c0c9019a05f433681ff034a05241f592150eb603cc65f8c8d030b0f6c0c240f387d648543ad80f304ee05720d2cce919f2239467a40cd819203320becd171a9a23946a840cd83fe03346538cb311ca32da0b4c8a702d1052666a8ce511ca3382066c2ef019a253428140cd8292335465c80cd190d05260a48153197e057666788e51995054e1eb826d0446032a0a4cc8d01e732744728c98819307fc06480f31a2e333465a8d4d19360fe462e83831ee2341a079c1ff1ee203cc6538cb3194a0e0c0a940f39ee20adc2b780910cda07fc0a4839d02ba0fac4a5820b05620bb490a86d10d8a1e8c1da87c10b8e03cc311872909aa00cc9ef415d99d232ec97280cd191103260ff80c91a2e333465a8d4d19360e2406640c985de3dc41cc81490191054e6538c9f1906146c65040c98d1e14a40a9866d05de48548e987c120c9003e00782d3001e0b3c00780c91962057467980ad03ee30ea0aeccc919be09b40648cb1001e0f546968223019607cc64b40c99992337c0078d2d02ba094420181bd04da0f540648d49114a069464b817d1a060b74178884a82fb06f4201826d019235240d28c97218607f46a58c3b1e2240a422a40c987aa100c136938303c634dc68182dd0192352c45380e702fa13b461d40c9a70634dc08280c91a7e1fa464b415d99be33240078d2d1a8e05746a483dd0eca0d1467980ad187609b40fe8217192d0d166648403037a09b43ef81a518f6325c52c82f192e211549ca415d9a8e003c696815d04a333cc05682d71875057666f8403037a078c681837f05ba4de46a5881d0d1205745308951130a234493a82a90689078e1ea826d1ee2352c11180cb192e44fc0fe875b1876096c13f40cb818a4dfc630400f801e0b341288d03001e032c6898d2d1992078c3d58d4b05e233cc1b18e4285e31eac6a58e4306f60fd41688c3b01860bc462e899b192e25bc89f875b005d0d8e0568349187618d431c810884a3003c0658d131a5a078c16691691a9633241288cf311c209c46a44251879e45a46a583fb070e088c62e841f192e266c0f8896f1876030c6f7802f26ba35220f1c00f013b0b44106400f8196344c66f800f1a9202744708f76813b344c66f809d04a233240f18cf31f0e02b41b141e39f0e22940f14363866230ea0f1cd031962078c9248f508663157c0d042519962340c4708d4b249234fc603811da3d226641c0841a813b344c8618f86801f032c6898d2d023a0944681836d07ee) (ReplayFast.packedGroup 6 0x250c4a48665103a47a452e892324ea301c46880f10d1a156c66e878f0a723eec26e8cd70a86141a094c4070d12136408e40178d1210240948cb9190a30a408a8951125a4c9444884c1039633341e58cbb02c622a43368c7905c60e3c27d8771078638fc1e4801704f104a62038689025204ae095812d0267338c46e8ce0825b04544a8892d12de318422a8c9a825730fc46e8c3c825313644548c790eb604743508c8712920f6c4308971042e00bc13582cb19a10476136811d01ee04544a8895512de24844bb8b69050104761368c2501ff0f6c10b4075840201d49bc8ccf19ca32740798d5080eb01d463c8ccf19ca3274037c75b0309001e03782cd000d03d61c0838719cd02362068c06800f003c0378007011903263008999013f0fdc239408d8ab6343406a8d31011a06840b8408d9a1a03540648d30800f003c037809f19aa0b5408e80ff194e30c406a8d1703ea323406093251292248400390051a15001e61880ff194e04cc0e780d51a2e156c0fa8c8d264a250c0dd8663140e346434288a50592343c2b888c309c2137c3a3894713b22524490890112ea29740608405157604a4359875b0ec213c427987c7087204ac2c7878f01ea02340b388d10962208c4108006825318745038d19080a0b24687855b01aa345c3ec87e308b20cec67483791032000c4688cfb0f1e0d340c680f1078d03fe0ef8c310ab606842188d191a161a2407f411d823a329c68a80d51a2e281c080411d9a2a035468b810105aa3db420a8cfb0d82156c6188cd501ee077c68a9225073a08e41c290f722c625a42a19265224a256c27d819502d102ce3f18150813f003c037815d013e02cc094814902de23841fd81c101aa156c16481f5193603041e88fc3125a266c20f8379028a047420983e700060b8c7d288030fe61144024814f0e760ccc3e3861d053205f2094c0d5025a1a240ef80d5029223842188d2501ff150c04781288167027c06a80b301fe33946718ca118560d0c0fa83d319a6321c1fa848281ff02cc04f80d503360f4c0ce80ff0ab607420f1c1f5193907461fb81f507a6281c64e80c11f8624b44cd841f070e0e0467c8d0900061f6440187f308a21acc14f875b0e761f1a0cec3f71882309c1a18a51014e30bc40c878f070208e420f899912ea24040e840b38ab6077c102809f0166077c1f681a104a105be06a88e11969052606a820a81ff0c0c65b40b38606310204fc0b301aa027c0cd88eb01fd027e0a4809f07a605bc47580f707f206746a741cd870234120cecf6d0d82105440c8d050702124a04fc3f903be30fc6a88d4d01ee1a3c1c6819d022a156c04f92650d5906764aa91e912ee266420f83a1078e0abc683878f00c5027e61f8687039e03bc04f86110a86349207fc0ff1965066e6a88a07196905260a48ce282df23ac61e415d85aa01ba0a2c3811a0d04b64708ce2823b0e1c67b40b381aa0572039c219118901be007806f09760b440398d0d198634cc1fd80b3023a066c6618c35192202fc0758d0d0cda45841568ced1a3602841c38223028a023c3ad9041207e35b4146411d9a1a12ec69983fb03360f3c8b0913f19da1d6c1c38145083e02dc4cd80fb12de25f40b182fe8167078c039c0b3023a345c03982d1186232fc0968c8d18c2252449085ad1a1618743d682f1086104b63b2866f01860b240e68d0f1a1605d479485ac823b19b403982d1016630c465f811d191a0ab463082b11a1504768b08ce90cda030c89f91750eb6343c0178973039a24c40ba8d0a80e702cc25d8d191a2a01cc46e8d1680e719b40598d150976346445382d1186232fc0398c8d0376199463089431292277c49085ad1a1615ac27f85ef0c22185c0e78d0f10361a142b888c30b82137422e868d0f5a14ca039c0b31a2a0b44618913f0ab601cc68580a10a861cdc04787c1215901ce33684fb0bde156c34684bb1a3207d46538407227e1dc43bd8c6f07e2345416886110c2e073c68781eb10361204096934f19f60e7c9498815032210440398648816705bc0598ccd09760472059c16f01660b4425d82450552030c17683fb11c20ba464d8c5d18c20a941bc894919ee24842d68d250c3a1d1c2c28995033a0bc608b893685db030c1e78d51193a1d9463086b3042e25243ec83a5124231742d6837908b2349a154c16f01660b4425d824501860aa447081f505d3156c16484311a763494050843d0a86023c8218915211d0aa625d82451aa21d940fa80c3196e0fe40a28cf907d209462ad82c90862148469380a901420aa2122cc410417238461f416f81660b44336816f1852082c26c8c85055a3f0c66089490a86248493c420ba2c232ec61481f518de0e1c2ad84310c12330405088930a86023c844416f85a202cc336816f04160ab426c80eb07f645841228251191233ac63082b1a3c616b2156c61d0ad613fa128c3fb22c219b40a2875b051a1fec3f78de1033a088c1c390d5219e232c44390d6848b458461282a51859082e8b081f5227e31bc0a3875b0ef61f64027873b0416030c1fd83cf04a2107c1bc81450702339c218824509b50946061899d124216b40a2843119d5082e1fd83cf185a12341e7899b12de25f41c38223060105be059916105a212ec6208cf9018605bc64e857f129225c42c1416f8186458425d8cf903ea44fc65b875b07f2))))) (q (q (q (ReplayFast.packedGroup 6 0x41e7ee934e80ff334400d869f020e05042168ce311be01fa0a0c10719aa239c476816719c504ae0a0820c812b03bc04a41078036328467088e911c6338c672894b01e6024c66d8cd30902337203fd37919c9014e906928c8037281c00d81f700a5006e00d805319a201fc0088cd91856339432b85450d0207cc46f8ce3129605d435182d3140624b4350407f94da17b2029c01b00a6335200dc07f03ee006c0298ce880ff014c00d807f26f233a203fc07f003603f667a88e319f101fe029801b19d20b4c029801b19d203f49c18a6d002233b40f993a719e230b465d8c8919de151433f92670be201fa07ec01b019733dc46f8cf88037281c00d40219b6a23a46db401b80a6006c01081f703e23232010c01b00a6032c1f080fd129607cc64e8c2511c632643ff8a3d072a29b416980210f861f0464880eb191622642a284d90472489486c40fd83be07cc20592088197014c00d8c8d1a3212bc807840080df206c61e401b80a61a7c00d806f129607dc20083490cee004494b8d11004a3464687876d0ae209c467d8825020e157c21a897f0f1e11744f28d9880df07dc25781f71a31006e029801b019603f461a8c4111c630f43b68a3d00de30a207ec0cb07d604ac34088e301fa1ffc1a4876d147a1d6c3bd87710296057465f414b872a38743db87c10f860b9c44c8b67009103f64a580110cb6071c34f906f0c4234bc69c85450d46280c49682c705fa348c07e80a1011e3c12095c94b0022196c34f8d331a8a151433f817b0d46280c4968c61199e1db417e86211a4e03f405480a1011e4242065c011067a19fc31e83730022196c09588a7080a237c2578d3107c20b4c1ca8545018233349f083db04da09a449680cb05b6280c110813d065220149d4412b9a6634646a882d3199e1d940ae401b8ede006c46f8c3f00360dcc46f8405114e196c0a5827b07b609b494680bf02ba09a44a4875b05b625c413e82210256345a0adc5470d4504ae2a883e1072a0ca4193845102560da46c0804d0a3d052e46f84af05a63332095c7470aa21fcc2288c5f098a1f1a00dc76f18821a7c68c8d5106e60f841ca83df05a6333c136928d017e052c4a4875b124225c413e822100360d9c05a85e70a8e49e200dd28d125a280c4a189751aa20f7c2a883730cb616bc33f815b02f634f435185710256151c68485e71bd2006a0adc55109c61a6c0e0817102b6360417c8c5e82f717c469e40a7816e362a029c053014e3342029c8ef014e014c0bd817d19ea33b48ee81f119120fdc16a8cbb01ea31720bec17b00a615a434e81071c8105ee05388e719f105d666d85f119b905c63d284e3051608c408c844f1b35029e4778a07014d05be0cf817a814f167c4738167014d014e02986a8814f029c6a741698a8a34ba0aec26d0295014e476841d0d3e239c0ae816700a633e20b3c35d201e1db407c8a3d19ca333c64e830d1a6505764738a071aa1056e3a3861b100a19c42248ef9112e13443b9877d04b1055e05a8e6082a30b741fe936b0a49053605b8dc682930b7411c8c07032a3a3a09ac3d9114a2954112412d825a41cc8af825d228104ce1d689f2825b04b412b8263210504b68b98255217d033604081ae815f294c317409b82ae4aca02fc723009100861c782e301364cc494a8187010e017c0108a56805300a400380dd0f1619dc23d402980520fac09a40a781e60fac05380930f4602ba005c7a9001501063c08677051a1fbc62387870ad236cc51d823101ae01043e3403d8f020adc7e3803d07561e8c8fe871d0f8d029694983ab014900ae349854d005502967d5851f014a114a014c0cd19e6344c099812d0052001c64b8d030cee1e040a48d47188e075c14641499a06001c3c082bd1a6e108415b8a51014e1c8c01e41359f8e001a014c029019b29b4003402985a2344c096802902b6337c6a58405000e33cc64b8c47019a34da099c12d041100a60998f77041231bc14e81f11a962474816814301f6360c0b187d9079e239420f91f70052382a099c5811a8d04b627c8006825719841718a5f0652058c3ec814c80cb0844032412992f24b6a027c3f10cf646a4027400b8abe1a643608a53001614dc39481da81ff157c3d4823520ea1dec16040938ada024a079c2b705f64bc44248134819b0f44066400f847608f428a4007800e0b4c0074075867214e2017cd07104a350a00bd36f0229003e003800f059e080c00b8cc319b230d4136812a802f080c00b820100ea00bc0798133025209b407f411d811e349207fc41d03f622ec1d38cb481e700bc0fd8c9f01fe3282017c4d9005e03cc65c8ce30d42321c615876512921acc49187d90592336c8ed817519a2335c1ca845881e71a240798c851852142466640f3825a30fc0798c24805f1364458916118f21d6c08e8cb90d4233447c5802e823b101c34484d9023a0a5c9b08c28802f005c6618cd904da080c61a812b840232449bc8d330256254426b412b87b602fc496896f1d5a0a0c698875b18f1005e10180750402005c095813383f6327a095c017083a04ac09480ff98f21d6c20e826d01fe22ea095c8bb02660f6c13682170eca134a094c1fb1941005e3448017025232e46428cbd185203dc08a895112aa24b44bb889107420f1a094c6890256005c203868909b231e43ad812919c21a846438cd31856) (ReplayFast.packedGroup 6 0x237c64e40258c621002010c087004a02944738069004a239c05480a5004200e462381ad05ee1d6c6998c9d018a333a01cc02511ce02a40528021193a0b54020865b02f619fc6998d3d19f2333c87e8571125a00e450186a309ee031613b82d119c900960528401004202a40128c47191a34340d68cbf018a4afc1e582f70eb631844a482d112e2490c66a40258152029401085af0d3e009416a80e50cee1e0414687d9191a33a429e8d0e81cb16bc34f802507de19fc6868c8d1a3233a46878535022a06ec45385710167250c4a3892d1186276450184ef0d4500e60b5803921f902a604a80a5814a008452540a5815223bc052833f140e32ca054ca07194d029650380e4811315c4059404f814a1472010c1fd02a219ec0b08193227e31bc37c82d10b5e1a7c0448021009e055c47386311a66333c67c9175028e1fbc0f580d90abe08c409c931f0446187c054914882af054433d816105a200840278193011244fc63786f91a3233a465f8d0d11c634540a387ef0abe08c409c931f04464f9c6854089811205460ab81fd016a07f4168802103e203940a888ed19ee1ea497780231a0d05460f881fd01ca06f4168802119aa345c67488a51ee20cc43608cfb197e20640ca92e702a1055e0fe8094828b087c69941159a1e323487e8cbe8037008400d8ca2801704540054141a492110a088c3f9022104f60ea80068263040c0ae402185de0082095c26d1402280c461896f04fe13d46e34115826236ca088c4070806376a084c551139903fe7b683ab01fd032692480c8820f0b741d48c0681f3138c08440f3885e350a072ccb511da329a070cd4511ce344206cc17b1a89027665685f1195d021e1778021059e021c34f809c816b02d468a88ed1a9902d647788e91a2d014e029813c810f0bbc01082d1010e0bbc01080d9201e07cc05a40d98d3e0b3c1074095895e025205ac4af0f5602566a888ed1a31021e17780210f5618c4167840080d323bc6a7405b850e0c6a017cc9911c63272010c0210cfe01fc00d869f00d202d406c80e5080610b401782d305ae081c62d8095046e021c02d8191103207944a9890914ee34ec46f8d3c812b100c07088df1882025466740e1880630fc666809581ee11941369374805f02d416b80e50d3e10b42f981950b5e02544aa895312ee261c169823901c2237c0178c3f01ee0442070cc4101c2333a072c69f085a0c5a06cd37900d102d69bc82d7013e16bc1b9894b20de1a7c3108a6d01b202d4171838f05a6081c1df8c6f227e03ec3ec87c10f86058c8c091c5045621f469c40b58b5e41bc33f8095016a06d206cc0d911c605a461e40d99a66151462040b58b5e41bc31486570c1a109c67f409f9966238c65b40978d921b1442b4095980e1194617406b91561a6446a4069804201fc00d869f00d20fdc47788ed11ce01ac0b38cb51aa202546838c07032a47a44cc8097016a333406c8c9b07a2027a05ac69f012a341c60391e91332051420d40978b5e4ea40838d3a80d716bc6598d4d1a9e03cc4a58d0520de050469c4069804201fc00d869f194e100c0358d15016a345c2578d19012a025c034895101ca036410440e592de20144528ca7080606f434f8cbf04da0f7441582db04120f741f4812b1dde060468680b7065e1d9414240b58ede1db480782711a1a32fc646827500d1025e68785af0d3e00946538095028233ea035c8e911c6345c68c894b01e6343c2408cfa80d3329c6038cfa804301a4010801b00d60b5c19e406b8d3e10b46a088e3077101a6010809705ae00840088a6d00fe4de4034806b06e501a6008937900d218ec05a40c789c6154434980e4816b29b461f406980224de453680690cb2195469d40698d0604548f48a0112aa25dc063801100d202d42f3818502b60fcc46f8d3a81cb0d7c41784750232240a034c0f70022100c058862725b606143c7823f00d1036e0518048812f008400d809701b6237c0828cb681b7004407c8cb4812f00840088a6d00364de4117402180fe025c06d8d110042055c64a80e507d61ffc3b682c1061a331a0abd00f01cb23b46a140218042025c06d8d1101ca23b473740e586ba239c73840db812e036c4778d4081b7344404bc011004300840e7809701f2036c47688e701923a2206dc0f9039e38ec1e280c98ad2138c35887a90d321b044f681030a6620c41758186812f008404b88ef11da1dbc7424097804238e4474876f1c75008604b807f0ede036c010859501b60324010406b89c61a4c98a85730c1e19c403584bd0232012411889628193032446f864481931dbc68b40218ede1a7c09280ef01ca008447788ed1ab6387c35886c101e2206406440218d3e1dbc09284030d06116c21f80210aa21ac43d486c11eda15b40788843076e04640f3901f0f8e254417a892d0dea296c9f040e585aa056206dc76f050e05f46ba80e511da239c9248551016a05d40ab8e7f01b619540c281b6830f04643e340e59aea0a1c3b78683275e49242a880b50afa036c0db811523d228040ad856081b719e407280db0b2d06162a385f682fb1dbc34f81250d2a22ac33c81bf0d621ea436085db06bd05d60ab85fd1cfd025e00d876f012e36444768da0812f1dbc0ba9249012d05d62ee88ef11da369a0b8c5511475057634985532409056e2fe815a829715040f04141832a)) (q (ReplayFast.packedGroup 6 0x2c01440c3801632c2060c00b199102f60058cde816b002c47840b3801623ca058c00b1a2502b60058cf28153002c69f40a78016340a052c00b1a95027e0058c96813b002c6a440998016351a04ac00b1a41021e0058c3a80ff16cc02a845e80a722b44578048800f002c00340418a5a173a017c0dd1385009e017802680731a34328402f91c223ac70740279c2223947064025801602b2010c1bd07b2229416e83a91cc9006e1fb84411da9004627193b0801f0c84013400b810e002c4738021001e33e2005c00f19d2021c0179379004a29b400780392706002c651801119da006c677809919e2151416681f30be232ec0298c8880734de400780fc805f021c9bc802514da003c005801119f233b467888e30a8a195c67a938319de17c42fb82cf00fd00960439379001e032a005c00f001630b2007c021001e00bc01282cd008100960178095001e00840058039032644fc008875b01c2009404c814722ea1e9c04e88e71a6634f406c85450186052c2e18d270a96049a04ec7a70d3e343468780c30296342c2ab9381263d00e60178038813319fc3408d44812b008404a802f859e003e005802f02b2008400788e7013205cc3c181610fb244fc3398c9d01ca34f2007c00b005e0564007809902e61e0c0b087d9227e19cc64680e51a1d00be010809d11ce00bc672409d805e003c66a402f801e00840178041997e239c667402f808200bc00780b30042002c136809d11ce02648ba8193227e0d3c0088d330eb6073c06c8545018619fc32f810a813b09b405983d5008200bc0078021013245d40c9913f1c520044686875b252e4eac2a280c30ce902660078021012901a63a3856306a2112430d817909a201dc0699291061e3742020c00f0073002c7c2402f8042003c012402b8212093a007c00b007200bc007813f062605cc0ac87d9190e039466d400f805e00e4010800f0166002c0158c6f227e1f643ad877b00824e0c0a387ef002232e46728cd919b6009c06186810a8a052c1158cd702c607cc07d8f7f04624d0a015c02f0072008400780b300824e0c0088c871972339466c8cdb19ba1a040154041805e008404c402f85a600e400780b3001600bc9c18041227e1d6c008813d004e01a42a2809d198a17c42fb81f3193d02762a2867f07aa09b426380c3050625cc49986a303e60272034ccc307aa09b4111827f12da47a40f984651955010601c802f27060f9417791d30042003c059800b06b603ac0088041190a32746488c93192a0f540618223114e1a042a285f100d101060088041128625244a3892d12e22764501809f02a606ec6678cc5198e229c340816b0261027e1eb8dad19850106260928d008101a6773857102561a8a017c021001e02cc017801103e6051404f85450cae131c94085f6805f008400780b3005e0f5c0a280c509820304471894908c6333a01cc0210bda02940f982d3001e008405980690072044426040a585a600840548021001e02cc1268068801f02940078148814b416c07f400f81fe07cc07f8a6d01660084005800f067a029405480a7080a229c13680b307aa03fc33c8a6d0042002c18b81bd08ca03dc07980e70f1e0b7406385f3106610241c98de2814f02cc536826d07aa008418b8d51037a100c23280f7114a04542f98409072621046f140a58cf229b401080b1045e0f54136822308ca25444b78dc7014e09fa007ca6d004202d400780a904da02cc1ea8405114e03fc33c8a6d00420bbc18b80a5037a3b5407b822308120e4c6f18951034e25bc0a68902801f02cc536800e81734ba487581dc801f008418b80a915e235440de8ed5080603dc1ea826d0446229432c895112aa03cc4b7882b026a25dc6e382df05c21d343b182ab017202f400740ff804229b401c80ff029329b42f5802119c903fe05982d314da03fc088c94912e2008405483d71b5903fe32d802124ce02a205ac02106e502ce01080ff016a044405980e0826317c42b883090d4502ce010800b02624e0c0088c35188230dc61c88a70d0217c42b881f3186e0bbc2e88c25044e06ec05990fa822303fc005869f032629b410740b5804202d4070c00b1862239c62040b58042044407f800b0d3e0f940a49383016a0c4c0a3867b03d61b44362873b1856309c0088c411852100c01388a707aa09b40708231185e0e4c41f889f0c3e0dd4812927082930084098c00b0c7d0446005802127ae03fc34f819314da1e0428e8c67048e0bdc3ec87fb0fde0444098814901ca30440e7894323d2079c07882311f3905260058241189d04c60058c6511ce31da07fc02101fd041e3b981a72632099207fc00b0c7903ce23280f7080604a2070c1bd020d02d60058a2c80434de40104041982236ea015c5f10a8a014a010ca071222002e16b80210d3e01040058125016a239c4778e87005602d4473800b0082008447780111d0d02d6020800b0d3e0494010841901e600ae33b88a91b66138c098802a8017002c4778041004202d407f8d408017008405a800b01c102d602080b481e70084070c0111a21010607980e10022010404a40e180420384079c33f249200840794115844609b445283fd05ba0df48ec88b310c903962f8853c80430b5c01040c59932332c0a98ce081530c5466740a58be60c5c065837d034a3394201814880d3105c69940399936) (q (ReplayFast.packedGroup 6 0x40204fd0a7029642ca039c0730f3a018a049c1d324e501a685f91cf02ae46f2022c007008a0b5c01080870ab61a3410082d3059e07ec58784e300d21edc191882f095648ba034c66b01c2412c2558352808b0b5c01080870ab6080416982cf000e05d42718429008e01a404987b7008a270a049c0870ab6138c0238323268a4192034c66b0ab61f043dd80e113760362026c5650f361edc4e14045808a4f3c4c79064804300840788007001e159416982cf05ae080434684e30f360d4c21480470f6e1eec9a289c3008a4192010c00f0402001c007856505a60b3c16b84e30852011c02680e100421edc3e080bb06464d1426d4021800e003c33584fb0aca07ec16982cf05ae039401080e113d61edc2558322809b159427180470d1a1e6c3db87bb138601147644047851227ec01b921a8043355c215400f82ee05e41ec80e7000e0b4c04f81f30cf20f8c00781dd084602dc06080c304da088c07b827d012625b42e280a4801f0b4c04f83e302f20bbc0038679017207cc07382cf05ae0304061822301ee003c2b18429004204fc3a38069008e062c7644021a1e249b4026400f81ce027c0f980c301ee05e416980c1044609b41f182ef000e19e405c8177059e0b5c050808f0bea411c0c5937909c6003c01080a7017e0e4c09440bf85a60f8c33c80b920ce04fc0e989b10f8202fa026c00120ce43c4091804d219d02fe3be8773029e5024083409f813e05e416982230181027e0bb817905a6027c1ec80e7018202fc6e38f8b1d5905e616b8025015905de0038a6d013905d616b80a081cb0b4c16782d701c905ce30e84ca805f1e1401741258e4a4f42005c00b009e0b5c046c029011a02c2005c00b05ae049400381390d61017e3e6805e82d70dc491b400d893600320b4c49d0019023e047800c82cf150c0064163892e00320b0c49500190576250800c82b712440064159891e00320abc48b00190556244800c82a7121c0064151890a00320a5c47f001904d6252800c824f128c0064121893e0032010c3ff004100ae0c9802a80a71a4c093400980a6002208fc11f11ca23ac73d411f9cf2238473b41019a2a040468b40418082099a04ac177012a412486241158e5a1c8401e40918122003207cc47901f214da082c5770b5503e638d803c81bb1bec95240d58d1a03e2064c77d0232014c9be40c5818a320463e88e518d503160628c7f11c231a2062c8dd11d631b2051c0a3039a3452051c38d070a33ea04ac121023e4102048c13524b242142459176811b2384052403f814e0dec056403d89aa00fc006403b8b221622006c03d1a1602540fd800d19d600ec9bc8d26807705446198091191e03146088d1d000e025453685651a4a27dc75680b7198223743c28d231f56130a006c151001a024464780c51a3a30cc5f482d3198100364a58d25001a0e3c17183e1018a024464791ef0076058c691831111ba0874693400d8122323c062800d02c647bc4a58d24801b32a467e80950cd20f8400680c91a4e252c06a808d0f1e037440283950c3222842d385a911360cac196836f000e1d040a5836b02aa028a06ecd271a46237469240c9801a025462488050c1619a42b985a518921a2c28980c922a61ca48a192ff0a9e0452064c60b0cd215cc2d2868b05864bfc5878114801b025406e80c91892203400640dd872a0372064c43707c24cfc3fc82e70459031606281051a4a348c9bc80c8820b250c8f4809503f632a40a88153020a0d0c0b0833c82a702540fd8ca902a230cc6938f11059e335a0a8c2030129035604a82030679032646e8d268127096c6e34091812a0804685803d82b2281c01e8159012a054c003403d807a0564027c0c9000d00f60ab8d27007a059c6918095083a056c0ae809103fe188c64780ef07a2508c20f899b125a0adc04980d5063e31840e48151016e3f1c3c0804e807b02542ae816702b200f4003415b87ee056c04a83f903f2361a0b3c1671a49035604a80d51981059e4758d2282c3301c67e415d8aba02520adc157244e349a0acc1571a4d00ae06a85650f02193c28e866d0d1a00aa06cc54f01c20ad406c8c5482af055c06d88e51a45055e4708d2482a73674913854f0cd61a3c45587a9086637c44f5824308cd05467008c111c9505366e78352829718dc9f440db81b622c40a640db800e052c3c087c70e761d040a5851d1f8e1fbc1d780da8297052c28e8006829b156c014414b8fde1fec1184145a27e3134508814482931c449f1411583da4fdc222405787c20e8a01dc03b00ad00a608a809d000e00a40c9809e8053001c5368028828f3ed416c4115822a02720a2c00b041d00d63648034827f02b41c58098807319ac2718038827b38b446e8e2e826b45e48be8485211104c61f69358825715440034129814a237404c41278efa161c08c41158016021a012c025010d04460c4839f2225042e085916b04aa4532085c26304ba44da07ac00127764e3483d40f3865e0b8c1ce409b8b3a026a02ec0f525ce33a201fc0f3042a017401f410988ee11b431140ff8baa12ac9aa40fd8b9e4e8207dc3270ab20e72079c21501e6125c23f90a081e7424c245918c81cf0b3c05e40e58402355a070c54f0cd60a8c4e140dd8c32086a06cd3cf13460d4a065c66b1475031e20180f702523b52062ca6d000d00a60e390308017) (ReplayFast.packedGroup 6 0x4f2a00fc1811dde06fc171803d01e204c4068801f101a0b34417864d0a5a13a402480f9019e0d549a4401f81e202bc082807d021e4b4200dc101013a041c00580a100d6054410283e903023bbc0df8017073a0b8c08d803d1312030c07889a3024a1c94295801f002a006c1bb83bb0b26194404c803700760a4c074401b806a0d5c192836104b209cc0334017820e0e74080809d001602840358151007a030c08d9227082a018c47a821d0f5e006c00b8205037e3bbc0c083e9013200941148a4c80df023c61c806f000501ae022806a813f055c0ad913080d7166c003851d000e027c0df8591020e03c403580b8813f001c005810701720a44102402581ca0092026d089210e05548454043804603140b3825e801b032c006812b013e010c2d893b300a2047a021c04d025604840ab8159238e003404f8591200e010c0b5404d80160484006812b013e46bc0ae804d0b36041c00691c10256027c0658121235e05740268ff50dea010c0618145026a438c091892722fe10a40628073073904d602889f1276600ec28b4121825642bc003800d013e032c8518153009a3b44021817500a24ecc01d80c30a2d032e095800d0196428c85781552175032e065812702ae46e2065d1cb02b646ba006c00d0876001c016c0c702e10036021800d005a001c094808581b2032c27180f3018e119c2e7817a805b40847ef86f5054100360069095005a42e4090812b215d00b67688731008600b404e80d70aaa1f1a016ced10e62010c0be8989010a00b2006c00d024e04d40c2812b238d06160938043000e027480381850b9200e20c2c043000e0274803817d82f6164401c417b823e00e402892890d921b142568248801b049c398800d013a465a088c39f0a1604448888155221d022e0459054817b02f48548127236505e60ad815520a905de1cf84e7073905d608f800682e703c4063891482d700e400341518a160e7c04440eb88e203ac147803d0bae37141de839e829f418482e816120c500fe85f803f2131010603e804081532ab409f400f8152003a065c0cb001d053690c800e808f011c007407380e6003a0a5c9fb001d051e957800e807300e4007407f80fe003a0a1c45f001d0506191800e827f0d4c007413d89fa003a002c005001d04e6625800e826f315400741299b3a003a08fc9c3001d046e305800e820f186400741018c2e003a07bc613001d03ce346800e81e319a400740e78c3a003a072c68f001d03860fd800e81bf157400740d98a9e003a06bc6a7001d0356337800e818f19ac00740c38d4a003a060c0c1018642d40b090c0818705a40b191d08183469c84d8127233902fe007868d02e60c1433587b502e24ee44e140bd82aa056c85a40b1801e153c34692e3057e0c8a052c1ff001d0276355800e811b17d42938ecc810f48bc007405f8402003a014c8c90041003e007800b010d006e406805e801f011400780c3140e0232007c01b014a00a404e88e1001e02c2014c1df000e046c1854023823e04f4715401ba6f200a401188c9003502de0f88007016e07cc0a340b7a0b6001a053c8ab0d3a194204fc09f014d02b6834825720f102a63358318814f465c8d78151215d027e04f814b02ae425204fd18f02c6428a04cc0f3073d022e82c815520a50226045808902c60584845408ba2f242240b4918281134214093917a809f44c40b1912a809b42e40ab91b68017001c026800a805700ac8d890b302a2466a01fc16102d242ca017c0350991003600691a1026a468a006c169001a4752015c02b2322055c84c402b82c6027a012c16b08a5008e05888eb01310086001801b0282001a00dc0210006492406180a90046030491380bd009e021c06d809d07ba4de405880250036031c809803e8047000c01092490152030c7b6840f082a02c40538023015a0b540124021940e000a00bc531032e1c4a001c0210006036c6a84003800633e401080a5002e32dc3488007068e2c3c18281f51a8a17bc69e80891939000e0108017196e00ac20980b7005e0294348800703ea0e4458781e90116069c442800301c1008601080bf017100ae00b8cb7014a078c68480211a320e0401540b7816e029400b8cb70d22008468c80d503de104c1c08d0881ab029400b8cb70d22001c06b8b0f01aa02dc1bc81c10cd603642238197049e226206cc00706a6029206bc0d5016e02940038379002e32dc34880211a32353c1c183891a1233e42098b2f05c605340f740d5816e035c0528007002e32dc3488173004202e205bc0a5002e32dc0fa8c9d0057008468c83d1005e310400b8cb7014a001c0158fb51aa233941fb841f133624b475689f7199e02dc288402f802e32dc0fc80a4802f001c052802103be005c667802f20b6081200bc021000e029405f8d5101aa339405c83471a8a1a1c06c8c9d0cce005c620804d8d1a050c09c804c81b3029406f802101aa09ec08d82d881ab008468c80d5017e029400380b9068e351434383470aca09ec1fc81df0d1a138c3d684310b6e48ec023832301420ce407885a31ea9035600380d50149035e0108d19000e036c3b78d4f071233e205fc0a5000e00ac05280070f023674271868d0ace22a433589c31476485414680d7025e0ec42c984bf25c5005e00b9266817712e425b9064804302ec0108c408177080c05240b9826e)))) (q (q (ReplayFast.packedGroup 6 0x26448dd40038f6e000a006c005003e0cf42df80070e221f1c0068029214202b4162813e8053049c0478069116630fa000c10701ce003c44a809d145e1c4406d888d01ee0004014804100160cf4002801f0b7e427413191ac805303dc08380e7001e225404e8a2f0e22262407a4025818e039c07b810700aa244c8aa86c504ce024c4814023813a003c44a80e70009007e011801e802303dc08382e50ab1003e04e800701ce03dc00780bf09c603cc03a8140801f039c07b800f002200f44c48007020e419414a84e3008d0046003801100ee01c409f401181ce4ab40078007018e27aa007c0070022039c012800e803f007c82f4023813e44bc093912c801f008c00880e7020e1c440078141027e044c4c89064801f002c011809d01ce041c3888045040a003c78380e30f8e0b6415d9064801f041c073807f020e039c011800b008a08140a1809d002a003a012c04b0151008e08380e700224ecc02881410f6a047a008c0250022041c0738023002203dc08380e70a32031c4c1826713461b443628137060e244c13783371131009607b810701ce1464022802513464d4c09b402581ce041c0088023802a4d349d98898802303dc08380e70a3226240cb80ff0e52005494491550d9200440bd93ef0052215a008c3c107760592007c0a50142005c212805f027a003c02e83970022013401286230052008a012c13907660eac00b842500be06fc07b80250b9600e2012c9c7017100461cb80a5002e1c449d284da801f04e400b842500be00140078011131203fc0994023811e00d2008c0a500be05fc00840038006232c29d90bd02aa429200fd06302aa4182008c0b105b1003e07b80ef0171001600b801d0e2214bc0058005003e009407b85d70b9a06ac0d1800f005606fc06a842500be00bc06281670046034c008402b804a001400581a90075003e00e852f004a175c00b80050356068c007802b01ee007c0058711011e000c61e8043044e015c4728c308087109402f8c3f11d630c2007c4e5013601b402a829b01a6003a017d0ad000203d41308359009900ae045802b223a055c88f4025804a1edc00e8025002e002c388802f23d6136a017c01d0a5e002c0068025024a005c31180db000e035c002871111260d6409688b3187e04740468903122a05cc079813f00f20144287928904961b24357400fa2aa003a012c017003a00940178141088900be00e8017004a006463885368057022c0bc81272235009601593d0803f0014077800521860092002c01d002e007c00281b3005d010605e91d12182055c8df4035800630fc4708c30800b030c06b801f00160074297801701ee175c2e685d9006a010c020842501360124070800525fe2682024c425115208141ce80a3038207a404a834b029a089c08840438bb203dc00b938f14a2271c102839d076a0eac09c814900d9010600b801d0a5e002c06b80f70bb200d400f804125fe050a020c0e103d203141ce80a3012900d6388844503b2129c00a92ff0d8a495c0708a51073a010a013c50d2279007e00b801d00a24a24364815f122a143c0b9801f0bb2019400b801d0e22002c0b984cd122a143c02892890d8a4f949a88471028a007c07b8035004e174c0df803b808a0812013c3c107660cbc1cd8061004e01141cd80a30a923f2a01ac1e9028d007e00b93510186014494486c902be245428784cd02e61c440d886230382029c0708517012e0f041d9801f113100be0a184448023004408f88ad00a500ae28c86c5026e4a2400c8c70803b002c00e4025802e188a00ed27b007a175c092801d000e07a409b401f81f60e5a00ec017007a1d2c0af85d727a21b144c48461003e188c00e813b0466001c01c80251f363b0412a8000804b009476681611d6d009609381631fb5007e00b803d0e96057c2eb93d10d8a065c23080810c464b5c44c833702d5006e0a7804f02d2049c8944017808a002c083801700360e7c00f82051dde3c8c005810700360e7c00f820507d206041ce82e31296030c197880d00e602e200fc10700360e7400b811b0202007c223833913e9007e00b8d7b003e0274080810700360e74209839f002e046c01784e703d227ba00fc10700360e7420980170186063c0f7811700f5006e00b809d00d6040400580a1020e046c00d8989022a024498687490056180c3788873143a003200dc1070202005c04e806b0016028408d801b0122142c05182e3004a007c10240259dde06041f48f23064d007e209925f1af600ba00dc1070202005c04e806b0016028408d80f10e3e1d2436486030de21bdc51d81b90085005e04e806b0202002c0508107023600f40a880170112028c171801b0756104c1028eef03023bf4149832680370b8c4c48dcf25d9005e080809d020e002c050806b023600f44c48017003650c4046806f0181006e080809d020e002c050806b02a200f41ce801b082602dc08d89890186007c27381e9024a05bc0838101026e14e42758253030602bc18e805901d61f1a00fc107073a104c0e080c3020203c49518729008207ba00dc01702020274083800b014201ac0a8803d023603c410281bf0302006c00f872928620d8402080ae803f006c080809d020e002c0358205002e046c06180a1007a26240a880c100de02348ad8eef037e0e7400f82d90822139c06685770072) (q (ReplayFast.packedGroup 4 0x28bc06080110042002c19e8015024e05a412e9166802b007c01f801900363afc75d80152161006e0b08eb51d62425c00ac709003a005400d4021813a0004006852b0f6e052c003401f8dce1b9401f81272335006683d816120ed0046073800d001e2254000801100323f647ed87b7010a001a00cc00f112a000400880e7013a28bc44680c1234a232c010401181ce0004007888d013a225407b800d145e03044c480db11260de442c800b067a00444d182670e0a008c00d801f1ffe40048b691cf0032473200fc163007e41fc7658ec7217a006637680159196084c3e585bd0b760d044148a43148a12d470b8a650e9e05b405980b5054e22dc45a923f083d0046073801102c6039c000809d001e225451780d7111a03040038021119642f43db81708023003c44a809d01ee039c0068a2f002a002c25989892006001c07a80ed0109003600780e7013a000444a8a2f0079000e0018157024e3fc2001cecd02aa3ae2000c001020e039c0078895013a28bc06d8893111a03dc010800d008223244658002801b001c06380f7008a039c0078895013a00140838a2f0e2222344c48025099e030c00683c107760ecc326837700220e5a006c0c702f60d2c8aa80270032005407e40038082002c002801f0e220cf42df800d22aa005400181270216) (ReplayFast.packedGroup 3 0x1eec4818bbd20c9002600581290002031c214839d073e0b64171905b0f0a1e94102890302e2104c9a4844b115a002200cc129002e000400a80d909c603cc06381090016006401689eb00220a6400d846b017610a47c0839d073e04647da8411247622b410282b30156016a00dc0c709c6036400a8129002e00040848019005a03cc311847501910066005801700024e6c25580ff0c46001438885cf09b60eec2148176802b00549a2808301b203cc2db8991057226ea00ac13f058a0502008c02d006e021a007c0010af215d4311400d81be040c0a34001813a003c449888d112a0de407380f710b2036c000800d1312))) (q (ReplayFast.packedGroup 2 0xc01c800f046100160948001002e00243118019027e005406c84e301e6031c15a802d00a204bc5de804527721c44266800520ca03d41cf8003007215342e5810d02ee4ef489d400b827e036406389eb177a00f2004c0190282036406380b10012002c00887030066066415a400b828204fc00a80c70f6e) (q (ReplayFast.packedGroup 1 0x4a40008017000607040e281bf0386004c3ad82b5005a01440188109001a00ea001c129002e005406c80190282002400287b50016037437d871101ea) (ReplayFast.packedGroup 0 0x1c06c84e3018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36732 : (runProg 6 (evenMask 217) (s36732,get4 s36732 0) p36732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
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
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h88 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s36732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2986,Z6607,(R u1 Z3 1)⟩,⟨(R u80 Z819 80),Z3758,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1566 29),Z4692,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2259,Z5608,Z2259,Z2259⟩⟩,⟨⟨(R u65 Z129 65),Z3072,Z6813,(R u65 Z129 65)⟩,⟨(R Z1118 u24 24),Z4011,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1820,Z4903,Z1820,Z1820⟩,⟨(R u45 Z2385 45),Z5855,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3325,Z7202,(R u103 Z330 103)⟩,⟨Z1329,Z4134,Z1329,Z1329⟩,⟨Z1945,(R (R Z4996 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2557 113),Z6082,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3568,Z7705,Z504⟩,⟨(R u20 Z1418 20),Z4487,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2150,Z5186,Z2150,Z2150⟩,⟨(R u120 Z2774 120),Z6369,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3011,Z6656,(R u65 Z25 65)⟩,⟨Z883,Z3814,Z883,Z883⟩,⟨(R u80 Z1638 80),Z4731,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2291 u76 76),Z5708,(R Z2291 u76 76),(R Z2291 u76 76)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3104 u128 128),Z6850,(R (R Z193 u76 76) u84 84)⟩,⟨Z1148,(R (R Z4052 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1836,(R (R Z4923 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u64 Z2452 64),Z5966,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z360,Z3382,Z7285,Z360⟩,⟨Z1350,Z4203,Z1350,Z1350⟩,⟨Z1974,(R (R Z5016 u12 12) u76 76),Z1974,Z1974⟩,⟨(R u113 Z2605 113),Z6148,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z551,Z3619,Z7749,Z551⟩,⟨(R u29 Z1470 29),Z4535,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2182,Z5301,Z2182,Z2182⟩,⟨(R u120 Z2817 120),Z6426,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3035,Z6720,(R u1 Z44 1)⟩,⟨Z962,Z3850,Z962,Z962⟩,⟨Z1734,(R (R Z4750 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u109 Z2319 109),Z5745,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z262,(R Z3206 u128 128),Z6872,Z262⟩,⟨Z1186,(R (R Z4080 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1857,(R (R Z4956 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u49 Z2503 49),Z6000,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z392,Z3430,Z7498,Z392⟩,⟨Z1380,Z4314,Z1380,Z1380⟩,⟨Z2041,(R (R Z5044 u12 12) u76 76),Z2041,Z2041⟩,⟨(R u120 Z2665 120),Z6208,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3671,Z7788,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z4580,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2210,Z5496,Z2210,Z2210⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6512,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3056,Z6771,(R u1 Z91 1)⟩,⟨(R u20 Z1004 20),Z3882,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1787 u39 39),Z4849,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2336 45),Z5788,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z291,(R u64 Z3268 64),Z6993,Z291⟩,⟨(R u29 Z1261 29),(R (R Z4109 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z1880 45),(R (R Z4976 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2522,Z6034,Z2522,Z2522⟩⟩,⟨⟨Z455,Z3503,Z7559,Z455⟩,⟨Z1401,Z4378,Z1401,Z1401⟩,⟨Z2067,Z5120,Z2067,Z2067⟩,⟨Z2751,Z6256,Z2751,Z2751⟩⟩,⟨⟨Z741,Z3718,Z741,Z741⟩,⟨(R u93 Z1527 93),Z4620,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2235,Z5550,Z2235,Z2235⟩,⟨Z2962,Z6556,Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2990,Z6616,(R u1 Z9 1)⟩,⟨(R u80 (R Z826 u76 76) 80),Z3763,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1580 93),Z4702,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2268 u12 12),Z5635,(R Z2268 u12 12),(R Z2268 u12 12)⟩⟩,⟨⟨(R u20 Z147 20),Z3086,Z6831,(R u20 Z147 20)⟩,⟨(R u88 Z1122 88),Z4027,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1824,(R (R Z4908 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u45 Z2398 45),Z5862,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u103 Z336 103),Z3333,Z7216,(R u103 Z336 103)⟩,⟨Z1335,Z4154,Z1335,Z1335⟩,⟨Z1949,(R (R Z5001 u12 12) u76 76),Z1949,Z1949⟩,⟨(R u49 Z2577 49),Z6096,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3579,Z7733,(R Z508 u76 76)⟩,⟨Z1426,Z4506,Z1426,Z1426⟩,⟨Z2157,Z5226,Z2157,Z2157⟩,⟨Z2778,Z6374,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3021,Z6666,(R u65 Z29 65)⟩,⟨Z927,Z3821,Z927,Z927⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z4736 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2298 45),Z5718,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u1 Z207 1),(R u109 (R u93 Z3141 93) 109),Z6854,(R u1 Z207 1)⟩,⟨Z1167,(R (R Z4063 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1845,(R (R Z4927 u12 12) u76 76),Z1845,Z1845⟩,⟨(R u80 Z2476 80),Z5978,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3393,Z7354,(R (R Z378 u16 16) u24 24)⟩,⟨Z1355,Z4216,Z1355,Z1355⟩,⟨(R u103 Z2010 103),(R (R Z5022 u12 12) u76 76),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2615 113),Z6170,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z557,Z3635,Z7761,Z557⟩,⟨(R u29 Z1483 29),Z4546,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2186,Z5311,Z2186,Z2186⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6436,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3043,Z6737,(R u65 Z64 65)⟩,⟨(R Z983 u84 84),Z3855,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1749,Z4761,Z1749,Z1749⟩,⟨(R u109 Z2323 109),Z5752,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z270,Z3211,Z6907,Z270⟩,⟨(R u88 Z1229 88),(R (R Z4084 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1861,(R (R Z4961 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u113 Z2508 113),Z6006,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3455,Z7524,(R u88 (R u80 Z396 80) 88)⟩,⟨Z1384,Z4332,Z1384,Z1384⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5049 u12 12) u76 76),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z2678 u84 84),Z6216,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z692 u16 16),Z3677,Z7801,(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),Z4588,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2217,Z5506,Z2217,Z2217⟩,⟨Z2893,Z6520,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3060,Z6797,(R u1 Z101 1)⟩,⟨(R (R u20 Z1015 20) u24 24),(R (R Z3975 u12 12) u76 76),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R u103 Z1796 103),Z4856,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2356 109),Z5800,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z296,(R u64 Z3276 64),Z7014,Z296⟩,⟨(R u93 Z1292 93),(R (R Z4113 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4980 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2527 49),Z6048,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z476,Z3514,Z7597,Z476⟩,⟨Z1405,Z4404,Z1405,Z1405⟩,⟨(R u120 Z2072 120),Z5145,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2756 u56 56),Z6270,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u80 Z755 80),Z3725,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),Z4664,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2239,Z5572,Z2239,Z2239⟩,⟨Z2969,Z6562,Z2969,Z2969⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2994,Z6632,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3773,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z4708,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2273,Z5652,Z2273,Z2273⟩⟩,⟨⟨(R Z163 u12 12),Z3093,Z6841,(R Z163 u12 12)⟩,⟨(R u88 Z1132 88),Z4040,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1828,(R (R Z4912 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u109 Z2412 109),Z5872,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z343,Z3351,Z7240,Z343⟩,⟨Z1342,Z4170,Z1342,Z1342⟩,⟨Z1962,(R (R Z5006 u12 12) u76 76),Z1962,Z1962⟩,⟨(R u49 Z2587 49),Z6130,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z512,Z3594,Z7738,Z512⟩,⟨Z1443,Z4516,Z1443,Z1443⟩,⟨Z2164,Z5262,Z2164,Z2164⟩,⟨(R (R Z2808 u39 39) u56 56),Z6406,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3026,Z6678,(R u65 Z34 65)⟩,⟨(R Z932 u84 84),Z3825,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4740 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2310 45),Z5735,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3158,Z6859,(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),(R (R Z4067 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1849,(R (R Z4932 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u49 Z2491 49),Z5989,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3413,Z7371,(R u88 Z382 88)⟩,⟨Z1359,Z4231,Z1359,Z1359⟩,⟨(R u103 Z2022 103),(R (R Z5027 u12 12) u76 76),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2628,Z6182,Z2628,Z2628⟩⟩,⟨⟨(R Z561 u76 76),Z3642,Z7773,(R Z561 u76 76)⟩,⟨(R u93 Z1487 93),Z4551,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2193,Z5449,Z2193,Z2193⟩,⟨(R u103 Z2830 103),Z6494,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3048,Z6754,(R u65 Z68 65)⟩,⟨Z988,Z3866,Z988,Z988⟩,⟨Z1756,Z4773,Z1756,Z1756⟩,⟨(R u109 Z2328 109),Z5771,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z281,Z3237,Z6951,Z281⟩,⟨(R u120 (R u88 Z1237 88) 120),(R (R Z4093 u12 12) u76 76),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1865,(R (R Z4966 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3462,Z7540,Z406⟩,⟨Z1390,Z4345,Z1390,Z1390⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z5056 u12 12) u76 76),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u113 Z2708 113),Z6226,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z696,Z3691,Z7806,Z696⟩,⟨(R u29 Z1503 29),Z4602,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2221,Z5527,Z2221,Z2221⟩,⟨(R u113 Z2928 113),Z6540,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3064 64),Z6801,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z3980,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,Z4865,Z1800,Z1800⟩,⟨(R u109 Z2360 109),Z5806,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z300,(R u64 (R Z3285 u56 56) 64),Z7084,Z300⟩,⟨Z1309,(R (R Z4117 u12 12) u76 76),Z1309,Z1309⟩,⟨Z1927,(R (R Z4985 u12 12) u76 76),Z1927,Z1927⟩,⟨(R u113 Z2549 113),Z6064,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3531,Z7618,(R Z482 u12 12)⟩,⟨Z1409,Z4426,Z1409,Z1409⟩,⟨(R u45 Z2084 45),Z5158,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2762 120),Z6282,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u80 Z805 80),Z3732,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1536 93),Z4674,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2243,Z5580,Z2243,Z2243⟩,⟨Z2975,Z6580,Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2999,Z6642,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3795,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z4726,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2280,Z5695,Z2280,Z2280⟩⟩,⟨⟨(R Z189 u76 76),(R Z3100 u128 128),Z6845,(R Z189 u76 76)⟩,⟨(R u88 Z1137 88),Z4047,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1832,(R (R Z4918 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5958,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z347,Z3357,Z7249,Z347⟩,⟨Z1346,Z4186,Z1346,Z1346⟩,⟨Z1969,(R (R Z5011 u12 12) u76 76),Z1969,Z1969⟩,⟨(R u49 Z2591 49),Z6140,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z534 u12 12),Z3614,Z7744,(R Z534 u12 12)⟩,⟨(R Z1462 u76 76),Z4527,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2175,Z5272,Z2175,Z2175⟩,⟨(R (R Z2812 u39 39) u56 56),Z6416,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3031,Z6692,(R u1 Z38 1)⟩,⟨(R u20 Z941 20),Z3845,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4745 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2315 109),Z5740,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z250,Z3176,Z6864,Z250⟩,⟨(R u88 Z1180 88),(R (R Z4075 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1853,(R (R Z4952 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2495 49),Z5996,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3422,Z7493,(R u88 (R u80 Z387 80) 88)⟩,⟨Z1369,Z4246,Z1369,Z1369⟩,⟨(R u103 Z2027 103),(R (R Z5039 u12 12) u76 76),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2649 u56 56),Z6194,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z618,Z3649,Z7782,Z618⟩,⟨(R u93 Z1491 93),Z4556,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2199,Z5466,Z2199,Z2199⟩,⟨(R u120 Z2872 120),Z6504,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z87,Z3052,Z6758,Z87⟩,⟨(R u20 Z997 20),Z3877,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1762,Z4828,Z1762,Z1762⟩,⟨(R u45 Z2332 45),Z5778,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z287,(R Z3261 u128 128),Z6963,Z287⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z4099 u12 12) u76 76),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1869,(R (R Z4970 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u113 Z2517 113),Z6022,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3467,Z7544,(R u65 Z440 65)⟩,⟨Z1394,Z4366,Z1394,Z1394⟩,⟨(R u103 Z2063 103),Z5099,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2731,Z6244,Z2731,Z2731⟩⟩,⟨⟨(R u80 Z712 80),Z3710,Z7835,(R u80 Z712 80)⟩,⟨(R u29 Z1507 29),Z4615,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2225,Z5540,Z2225,Z2225⟩,⟨Z2946,Z6546,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3068,Z6809,(R u65 Z125 65)⟩,⟨Z1091,Z4006,Z1091,Z1091⟩,⟨(R u103 Z1810 103),Z4895,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u109 Z2364 109),Z5815,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z314,Z3319,Z7120,Z314⟩,⟨Z1322,Z4123,Z1322,Z1322⟩,⟨Z1937,(R (R Z4990 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2553 113),Z6074,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z492,Z3542,Z7689,Z492⟩,⟨Z1413,Z4450,Z1413,Z1413⟩,⟨(R u109 Z2121 109),Z5172,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2769,Z6358,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z812 80),Z3738,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1556 29),Z4686,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2248,Z5591,Z2248,Z2248⟩,⟨Z2982,Z6592,Z2982,Z2982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2987,Z6608,(R u1 Z4 1)⟩,⟨(R u80 Z823 80),Z3759,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1567 29),Z4698,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2263,Z5616,Z2263,Z2263⟩⟩,⟨⟨(R u65 Z130 65),Z3080,Z6815,(R u65 Z130 65)⟩,⟨(R Z1119 u24 24),Z4012,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,(R (R Z4904 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u45 Z2386 45),Z5856,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3326,Z7207,(R u103 Z333 103)⟩,⟨Z1330,Z4143,Z1330,Z1330⟩,⟨Z1946,(R (R Z4997 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2558 113),Z6084,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z3572,Z7706,Z505⟩,⟨Z1420,Z4494,Z1420,Z1420⟩,⟨Z2151,Z5217,Z2151,Z2151⟩,⟨(R u120 Z2775 120),Z6370,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3016,Z6660,(R u65 Z26 65)⟩,⟨(R u20 Z894 20),Z3816,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4732,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2292 u76 76),Z5714,(R Z2292 u76 76),(R Z2292 u76 76)⟩⟩,⟨⟨Z194,Z3105,Z6851,Z194⟩,⟨Z1160,(R (R Z4054 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1837,(R (R Z4924 u12 12) u76 76),Z1837,Z1837⟩,⟨(R Z2457 u16 16),Z5968,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z366,Z3385,Z7312,Z366⟩,⟨Z1351,Z4210,Z1351,Z1351⟩,⟨Z1975,(R (R Z5018 u12 12) u76 76),Z1975,Z1975⟩,⟨(R u113 Z2612 113),Z6150,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z554,Z3620,Z7754,Z554⟩,⟨(R u29 Z1473 29),Z4542,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2183,Z5302,Z2183,Z2183⟩,⟨(R u120 Z2818 120),Z6428,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3037,Z6723,(R u1 Z45 1)⟩,⟨Z979,Z3852,Z979,Z979⟩,⟨Z1735,Z4757,Z1735,Z1735⟩,⟨(R u109 Z2320 109),Z5746,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z263,(R Z3207 u128 128),Z6876,Z263⟩,⟨Z1187,(R (R Z4081 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1858,(R (R Z4957 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u49 Z2505 49),Z6002,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3451,Z7514,(R u88 (R u80 Z393 80) 88)⟩,⟨Z1381,Z4319,Z1381,Z1381⟩,⟨Z2043,(R (R Z5045 u12 12) u76 76),Z2043,Z2043⟩,⟨(R u120 Z2666 120),Z6210,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3672,Z7789,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z4583,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2211,Z5498,Z2211,Z2211⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6514,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3057 64),Z6773,(R u1 Z92 1)⟩,⟨(R u20 Z1005 20),Z3885,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1788 u39 39),Z4850,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u45 Z2337 45),Z5796,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z293,(R u64 Z3270 64),Z7004,Z293⟩,⟨(R u93 Z1281 93),(R (R Z4110 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4977 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2523 49),Z6036,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3505,Z7580,Z459⟩,⟨Z1402,Z4379,Z1402,Z1402⟩,⟨(R u120 Z2068 120),Z5121,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2752,Z6264,Z2752,Z2752⟩⟩,⟨⟨(R Z745 u16 16),Z3719,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),Z4649,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2236,Z5554,Z2236,Z2236⟩,⟨Z2965,Z6558,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2991,Z6620,(R u1 Z11 1)⟩,⟨(R u80 Z827 80),Z3765,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1581 93),Z4703,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2269,Z5644,Z2269,Z2269⟩⟩,⟨⟨(R u20 Z151 20),Z3087,Z6833,(R u20 Z151 20)⟩,⟨(R u88 Z1124 88),Z4030,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1825,(R (R Z4909 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u109 Z2409 109),Z5866,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z340,Z3335,Z7220,Z340⟩,⟨Z1336,Z4155,Z1336,Z1336⟩,⟨Z1950,(R (R Z5002 u12 12) u76 76),Z1950,Z1950⟩,⟨(R u49 Z2578 49),Z6102,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3589,Z7734,(R Z509 u76 76)⟩,⟨(R u20 Z1428 20),Z4507,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2158,Z5230,Z2158,Z2158⟩,⟨Z2780,Z6378,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3022,Z6668,(R u65 Z30 65)⟩,⟨Z929,Z3822,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4737 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2299 45),Z5722,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 (R u93 Z3147 93) 109),Z6856,(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),(R (R Z4064 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1846,(R (R Z4928 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u80 Z2479 80),Z5980,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3395,Z7356,(R (R Z379 u16 16) u24 24)⟩,⟨Z1356,Z4219,Z1356,Z1356⟩,⟨(R u103 Z2015 103),(R (R Z5023 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2616 113),Z6172,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z558,Z3637,Z7769,Z558⟩,⟨(R u93 Z1484 93),Z4547,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2187,Z5312,Z2187,Z2187⟩,⟨(R u120 Z2822 120),Z6438,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3044,Z6742,(R u65 Z65 65)⟩,⟨(R Z984 u84 84),Z3856,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1750,Z4765,Z1750,Z1750⟩,⟨(R u109 Z2324 109),Z5754,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z272,(R u64 Z3216 64),Z6909,Z272⟩,⟨(R u88 Z1230 88),(R (R Z4086 u12 12) u76 76),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1862,(R (R Z4963 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u113 Z2509 113),Z6007,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3456,Z7531,(R u80 Z397 80)⟩,⟨Z1385,Z4334,Z1385,Z1385⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5050 u12 12) u76 76),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2681,Z6220,Z2681,Z2681⟩⟩,⟨⟨(R Z693 u16 16),Z3679,Z7803,(R Z693 u16 16)⟩,⟨Z1500,Z4593,Z1500,Z1500⟩,⟨Z2218,Z5507,Z2218,Z2218⟩,⟨(R u49 Z2895 49),Z6524,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3061,Z6798,(R u1 Z102 1)⟩,⟨Z1042,(R (R Z3976 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z4857,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 Z2357 109),Z5801,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z297,(R u64 Z3277 64),Z7029,Z297⟩,⟨(R u93 Z1293 93),(R (R Z4114 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4981 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2528 49),Z6052,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z478,Z3515,Z7599,Z478⟩,⟨Z1406,Z4414,Z1406,Z1406⟩,⟨(R u120 Z2073 120),Z5146,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2757 u56 56),Z6272,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u80 Z757 80),Z3726,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1533 93),Z4667,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2240,Z5574,Z2240,Z2240⟩,⟨Z2970,Z6564,Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2995,Z6634,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z4722,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2274,Z5666,Z2274,Z2274⟩⟩,⟨⟨Z174,Z3094,Z6842,Z174⟩,⟨(R u88 Z1133 88),Z4042,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1829,(R (R Z4914 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5922,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3352,Z7242,(R u103 Z344 103)⟩,⟨Z1343,Z4179,Z1343,Z1343⟩,⟨Z1963,(R (R Z5007 u12 12) u76 76),Z1963,Z1963⟩,⟨(R u49 Z2588 49),Z6132,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z524,Z3595,Z7741,Z524⟩,⟨Z1446,Z4518,Z1446,Z1446⟩,⟨Z2165,Z5265,Z2165,Z2165⟩,⟨(R Z2809 u56 56),Z6408,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z3028,Z6680,Z35⟩,⟨(R Z933 u84 84),Z3830,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4741 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2312 45),Z5736,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z239 65),(R u64 Z3169 64),Z6860,(R u65 Z239 65)⟩,⟨(R u88 Z1177 88),(R (R Z4070 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1850,(R (R Z4934 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u49 Z2492 49),Z5990,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3417,Z7390,(R u80 Z384 80)⟩,⟨Z1360,Z4234,Z1360,Z1360⟩,⟨(R u103 Z2024 103),(R (R Z5028 u12 12) u76 76),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u20 Z2638 20),Z6184,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R Z562 u76 76),Z3644,Z7774,(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),Z4552,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2196,Z5459,Z2196,Z2196⟩,⟨(R u103 Z2833 103),Z6496,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3049,Z6755,(R u65 Z69 65)⟩,⟨(R u20 Z991 20),Z3868,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1759,Z4783,Z1759,Z1759⟩,⟨Z2329,Z5772,Z2329,Z2329⟩⟩,⟨⟨Z282,(R Z3258 u128 128),Z6954,Z282⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z4094 u12 12) u76 76),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1866,(R (R Z4967 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u113 Z2513 113),Z6016,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3463,Z7541,(R u1 Z408 1)⟩,⟨Z1391,Z4350,Z1391,Z1391⟩,⟨(R u103 Z2060 103),Z5068,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u113 Z2713 113),Z6228,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z708 80),Z3696,Z7810,(R u80 Z708 80)⟩,⟨(R u29 Z1504 29),Z4603,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2222,Z5531,Z2222,Z2222⟩,⟨(R u113 Z2933 113),Z6542,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3065 64),Z6803,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z3983,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1801,Z4866,Z1801,Z1801⟩,⟨(R u109 Z2361 109),Z5808,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z302,(R u64 (R Z3289 u56 56) 64),Z7087,Z302⟩,⟨Z1310,(R (R Z4118 u12 12) u76 76),Z1310,Z1310⟩,⟨Z1930,(R (R Z4986 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2550 113),Z6068,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3533,Z7620,(R Z483 u12 12)⟩,⟨Z1410,Z4435,Z1410,Z1410⟩,⟨(R u109 Z2110 109),Z5159,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2763 120),Z6284,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u80 Z806 80),Z3733,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1553,Z4675,Z1553,Z1553⟩,⟨Z2244,Z5584,Z2244,Z2244⟩,⟨Z2976,Z6582,Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3005,Z6644,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3799,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z4727,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2282,Z5697,Z2282,Z2282⟩⟩,⟨⟨(R Z190 u84 84),(R Z3101 u128 128),Z6846,(R Z190 u84 84)⟩,⟨Z1138,Z4048,Z1138,Z1138⟩,⟨Z1833,(R (R Z4919 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5960,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z353,Z3359,Z7257,Z353⟩,⟨Z1347,Z4187,Z1347,Z1347⟩,⟨Z1971,(R (R Z5012 u12 12) u76 76),Z1971,Z1971⟩,⟨(R u113 Z2602 113),Z6142,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3615,Z7745,(R Z536 u12 12)⟩,⟨(R (R Z1463 u76 76) u84 84),Z4530,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2176,Z5280,Z2176,Z2176⟩,⟨(R Z2813 u39 39),Z6420,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3032,Z6696,(R u1 Z39 1)⟩,⟨(R u20 Z942 20),Z3847,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1712,(R (R Z4746 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u109 Z2316 109),Z5741,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z256,Z3183,Z6869,Z256⟩,⟨(R u88 Z1181 88),(R (R Z4077 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1854,(R (R Z4953 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2496 49),Z5997,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3424,Z7494,(R u88 Z389 88)⟩,⟨Z1370,Z4247,Z1370,Z1370⟩,⟨(R u103 Z2028 103),(R (R Z5040 u12 12) u76 76),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2659 120),Z6200,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3651,Z7783,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z4567,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2205,Z5474,Z2205,Z2205⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6506,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3053 64),Z6766,Z88⟩,⟨(R u20 Z998 20),Z3879,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1763,Z4831,Z1763,Z1763⟩,⟨(R u45 Z2333 45),Z5780,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z288,Z3263,Z6966,Z288⟩,⟨Z1254,(R (R Z4102 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1870,(R (R Z4972 u12 12) u76 76),Z1870,Z1870⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3495,Z7546,(R u65 Z441 65)⟩,⟨Z1395,Z4367,Z1395,Z1395⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5100,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2734,Z6250,Z2734,Z2734⟩⟩,⟨⟨Z714,Z3712,Z7844,Z714⟩,⟨(R u29 Z1508 29),Z4616,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2229,Z5541,Z2229,Z2229⟩,⟨Z2947,Z6548,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3069 64),Z6810,(R u65 Z126 65)⟩,⟨Z1095,Z4007,Z1095,Z1095⟩,⟨Z1815,Z4897,Z1815,Z1815⟩,⟨(R u109 Z2365 109),Z5816,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3320,Z7122,(R Z323 u39 39)⟩,⟨Z1323,Z4130,Z1323,Z1323⟩,⟨Z1940,(R (R Z4991 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2554 113),Z6076,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3563,Z7691,Z495⟩,⟨Z1414,Z4466,Z1414,Z1414⟩,⟨(R u109 Z2122 109),Z5173,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2771 120),Z6360,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u80 Z813 80),Z3739,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1557 29),Z4687,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2250,Z5601,Z2250,Z2250⟩,⟨Z2983,Z6596,Z2983,Z2983⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2988,Z6610,(R u1 Z5 1)⟩,⟨(R u80 (R Z824 u76 76) 80),Z3761,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1568 29),Z4699,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2266 u12 12),Z5618,(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨Z139,Z3081,Z6829,Z139⟩,⟨Z1120,Z4016,Z1120,Z1120⟩,⟨Z1822,(R (R Z4906 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u45 Z2394 45),Z5860,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z334,Z3327,Z7208,Z334⟩,⟨Z1331,Z4146,Z1331,Z1331⟩,⟨Z1947,(R (R Z4999 u12 12) u76 76),Z1947,Z1947⟩,⟨Z2575,Z6090,Z2575,Z2575⟩⟩,⟨⟨(R Z506 u76 76),Z3574,Z7710,(R Z506 u76 76)⟩,⟨(R u20 Z1422 20),Z4495,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2152,Z5219,Z2152,Z2152⟩,⟨(R u120 Z2776 120),Z6371,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3018,Z6662,(R u65 Z27 65)⟩,⟨Z908,Z3818,Z908,Z908⟩,⟨(R u88 Z1643 88),(R (R Z4733 u12 12) u76 76),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2293 u76 76),Z5715,(R Z2293 u76 76),(R Z2293 u76 76)⟩⟩,⟨⟨(R u1 Z195 1),(R u45 (R u29 Z3115 29) 45),Z6852,(R u1 Z195 1)⟩,⟨Z1161,(R (R Z4055 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1838,(R (R Z4925 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u80 Z2468 80),Z5974,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3386,Z7321,(R (R Z374 u16 16) u24 24)⟩,⟨Z1353,Z4211,Z1353,Z1353⟩,⟨Z1976,(R (R Z5019 u12 12) u76 76),Z1976,Z1976⟩,⟨(R u113 Z2613 113),Z6158,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z555,Z3632,Z7755,Z555⟩,⟨(R u29 Z1474 29),Z4543,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2184,Z5306,Z2184,Z2184⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6430,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3038,Z6726,(R u65 Z62 65)⟩,⟨Z980,Z3853,Z980,Z980⟩,⟨Z1736,Z4758,Z1736,Z1736⟩,⟨(R u109 Z2321 109),Z5750,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z267,(R Z3208 u128 128),Z6890,Z267⟩,⟨Z1193,(R (R Z4082 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1859,(R (R Z4959 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2506 113),Z6004,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3452,Z7516,(R u80 Z394 80)⟩,⟨Z1382,Z4326,Z1382,Z1382⟩,⟨Z2045,(R (R Z5046 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2668,Z6212,Z2668,Z2668⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3674,Z7797,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z4584,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2212,Z5500,Z2212,Z2212⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6516,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3058 64),Z6793,(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),Z3889,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1789,Z4852,Z1789,Z1789⟩,⟨(R u45 Z2338 45),Z5797,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z294,(R u64 Z3271 64),Z7012,Z294⟩,⟨(R u93 Z1286 93),(R (R Z4111 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z1905 109),(R (R Z4978 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2524 49),Z6040,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z465,Z3506,Z7582,Z465⟩,⟨Z1403,Z4384,Z1403,Z1403⟩,⟨(R u120 Z2070 120),Z5141,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2754,Z6266,Z2754,Z2754⟩⟩,⟨⟨(R Z747 u16 16),Z3722,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1530 93),Z4651,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2237,Z5566,Z2237,Z2237⟩,⟨Z2967,Z6560,Z2967,Z2967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2992,Z6624,(R u1 Z13 1)⟩,⟨(R u80 (R Z828 u76 76) 80),Z3767,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1582 93),Z4706,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2270,Z5650,Z2270,Z2270⟩⟩,⟨⟨(R u20 Z153 20),Z3088,Z6839,(R u20 Z153 20)⟩,⟨(R u88 Z1125 88),Z4038,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1826,(R (R Z4910 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5867,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3337,Z7221,(R u103 Z341 103)⟩,⟨Z1337,Z4156,Z1337,Z1337⟩,⟨Z1956,(R (R Z5003 u12 12) u76 76),Z1956,Z1956⟩,⟨(R u49 Z2579 49),Z6120,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z510,Z3591,Z7735,Z510⟩,⟨(R u20 Z1431 20),Z4514,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2159,Z5234,Z2159,Z2159⟩,⟨Z2785,Z6382,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3023,Z6674,(R u65 Z31 65)⟩,⟨(R Z930 u84 84),Z3823,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4738 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2303 45),Z5723,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z226 65),(R u109 (R u93 Z3150 93) 109),Z6857,(R u65 Z226 65)⟩,⟨(R Z1170 u24 24),(R (R Z4065 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1847,(R (R Z4930 u12 12) u76 76),Z1847,Z1847⟩,⟨(R Z2482 u128 128),Z5986,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z380,Z3397,Z7362,Z380⟩,⟨Z1357,Z4227,Z1357,Z1357⟩,⟨(R u103 Z2016 103),(R (R Z5024 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2617 113),Z6178,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3639,Z7770,(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),Z4548,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2188,Z5426,Z2188,Z2188⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6440,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3046,Z6750,(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z3857,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1752,Z4766,Z1752,Z1752⟩,⟨(R u109 Z2325 109),Z5759,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z276,Z3228,Z6914,Z276⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z4087 u12 12) u76 76),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1863,(R (R Z4964 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3458,Z7533,(R u88 Z398 88)⟩,⟨Z1386,Z4336,Z1386,Z1386⟩,⟨(R u103 Z2057 103),(R (R Z5054 u12 12) u76 76),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u49 Z2682 49),Z6222,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z694 u16 16),Z3689,Z7804,(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z4595,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2219,Z5508,Z2219,Z2219⟩,⟨(R u113 Z2921 113),Z6528,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3062,Z6799,(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z3978,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),Z4858,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2358 109),Z5804,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z298,(R u64 Z3280 64),Z7055,Z298⟩,⟨Z1304,(R (R Z4115 u12 12) u76 76),Z1304,Z1304⟩,⟨Z1924,(R (R Z4982 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u49 Z2530 49),Z6060,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3527,Z7606,(R Z480 u12 12)⟩,⟨Z1407,Z4418,Z1407,Z1407⟩,⟨(R u120 Z2075 120),Z5150,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z2758 u56 56),Z6274,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u80 Z758 80),Z3729,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1534 93),Z4668,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2241,Z5576,Z2241,Z2241⟩,⟨Z2972,Z6572,Z2972,Z2972⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2996,Z6636,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3793,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z4723,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2276,Z5669,Z2276,Z2276⟩⟩,⟨⟨Z180,Z3098,Z6843,Z180⟩,⟨(R u88 Z1134 88),Z4044,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1830,(R (R Z4915 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u109 Z2420 109),Z5954,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3353,Z7246,(R u103 Z345 103)⟩,⟨Z1344,Z4183,Z1344,Z1344⟩,⟨Z1967,(R (R Z5009 u12 12) u76 76),Z1967,Z1967⟩,⟨(R u49 Z2589 49),Z6136,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z531,Z3596,Z7742,Z531⟩,⟨Z1452,Z4519,Z1452,Z1452⟩,⟨Z2166,Z5266,Z2166,Z2166⟩,⟨(R (R Z2810 u39 39) u56 56),Z6410,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3029,Z6682,(R u1 Z36 1)⟩,⟨Z934,Z3842,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4742 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2313 109),Z5737,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z244,(R u64 Z3170 64),Z6861,Z244⟩,⟨(R u88 Z1178 88),(R (R Z4071 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1851,(R (R Z4935 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u49 Z2493 49),Z5991,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3418,Z7490,(R u88 Z385 88)⟩,⟨Z1363,Z4236,Z1363,Z1363⟩,⟨(R u103 Z2025 103),(R (R Z5036 u12 12) u76 76),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u20 Z2644 20),Z6190,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R Z563 u76 76),Z3645,Z7776,(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z4553,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2197,Z5461,Z2197,Z2197⟩,⟨(R u120 Z2867 120),Z6498,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3050,Z6756,(R u65 Z70 65)⟩,⟨(R u20 Z992 20),Z3874,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1760,Z4803,Z1760,Z1760⟩,⟨(R u45 Z2330 45),Z5774,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z285,(R Z3259 u128 128),Z6955,Z285⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z4095 u12 12) u76 76),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1867,(R (R Z4968 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u113 Z2514 113),Z6018,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3464,Z7542,(R u1 Z420 1)⟩,⟨Z1392,Z4351,Z1392,Z1392⟩,⟨(R u103 Z2061 103),Z5096,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2714 113),Z6238,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z709 80),Z3707,Z7818,(R u80 Z709 80)⟩,⟨(R u29 Z1505 29),Z4611,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2223,Z5536,Z2223,Z2223⟩,⟨(R u113 Z2934 113),Z6543,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3066,Z6807,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z3992,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z4867,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u109 Z2362 109),Z5810,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z306,Z3317,Z7089,Z306⟩,⟨Z1316,(R (R Z4119 u12 12) u76 76),Z1316,Z1316⟩,⟨Z1934,(R (R Z4988 u12 12) u76 76),Z1934,Z1934⟩,⟨(R u113 Z2551 113),Z6070,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3536,Z7625,(R Z485 u12 12)⟩,⟨Z1411,Z4443,Z1411,Z1411⟩,⟨(R u109 Z2115 109),Z5160,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2764 120),Z6286,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u80 Z807 80),Z3735,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1554 29),Z4681,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2245,Z5585,Z2245,Z2245⟩,⟨Z2978,Z6584,Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3006,Z6648,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3811,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z4728,Z1606,Z1606⟩,⟨Z2285,Z5701,Z2285,Z2285⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3102,Z6848,(R (R Z191 u76 76) u84 84)⟩,⟨Z1140,(R (R Z4050 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1834,(R (R Z4920 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u109 Z2424 109),Z5962,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z354,Z3373,Z7259,Z354⟩,⟨Z1348,Z4188,Z1348,Z1348⟩,⟨Z1972,(R (R Z5014 u12 12) u76 76),Z1972,Z1972⟩,⟨(R u113 Z2603 113),Z6144,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3617,Z7746,(R Z537 u12 12)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4531,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2177,Z5292,Z2177,Z2177⟩,⟨(R u120 Z2815 120),Z6422,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3033,Z6704,(R u1 Z40 1)⟩,⟨(R u20 Z943 20),Z3848,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1723,(R (R Z4748 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u109 Z2317 109),Z5742,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z259,Z3202,Z6870,Z259⟩,⟨(R u88 Z1182 88),(R (R Z4078 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1855,(R (R Z4954 u12 12) u76 76),Z1855,Z1855⟩,⟨(R u49 Z2500 49),Z5998,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3425,Z7495,(R u80 Z390 80)⟩,⟨Z1374,Z4251,Z1374,Z1374⟩,⟨(R u103 Z2029 103),(R (R Z5041 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2660 120),Z6204,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3658,Z7784,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z4577,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2208,Z5475,Z2208,Z2208⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6508,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3054,Z6769,(R u1 Z89 1)⟩,⟨(R u20 Z999 20),Z3880,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1765,Z4837,Z1765,Z1765⟩,⟨(R u45 Z2334 45),Z5786,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z289,(R u64 Z3265 64),Z6969,Z289⟩,⟨(R u29 Z1255 29),(R (R Z4103 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1871,(R (R Z4973 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2519 113),Z6030,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3500,Z7552,(R u65 Z446 65)⟩,⟨Z1396,Z4368,Z1396,Z1396⟩,⟨(R u103 Z2065 103),Z5109,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2742,Z6252,Z2742,Z2742⟩⟩,⟨⟨Z722,Z3715,Z7846,Z722⟩,⟨(R u29 Z1509 29),Z4618,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2232,Z5545,Z2232,Z2232⟩,⟨Z2958,Z6550,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3070 64),Z6811,(R u65 Z127 65)⟩,⟨(R Z1116 u24 24),Z4009,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1818,Z4901,Z1818,Z1818⟩,⟨Z2382,Z5842,Z2382,Z2382⟩⟩,⟨⟨(R Z325 u39 39),Z3323,Z7165,(R Z325 u39 39)⟩,⟨Z1327,Z4131,Z1327,Z1327⟩,⟨Z1941,(R (R Z4992 u12 12) u76 76),Z1941,Z1941⟩,⟨(R u113 Z2555 113),Z6078,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z3564,Z7697,Z502⟩,⟨(R u20 Z1415 20),Z4467,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2133,Z5180,Z2133,Z2133⟩,⟨(R u120 Z2772 120),Z6362,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u80 Z817 80),Z3741,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1564 29),Z4689,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2253,Z5605,Z2253,Z2253⟩,⟨Z2984,Z6604,Z2984,Z2984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2989,Z6612,(R u1 Z6 1)⟩,⟨(R u80 (R Z825 u76 76) 80),Z3762,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1569 29),Z4700,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2267 u12 12),Z5619,(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨Z141,Z3082,Z6830,Z141⟩,⟨(R Z1121 u24 24),Z4023,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1823,(R (R Z4907 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u45 Z2395 45),Z5861,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3328,Z7209,(R u103 Z335 103)⟩,⟨Z1333,Z4151,Z1333,Z1333⟩,⟨Z1948,(R (R Z5000 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u49 Z2576 49),Z6094,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3575,Z7725,(R Z507 u76 76)⟩,⟨(R u20 Z1424 20),Z4503,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2156,Z5225,Z2156,Z2156⟩,⟨Z2777,Z6372,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3020,Z6664,(R u65 Z28 65)⟩,⟨Z926,Z3820,Z926,Z926⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4734 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R Z2294 u76 76),Z5716,(R Z2294 u76 76),(R Z2294 u76 76)⟩⟩,⟨⟨(R u1 Z206 1),(R u45 (R u29 Z3121 29) 45),Z6853,(R u1 Z206 1)⟩,⟨Z1166,(R (R Z4062 u12 12) u76 76),Z1166,Z1166⟩,⟨Z1843,(R (R Z4926 u12 12) u76 76),Z1843,Z1843⟩,⟨(R u80 Z2474 80),Z5976,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3390,Z7323,(R (R Z377 u16 16) u24 24)⟩,⟨Z1354,Z4215,Z1354,Z1354⟩,⟨(R u103 Z2009 103),(R (R Z5020 u12 12) u76 76),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2614 113),Z6160,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z556,Z3633,Z7757,Z556⟩,⟨(R u29 Z1477 29),Z4544,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2185,Z5310,Z2185,Z2185⟩,⟨(R u120 Z2820 120),Z6432,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3042,Z6734,(R u65 Z63 65)⟩,⟨Z982,Z3854,Z982,Z982⟩,⟨Z1737,Z4759,Z1737,Z1737⟩,⟨(R u109 Z2322 109),Z5751,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z269,Z3209,Z6903,Z269⟩,⟨Z1200,(R (R Z4083 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1860,(R (R Z4960 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2507 113),Z6005,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3454,Z7523,(R u88 Z395 88)⟩,⟨Z1383,Z4327,Z1383,Z1383⟩,⟨Z2048,(R (R Z5048 u12 12) u76 76),Z2048,Z2048⟩,⟨(R u120 Z2671 120),Z6214,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z671,Z3675,Z7798,Z671⟩,⟨(R u93 Z1498 93),Z4587,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2215,Z5502,Z2215,Z2215⟩,⟨(R (R u120 Z2887 120) u128 128),Z6518,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3059 64),Z6795,(R u1 Z100 1)⟩,⟨(R u20 Z1013 20),(R (R Z3974 u12 12) u76 76),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R Z1791 u39 39),Z4854,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u45 Z2339 45),Z5799,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z295,(R u64 Z3274 64),Z7013,Z295⟩,⟨(R u93 Z1287 93),(R (R Z4112 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1906 109),(R (R Z4979 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2525 49),Z6045,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z466,Z3512,Z7589,Z466⟩,⟨Z1404,Z4402,Z1404,Z1404⟩,⟨Z2071,Z5142,Z2071,Z2071⟩,⟨(R Z2755 u56 56),Z6268,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z748 u16 16),Z3724,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z4655,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2238,Z5567,Z2238,Z2238⟩,⟨Z2968,Z6561,Z2968,Z2968⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2993,Z6630,(R u1 Z15 1)⟩,⟨(R u80 (R Z829 u76 76) 80),Z3769,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1583 93),Z4707,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2271,Z5651,Z2271,Z2271⟩⟩,⟨⟨(R u20 Z160 20),Z3092,Z6840,(R u20 Z160 20)⟩,⟨Z1131,Z4039,Z1131,Z1131⟩,⟨Z1827,(R (R Z4911 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u109 Z2411 109),Z5868,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3339,Z7239,(R u103 Z342 103)⟩,⟨Z1341,Z4165,Z1341,Z1341⟩,⟨Z1957,(R (R Z5005 u12 12) u76 76),Z1957,Z1957⟩,⟨(R u49 Z2586 49),Z6126,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3593,Z7736,(R Z511 u76 76)⟩,⟨Z1440,Z4515,Z1440,Z1440⟩,⟨Z2161,Z5244,Z2161,Z2161⟩,⟨Z2787,Z6392,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3024,Z6676,(R u65 Z32 65)⟩,⟨(R Z931 u84 84),Z3824,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4739 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2306 45),Z5724,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z232 65),(R u109 (R u93 Z3151 93) 109),Z6858,(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R (R Z4066 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1848,(R (R Z4931 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u49 Z2490 49),Z5988,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3412,Z7364,(R u80 Z381 80)⟩,⟨Z1358,Z4229,Z1358,Z1358⟩,⟨(R u103 Z2021 103),(R (R Z5026 u12 12) u76 76),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2626,Z6180,Z2626,Z2626⟩⟩,⟨⟨(R Z560 u76 76),Z3641,Z7771,(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),Z4550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2189,Z5434,Z2189,Z2189⟩,⟨(R u103 Z2827 103),Z6444,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3047,Z6751,(R u65 Z67 65)⟩,⟨(R Z986 u84 84),Z3861,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,Z4767,Z1755,Z1755⟩,⟨(R u109 Z2326 109),Z5760,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z277,Z3229,Z6948,Z277⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4088 u12 12) u76 76),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1864,(R (R Z4965 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2511 113),Z6010,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3460,Z7539,(R u88 (R u80 Z399 80) 88)⟩,⟨Z1388,Z4343,Z1388,Z1388⟩,⟨(R u103 Z2058 103),(R (R Z5055 u12 12) u76 76),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u49 Z2693 49),Z6224,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z695 u16 16),Z3690,Z7805,(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),Z4599,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2220,Z5521,Z2220,Z2220⟩,⟨(R u113 Z2927 113),Z6536,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3063 64),Z6800,(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z3979,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z4859,Z1799,Z1799⟩,⟨(R u109 Z2359 109),Z5805,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z299,(R u64 Z3283 64),Z7057,Z299⟩,⟨Z1307,(R (R Z4116 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1925,(R (R Z4984 u12 12) u76 76),Z1925,Z1925⟩,⟨(R u49 Z2532 49),Z6062,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3528,Z7612,(R Z481 u12 12)⟩,⟨Z1408,Z4423,Z1408,Z1408⟩,⟨(R u120 Z2076 120),Z5151,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2760 u56 56),Z6276,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z776,Z3730,Z776,Z776⟩,⟨(R u93 Z1535 93),Z4671,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2242,Z5578,Z2242,Z2242⟩,⟨Z2973,Z6576,Z2973,Z2973⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2997,Z6640,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3794,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z4724,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2279,Z5670,Z2279,Z2279⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3099 u128 128),Z6844,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1135 88),Z4046,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1831,(R (R Z4916 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u109 Z2421 109),Z5956,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3355,Z7248,(R u103 Z346 103)⟩,⟨Z1345,Z4184,Z1345,Z1345⟩,⟨Z1968,(R (R Z5010 u12 12) u76 76),Z1968,Z1968⟩,⟨(R u49 Z2590 49),Z6138,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z533 u12 12),Z3613,Z7743,(R Z533 u12 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4526,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2174,Z5267,Z2174,Z2174⟩,⟨(R (R Z2811 u39 39) u56 56),Z6412,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3030,Z6684,(R u1 Z37 1)⟩,⟨Z936,Z3843,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4744 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z247,(R u64 Z3171 64),Z6863,Z247⟩,⟨(R u88 Z1179 88),(R (R Z4074 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1852,(R (R Z4936 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2494 49),Z5992,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z386,Z3420,Z7492,Z386⟩,⟨Z1368,Z4243,Z1368,Z1368⟩,⟨(R u103 Z2026 103),(R (R Z5037 u12 12) u76 76),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u20 Z2648 20),Z6192,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z564,Z3647,Z7777,Z564⟩,⟨(R u93 Z1490 93),Z4554,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2198,Z5462,Z2198,Z2198⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6500,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3051,Z6757,(R u65 Z71 65)⟩,⟨(R u20 Z993 20),Z3875,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1761,Z4816,Z1761,Z1761⟩,⟨(R u45 Z2331 45),Z5777,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z286,(R Z3260 u128 128),Z6957,Z286⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R Z4098 u12 12) u76 76),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1868,(R (R Z4969 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3465,Z7543,(R u65 Z434 65)⟩,⟨Z1393,Z4359,Z1393,Z1393⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5097,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2720 113),Z6242,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z711 80),Z3708,Z7825,(R u80 Z711 80)⟩,⟨(R u29 Z1506 29),Z4612,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2224,Z5539,Z2224,Z2224⟩,⟨Z2942,Z6544,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3067,Z6808,(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z3994,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z4888,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u109 Z2363 109),Z5814,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z308,Z3318,Z7096,Z308⟩,⟨Z1321,(R (R Z4120 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1936,(R (R Z4989 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2552 113),Z6072,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z491,Z3540,Z7688,Z491⟩,⟨Z1412,Z4447,Z1412,Z1412⟩,⟨(R u109 Z2116 109),Z5163,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2768,Z6350,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z811 80),Z3737,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1555 29),Z4683,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2247,Z5586,Z2247,Z2247⟩,⟨Z2979,Z6588,Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3009,Z6654,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3813,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4730,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2290 u76 76),Z5705,(R Z2290 u76 76),(R Z2290 u76 76)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3103 u128 128),Z6849,(R (R Z192 u76 76) u84 84)⟩,⟨Z1146,(R (R Z4051 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1835,(R (R Z4922 u12 12) u76 76),Z1835,Z1835⟩,⟨Z2435,Z5964,Z2435,Z2435⟩⟩,⟨⟨Z357,Z3375,Z7266,Z357⟩,⟨Z1349,Z4195,Z1349,Z1349⟩,⟨Z1973,(R (R Z5015 u12 12) u76 76),Z1973,Z1973⟩,⟨(R u113 Z2604 113),Z6146,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z550,Z3618,Z7748,Z550⟩,⟨(R (R Z1465 u76 76) u84 84),Z4534,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2178,Z5300,Z2178,Z2178⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6424,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3034,Z6717,(R u1 Z42 1)⟩,⟨(R u20 Z944 20),Z3849,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1733,(R (R Z4749 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u109 Z2318 109),Z5744,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z261,(R Z3205 u128 128),Z6871,Z261⟩,⟨(R u88 Z1184 88),(R (R Z4079 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1856,(R (R Z4955 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u49 Z2502 49),Z5999,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3427,Z7496,(R u88 Z391 88)⟩,⟨Z1377,Z4252,Z1377,Z1377⟩,⟨Z2030,(R (R Z5042 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2662,Z6206,Z2662,Z2662⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3660,Z7785,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z4579,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2209,Z5476,Z2209,Z2209⟩,⟨(R u120 Z2878 120),Z6510,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3055,Z6770,(R u1 Z90 1)⟩,⟨(R u20 Z1003 20),Z3881,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1786 u39 39),Z4839,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u45 Z2335 45),Z5787,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z290,(R u64 Z3267 64),Z6984,Z290⟩,⟨(R u29 Z1260 29),(R (R Z4104 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z1879 45),(R (R Z4974 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2521 113),Z6032,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3501,Z7554,(R u65 Z447 65)⟩,⟨Z1400,Z4374,Z1400,Z1400⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5110,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨Z2743,Z6254,Z2743,Z2743⟩⟩,⟨⟨Z724,Z3716,Z724,Z724⟩,⟨(R u29 Z1510 29),Z4619,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2233,Z5546,Z2233,Z2233⟩,⟨Z2959,Z6552,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3071 64),Z6812,(R u65 Z128 65)⟩,⟨(R Z1117 u24 24),Z4010,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1819,Z4902,Z1819,Z1819⟩,⟨(R u45 Z2383 45),Z5852,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z329,Z3324,Z7177,Z329⟩,⟨Z1328,Z4132,Z1328,Z1328⟩,⟨Z1943,(R (R Z4993 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2556 113),Z6080,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z503,Z3566,Z7700,Z503⟩,⟨Z1417,Z4471,Z1417,Z1417⟩,⟨Z2136,Z5182,Z2136,Z2136⟩,⟨(R u120 Z2773 120),Z6366,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u80 Z818 80),Z3756,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1565 29),Z4691,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2254,Z5606,Z2254,Z2254⟩,⟨Z2985,Z6605,Z2985,Z2985⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36732 ok36732)
