import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s29781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955829489692) (lf 57349) (lf 57349)) (node (lf 4362477613) (lf 9150368773764572102686) (lf 4362477613) (lf 4362477613)) (node (lf 1712329) (lf 9150593979034708475980) (lf 1712329) (lf 1712329)) (node (lf 68727329415221) (lf 1062940778772611080) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112710479093893) (lf 1008900880973979692) (lf 112710479093893) (lf 112710479093893)) (node (lf 1405158271937331252) (lf 900825489865244736) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 8560081960708442816524) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 1135012667535679552) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8265105209906579554348) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1130517866685792292) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 936838887815544854) (lf 3522847) (lf 3522847))) (node (node (lf 1044931881915957412) (lf 7084333436405832597532) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5167996939) (lf 8265096207105371308084) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939)) (node (lf 3408215) (lf 1044949469739221048) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 1008892084880957468) (lf 1597579) (lf 1597579)) (node (lf 7717953587) (lf 8265006123018195828766) (lf 7717953587) (lf 7717953587)) (node (lf 12544200348022960848916) (lf 16844488712) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028021) (lf 1062957271447273480) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 25840603750407) (lf 1008901980485607470) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564843) (lf 1135019267558703180) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 882790748645785614) (lf 8389402717) (lf 8389402717)) (node (lf 1024065) (lf 9076861010750892507148) (lf 1024065) (lf 1024065))) (node (node (lf 123158188507292) (lf 1135019269370642508) (lf 123158188507292) (lf 123158188507292)) (node (lf 55531042086981) (lf 9150404811357684154414) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 1071971067906097174) (lf 3359023) (lf 3359023))) (node (node (lf 24741897609229) (lf 9150404801462079504412) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 9150503894947532996662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 1071984265065775208) (lf 15906726061) (lf 15906726061)) (node (lf 3342691) (lf 8707800060372300988486) (lf 3342691) (lf 3342691)))) (node (node (node (lf 107763146522757) (lf 1134993975838007326) (lf 107763146522757) (lf 107763146522757)) (node (lf 93089501971846011145191444) (lf 9298167906335885885470) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672278) (lf 127553751547912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 1099008059235991560) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219401) (lf 1135006073083625524) (lf 5436219401) (lf 5436219401)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 137999849668628) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 747675607227482126) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 1135043453861691459) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 9150503890549486485550) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 1071953478740197424) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 936838887815708708) (lf 3391803) (lf 3391803))) (node (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 7896125303430559924288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958123) (lf 738667307118723080) (lf 1958123) (lf 1958123)) (lf 3359091))) (node (node (node (lf 1188989884648439812) (lf 138551552704636) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424767508503) (lf 1135002774884286510) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843413) (lf 1130494775330652172) (lf 1843413) (lf 1843413)) (node (lf 8121147509) (lf 882782497342144524) (lf 8121147509) (lf 8121147509))) (node (node (lf 10256632915856606773254) (lf 918841539252813888) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 1843409) (lf 138000520839190) (lf 1843409) (lf 1843409)) (node (lf 3293461) (lf 8707800029585975410702) (lf 3293461) (lf 3293461))) (node (node (lf 100617059377319) (lf 864783497901375516) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 7379562419573154644020) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 891820488761327684) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 1107982273275691056) (lf 3227975) (lf 3227975))) (node (node (lf 91277957943850287122169870) (lf 6420241643651337650206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040648847) (lf 9150503904843137646664) (lf 16040648847) (lf 16040648847)) (node (lf 130857723298000) (lf 1098956382188716040) (lf 130857723298000) (lf 130857723298000)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 819744752848519196) (lf 286739) (lf 286739)) (node (lf 11879702701) (lf 7822230222052832739358) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 66528305913909) (lf 936845484885409800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918820095354028164) (lf 1116999921515298860) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 499763) (lf 1008911880922333248) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1130534357749841932) (lf 1827019) (lf 1827019)) (node (lf 14020088509751603462204) (lf 9076590794773249785868) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 86441664369572064459407374) (lf 1008916280780783688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304816) (lf 9298167914032467279916) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 792724804284579878) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 936845484885409814) (lf 3260709) (lf 3260709))) (node (node (lf 127555161366692) (lf 8264925057125391384604) (lf 127555161366692) (lf 127555161366692)) (node (lf 1925323) (lf 9150593965840568942644) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 1130538759688732742) (lf 15906726091) (lf 15906726091)) (node (lf 3440987) (lf 8560181070686570725444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 1135014318951071772) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 9150485867354883948574) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 91269867290632) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 1044943972181000200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222791) (lf 1135002771931029550) (lf 11745222791) (lf 11745222791)) (node (lf 1466523) (lf 1008923975550238806) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 936833944174329870) (lf 6241820701) (lf 6241820701)) (node (lf 8389599329) (lf 792711602964185102) (lf 8389599329) (lf 8389599329))) (node (node (lf 417827) (lf 1135023662652096579) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 7822284274044454305838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 96767425577008) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 7231871364596804927524) (lf 3178801) (lf 3178801))) (node (node (lf 59926672416805) (lf 7822284264148849655836) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 8265105215404137693238) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1130538761970434152) (lf 15906676909) (lf 15906676909)) (node (lf 3260777) (lf 9003056051943247773766) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2617319431) (lf 95668787241006) (lf 2617319431) (lf 2617319431)) (node (lf 103366241173668) (lf 864785697729937452) (lf 103366241173668) (lf 103366241173668)) (node (lf 16577650887) (lf 130852286480392) (lf 16577650887) (lf 16577650887)) (node (lf 136905775538359) (lf 639588116658765836) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1225023082331226120) (lf 900827140072210486) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12953559221) (lf 7527082324569524437036) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 138001863180308) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 792711603501269006) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 6420178592157042720796) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 9298113871936450363438) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1107982275759226928) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 8560226089090658467876) (lf 3375425) (lf 3375425))) (node (node (lf 8707709976289488486540) (lf 8265105201110486532124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415751) (lf 7896161332227578953792) (lf 14027415751) (lf 14027415751)) (node (lf 1958063) (lf 891789696731021320) (lf 1958063) (lf 1958063)) (lf 3342709))) (node (node (node (lf 13624254603) (lf 810742495423397932) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 954862088324022324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950537) (lf 76969572261900) (lf 16711950537) (lf 16711950537)) (node (lf 8121147449) (lf 7231862344203410636812) (lf 8121147449) (lf 8121147449))) (node (node (lf 1286299) (lf 963875884313002048) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 7896107278036934131756) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 114359611818006) (lf 876647) (lf 876647)) (node (lf 3326231) (lf 9076870019049658892302) (lf 3326231) (lf 3326231))) (node (node (lf 127005875314855) (lf 1116985077034582044) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 8265006135112823734324) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361843598311496) (lf 1044942876092203076) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3244363) (lf 9002893910262034235440) (lf 3244363) (lf 3244363))) (node (node (lf 131403519221903) (lf 7822194193255813709854) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 8265105225299742343240) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 130857454665904) (lf 127550328307720) (lf 130857454665904) (lf 130857454665904)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 878307490923020316) (lf 1204357) (lf 1204357)) (node (lf 106114751766697) (lf 7527091324072197799966) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309215443) (lf 9298167937122211463254) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187076642734132) (lf 108856349229064) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 918828892453707908) (lf 810743601377476654) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 417835) (lf 954873083440300104) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1130538755796418572) (lf 2056403) (lf 2056403)) (node (lf 1139548160517701820) (lf 1107962482066391052) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12953313437) (lf 1135017070347386952) (lf 12953313437) (lf 12953313437)) (node (lf 614467) (lf 7527082325669036064814) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1130511269750145062) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 936856480001851414) (lf 3211559) (lf 3211559))) (node (node (lf 11745468587) (lf 7527082315773431414812) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 7822284278442500816950) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930162339885) (lf 1130533262801600592) (lf 59930162339885) (lf 59930162339885)) (node (lf 3408225) (lf 8560226106682844512324) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 864780749256523806) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579237) (lf 9298077834343338311710) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 10402332680) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 1044949469739221000) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3288457229) (lf 864790088998453300) (lf 3288457229) (lf 3288457229)) (node (lf 2056347) (lf 1135030262674980960) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 1062934733740933134) (lf 15101305045) (lf 15101305045)) (node (lf 1729450434685042752) (lf 1044913185855029262) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 1466531) (lf 1117015863829921888) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 9298023799943902789678) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 891809493645049904) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 7305703376888051138596) (lf 3359031) (lf 3359031))) (node (node (lf 90673421238059478307651620) (lf 9298023790048298139676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 9298276005921082507318) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1130537662727225452) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195245) (lf 9003056057440805912656) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764852231) (lf 112163273637964) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319574692) (lf 1116987276863143980) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711868629) (lf 135250333057032) (lf 16711868629) (lf 16711868629)) (node (lf 135805995245751) (lf 738667307118788620) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 115460667555987) (lf 1116992774085738550) (lf 115460667555987) (lf 115460667555987)) (node (lf 12685058221) (lf 7527091331768779194412) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 127553751547924) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 9076590795872761413646) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 7379409283991684235292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 9150593962542034059310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 114359611818040) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 9076734923155465437220) (lf 3178821) (lf 3178821))) (node (node (lf 26941189316623) (lf 9298167905236374257692) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027382927) (lf 8265105220901695832128) (lf 14027382927) (lf 14027382927)) (node (lf 16040960177) (lf 1098955282677071880) (lf 16040960177) (lf 16040960177)) (lf 3342711))) (node (node (node (lf 1946263563) (lf 878307491996762156) (lf 1946263563) (lf 1946263563)) (node (lf 135252682399922) (lf 864791195288076342) (lf 135252682399922) (lf 135252682399922)) (node (lf 1117015867253227720) (lf 882790748511567884) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 66528306077753) (lf 6494001588452941152268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 1286173) (lf 1286173)) (node (lf 516127) (lf 7822338316140471222316) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 138004682096662) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 936856480001851412) (lf 3473693) (lf 3473693))) (node (node (lf 8486285992611741450374) (lf 7084324429206577840156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 7896107282434980642868) (lf 15638012103) (lf 15638012103)) (node (lf 15638257833) (lf 1130534361507938372) (lf 15638257833) (lf 15638257833)) (node (lf 3457357) (lf 9002947953457562779696) (lf 3457357) (lf 3457357))) (node (node (lf 8781442908838841073806) (lf 9297933719155262193694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 9298167929425630068808) (lf 53331750395977) (lf 53331750395977)) (node (lf 13651122103080490516530) (lf 108856348950536) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 3178881)))) (node (node (node (node (lf 1204359) (lf 954848888547205148) (lf 1204359) (lf 1204359)) (node (lf 864788446912544936) (lf 7379562407478526738462) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 137998104625160) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 135247849521160) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080497671) (lf 878307492130979886) (lf 2080497671) (lf 2080497671)) (node (lf 1548459) (lf 954875282463555660) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 909375) (lf 8781587004781436207116) (lf 909375) (lf 909375))) (node (node (lf 1581213) (lf 1008918479804039244) (lf 1581213) (lf 1581213)) (node (lf 1663171) (lf 9297969756748374245422) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1130517866820010022) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 1062958370958917654) (lf 3375405) (lf 3375405))) (node (node (lf 15772016811) (lf 7084369465202851627036) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 9298023804341949300790) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845393964) (lf 1107999867945271376) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3162467) (lf 8707908145663846449220) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630814725) (lf 1008893184392585246) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 8265105202209998159902) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907479) (lf 108862053597192) (lf 65427317907479) (lf 65427317907479)) (node (lf 9298276040562678857908) (lf 1062977062656868360) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5436219407) (lf 1008905283517022260) (lf 5436219407) (lf 5436219407)) (node (lf 4362575917) (lf 7084333445201925619756) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1130537656418992142) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 6493992582353198022670) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927598900822020) (lf 1135030262339436640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 9298059828740921819182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1044931880975925296) (lf 7986815079) (lf 7986815079)) (node (lf 3277113) (lf 8781442902787499622436) (lf 3277113) (lf 3277113))) (node (node (lf 130303739125925) (lf 9298059818845317169180) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 8265042170506912530496) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 9076870070726705397868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 123158389915744) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796951) (lf 900815594260594734) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711868617) (lf 137998104690700) (lf 16711868617) (lf 16711868617)) (node (lf 9150697582724241866934) (lf 1071933684510261260) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801122309) (lf 900825483422752832) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980091053) (lf 7379562415175108132908) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 138005084798996) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 1071934784022183950) (lf 3522833) (lf 3522833))) (node (node (lf 10847144912193109418018) (lf 8264852999531353325596) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 40136939708425) (lf 7527091336166825705524) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 138004547862584) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 9076861025044543668262) (lf 3293509) (lf 3293509))) (node (node (lf 61026049777679) (lf 918826693564137502) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 9298167925027583557696) (lf 16040681671) (lf 16040681671)) (node (lf 15906709713) (lf 792711602964119560) (lf 15906709713) (lf 15906709713)) (lf 3375485))) (node (node (node (lf 5167620109) (lf 918841537910636588) (lf 5167620109) (lf 5167620109)) (node (lf 35737953558581) (lf 963870387090407478) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 936825693675937804) (lf 680011) (lf 680011)) (node (lf 16712130793) (lf 792710503989641228) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478164998020038606860) (lf 1116998271643877440) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 9298077842039919706156) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130500274499485732) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1062963868517138452) (lf 3408159) (lf 3408159))) (node (node (lf 128104447402149) (lf 9150359765465805717532) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638077641) (lf 7822338320538517733428) (lf 15638077641) (lf 15638077641)) (node (lf 16712016041) (lf 1130517868967493702) (lf 16712016041) (lf 16712016041)) (node (lf 3391829) (lf 936856480001851448) (lf 3391829) (lf 3391829))) (node (node (lf 1450033) (lf 7527055295275178770462) (lf 1450033) (lf 1450033)) (node (lf 1513262256791060552) (lf 9150539935839179931724) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880275) (lf 936838887815544840) (lf 16577880275) (lf 16577880275)) (lf 92369916755996))))) (node (node (node (node (node (lf 155653) (lf 783712101566103580) (lf 155653) (lf 155653)) (node (lf 1369129474381430828) (lf 9297942726354516951070) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1843409) (lf 9298167931624653324364) (lf 1843409) (lf 1843409)) (node (lf 64329148440629) (lf 96760781733896) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 112711552835717) (lf 1008913530458210348) (lf 112711552835717) (lf 112711552835717)) (node (lf 1405189058262908980) (lf 918839888374759488) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810635) (lf 1062934733606715404) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 8707655913298387664908) (lf 2056427) (lf 2056427))) (node (node (lf 10551816850382935736334) (lf 1135014321366990912) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543153) (lf 9150548925446248644652) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 1044925283906158628) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 891803990382395414) (lf 3178789) (lf 3178789))) (node (node (lf 1044931881915957412) (lf 7527055294175667142684) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12175328511995280900106) (lf 8265105214304626065460) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960491) (lf 1071965573368102982) (lf 7449960491) (lf 7449960491)) (node (lf 3424599) (lf 1098992666072973368) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 1008913529384468508) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 9150449838557864919070) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 10402054152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641205973) (lf 1098986069003108360) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671480971) (lf 1008913530592428078) (lf 10671480971) (lf 10671480971)) (node (lf 1564827) (lf 1008922876038611028) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1130511268139532302) (lf 6510321693) (lf 6510321693)) (node (lf 991329) (lf 1107963581577723918) (lf 991329) (lf 991329))) (node (node (lf 303139) (lf 1008922871206674499) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 9297978763947629002798) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645)) (node (lf 3408175) (lf 1107999865461932054) (lf 3408175) (lf 3408175))) (node (node (lf 59926403964965) (lf 9297978754052024352796) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 9298077847537477845046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1130534363923857512) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178857) (lf 9002947965552190685254) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1105927) (lf 1135014319085289502) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 9298275992726942973982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134471) (lf 138004279394312) (lf 14430134471) (lf 14430134471)) (node (lf 66528440148023) (lf 1108015258624950280) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1225005487863463944) (lf 864791194952532022) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4094009373) (lf 9150368781461153497132) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976408625308) (lf 96767425511444) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3449251) (lf 7674593210272011567118) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 1135043458626453624) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 9298077843139431333934) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1130534360165761072) (lf 7449927719) (lf 7449927719)) (node (lf 3473723) (lf 7674728330355460833316) (lf 3473723) (lf 3473723))) (node (node (lf 6936768500368374268044) (lf 9298077833243826683932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 8265060184905422045248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 792710503452475400) (lf 16040943791) (lf 16040943791)) (lf 3195253))) (node (node (node (lf 1006739467) (lf 783720904101576748) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 864790095776448564) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711852233) (lf 792710503452598284) (lf 16711852233) (lf 16711852233)) (node (lf 66528440393833) (lf 891789696731103244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10256777044238822162438) (lf 954868685058244672) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592287) (lf 9150449846254446313516) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 16844783638) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 9002947934765865107470) (lf 3326229) (lf 3326229))) (node (node (lf 96218610196615) (lf 918826693429919772) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 7527136372163099492404) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621361843598311524) (lf 1130512371275055172) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260743) (lf 7305793455477668479024) (lf 3260743) (lf 3260743))) (node (node (lf 91277957943850287122137102) (lf 6641602572536254922782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159878) (lf 9298077857433082495048) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 130857723297968) (lf 1107963581577674760) (lf 130857723297968) (lf 130857723297968)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740898585133084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751783081) (lf 8264952079822667284510) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 9298167936022699835476) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 1044931877552914440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828891447050372) (lf 1135001675037114412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499755) (lf 1116998271979421760) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1098963530625744908) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 882782497342423052) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14966579343) (lf 1117002666804314179) (lf 14966579343) (lf 14966579343)) (node (lf 1597507) (lf 9298276000423524368428) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1130500274633703462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 108856349229078) (lf 3309861) (lf 3309861))) (node (node (lf 1400875) (lf 9150368772665060474908) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 9298167918430513791028) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 1044949473161969744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539291) (lf 8707755023276515573828) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 92369916772382) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 9298059819944828796958) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 137999849668616) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 1062958370958917640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745353871) (lf 1135014320159031342) (lf 11745353871) (lf 11745353871)) (node (lf 2056371) (lf 1117010366607327318) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 1130517865209397262) (lf 8389369933) (lf 8389369933)) (node (lf 8389599297) (lf 78069083848718) (lf 8389599297) (lf 8389599297))) (node (node (lf 1351843) (lf 1008923970718318659) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 7896071250339426730030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 138000520904752) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 7674593222366639472676) (lf 3211569) (lf 3211569))) (node (node (lf 59926672416781) (lf 7896071240443822080028) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 9298122883533751631926) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1071986464089030764) (lf 16980484301) (lf 16980484301)) (node (lf 3309929) (lf 9076843028238220197958) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764803079) (lf 107214062026798) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574692) (lf 900814494748966956) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951430) (lf 138004682096648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775440087) (lf 7674485122781442850828) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1225023082331209736) (lf 963877534855512118) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 138001997414420) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 7305703364793423233038) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 6641539521041959993372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 8265105211006091182126) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 1130538758212337712) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 8707800041680603316260) (lf 3408193) (lf 3408193))) (node (node (lf 8707709974640019669132) (lf 9150548916650155622428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415695) (lf 8265096213702441074752) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 936825693675814920) (lf 16040911023) (lf 16040911023)) (lf 3211639))) (node (node (node (lf 13624270987) (lf 819749701120606252) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730988573316399126) (lf 1008905283852566580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843401) (lf 85221546852364) (lf 1843401) (lf 1843401)) (node (lf 66528440295481) (lf 7305649320498383061004) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1302683) (lf 963875879145463872) (lf 1302683) (lf 1302683)) (node (lf 516151) (lf 8265042159511796252716) (lf 516151) (lf 516151)) (node (lf 942183) (lf 138004279394326) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 114354578178068) (lf 3375389) (lf 3375389))) (node (node (lf 127004935774343) (lf 1134999475544096796) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512069) (lf 9150449850652492824628) (lf 13490512069) (lf 13490512069)) (node (lf 1621361843598295112) (lf 1130531062973005892) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3293515) (lf 7674737344151785357360) (lf 3293515) (lf 3293515))) (node (node (lf 131403384938639) (lf 7895981169550786134046) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065127054) (lf 9150548940839411433544) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 129757943038128) (lf 129749619998728) (lf 129757943038128) (lf 129757943038128)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 918823944650850332) (lf 1335429) (lf 1335429)) (node (lf 11879686313) (lf 8264961087021922041886) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 9298276023513268551766) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 114354578456584) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 11584834534455200006170) (lf 1008916278968844360) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 85221680791566) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 7674728317161321299980) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100797085) (lf 954875276826345539) (lf 15100797085) (lf 15100797085)) (node (lf 680003) (lf 7896017207143898185774) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 891803996086911014) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 1044942872669356054) (lf 3260711) (lf 3260711))) (node (node (lf 11611234443) (lf 8264952078723155656732) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 7896071254737473241142) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 1071971070926241872) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 8707800059272789360708) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630618117) (lf 864777994370547742) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579221) (lf 8265096195010743402526) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 16844783624) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 1062963868517138440) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5435940877) (lf 878307492533633076) (lf 5435940877) (lf 5435940877)) (node (lf 9224227824150015983770) (lf 1135043456814514296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 1130533258372415502) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 1062927584632946702) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 1117015860944044099) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 7527172397661583638574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1130512369932877872) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 7674638258362913259556) (lf 3424567) (lf 3424567))) (node (node (lf 90673421184014633310388236) (lf 7527172387765978988572) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 7527172407557188288576) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590573) (lf 1108015261108060268) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244397) (lf 9076843033735778336848) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617434119) (lf 116561320149076) (lf 2617434119) (lf 2617434119)) (node (lf 134153036538020) (lf 810743601713020974) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761493) (lf 138005219033096) (lf 1761493) (lf 1761493)) (node (lf 1117028513516142806) (lf 792710503452540940) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 46731190509587) (lf 1116999922186387510) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685058205) (lf 7896026213243641315372) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 138004279394324) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 882783596854050830) (lf 3375377) (lf 3375377))) (node (node (lf 8412526040113556504708) (lf 7526983236581629083676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9298167915131978907694) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 138002668585016) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 9076861023945032040484) (lf 3195205) (lf 3195205))) (node (node (lf 61026184060967) (lf 9298275991627431346204) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040845521) (lf 9150548936441364922432) (lf 16040845521) (lf 16040845521)) (node (lf 16040927441) (lf 1107962482066030600) (lf 16040927441) (lf 16040927441)) (lf 3449251))) (node (node (node (lf 24740957888523) (lf 900827139401121836) (lf 24740957888523) (lf 24740957888523)) (node (lf 135252212596902) (lf 900819992307105846) (lf 135252212596902) (lf 135252212596902)) (node (lf 778333) (lf 1130511268005314572) (lf 778333) (lf 778333)) (node (lf 8121032761) (lf 7231871351402665394188) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478020865789331144716) (lf 1008911876090257472) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 7896125292435443646508) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 138005084798998) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 936857579513495572) (lf 3490077) (lf 3490077))) (node (node (lf 8486322021408760414342) (lf 7527046286976412385308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 8265042163909842763828) (lf 14027399365) (lf 14027399365)) (node (lf 16712016101) (lf 1130537660042870852) (lf 16712016101) (lf 16712016101)) (node (lf 3490125) (lf 9076734929752535203888) (lf 3490125) (lf 3490125))) (node (node (lf 8781505959783715651726) (lf 6641611579735509680158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448841) (lf 9298276015816687157320) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 114354578178056) (lf 16577896691) (lf 16577896691)) (lf 3342721)))) (node (node (node (node (lf 1335431) (lf 954870333855924252) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 85221680726024) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 891820483057057800) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154239495) (lf 900827139535339566) (lf 3154239495) (lf 3154239495)) (node (lf 1548443) (lf 963882481718313036) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 792711602964226062) (lf 1810525) (lf 1810525)) (node (lf 1720439936224313406) (lf 9002947933666353479692) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1843357) (lf 1117004865827602499) (lf 1843357) (lf 1843357)) (node (lf 1728707) (lf 7527091332868290822190) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 1071965570347876374) (lf 3391789) (lf 3391789))) (node (node (lf 1417261) (lf 7527091322972686172188) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944442740780) (lf 1130538760359821392) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3195235) (lf 9076843027138708570180) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074117765) (lf 1008913529518686238) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 9150548917749667250206) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 138001997414408) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1099005860212703240) (lf 2023543) (lf 2023543))) (node (node (lf 3288440841) (lf 1008905279020490804) (lf 3288440841) (lf 3288440841)) (node (lf 4362575901) (lf 7527055302971760164908) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 16844505108) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 7231862345302922264590) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 1135030259721961539) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 7822338317239982850094) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 1130531061630828592) (lf 7047274567) (lf 7047274567)) (node (lf 3309881) (lf 9002803831672416895012) (lf 3309881) (lf 3309881))) (node (node (lf 97318390243469) (lf 7822338307344378200092) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 9150485886046581620800) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 639588113840177160) (lf 7449960495) (lf 7449960495)) (node (lf 3309935) (lf 9076897092324469669996) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13355835527) (lf 136350717468792) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508531) (lf 918829992770109486) (lf 65424767508531) (lf 65424767508531)) (node (lf 1761481) (lf 85221546573836) (lf 1761481) (lf 1761481)) (node (lf 1117028512710705334) (lf 1098955282677137420) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10182836931262867980292) (lf 900827140743299136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16980091037) (lf 7527136367765052981292) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 138005219033108) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178773) (lf 1107963581578018830) (lf 3178773) (lf 3178773))) (node (node (lf 10847144907794593103878) (lf 9150296715071022415900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 7896026217641687826484) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 138004682096696) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 882802288551723056) (lf 3342661) (lf 3342661))) (node (node (lf 91276186993368266130636814) (lf 1008898686111711262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13624729743) (lf 9298276011418640646208) (lf 13624729743) (lf 13624729743)) (node (lf 15906709681) (lf 78069083783176) (lf 15906709681) (lf 15906709681)) (lf 3391869))) (node (node (node (lf 5167751181) (lf 954857689941966892) (lf 5167751181) (lf 5167751181)) (node (lf 66524279136309) (lf 1008906383364194358) (lf 66524279136309) (lf 66524279136309)) (node (lf 614427) (lf 936833944040112140) (lf 614427) (lf 614427)) (node (lf 16712114409) (lf 7231916387398939181068) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663780156267462668) (lf 1116998268757762112) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 7896161321232462676012) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 882795697320525860) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 1108015258624950292) (lf 3440927) (lf 3440927))) (node (node (lf 128104984289447) (lf 9297933718055750565916) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044949476249747652) (lf 7896125296833490157620) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638012073) (lf 1044943975603830854) (lf 15638012073) (lf 15638012073)) (node (lf 3424597) (lf 1044942872669356088) (lf 3424597) (lf 3424597))) (node (node (lf 35737416622125) (lf 7822203200455068467230) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432137) (lf 8265105227498765598796) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 1062939679260966920) (lf 16577880243) (lf 16577880243)) (lf 774708756574732316))))) (node (node (node (node (node (lf 155655) (lf 878297595318222876) (lf 155655) (lf 155655)) (node (lf 97318524526761) (lf 7084360459103108497438) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 9298276018015710412876) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 882802288551657480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552966797) (lf 1116987276527599660) (lf 112711552966797) (lf 112711552966797)) (node (lf 1405189058732695606) (lf 954868685393788992) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056413) (lf 1130533258238197772) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 8781442889593360089100) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 918844288233209928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 9298122878036193493036) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 936839987327189014) (lf 3195173) (lf 3195173))) (node (node (lf 127554691580068) (lf 7822203199355556839452) (lf 127554691580068) (lf 127554691580068)) (node (lf 1679563) (lf 9150548929844295155764) (lf 1679563) (lf 1679563)) (node (lf 7181262891) (lf 1130534361642156102) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 1108015258624950328) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548462108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 9298023791147809767454) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 16844505096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205941) (lf 1107993268392067080) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222795) (lf 1116988376039227438) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 1117009267095699540) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 891797947900542990) (lf 6241820749) (lf 6241820749)) (node (lf 991297) (lf 738668406630432782) (lf 991297) (lf 991297))) (node (node (lf 319523) (lf 1008922877850550356) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 7379562416274619760686) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 1130537658029604902) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 1108015258624950294) (lf 3457327) (lf 3457327))) (node (node (lf 59926403964941) (lf 7379562406379015110684) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939107644646129676) (lf 8265096208204882935862) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 1130537662458789992) (lf 16980484325) (lf 16980484325)) (node (lf 3211625) (lf 9076734941847163109446) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1006706695) (lf 94569275613228) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025196665124454420) (lf 783720904437121068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16577650899) (lf 129752774836232) (lf 16577650899) (lf 16577650899)) (node (lf 7986667575) (lf 6124958620587021942796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1225023080049508360) (lf 864791188510081078) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8389107757) (lf 9297942734051098345516) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 16844783636) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 8781397854696597929998) (lf 3482023) (lf 3482023))) (node (node (lf 125905424130181) (lf 756691609286066204) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 8265096203806836424750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1098975076504469552) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 8781532974780047196196) (lf 3506491) (lf 3506491))) (node (node (lf 8707709976289488486564) (lf 8265096193911231774748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 9150503900445091135552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958119) (lf 76969572139016) (lf 1958119) (lf 1958119)) (lf 3277173))) (node (node (node (lf 5033517067) (lf 878297596391964716) (lf 5033517067) (lf 5033517067)) (node (lf 65424633159703) (lf 900818892795478068) (lf 65424633159703) (lf 65424633159703)) (node (lf 1745097) (lf 792718755963994124) (lf 1745097) (lf 1745097)) (node (lf 66528440393785) (lf 1044912086343401484) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 237595) (lf 954868679756505152) (lf 237595) (lf 237595)) (node (lf 532543) (lf 9298023798844391161900) (lf 532543) (lf 532543)) (node (lf 876645) (lf 138001863180310) (lf 876645) (lf 876645)) (node (lf 3162391) (lf 9076734911060837531662) (lf 3162391) (lf 3162391))) (node (node (lf 127005338443943) (lf 954855490448949276) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 936856485035114564) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293511) (lf 7674728336952530599984) (lf 3293511) (lf 3293511))) (node (node (lf 97318524477583) (lf 7084324430306089467934) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480043151502) (lf 8265096218100487585864) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1071986469257216176) (lf 108856348934152) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 864780749122306076) (lf 1106053) (lf 1106053)) (node (lf 11879702697) (lf 9150395795362336374814) (lf 11879702697) (lf 11879702697)) (node (lf 16309199059) (lf 9298276022413756923988) (lf 16309199059) (lf 16309199059)) (node (lf 64328208916533) (lf 1098975073886666760) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 918828892453707914) (lf 1135001672419401772) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 516147) (lf 1135012670488936512) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 1130537656284774412) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703804) (lf 891789696731381772) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999903581552459918) (lf 1117002671837872200) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 137999849816102) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 114354578456598) (lf 3326245) (lf 3326245))) (node (node (lf 3154485291) (lf 9297942725255005323292) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 9298276004821570879540) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1130531063778312272) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 9002902928456405270596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 774708756708950046) (lf 2483101701) (lf 2483101701)) (node (lf 16308920467) (lf 8265060166213724373022) (lf 16308920467) (lf 16308920467)) (node (lf 14832804037) (lf 96767425511432) (lf 14832804037) (lf 14832804037)) (node (lf 139104664330421) (lf 1098987168514752520) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783713206178758790) (lf 819754099167117364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1400987) (lf 1135024765116842070) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 1044920335231418382) (lf 6241755165) (lf 6241755165)) (node (lf 8389402689) (lf 891790796242731022) (lf 8389402689) (lf 8389402689))) (node (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 8265006131814288850990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 882802294390292528) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 792723698129174564) (lf 3244337) (lf 3244337))) (node (node (lf 59926403915789) (lf 8265006121918684200988) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 9150593966940080570422) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484269) (lf 1130534364192292972) (lf 16980484269) (lf 16980484269)) (node (lf 3342697) (lf 9076861042636729712710) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1543626759) (lf 105564391891008) (lf 1543626759) (lf 1543626759)) (node (lf 134153036538034) (lf 918828893258481708) (lf 134153036538034) (lf 134153036538034)) (node (lf 15101255893) (lf 134150821412872) (lf 15101255893) (lf 15101255893)) (node (lf 136905775440055) (lf 9002650696090946486284) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 9150395803058917769260) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 114359611818004) (lf 6376054815) (lf 6376054815)) (node (lf 3260681) (lf 7674638246268285353998) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113757855906) (lf 6715326497336932417564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 9150548926545760272430) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 138001863180344) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 8781587017975575740452) (lf 3473729) (lf 3473729))) (node (node (lf 8707709976289488437388) (lf 9298122869240100470812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966988999) (lf 9150539929242110165056) (lf 14966988999) (lf 14966988999)) (node (lf 16040960233) (lf 1044912086343319560) (lf 16040960233) (lf 16040960233)) (lf 3252619))) (node (node (node (lf 7453250302387237781643) (lf 864785697394393132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104465887019174) (lf 1116991674909655092) (lf 104465887019174) (lf 104465887019174)) (node (lf 2040033) (lf 137998104985612) (lf 2040033) (lf 2040033)) (node (lf 8121131113) (lf 7674584201973245181964) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269907) (lf 963877535526600768) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 9150485875051465343020) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 129752774836246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 792723697592205332) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 6420241642551826022428) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 9298023803242437673012) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016103) (lf 1062957274601717828) (lf 16712016103) (lf 16712016103)) (node (lf 3375437) (lf 8560181059691454447664) (lf 3375437) (lf 3375437))) (node (node (lf 7010555477762724118670) (lf 8264916051025648255006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770662473870) (lf 9298122893429356281928) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1990771) (lf 91262015422472) (lf 1990771) (lf 1990771)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 918820090991370268) (lf 1597573) (lf 1597573)) (node (lf 12953460909) (lf 9150404802561591132190) (lf 12953460909) (lf 12953460909)) (node (lf 16309182611) (lf 9298276029010826690656) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320661) (lf 127550328602632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080497675) (lf 864786796906020910) (lf 2080497675) (lf 2080497675)) (node (lf 1564861) (lf 1117002670025932872) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 738675560569667598) (lf 2056395) (lf 2056395)) (node (lf 974959) (lf 9076680866765797359628) (lf 974959) (lf 974959))) (node (node (lf 1581215) (lf 1008918477656555596) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 8264952088618760306734) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 936857579513495574) (lf 3309863) (lf 3309863))) (node (node (lf 15772000427) (lf 9150395794262824747036) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 8265006136212335362102) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 1130534362313244752) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3514795) (lf 9002947964452679057476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 878307491057238046) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864371) (lf 9150539910550412492830) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 107762541953032) (lf 1761367) (lf 1761367)) (node (lf 9150688575524852891828) (lf 1098992666072973320) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3288457225) (lf 954862082686738484) (lf 3288457225) (lf 3288457225)) (node (lf 1548349) (lf 6641611587432091074604) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1071941932995690510) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 1071934784021905422) (lf 3187075) (lf 3187075))) (node (node (lf 29140078338053) (lf 1117015865977405536) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 8265042160611307880494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 936845489918836784) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 8560081973902582349860) (lf 3178809) (lf 3178809))) (node (node (lf 90673421238059478307651596) (lf 8265042150715703230492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 7822320312737077985344) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 1130537662861443182) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309933) (lf 9076861048134287851600) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764917767) (lf 117660831776854) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 819750800967778350) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 698136016963354636) (lf 16711950551) (lf 16711950551)) (node (lf 1117028513516142774) (lf 76969572204556) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 46732801122323) (lf 1135007172595253302) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980091061) (lf 8264961094718503436332) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 129752774836244) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 936826793187803150) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 7822131141761518780444) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 9298276001523035996206) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 138004279394360) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 1098969576328593446) (lf 3227973) (lf 3227973))) (node (node (lf 61026184060943) (lf 864783498035593246) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966988943) (lf 9298122889031309770816) (lf 14966988943) (lf 14966988943)) (node (lf 16040927409) (lf 738668406630367240) (lf 16040927409) (lf 16040927409)) (lf 3187075))) (node (node (node (lf 42333143932939) (lf 918828892922937388) (lf 42333143932939) (lf 42333143932939)) (node (lf 135252682399910) (lf 918834390816620598) (lf 135252682399910) (lf 135252682399910)) (node (lf 761939) (lf 891797947766325260) (lf 761939) (lf 761939)) (node (lf 136905775554793) (lf 7674593209172499939340) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164980977407000588) (lf 1008913531800387648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 8265060173910305767468) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 138005219033110) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 1044943972181000212) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707295297670) (lf 7895981168451274506268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 9150485879449511854132) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 1130538759554515012) (lf 15638241449) (lf 15638241449)) (node (lf 3244369) (lf 9076861030542101807152) (lf 3244369) (lf 3244369))) (node (node (lf 8781505959783715618958) (lf 7084333437505344225310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223437) (lf 7896161338824648720460) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 127550328324104) (lf 16443662547) (lf 16443662547)) (lf 123158389325859)))) (node (node (node (node (lf 1597575) (lf 963856087936163868) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 7822284265248361283614) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 137998238859272) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 936856480001851400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154370575) (lf 954858789453594670) (lf 3154370575) (lf 3154370575)) (node (lf 2056381) (lf 1008918477992099916) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 792718756098211854) (lf 6510321749) (lf 6510321749)) (node (lf 1024121) (lf 9076734909961325903884) (lf 1024121) (lf 1024121))) (node (node (lf 15101075613) (lf 1117004870861127756) (lf 15101075613) (lf 15101075613)) (node (lf 1613893) (lf 7896026214343152943150) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 1107994367903711254) (lf 3457325) (lf 3457325))) (node (node (lf 26941055131685) (lf 7896026204447548293148) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 7896125297933001785398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484331) (lf 1062977065811017832) (lf 16980484331) (lf 16980484331)) (node (lf 3228003) (lf 9076861041537218084932) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221601413) (lf 1116982328389730334) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 9298122870339612098590) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672326) (lf 114359611817992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147495) (lf 1108013059601661960) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435924489) (lf 1008913530995081268) (lf 5435924489) (lf 5435924489)) (node (lf 4094074925) (lf 7822203208151649861676) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 90170355646484) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 7674584203072756809742) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552453) (lf 1135030264486920288) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 7896125293534955274286) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1062946279485440048) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 9076590807967389319204) (lf 3326265) (lf 3326265))) (node (node (lf 130304007577765) (lf 7896125283639350624284) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 9298059838636526469184) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 76967156219912) (lf 7449927727) (lf 7449927727)) (lf 3342703))) (node (node (node (lf 13356032135) (lf 136352529449080) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 963865989043896366) (lf 31339772698647) (lf 31339772698647)) (node (lf 2040023) (lf 738675560435449868) (lf 2040023) (lf 2040023)) (node (lf 1112522164304265398) (lf 1107962482066096140) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182981059645083369476) (lf 918839888039215168) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 137999849668630) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 7674728318260832927758) (lf 3195157) (lf 3195157))) (node (node (lf 10847144912192639614982) (lf 9297870667660967264284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 138005084799032) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 936845484885475376) (lf 3162439) (lf 3162439))) (node (node (lf 91277957943850287122169894) (lf 1116985077168799774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040681615) (lf 7822338331533634011208) (lf 16040681615) (lf 16040681615)) (node (lf 15906513073) (lf 936826793187459080) (lf 15906513073) (lf 15906513073)) (lf 3416479))) (node (node (node (lf 42334217805837) (lf 954857684640227372) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023607) (lf 1116992774421282870) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765570287955020955674) (lf 1130517865075179532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905708437736) (lf 7305703363693911605260) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12684861581) (lf 1116999922857476160) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 8265096202707324796972) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 891802896575283236) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 792723697592205334) (lf 3473695) (lf 3473695))) (node (node (lf 128104984289445) (lf 6641611578635998052380) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 8265060178308352278580) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 1130531063107223622) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539285) (lf 936857579513495608) (lf 3539285) (lf 3539285))) (node (node (lf 3288719405) (lf 7895990176750040891422) (lf 3288719405) (lf 3288719405)) (node (lf 15101206733) (lf 9150548943038434689100) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 882796790993436680) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 774704902311346204))))) (node (node (node (node (node (lf 286727) (lf 810737553593761820) (lf 286727) (lf 286727)) (node (lf 106114751783085) (lf 7527082316872943042590) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 9150548947436481200212) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867061) (lf 891809487940616200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 774704907278172292) (lf 1116987273641484332) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1405189058732695604) (lf 963875884648546368) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1810587) (lf 1071941932861472780) (lf 1810587) (lf 1810587)) (node (lf 8389566573) (lf 9002803818478277361676) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960982613777399822) (lf 963880284506996808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575601) (lf 9150593961442522431532) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 1071946881670430756) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 891809487940616214) (lf 3227941) (lf 3227941))) (node (node (lf 127555161366694) (lf 7895990175650529263644) (lf 127555161366694) (lf 127555161366694)) (node (lf 15772262603) (lf 9298122882434240004148) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1130537660177088582) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 7674737355146901635140) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 1134992876326379548) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 8265042151815214858270) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509764628) (lf 90170355646472) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641074869) (lf 936857579513495560) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671480967) (lf 1135002774548742190) (lf 10671480967) (lf 10671480967)) (node (lf 1466539) (lf 1135023665605214292) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1130512367651176462) (lf 8389369941) (lf 8389369941)) (node (lf 794689) (lf 747675606019391502) (lf 794689) (lf 794689))) (node (node (lf 352291) (lf 1117009263874179139) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 7527136368864564609070) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 1130538757541249062) (lf 15638241445) (lf 15638241445)) (node (lf 3506479) (lf 6494001601647080685604) (lf 3506479) (lf 3506479))) (node (node (lf 26941055082509) (lf 7527136358968959959068) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 9150539923744552026166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 1108013062084804712) (lf 15906676941) (lf 15906676941)) (node (lf 3228009) (lf 8707908146763358076998) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1543577607) (lf 107213927809068) (lf 1543577607) (lf 1543577607)) (node (lf 134702322573477) (lf 810742502201393196) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038151) (lf 138004547862536) (lf 14967038151) (lf 14967038151)) (node (lf 113038991888536552793096246) (lf 6493893502061884063756) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1225023082331226124) (lf 878307492667850806) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 8389107741) (lf 7084360466799689891884) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 107762541953044) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 9076545759876487626766) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 6346391615862070296604) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 9150539919346505515054) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 1130537658700693552) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935))) (node (node (lf 8707655931444491223180) (lf 9298113862040845713436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 9298077853035035983936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 882782497342062600) (lf 16040911023) (lf 16040911023)) (lf 3309941))) (node (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 918833291304992820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2040021) (lf 1130500272888872972) (lf 2040021) (lf 2040021)) (node (lf 8121147497) (lf 6493992581253686394892) (lf 8121147497) (lf 8121147497))) (node (node (lf 253979) (lf 954870336271843392) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 138001997414422) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 9076861011850404134926) (lf 3277079) (lf 3277079))) (node (node (lf 100616656707719) (lf 1008898685977493532) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 7896071253637961613364) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 1130517868833275972) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342663) (lf 8560172052492199690288) (lf 3342663) (lf 3342663))) (node (node (lf 131403519221927) (lf 7527046288075924013086) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074081079438) (lf 9150539933640156676168) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130857723101360) (lf 114354578161672) (lf 130857723101360) (lf 130857723101360)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 864776894858919964) (lf 1138821) (lf 1138821)) (node (lf 12953460911) (lf 9297969747952281223198) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 9150593984532266614870) (lf 14295916691) (lf 14295916691)) (node (lf 112434528969722038816768052) (lf 107756703383560) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7527046286980775231620) (lf 1135014320024813612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516139) (lf 918844286421270600) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1107970729880502284) (lf 1728715) (lf 1728715)) (node (lf 1139548161054572732) (lf 936825693676175372) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1302685) (lf 1135017065582231619) (lf 1302685) (lf 1302685)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 882796796832153638) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 891820483057057814) (lf 3162407) (lf 3162407))) (node (node (lf 7181033515) (lf 7084360458003596869660) (lf 7181033515) (lf 7181033515)) (node (lf 44535388921925) (lf 7527136373262611120182) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478765) (lf 1062963871671484496) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375457) (lf 9076689904751377694788) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 819744752982736926) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 9150503881753393463326) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 138000520839176) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618513108) (lf 1107994367903711240) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1006739465) (lf 864790095440904244) (lf 1006739465) (lf 1006739465)) (node (lf 2056363) (lf 1117015864165466208) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1130531059349127182) (lf 8389369885) (lf 8389369885)) (node (lf 8120967233) (lf 936826793187524622) (lf 8120967233) (lf 8120967233))) (node (node (lf 1400995) (lf 1117015860944044067) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 9150449847353957941294) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1130511270421233712) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 7231916400593078714404) (lf 3424565) (lf 3424565))) (node (node (lf 90671650296583557193433100) (lf 9150449837458353291292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 9298167919530025418806) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1099008061853302892) (lf 15906480301) (lf 15906480301)) (node (lf 3178861) (lf 8707908152260916215888) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617368583) (lf 109964250382408) (lf 2617368583) (lf 2617368583)) (node (lf 134152566751396) (lf 1008900885806055468) (lf 134152566751396) (lf 134152566751396)) (node (lf 14430150857) (lf 138005084798984) (lf 14430150857) (lf 14430150857)) (node (lf 136905775308983) (lf 9076437672385918910476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1543675923) (lf 1008913531129298998) (lf 1543675923) (lf 1543675923)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 138002668584980) (lf 778271) (lf 778271)) (node (lf 3293449) (lf 8560081961807954444302) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 7084261378811794538524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 9298122879135705120814) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 138001997414456) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 9002947946860493013028) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 16040730823) (lf 9298113881832055013440) (lf 16040730823) (lf 16040730823)) (node (lf 16040960209) (lf 1062926485121237000) (lf 16040960209) (lf 16040960209)) (lf 3277175))) (node (node (node (lf 1155085) (lf 864785690951942188) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 1135006073419169844) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040009) (lf 882782497342185484) (lf 2040009) (lf 2040009)) (node (lf 8121131065) (lf 9002749775282748817420) (lf 8121131065) (lf 8121131065))) (node (node (lf 1269899) (lf 1008911876090232867) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 9298059827641410191404) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 138004547862550) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 936838887815544852) (lf 3440925) (lf 3440925))) (node (node (lf 127005875364007) (lf 6715389547731715719196) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 7527172400960118521908) (lf 14027399367) (lf 14027399367)) (node (lf 15638257865) (lf 1130533261996294212) (lf 15638257865) (lf 15638257865)) (node (lf 3391821) (lf 9002902917461288992816) (lf 3391821) (lf 3391821))) (node (node (lf 8781505959783715651750) (lf 9150359766565317345310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 107756703105032) (lf 7986913395) (lf 7986913395)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 918841536836894748) (lf 1138823) (lf 1138823)) (node (lf 12953460905) (lf 9297978755151535980574) (lf 12953460905) (lf 12953460905)) (node (lf 8929188018558074372242) (lf 85221546491912) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320629) (lf 130849266139144) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3154239499) (lf 864786790463569966) (lf 3154239499) (lf 3154239499)) (node (lf 1548467) (lf 1135017068535447624) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131)) (node (lf 909407) (lf 8707800028486463782924) (lf 909407) (lf 909407))) (node (node (lf 1843359) (lf 1008918473160097859) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 9150395804158429397038) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 936839992360697894) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 1044943972181000214) (lf 3326247) (lf 3326247))) (node (node (lf 11745452171) (lf 9297969746852769595420) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 9150449851752004452406) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 1130537660848177232) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539297) (lf 9076734940747651481668) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 900827138461597726) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 9298113863140357341214) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 138001863180296) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298262528114529304756) (lf 1107999865461932040) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5435940873) (lf 1008905279020367907) (lf 5435940873) (lf 5435940873)) (node (lf 4362575925) (lf 6715398563727063498796) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130534357884059662) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 1107963581577740302) (lf 3195139) (lf 3195139))) (node (node (lf 10773348923200854310916) (lf 1135030259721961507) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 9150485876150976970798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1130517867491098672) (lf 7449944167) (lf 7449944167)) (node (lf 3211577) (lf 8707655926492527198244) (lf 3211577) (lf 3211577))) (node (node (lf 90673421238059478307602444) (lf 9150485866255372320796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 7896107289032050409536) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1130538762373087342) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162479) (lf 9076861061328427384936) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4765048839) (lf 123156577935456) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796967) (lf 864786797241565230) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843415) (lf 85221546557452) (lf 1843415) (lf 1843415)) (node (lf 1117028513516011702) (lf 936825693675880460) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 46732801187861) (lf 900825489529700416) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 9150404810258172526636) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 138004547862548) (lf 1826975) (lf 1826975)) (node (lf 3457297) (lf 1062927584633225230) (lf 3457297) (lf 3457297))) (node (node (lf 10846928735012479320070) (lf 7895918118056491204636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 7379517383576880857140) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 129752774836280) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 9076734924254977064998) (lf 3260741) (lf 3260741))) (node (node (lf 61026049810471) (lf 900812295054622750) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040730767) (lf 9150593972437638709312) (lf 16040730767) (lf 16040730767)) (node (lf 16040730801) (lf 747675606019325960) (lf 16040730801) (lf 16040730801)) (lf 3219847))) (node (node (node (lf 3020136461) (lf 918828887084392492) (lf 3020136461) (lf 3020136461)) (node (lf 1107989974220161190) (lf 954863187835650102) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 1130512367516958732) (lf 761931) (lf 761931)) (node (lf 16712130805) (lf 8560036924712169029644) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478164998020038606868) (lf 1116998268757737507) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 9150503889449974857772) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 792723704772952100) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1044949469739221012) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824421) (lf 8264916049926136627228) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012101) (lf 9298059832039456702516) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 936857584546742342) (lf 16712016073) (lf 16712016073)) (node (lf 3375445) (lf 891820483057057848) (lf 3375445) (lf 3375445))) (node (node (lf 8781505959233624260750) (lf 7379481342685233922078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 8265096220299510841420) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 792723697592205320) (lf 16443662515) (lf 16443662515)) (lf 711654507528044572)))) (node (node (node (node (lf 1335435) (lf 1008895937198424092) (lf 1335435) (lf 1335435)) (node (lf 3557187603) (lf 7896071241543333707806) (lf 3557187603) (lf 3557187603)) (node (lf 12544308438262509879364) (lf 10402037768) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028053) (lf 1044942872669356040) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603750411) (lf 1008901984982138926) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564851) (lf 1117004869049188428) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 137998239203342) (lf 6510321741) (lf 6510321741)) (node (lf 1024097) (lf 9076842996352382992396) (lf 1024097) (lf 1024097))) (node (node (lf 1843393) (lf 1135019264605519939) (lf 1843393) (lf 1843393)) (node (lf 46734412161093) (lf 8264961095818015064110) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (node (lf 3506477) (lf 1044949469739221014) (lf 3506477) (lf 3506477))) (node (node (lf 59926672416811) (lf 8264961085922410414108) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 8265060179407863906358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 1130533264412213352) (lf 15906726093) (lf 15906726093)) (node (lf 3309923) (lf 8560226107782356140102) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221798021) (lf 1116979577060089886) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 9150593953745941037086) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 138002668584968) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147479) (lf 1071986461069115400) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219405) (lf 1116991674574110772) (lf 5436219405) (lf 5436219405)) (node (lf 4094074909) (lf 7895990184446622285868) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 91269867290644) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 6494001589552452780046) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 1135043456478969976) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687899719) (lf 8265060175009817395246) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 1130533260654116912) (lf 7986864231) (lf 7986864231)) (node (lf 3359035) (lf 882795691481956388) (lf 3359035) (lf 3359035))) (node (node (lf 130304812884133) (lf 8265060165114212745244) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 7822338327135587500096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648378493627318318) (lf 76967290437640) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3482023))) (node (node (node (lf 4899020807) (lf 138549740724348) (lf 4899020807) (lf 4899020807)) (node (lf 65424767508519) (lf 1008901985317683246) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101239497) (lf 747682759690207244) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 792710503452557324) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 918839882200670272) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 96767425511446) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 8707745986390446866446) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120685952352403462) (lf 783718704608559132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 9150404814656219037748) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 138005219033144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 1071953475719856176) (lf 3211591) (lf 3211591))) (node (node (lf 91277957880799342247591950) (lf 1134999475678314526) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966907023) (lf 8265060189303468556360) (lf 14966907023) (lf 14966907023)) (node (lf 15638077617) (lf 1062927584632881160) (lf 15638077617) (lf 15638077617)) (lf 3441021))) (node (node (node (lf 112711552835723) (lf 1008900885470511148) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524816023605) (lf 1135007172930797622) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 1044920335097200652) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 7674638245168773726220) (lf 2072827) (lf 2072827))) (node (node (lf 990895282651873420) (lf 1135012670153392192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864796144030826654) (lf 9298113870836938735660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892515) (lf 936838892849070116) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 891802890870751254) (lf 3490079) (lf 3490079))) (node (node (lf 96768366002340) (lf 6715398554930970476572) (lf 96768366002340) (lf 96768366002340)) (node (lf 7181279307) (lf 9150503893848021368884) (lf 7181279307) (lf 7181279307)) (node (lf 9150634525732254580904) (lf 1062958374113345606) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359063) (lf 1044943972181000248) (lf 3359063) (lf 3359063))) (node (node (lf 4362477615) (lf 8264925058224903012382) (lf 4362477615) (lf 4362477615)) (node (lf 1712333) (lf 9298122895628379537484) (lf 1712333) (lf 1712333)) (node (lf 2007157) (lf 891803990382395400) (lf 2007157) (lf 2007157)) (lf 878296495806578716))))))
set_option maxRecDepth 524288 in
private def p29781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11741a850a58a9e0db4292857ea14704940248f1d8a8e3c72850c30d005e0caa84fc6951e9942762f98654a117421c2908283045e422c7a7823d1ddd422e2f9908aa11f421c18785db1e6619a48478f50a1371bb437c509983320aca84bc6c90faa1b942a7831706e20d442248f511e0242541308f40a12b153c18b837106a23c0402384352127038c848c0cf1ddd423e32f866f06063d3c14085230be608bc845c635083210bc845508d824a15240ae508b86563d0a844c7dd0f22136a843c02b1ddd42160e8815aa1071b443a387671e3142060f3902ea0cf419c38b505184ba19c411e86c320a141fe006801d0a5e10bc19c506ba0d6018283ec75d0faa41ee3648060a0f33fe43af50778f1a1c5283ac50f0acd41ce2b390719e1a41be75687a2a0db074c0ad506b8da21d1c3b38f0ca0c708f406e4341861e0d023b1d0630ec6038a7e8c3151fa1000e02380e300060182834c26520a1419e3a387ad0ac541961a9836b0ace144c7a14763a0961d8a831c54508760d12830d0430096417e3d5905d80c209d63c686ce84e709cc14f8274a0b7148c33d857e8e6b048c39a50598c5e089c3195051824a414282bc12504be057475a8568a0ab04940ad90539e0e0182828c53d00a60572827c125019e09740ae904d81c61c4c825c7b90dcd094e0a0824f84a60a5c1274ff780ba3fda824c6a7208f1a84558414b825600ec0a54639870a0f92319c63909e618ca3f0c7e10e3b1efc38e50458c0e18245e7406b87d60f8c03580aca08714ec2b35041831a078281fc53302a540f60338086a07701ec74b503985f209b281bc509004940d63a387ac826f1f543ae8f0c8063048c01881ad026d40ce03380ac8cb7019c04546578cae13ec32d5031825a156c0ba47338fa61cca0c9c1c5039a064c044501780ce0222790c0ef01d20222206c40d0bf91f0e3eb87c29e3b097c0ae4f1b8036142a78cc5491e1b0c3c1a14f0b861e015c1a247c58f721f12784c12d0aae142a783c7990d913c1626883e49ba702fc0608dd28e5b1f343964eff8aca3bae0ad8eb58f321e8a394c7d50e513ace3ae87d50d913ac61b3835b18751dee3e9877a9d5f142c34085f909310ca618683289d5b1f543ae4ea9824604da752c6811d493a9e186851306c20ca2752c5f509311cd611c8515006a04e2361c2830e1e1f5439a46298c5a1a3a048c4d502190236046800f012111de1fa80c6880b15dc20285ea874f18a430c850a87430e8423b83a68883110436186fa8d2312f434847058cfe1a3c34885f30a52142a35cc6cb00161ae435b44318a4a0cca003c515026d000605e8047009601142188f151d5a00041eb8f1a8003011c218804b0086012478180bb1e0e011475681e5205e3c5c00086731e15000602384310096010c0248f0301763c1c0228ead03ca40bc78b8537025a00040b8855b0d2a3c72000c0470862012c02180491e0602ec78380451d5a07948178f17017a3c5402f8007000205dc77f85151e3110c605d80bd00be011c0248045008610c47848eaf1e0a405c096855d205e05c478f81771e023c34339870507c23c82382cf1f0a6e145478680070002159c3d286b90e0a04e411c8eea8863011c02480451d4e10c4023804507a20f3c75a44318aba011c022804308623aa48178ea507a240c2752c431008604b42ae8ea902e205dc817805f008e0114003800107a23ac475285370a2a159c3d286b90e0a04dc0d685dd1d653aa6218855d008e011402181e51d52177c818ceb11d560c5c3358eb706de404622483509d53157402f80431d52058418b836f06a2117454a4ea981764042218c0bb1d5110ae2158431093140be096855102f605c2816c5370ad140ae32384e70acd40a611582b2a04f08f47a750259f7e270403d8978a0471ee439c4f198ace1e9435c8705026e06b42ee8f18a023011c0258045008604b42ae900502e6083480850218886126280fc315025600fc012501d881612621dbc52b076e0cca3e3c4b709311ede3ea87b68d7f1afc3e34cb5996e32d424c501b8e1a1e9280cc533007e0cda3acc78d0eb13a9e1e88ea68e1b1f5c38246c18d821c32036c0ef00d9405e75781e51e09404e259838507fa0efa577c69f15dd403e1e8900ea00f12bc2518b088def401c37b4ea9808e01147549012a02b0bd48015013808e012c78350119e0e3aa61e88ea8a01f0f3c0f9500d825a05d2805c2cb04220c22804c0ab03e5401e3f4878ea00b04b42ae8174a0070b2c18446df8dbe0372800c7b90dbd1ece3e687b29fff17cc3174ffd896a0b547fdc67f0d213fe63eb87529fef15740b9477f8fd21dfa7fac6ed0f211c6e3ee871a8d871b0c3c14ff384160c227f8c7590f1a1c2a7f7c2cb1fc53fb639787d30ddd3fae3a987d70f493fa60c881ee8fc71b1c3f14fe7854e07da7f2c12f02620aca7f1c19103913f8614c81ee9fbf19fc16c85b50d251b1636286d7018d3f763a586ed8fba1bb27edc319063612627ecc40908813f5e1118fd583220b441594fd381ca12bc07b4fd18a5e0ce27e7c7030f331f5438746b58d6a1e6427647258f7e1c92390c7e90e411f6e3ee87da9f9b1d247e5c7e90ded3f263f786ff8f2a1bfa3f3c7e90fcd3f1e16881c48d8f1b1c3794fc581ca01dc07c8fc3818e3f0637687dd0da93efe03b807915ed3ef62c582ad0931) (q (ReplayFast.packedGroup 6 0x5d4780810b1e56097402d8ebd009204947a4854f01c20d4c2bf817f0baa176c7a68f4b0a8607642c0865902b905d60858f2b1e8237e47a480710a9e0c5c070835306a210d485e83391e9e05d429fc0490a8e199478e433980e203841a98f490a9e042c291857f02fe17548548f4c82eb40447a8410b821601c47a4854f01c20d4c18b805d214d042e6fc8f4900e201747a0854f01c20d4c18b8351086a40447a88f0104c2011c0858f3302ea05ec84090a520b63d347a185db1e9e0c347a585ef0cca002629f80088217042c05a8ebc82173d24038805d2022427c7a840719bf2042c038800d003a3d1c07083531e920d647a1852508ce0ce2085c10b1bf10fae11e86650d850f9e3eb87b0821701c400e800d1e923d1c07083591e8614941a98339066e12dc777907f1e9e34047a0824f047a042c2ed8f4b0d161a1c3378b8c82173d1c03886e300b2422a038c0710cbe3d1c7a486790cf6042c6fc428787ce12241f5410b9e9e3d447a080e106a63d240258359210e3d0c2928eef047a042c79986c3050e3caa361c25f0d86103a143cf5121623d22085c303050e1cdc39c87d70f721b74389840f1e5602d405d812d1d7a042c73646bf8356145c1cd90c08d6f012c067826508764134846407180e237e2308c50d16e21b7c11e86e10d7e184232cc5bf0e2e1d1c3de410b862a00f40338339004a106421780cd204e0372038cf4702163cac7808f4901c20d647a18525062a3d04843854900ae0494187835320aa1c443eb86b70dba33fc19c803d1dde39b482780cf086a10ec0058f5100e2153432c902701b51e6e38b860f0e8e1f2236fc5231e9e14947a18b71006e1b7a371cf411e6603841a98f4906b205fc7a185250afe15347a886e31e01042e7a4855101c20d4c085817b0afe14947a183591bf1042e085908b1bf11cfe3f4873f0525042e7998f411e02042c7a886e31bf100262c086470f961f443eb87470f361ba4276800901c51b8e21d854501c20d4c7a48359210e3d0c18a85250dc60ce401e80bb1cd91b8e130842f19fe3d3c37185ef0cca1d1c3e8864682173ccc7a4855101c20d4c6fc83591e861494085857e99ff10642178eef1e9e1b7e06790628217340467f80bb021639b2070cf4901c21b7c02e805b1d7a37e40218f2b1e823c0405a8f3320a6150c2ea8f4ca0a70974092905302b91b7e07086df1e91421609290849e0f17cc3294b718a4a148c85d8f428ec71b443a3876706811b7e6fc8f471e022dc47a08043210e0ddc237845b08ca3d0c78390871e820c3c02185511dde033c36f8f51087609843b146df9dde3d0484786590eae3d3c3dc823d083a1b7a847ceef0cb23d3c28d841d0655196629185f30c6a18bc32c822305aa09225b8cf011bf23d1c8478f410086421c5b88f079e560184783905496e33d042a8905b1e9e3bbc127823d212619e422e8f5108762dc2849c66f16e9423e7808df91e82010c84380610d9e1e3438a90551e5601640bd908b9d7a02d4799505584ba4232070c0e11bf13fde0968ff69e3b103c2f78647215e1c5a394c31506711c3e394870e8e77148c2bf46e58faa1b92070cf491e821cec070417582f6176c85281748ebb09740ae473ba10e153c18b837120220d447a88f01086a011c13080610d921f54372909286870c5401e834282eb3d2c28b8f4281c33d1c070804b09c6421c8354173870a0fa2070c17502e603847a04173809201148478f2a81c3421c07080610d9e1e3438a86791ea2103c0b98f2a881f049478e4173881e3d1c84380610d921f54372854f20aa04b40b982552129103e07086791ea2103c39d8f2a881f05d4025875d081d41560ba80e102f63cac0928049217a421c03086cf0f1a1c540ae85470cf23d42829d08720a51cee024825f211642320bac0e10cf23d4439d81cf210e41540ba8f2aa0ab01242a3905482eb05d47a3854f218604b40b98255210e3c0402380610d921f54372909482eb038433c81748e77038486186791ea23d04799865f1e02011c130908700c21b3c3c6873b050a07fc2bb8a58a18715e4070509f87c2427a860c5810b2d422e38b87470ece422a85bc0cf01c542a680890a881c3038484bc0471e010386843806101c2425c7a3508f9d7a40be0f2902ea117012c78c5077a0ee1d92070c0e102eb3d4402581750ebb1d743ea86c92107421c3a9c04b00c105d62a28f0c81c305d42ed80e082eb3ccc0ba90b686870eec19b4175a10e420c7a080b51d7a03840258061025a012c187854d0da21d1c3b3875302ea07ac7a6854106851d4e367878d0e761b2c3eb8753061e0954847908a81c3038485b50bf89a6126285ec25d1e01038607090839e56012484190b8a0fb41f478c50bb883a3d3a070c0e1216f3d1c808c3170a9a0dc480840e1825a3d2c2a6804b01c205c485b90b9a10e018285bc1cf00961b443a387670f7a103c79980b51d7a07ac7a68581212315042df440fa1023d341d5c5411e1903860bd8f33016a02ec75e80e11cd9042e033812d062a00f419b8339004a0ee41d5840f021503860bd812d0a9a421c2f381eb01c205d2085c49909a6042c81981610cad0386025825502c23c04819810100c21b243ea86e52122038285ac04b1e1942ce1818284a163420484f50af8e8e1f42856c7d70f3613b2855c12d02e542a634a8f50a14f) (ReplayFast.packedGroup 6 0x3e7401790d780c21b243cc90c91e4943567a58f24a1a305547c28f2504e6097453944519c860d4c1b1835d1f3a3eb401e85250e52434402d84510f7d434e1e88ee6a1a3390c85285df1f3a0d8c7da50cf8aba05c2857ce4306a60d741ac90aea19b0d6c2b25079871a3c3483c8328a19700dc11c8138a193014c12e8736a18f108c3bd876aa18b14c40a850c384460be41384fe385a23f8a85ec527029d42ee38690b98f4a1592205c40b217d42ce25b87c8a1631d6c3608138a15f3ed47ce852509cd42a62a88527214f42ac0b881511bf2053a84fc53302a1425e299814ea12b06ec0a74709a0021c2275ac6730acd0f1e29e8eb487830f0424183c68fd3152402b81d30fd1184628986111e8d424e2b5838508fe0f8a847c1eb0aae40323e7c1eb0f9d42367e28f46a1170bcc18447418e3a1d02844c4e520e5421e1118248a10b191c3c487a8a1070664285507781a20092839c1d50b7d41b629d851320e5419626b810ca0c70e547535061870a0ef282bc4b50d151d76029875c9d6b3ad439c5055891e3c32829c5c90bcd413e28886710acd3d1e0198f46a09b0c2414b826c8a37146c195503f9fd60c9281ac5110ac940be26b82fb021940ae3d18562a04f3c3483785689e9709747a5501987d20e14802c06901113f7e2a686751e0d15ae1c283be8ad315ac27185688f6319ac3d84fd78cf610ca7e2cfeb1e9d3ad675a8f4e9f7b3d3c28980370f4a3fe41954739809e1ce27a8c53d02b53d3e28985649e9b15541a84f4b9e3241dc7a14f47872e3a9a3f4c7d31e311f7628886710ad51f5678c854903a21f4e3b3871702b51f460f387cf8aae05c23dcc47f0f711f3626886388f8315741a847bf8a9e0d423dcc48307c91ec629e90568f430d7c830479f85863f123cec53d0f611e5628785648f1b14f43e846e78a7a1b9a3c5c0490d851dce3418fbc89cf0c54273453f84be14fa3a7c05720a9001e09180068c5319fc31440f781ca03da081c0e70205041e07381068273048c09c40f981ca03e207dc0e501f503ce07280f281eb039407a4325861a0c92193c30d064d0cb6186832c8213039c084410581ce04120afc12502bd055e0928156868b0c3c1a2415b824a056a0acc12502b11c063a787008deb1d3c37a46d98e9e1b623a3c7950ee51cf63a3873c8da31d1c36847438f1a1d0a35ec78d0d791d963c687648ee31efc3b846d78f7e1b5a397c7d30e5d1d163ee87448d771f7435d476f8fba1dba2f8c7e90be11da63f487688e631fa439847898f721f3a1c1c7cd07051dd63e687748d671f5435945f18f8217c2276c7a109d91e1e3cf84ec8f0b1e74276447d8f1611f23b5c78908f91da63c2847c8e8b1e1c23e43838ed20e0a3a1c76b07050a4e3a282928e831d0c14946bb8e820a4a005c6bb00151ace359800a8d7b1af4005405180a20eaa7a1c05721193d06095903e881b1a0420640318a3200c278cc0571e31024607580908d2319fc34843b7862a0eda218c3150861034607680d08bfb1a042fe4171825a05c207fc0e901fd054e095815282a304ac0a8414d825605320a7c12b029d0cd618a833486770c5419d458b8d06162a347c67f0d1d1a3633f868c8d1719fc3454351862e0d4220bc31b082d0436075810c8d2719fc3494337862a0cda199c31506653cce02c902e9e5701748024f01862a406277fc4bd1fbd139e1d88336839b0a9c150826e82bb14f409284e702b9071e0e3829903993bbe24183e89dd717242f443438a560d0a6fcc2f91fad1bce37982930f2a1d1238bc7470e2d1f46092902d03a63baa3e4c38507851ec609281d31dfd1ba675a85648dcf19ac20784e79d6a159a247d06f0ac910e6247844a886f135c1f5c38507c501c66fc90971e8237e477786cf06a601c41b28f4306be3d1c7998f01019e0fac21a84491ea214e413080e30dce1ba43dc87470f521f4432384e70ac50fae367835300e237e41af8f471e823bbc1b28f431e021ec418a856106a214d42ac855d1ea209cc795818504c20fac82787c9086e10e4236846714f629dc24e84db083e3d263c887798fba1de2799c31500e219c43358f4f1ea241fc224855906a13c7601780609cdb04040904d019fba0c12367cdf900e23c74367843508923d447808f410cd6098468085391cd91eb609281d902b50cae186832a8d9f1b3c84b8df88d9f3d0436790b91bf11b3e6fc90970d9d1cde092815c8d9f1b3c3c687150da21d1c3d68f1d062e01c478087370eba3cac02e855d1e660d447a8853920c91d76092853d0eb93cce78e85590e6e1b443a387ad062e01c402e835120ca138c2b54f1d9e8e37e40258f1d0e8e1b448414f1d8ece01c475ec53b1e1939b63d687d1205534063a386d10dd2000a67fc02b00c12dc605280248faf095485947cb824a41b23e4cf41062e01c478087b106a215642ae8f5104e619ac1308a7c8f6301c402e907f1e5641447a74783887a11f43c187d30f111ce629e90848e6f19cc03846e38a261b8629b85648dbf42243bc46dd8a7641c2308cfeb20850f7e36890350ac90ce681a86d082eb1c5c27687470f41042e1ef849881c3014c827407182163cac7a08f491bf201c40708f51009219ec0ba8f4e81c33d2433c807181c201c20bac3eb1ddd03867a485211e96148c7a78f411e0219bc34386111ddd01c67a08df900e2))) (q (q (ReplayFast.packedGroup 6 0x53c09584f5004921d607680ef10ea21e40125147a28e0e641ca8c70a28f31ec1cd8d649f7301e443a436d892e121c1b68fb9066d0db61b68182a28303b4077812d004a45048a1cc83017631128a0c487092e0c541e2831707be06a428c8879228231c463a8039228631fc29d8357228b42ec0035143890e125c18a83c5035221e48a08c71072a174c63d514181d206a489f43df89ea0c5c18a80e907be06ac43c913f80f21ffa1efcc7118ea317428b814f02f2305c63f802f06ca012c29d83dea26b0a6c15681c9190615846328c870bca44d489ecc871906143c14d82ad0392319407682a301de317c0f781d3227206a462e812b203e0094638831718ea015c1ab879ca27303b4077886510c6009289ac5370a1e03b4077812d004a0c5418b8c7118ea0d5c2b287a31d5a44e489a913b8352317289cc0ef01da407c6388537025a44dc012831718ea0d5c85a8c16a26f03bc076901f18e2009c60b83650aca1eac13a8061016a012c62a83d118e944d618b8c7506ae1004439462989720b54314513380fa03e2898c161030d169e2bd8183025600940a2850a8b3f167c2d3850aa25f0b6c260911b1ff6184c894512d898e03942518744a2570c5418c83bca25316942ce850aa24f186c315850aa24b13ec2778634a24716ac1e2479789463e4236cc0c70db21e5a145c52f0e5206de04080fe836706dc14581b2a23b083488e443989a610e41f6417387fe05ca7c8c2c300ee03e2718cf911c620d647cf512186aa0d8c708511f8976187c88d511d82c207c288dc2db0d1d43fe26090fea2330ae40fd911883eb14c40a9416782ce05fa0f8c1f5054207c288cc18d0369445e2d583bca22b0584139511382c207340f751118a4e054a887c531029d44363058242a2170b3c7fd4109899e0bc43228108a1f33fdc14347dfa1f21f7a036c38b00d94426296814ea20f17e420b4fc9833a0902084c0df0d363f24084414d8a5a0532393c6ff0e4d44160b081eea20714c42968692a203164c2558688a1ff0b6c7fd50fd8af206221a7c34f050d43ee310868ea1f31dec21150f78b52168428550d585b2435287ac13b049143ce09d817ea1e3088c12650ef89120f0a876c52b0e51438e06f86431fb1438639986faa1ab12d4857477d8dea1df2869c29f0499434602c8024a15f16b47fd508f854e0712844c2a1038940863bd841e9e0701f47814fb785ea07ca7dac21d0e7d3c0e18f8f751e060e827d6cf03073d3dd615e84a500fa3d6606b80fa9e071dc43784ee782c207b2759c527029911de03d809d03fa041c23b8dff8dae1bf26f6ceb31bfe015c02a8dec9bff3acc6ff80531be13ace023804900963c0a721c0611d660d12066ce4321c2033477383e11f5a390c1eb8fb506ba3d640608f749eb33edc7738f331eb240840668e4307c241f47d65021819a3b9c8108e429f6f3b9c0668e431f6e408602590209f6f3b9c06690211c8643847218fb706be14ec86a506b80b2423a000c00100c140861f08fac8a37107428d44e78a660dcc27347cf80b21f3a140c25d05013eee39f871903693ee61e783c29f3b00f41dc83369f0b00ec0a74ee79f0a3ed406685d71dce3dd27c2d0d11c853d4e29990209dcf390c05a8ee69df71e0421e4ea1807a0cd2278c533007e0cea228c50109e218d2066c4511f6e3ee477d8f9d1ea6145429b8565019a3a8472180011c86033475080af1dce1e8c05e8f851f693e760668ea11c86000472180cd1d4202f40578fb51dce3e143d18efb1f7211447db85370aca3d3c28685111f3a3eec1b9842f204300fc3944f859d5a3bec7dc84511f6e14dc1e88f0d1f593c967f583289df7033475084511f6e390c1b38fb506be3bec7d64447888e408277dce43015e434a066c4511f6e390c066835306ce0d7c1b28fb51f5a3e7401e83b121be3c0419a850d0a5e3d4c20c8fbb005a3bec792823f019e1c263848138819b390c87184511f6e03347a98515215e3ee429b8e4307bf0f7c03040cda15e390c0668ee7008a01840668ee71f7211447db85370d9209d47c287b70f563dd48448564819b00ec8358fad062e04ac02d8067004a033477d90af1c860f441ed90ed1eea06ec32d903d01e212fc1de8f41045e3c94023806101b6400436650ed88a20f44875c1f90bc93e167218045007611447db8fb90d9209d43cc87ab1f0a3d64874c1d91ea1437e1b484e69f0b3ee42288fb70a6e06ec0bb814f0a1a14c47c285670ce23eea857d0e11c8541ae72190e120d6390a82ac53720a9114672184511eea03047da80bb1d4243947ce802f21be0f447d690af20d73ee42a0804b20d5439e09b8702a1cb14941ba84e7807a139a871c0471e4942a60bc90a882170f6c08547cb8a861f2a86fd0df1dcd43860158efaa1bf11447ba80b51c85437628f8328a1b7150486cc3591e19435e3688060a1ab41ac7214387870e162a864c22304e111462288ea11c86177c05e8fb48e131c2406e44518bbe1142857ce43215e0d6401e8f9c88a33ee47218fb508a205f40bd8f531f0a3d64016854321aa0d4c1b18f9d007a14943948efb08323c940678239219203748008712a1ab3ee4228817b1eb2150c721804902fa3d4c01690d71f0911467da8e4308a23d6479990d088a3390c22890d1816e3b9a228cfb90a86390c0248f8508a2434486a8fad06da) (ReplayFast.packedGroup 6 0xf8a09bc61f0d1d048e27c85b6806304dc0d38d3d18ca09dc696803f185a009c0188123017a34d2091cd3919ee30b41ba8d3106be0cb2018c03f18ca330c6168013002a048c1ba80311a6215442a68d091a921adc66f412386ee319469e8cf7035a330c14d82ad0392125c24382a9078634d42188399085e3514128823f159100c62928cf71a7a00c4381851902460dd469885d3061e34f424b848d090e124c3b98d410a1616042a081aa86eb0f440578c9c865b0dd40184277834e319469e813705360ab40e48497090e0c7428b839b078a0cb40d68cf7185a009c3d7827706521d6c3688c2d004e000213bc2ad05460aa41b2835906c634e46988d351d660f3c80883d102f2403c6a08d4904ee32746948d0903b2097c58d47af985a0a6c15481410f6a0d941ac8d391a62153c3d7824c8f6b08bc661802706521d5c800807701b6033c66f4707808e337a196c487092e0c741e281a718ca34f41cd813705360ab40e48707185a0cb4564814114991ebe1a9905a865b330c0748973065a035c5738af106ca0d642298d390f7e34c2383c31d008204da0d3c1a7188a069c05d8c82834f1c1c60b81a70eb302fc61e41a78e0e069c60b83d70162306a383c0bb034e1d6406083d718f51afe1cd83650651196605a8ca886eb1c2c13a8000865b03a44b980d708ca2bc20d5c5ed0d69069e0d58137004e069c1ba832d0352146475487030f6e31240e785810b7e150415682a3182e30e405f900f18790dd615681cf054631242c08c17017e1afc61e87af201e1edc8488c38865b30d401f8c26834f06ac09b802706ea069c19685191d521c0c3db82ad0546073c06080bb18f6321c80785810b7e150463a4375855a0a8c0d581f3039e03b4077901f018202ec63d8c8706ea403c2c08c750a82012c2df8f0d0eca1eea1bacc7106b20dd21efc3d11b250dd66388c7506c60f4463d432d817631720d5c1ab01de03ac058832d015a306a196c0bb03570a6c15681c9026e06ac19681a7090e123424b84930ee6009c62e8c170a323aa4381879906ea0f7c62f80490f950f7e2c08c5d0a32009c75487070f66165c38687a50e061b940918013002a0f7c63f85510cb231c48a3830d0f6a1ad42f685750a151ed62a08c7507a21d6605a8c548cb331ac62e81230026005414d82a90a4a315c124850b047217b44348ab50b7a1ad21efc5370aca0d4c1af8c750f823cac62b8c5b086a095402390b686eb0a6c15681c901de03ac89d8a44835706ac196cc87017631220d5c487092e03bc076901f078a04dc14d82ad0392160419681ab18e2305c28b837518be05c42ae855118ea31fc1ac804b20a906ae0d5865907362932196c0ef01da407c013814107be0cb432cc0bb18690ce619c80008b4f1124138432d835603a41cd85170d7e2aec4b98ac90f6a074c3ac8329065a035c65f8c1f02f20d9466843df8b0203bc076901f004e31c460b851706ea317c0bc8c7f06ca14dc89b879518f61e947fc906286eb074c2a1804906db19640ad413785360ab40e4849701da0a8c24380ef026e0db40958133203e169c3ea8025078a0c5c1ba914303560f7c6438c7118ea317c89e81ef03a631fc2bd8c1706b2226a1bac29b055a07241b680ef01da04ac0128487092e407c1e280e910ea1ffc1ba807919050dd614d82ad0392121c24b80ef01da0db480f83c5025600943ea8133026e0a8c1ef81ef06e90db609b829b055a072407682a3090e03bc1b68d21034e21d468781ef025a00948a19139190e44d463f8ffb111e1a5434e8687191e222433a8c8aa27303a489f4d0f834e0dd689c8375092e03b424680ef1a1e04b4012831707d944ee0ea80ad18a9069e0d3913b190534861b6813705360ab40e4849701da0a8c24380ef078a0c54012812d03de0dd46879139034e452c64141a7834e06ac6824d0f9a1e07540e88d209a1f125c24684870926325c0e98cb486eb03bc07580ac86db04dc14d82ad0392125c07682a3090e03bc0758d3d18ca350467b8375035a0f1418a8025025a07bc684913903b202b464e413785360ab40e4849701da121c07781371a7a31943ea8cf7035a0dd41e183c5062a009409684f71a1221141b680311a621c0c2a480570f32056c075882d07ae027464e437599ee06b407680ef10ea0e641cd8d351a5a0c54012812d09ee0cdc1ba818310891f566328d3d05360ab40e4849701da03a424380ef0256407c01283c51a5a0e6c43c8077102d04de14d82ad0392125c07682a3090e03bc8a09143026e07b48a4812b203e00941e283171a1e317c62a8c7118ea013c3ea8359182d343e0d58d0f22714526151829b055a07248a0813703da450c24b80ed090e03bc8a581ab229244e40128315078a343e43a839b1a1e0744650514b98be315462e81d1035244e28a4c29b055a07248a181ab22920ffc07481ab0ff601e443a514985360ab40e49143026e450442284f7092e123424383c307ca21d41b691468b4f03b40779148826f450c14d82ad0392450424b848707ae0f0c1f083d701da03bc2d381ab10ea451c1cc8315203e345c6bb802500e2152402b84f700620cdc3818353026d169e1eb80ed01de452c62e81a910ea451c18a80250a1213dc27f8505108a169c19b514b87c231d41eb8c7b01da03bc095901f004a31c48a3835510a224142bd837aa293)) (q (ReplayFast.packedGroup 6 0x294c6988d41009632c424b848d02f60f8a658c7b520a932a6046819b1961294e01880e90182294c025853b1952364c1da817b011a009c01d819b1a0e32c68738006995314ec01880e91952320c790808d004e00f401d819b19f614548a24ca98a76012c83886e294a700c40748d831aee0ed40bd8a53011a009c01d8d61033633f4371901b000d320e1da83bb1ac931d61c68c458a260ca2526cd3906ca34b23e9c1d919390da61b483af1e011c2633c857e84a300ec12845a7807e0142207c55d1fee01742d3835084a314b40e0814e83d3035c411417b876a3c82028c1bd221100c60f48d8f006201441bc8d9c80a3311401881e91b1e01441b78d7e80a314ec02580511ada00bc018835320f6012c02882511ad901460f48d8f06e600c60f48d8f006200340288d6d081e05ec658805b1afe3114676835f1b3a4394292907f19061ca466a8daf0fa600a420c80cf1a0a147411f87088fa71494872829b055231d4156829b055205f40e4824d1e81103e018840f00b205ec658440f9a3a1f4c207417b988a01446b681e91b1e294c0bd405180a2103e0f487731b1d01466228031149a347402e8d7f00b232c401781e91b1e103c02180610d923ab402885d71b55293620787d382aa07a46c780eb01d20a8c15484e10242355c1368ced04ba085c539440f988a0d941ac8d9d1afe00c402d8cb103d2363c2ef80b51a7905ee0578c82806303bc0bd8d9d188a103c0188c8301d629346bf853b06be012c0578cb1015a073c0f28f0d0fa63472526cc45081e320c0f48d8f07a202bc65847598a5e1d62207c17b1b3a07a46c780e901d6294c6b68513081e35fc1e78dab149a009c622836519520ca41c6808d13ae138410a8120995314dc0f48d8f14a63f146b64a4d82f636740f48d8f081e35fc1e78dab0a6e0c5c5298d6d0a2603b407480ef010e31ac01283d1033634740958cb11a0a013c0ec80391499103e0bd8d9d03d2363c5298d6d0a2603a4077840f195234841c68d49010e066c0dd8d05007243743ad86c11d51352665481e91b1e294c6b68513004e0ca4622875b0096435a690c53b03d2363c5298d6d0a2603a40778089011a009c01d819b188a34140258ea904a21c0a529c03d14a532a61af8c4494a70ec4790440f82f636740f48d8f13ae0ec46b6835703d2363c4eb83b11ada0e340bd8d9d188a144c29d802f081e0ca24ebc2ad053603a40778089011a00ec0e2440f80961d44128cead21b105ee62281e91b1e34848728d6d01d605ec2078d1d009209446bf83590a923c644eb87670e2e056c0e7809d206632c2128cd1d03d2363c15680ed05360a8c15480ef062e0f441e7854f196236ac0fb81d91092009401d905b1a0a33546d78251047e294a207c17b03d2363c15682a30aa205c420785df201d103e0bd812d03d2363c69090e51ada35fc6548359055a03b414d80e901de213c012803b038a0ffc046417b83d2363c69090e51ada05ec69e8cd5081e341428f8d5721961c0c75680b519620f441eb8d7f1b56012c86d440f83d2363c8728d6d005e03b4077812b007605e40128d1d062e01246bf835920f905ee0f48d8f21ca35b40bd817d1a3a34146ab80491a921c0c385879904ea103c6d9802f00c20d648088d7e9a93147c8658cd49a4300c40f485df1b1d32a624b848d1e6642041f64c8b885e18d2635c0ed01de04b402e802483d3322c63581e8949b293475441e9995234f41f781e900b234746bf8c4506ba33b47a58d5683d3125c24680ef01d602b40f483e298d731ac64183ef195234f468780ef01d6016c10480ac9a1f125c074848701de0234043803d077932a60608c449917311405b8cb098eb09340a84c7188ca13c2635c0bd18893196267810698bf15641a84c5b95121a945574c5580ba433a60bcc55182e02bc0598c3c982f305c05b8c7a98ab306c62a80bd1951315e07480eb02411eee2ec83e28503319414080b1016a305a140cc65034e343c60b8c550f76016c02c8c7518be316c635874f0e261c54811827518d6010c07480eb09c204841808c57050200ac11e806119160d4c1ac907f18e1343e63280bb017e1dcc61e4c6598ca30b405e87731a69337e18b83e28c9f193c1384cd18b9207ba65fc2ad054603bc07580ad07c207ba649c6130bf9323e60086a51785321e7958c7f85460aa4808827098bb0f44656475986e61d6255dc54f07d929367e7815a918f097c18188c6911330e41ab8c3490eb21d41b283671ac921d661e8361186921a6022804719251d662178332834f069c3ac87730f751f5628085b6867300a419c47bb818202ec63d47598ee6069c3ac8c168ee70a6c07482a301d60dd62708309024100060148000865b161c78441a7834e34e4632832d185a0d9c1af8d3506ea34c2196c1a71a720cb40138c65185a00043b98d288f6b144c28a8d2d007e33da3b9c2750f561b2c3868ff90ee634b42898f471a6a3ad429b853b1a820f3c6984773807e33dc39a8cc2865b0cb40d3803101de03b43da877300491ed60d38c65055a0a6c09581c3025604b407481830f5f211403b87f88ee734e428c8d2d062e34c42898c65006630b469486730f411ade07680ef0a0e40da28cc52b06e60ebc19b432d98ca34d405e8c2c84ef0d8484641ab86f624120d3c0310bb200c424b848d0b9a350434a8d492022) (ReplayFast.packedGroup 6 0x1c32383c4b30e0d146e01b851a986b0b14880487589ae21d2618c31718d530b601f90969853130488d47c180ba1f02613c03f1e81308e2569132983f12b468091329837058481c4b578c9219342cf4a59870a0ff41f44a4d85720804182428b866612fc145488989523e42246c4ad091921d617e80ab0219110622081048193041c6ff80c890d3083c7f083088fa70be477347bb85f609b23dac6210d191dce15382970276071239ac1ef03e6019c868470d895e03e2385c2a1052a084c384c5af03911c1e1c283fd07851ba602c90308dcb115c5db46cf897e03fa2dac5b50d211b067e5851f8f1e136a28ac3ff0f91123603c80f887bf0b7c0fd818d060a0a4c1e3c25703b50dd60248f5083d712dc1c2840a82f71534384415b8892195a09cc23f027100e6374815a805b09740ae4007800e00e41a9802d06d630d41b88c41062e07ac6358281183e00ec613817b18920dd4371417b800e0a040168317007207ac635803106a60dac61a83711882144c0138c1f0076309c0bd8c4d0a52161c78485f318a214e47a783758f4a1c3428a41eb86d630d41b88c410a2630b41a98c29078e306c1f08c2906a630b4624879d00a6308a071c2711e5500e601c8007050200c41a1802d01c631043b9887481c70a040718281001a00ec3df85d9202231446138c1f18460a6c1548c3d186231fc124826104720fdc22b8b5c8073001c140802d00620a6c15480391882308c0f5805b202232fc62886c1186231fc6138c1f04920f7a0f5c773092e12342e683e88073001c0188281068630d401680390a26003428f87a50dc6159462485391e9a112462840398502038c018402d853603a415180eb06ea001c016803900620a041a18889186a144c61c853b092e123461e90cd0f463ab41f183e51e3207ac614451f8e1a00ec60f8c270a2b1cd461840398a2a001c620402d8a2a001c01882811872310401c802d06f500e629d800705020d4c1b98039186905ee28d823f216100e62898031076a03a40bd808d0076066c61390bb0072147c75445158062173428a40e381d203bc04380458b5e0222003c031092e123400380450b9a1eea022c0070062125c2468045034e016c2e680e307d1011618b804518d61b3c02d8cbe8d9f00c400385cd092e12341f48031008a05ea360c17904a107ae07780eb03d601640564659803a3c6a071c0310bb2001a022c007006200340d3803d008a34b407183630bb234d2071c00d034e0114661803b19ee00f469680271a521c1c32c905d0e1501160188007008a038c28ac497091a1eea071c0070b9a00c2022c00d000e00c424b848d008a05542ec85cd197e0fa2022c007001a0ab415180e3008a403c6434045808a001c00681a70076145232cc51f21951456006829b055240441b8824918fe030466680711b3233a46a883df847209845ab40e3800e00c42ec80c11a2d0116003800d034e00ec022836300621764666805f06c60d4c3df843500e2404428f8d9919d2033c6a890cb04c21c0c37280e2808b00340d3803d018202d428a8d64800f00c4140800706a60d0c526804506be0d9443a87b51ac10116003828100620d4c1a18a4d1ad20d641ef8d7a800f001c1408d39008a0f7e06080b518ba362a022c0311af60114681803b07bd011602580451ad200bc01880e90a3e030405a8d8b195a0ed41eb808d1b42066c2a090e71d510f7e060817b1b150116018802d807a0eec7904007850200c407480ef008a1b040038027005e00b40158c83198e023c32c81c10d9d001e3608045193a0a0402286c1000e0c5c1ef8c6b007a359469687b5816a14561e88ca087bf0a0402286c1000e0f7c01880ed01de1ed480f865900e2364c69a8d170a2a124a3daccbf1a5a02d465046598a56437a1efc0311906003479040078d8201141408031000e003402d817b0cb1001e3608045193a001c28986c1008a0a0415682a303de0f7c6848d351a821ed401d818306de0f443e98a588f6b05ec01843df997e02d464b83df092701243ce40078d82011418b828118d600ec64e8007055a0a8c69a83d10f69001e64e831718d600ec01880e9016a124c3d287ab1ff21c3413a8c9500c20234434819b07a2001c0384c9d87c20f3c32cc6591a691ed60f9818918a9124e37183df892e1234243849307be32d2360c04505021b043da803d006203a406080b71a5a32741f08d410a6e3d3c3d28ff90e1a32c4654808c994b144c529c53d0ac91ed636082810f6a00c407480ef0182021c6548ff119611ed679082808d8301141408031005e00ac663836b06850116140803114a61ed40228027005e00b401586c10776331a360c0e901de023c0e08cbc808b00c407480ef008a0304044817b010e32540cd81c10eb61b043674c95871a311464140458062003464a8cd5071a01147fc8c450182320a64ac03b001a066c022870d000e02d40608c9507ae1b3a022c0450ebe02d40608ebd194a0f5c6bb404581de03ac0258049008a344c65281eb01593356074808c8f6b1ed46984cb1871a0ed41dd8d351d4e34b2654c031033607040038cf68f6b012c01880e901de1ed4013802f01120eec69647b5806203a407787b5011205ec043838d077634d40cd81c11a5a3a9c67b875b0d831b0400347b58a7603a401d8cf7195200f469687b50a7641e2529c2810062)))) (q (q (q (ReplayFast.packedGroup 6 0x62c124829f044607cc0fb820d0bba43e2131c2e516a2098c88c8eb58e3a1bf265ac9ed0d9e2b02131cb510d9e28fa12dc1dd05aa096c13182011a923584441887f12ee1a9431490a7196a2c1c855858d0de21dc42378cd49aa3024c6324ca1831a3282131d07904c534d62e49008996b0b54346861b0c56170c65a857121b9340616a90a684c7096c0ee86a504c60b548538629131226fc4bb89cf138a01ec3da858d08de44644da871f0f0b0fcc82e426385aa429c314826321561bac378871d0ee21e143da858d08de335403b90e9168a2cfc8488b3499ab2bd457e8aeb192f01e4848478581ca0b541728b51160e3efc0c681af1e8e1cfa2e5c9ed111228ca131c2bb057225da12dc25b03f2077416a867f0d4216b42da868d219642ec30d862b10b2215c2e1878504c5096e0ee825b0b3716b43da425b83ba19fc12d906d03ba0b5412d8223049204ec126862b0c3619fc8664599a1361b3a272c59b09ca166212dc1dd05aa33540ee82d505ca367435285b5139e300415d8d0083bb0b943508939127a077407482d3192e2c2415c820121de448c2e58223187a092431286170266096c5a982f919621a0c27c8d5084b7063412d8719035d172e35081dd192e2c2410082d321de448c49e893905ca2ebc823907b0af23ad4106810f148234d438c85ca9a6b133c7e58d349d6b2ebc584820105720b945a9818d021e290407386cf013a439a69ac10501be11746084c95844637e417c86831961077683c81dc8b97172c30b8cb50b1a32540d945cb849e0934099822703660f7e2c68cb483bb1a844e88c97161201dc100913305760b945a9818d03ba088c12d86eb0e3222240d785cb1815096e7e587210d9e419452041dd8d4244cc17289d1192e2d4c5848201057603945d7825b03ba290469a86cf013a3ad212dcb09031a274410082bb05ca44f20eec9d11612063410082bb052a44fc0ee8c0b0c4e093a0eecb09031a274410082bb01ca0b9444486eb0dda1b1c390877f0e7e1d2c1ef90b10126095c12c825b0122077460886971fb144fe03b8133035e1c7c23386c71112302a89ec07701ca44f40d781330492093c10d86270e7e302c3758888a27b039438c871f0e7e1b1c10d8889049a189c605513b8aa6197289cc63b226f16e434d4c978d4244cc64b8ab0a26b04ec10981c6a2671a84891c6a51829446e310910f85aa0932880c621185143be037807b01fe12fc60150e980ee0b5431487b5214e42ac2c68f1aa1cf42dc75aceb50df941ee3128143049d172e313907a869f172c0128b71069d437686e9126a1bf0a7c12450dd833235a286dc5ad21fd43660878a40a1af3f6c38250d182820922680cd01091934d669a8baf13a22d4c5848a410576063485b50cf82c21eea866c12101d61eec17d82b304e2156c0ca865902e1432e0ff8d051a922d4c85dc2d519ab084c09d85ad19a942de04e8102a1630c1452682bb12ed42ae15d8d21091a222457a50a78b561a4284bc2bb09191e1617e812087070e0c3c2509594be02744ed509187e60c7c1d0508d8b920ffc2f4417389ae17240b950838f760482840c5790bc541f60d7907b8266093a0b9c0ab02e541e643a8120a0e311fc877506d98ae37e2832c2fb0f7605540ed809320c9040e0738fcb0e42040c39f505d863e1d1c1d04d2d8d3a2c1a367c4cf1a59021604286cea0ab256404e8988a073089c1244fd580de3f52362c6c50df940de2bc8218a03f27b465e8958a0372b0465e89889d533aa456a4d83814e360a6c5c6251b15325e2bc8c969fe30bb40834fe1821e28827eac2d30d9d2dc60548b7081db03b41128fd49f9f076c148826a9f8b076c0aa826c9ea31be438d86bb1e9706bc7a3c21b1e8304cc1244cfb813a0bb467d4f1ba2323b9e38e86f09d6b1bfc392874907bd3aa665e899e9b3b36745574dff828e405a6d9d033001a196a6d7c62f049936ae39086ea9b4315ec64b4d9d84fa29ea681c4b71a05364e2bd8d8f841a44c2040c2d3187a03fc1248081221d362e168824c9b07028c0124d7f80de1c326bdc4a70d1135de11385fc9adb21fc441850a9ad30e242c5426383220b447f481f31fc60714096806700b2275c09d8147214e3f5427e82250049040e0ed8263020535963758fcb020d35861008a4e9aaf07bc69c81f29a1f121c24b8d0f078535467f29083056535260ff82011581350601d90bc9a7b00ec81e4d3585c234d269cc059215534d616f8b1e9a63089c1594d2d813a041a694c0df020534864e2848d17ed34765a8809d147d345e25d80fe99bf0c6466f4d13953a12344b34d099f9a0c12683c03d067534160ff8a5e8bf317e42854d03865e0ef267ec593194133ee266810699db0b8c0834ce9842604ec66ac7730491333601d9094998f037c2668104998705940c04cbf8286062265ec4af1f2132d610685c30bc532c62858ca9195b05bc1374ca98c9219342854ca180f606d264ec5c10b8a142a64bc213190532560998188990f10042f44c838276062263fc4d307d131ae20085e08b87170c2e3850a88ef0bb423b486985ea21a262ec53d0f2918461ad8610989b0d5c836428b8a5e0a2a28ec4c51fb104e628e81389893012c86c4c41897a448a61ec2d3049930e602490e887070c441c1474386221d0a611c2c3184529662688a588f6b0b543da470d858e) (ReplayFast.packedGroup 6 0x99e07a8266871f40cc006903c84cf1c240ee8bd9165a2b841628cbd03fa063403b86f10e3a06d42c685ff15c22cb40fe818d02062f0c47888f50d3a2f5c3128617193a0ffc12bc5e7206e1782081c2c5186a1f8467e40f5822a040c07a82670c5a0b2438490a704ae0c2410b8967214e0bbc2e586eb1f961b3c4ed425785de06340fe825712b241544df86cf00f61bf436b8725018e076c4b383f302aa085c0c3857b1369095e179808d05de06340fe80e5058601dc1c7841b0b961bac39081db22a6284c12b873e8b970b0c4448d2088370394177809d1426172c37590950e7e085c12c8e5e84cf03d4315861b0c5a18845a2898911121bac7e589ff05e2133c0828c650de21dc43bf84a900ee0b2438490a7011a099c18482172129099e2678b5105420bcc58f864121c62d2c133838f04ba297c10b8e7119363a221c7c3071cf1099e26990a7167e228c44f8c9d012607e405c82670b1a3fec241877284cf0e841d1831f06fa2cd42008c7e81eb1c244bb82c9214e023438482c9214e2bd403c862d15fa12a456089ed05da02740728621160e186c26786cf0df21bf437d86ff0dda1b5c39987ef091a03d414486b9042e0c2414f82f304922b5427886410d36099c0e980c71cf60e3c20d4267960e2b54320807904ce19cc68e8d2d0dd205e474f4d2d80f239cc73b857b15d534767278e451937156c32a46b98e12293a081c11502050f1e36387ee82831ae4030410382060b2410b908b0206085c83682c90bfe0c2438482171a3a3aa417782c9053e34b464d8249031a07f417782170e1204cc0a0903d1e822744520914d01ca0b0c36783c71cf13d0610b8f4103fa25648a580e5219a39e27a0c2c5031a07f417790b70dd61c6465e81b119fa1a742c689bf139e0ffc8434c9b8592085c14f8f411935347604e8a4113da452c80f82c503fa0634378871d036a33f42c68a2d0d3a0ffc68e90878af217aa64dc7091d520bbc8438d2d03fa063464d8ec9219a274452082c3078e1b3a866c18d03fa0bbc16283c70d9e452c80f90079dce06ba1e3c6f90dfa1aec39283c69a5b1c24584897713da401c65a82c70df21f6c3448d2d0b1a15e42f185b9021211745805087813a453c0fe89eca0db0b242ff870916a6227c4518ac120361bd43f28309186a0bcc59f90ef07fe0e1404990cc9d9b1bd47664103822a41b41649087020543be4ff82f121dd45661778ab1149e259c4ed85998b3232f28a6cb0900ee27428a5c9ed00ee2562081c709229642548a68ea905ce2ac4527896713b60b140c68103197945461ff83e90b8a142c2cf852f0779453658f82eb21dd433658f82eb219943be5a989ff2036426c63250cd8e122d4c58f89ff2036133c3758fcb020a1a7406f8b511696189430b8c9d18fd41b608a906d0a621c240a7800f001a00ec8a68247219a4172836d06d0e1214c40a7803b185a04cc313914b21de16348a88b5313122b0480d80770de21c740d950efa29617fc8779151a29e45447545157817a376a754cbaf1d52284c8aac6eb05de454e7e586cea2a30b9c5588a4f12ce276c55182c711120634081c1030dd5453e82a809d1482407c4f682c70de201dc0c6871d035d453617b80ad060e4532836d06d156145368a58a4f12ce4254723c0771c8d43be5a98ac120361bd43f28c3521de2cfa8a5ca5f03fa293a899c58d21fd42ee2ad867c8883102426684408e1344cc85d8708a29340cc0069016a28b1ecc3d3441b88361d12682cd05151144ce89990f8a27f0bd4184513385a244fc10891330611450e2d69089a1120c2289fc2d1227e0bd41038308a27f045489f514185a218ac2d9868ca27f08544ed913f05a20c241798a7aa27f1c241748a5f0d9e133c37f87ef10ae216416885ad0b36429c18490ff0d1a442c55782a10c3618ac23f84830c8207140e4869b028e16e480b8772a1a716b42f14abba1a60c2207ac07901e91dce2f1858b1576142a384c773053e0b4487a8708a27b0b1c24647098e12362c3b982f515111c263b9870922670b4414f90f4a1f3362c54443918722107a384cd8b0e122a227e9c2c71fa543be1ff83c09ce701e418f8e72a1d31a745a847098ee60a7c16890f50e11439e2d78d9d87fe179a689d0f71ad2142a384c77305ee085416e82a11b3a0b4452f89db0d9e1be4376811912ce0b1c3868d1300de1c2286fc2d10109437605581f6a1972eb431f8ba89c4f0d5c713506d8d3a2aba766c7e50d11011602281c28ee7362c8368ecd21962a2409d88f111ea0b441248189044e1dcc2a890f6a19b05c42ad8270a19741b48798d8b15123b3683682d1061137666ec8e47017a3b32858c47f09060fb26e1cdd91b8602cc70450ab882e1262836c21520d941ee06f845d17a141b66c582131511360e26b8d830219419634e8bd6a0bb088c1364d9d9b3a2ac2823c0930b9207ca804d0e104d5367609d8d8b17b2084416890df0611362e18081dc9a6b08240c88c9585fa34d212dc2231b1637e43408c9483bb077412d8d9d04021a9461490ff0c4216b45834f47812605540f84d9d84b6077416a84c101fe01bc08786a5185243fc310861b0c5616342d6859d160e24d44988a3f0a16098c2e18b07057201bc1728f47149a3efc6ce8251210d3efe10681650ae2061a7a3c58d0e921d2c7e5871b18ca06cc0da80930266)) (q (ReplayFast.packedGroup 6 0x58417c8fe8882b10542fe4ee789963b9a84fd09f135943ee2f583d70bc5099e2bc82130b5e099a2dac2d90b6943e67ee8ecca1df04f40c44597a28a165a874c3b51271393e7278b8a87670ecc49e4137897204da121c0d70485438e2d58d50a1c316ac34550cd84f209f45c450cb84fe2eb20f6c1ed0dd5310618a83190e1231022d8c4bd0b610f1e1e3869a9fe70bd47f945b18b62187434550bb87fe178285bc16904e542ce2a7850aa13f1a944e75099897a16ac28a4c7f897a16ac1c28c7ea12b1a945c4507d8c3e1a2a3a0c23904661d027ddc2bd1f7541562f991250ca9411e30b9055208d08de11b81ae9f9b3f34663506d85e2133c10582f502c241b437f87ef06120a5c14c826f227207ba83dcfcb0c2d41b610586170126407e80f87d2a0ab0a64739503783de407e1538c1aa03b083464a501b8c163f862338bca9f930b7c5264fbf8dd61bbc39f872f1f9106760ce873e9f771bac378873f0e3a3e161488231035d07b639f818b192905b60b681ec9ea300ec2938150881b08ac30a840c851f411c30b41f385e21bac7e581f283c7132c34d41df83c60a3c0ef4f4b8a4e071a6cec0d7221935462e48d9c83e717246a881f29d9b0afc25480d701ed331e1748cc69cef00fc84f47418e8206ba120c6ef0e5e0902134c0df099a09a487081049ce7083c89f459985de1662727c6a116d1090e7f682428c47188c2854c65895e0b1c766870c987b07240e2803b218930d600f801301112dc601d82488e6b432c3208645181d0f7e84d8c2283bb3a3c70980af1da903d615c81b481032dc439a83df03ba23c447a808101ea43fc614861b1f7e44a25b8c3df21f11cd61ef8e728e13008400a80868c5b133c17881048c4b0b5431684b90d25185e1788c6487bf03d417a808105aa083c1844253880215bc1a4837a848f1bac65e41b7989e1a1c623419785be0c12040c1970102077407a820d151106962938523049d065e07a820f010102ae05585c903e10206727808101ea077454482231835020672783df1c9e07745ca8e77021e2884174870915c2065c1538131010203d426781b7034a172447a81ef048e15b485d424784a6355a0d2c225044e0a9c10d8131048e06920dbce4f19a906962ff80e7058a23d431386251796170c25381f30126041c37c87db0d7630d43448bc3034606940cf81b70e6a399a0cbce4f032e0f7e0ee8bd8832f393c66a8e77187a393c07a86250c2e065c1da83b30b850ed635088f0832f39dc72780f505a602040748e9f0e12065c1d9c6a111e9065e5b886170c4a0b4c285856d0bc617a42db83b5076603fa040ce4f1cee03d414f82dd05fa077451081dd17b21c2407a8cd5032e1be43ed8080832f133c5ca907b0209020661e86271796129c57082c50bfe23c447a8c3507be2f0c25f808080db065c0364b71825e04b40f74253987a0a9c11281f304a62dc27a0c16503e13b9e322869a9d530a641264cb18446189430b8cb09d3f1a0c84c4e779c9e39ce090887501e90f7e2bc85ff0c4a185c1ef86889c9f03d4164913e9c8b374c74e4d318d0234c26ecc03b049d370e16a90fa896f12dc80e4cd599aa35226c5cdc31bb202bc05b8e7e836f12fc16981b69a93448c5ec4d2d8af6321a66ac6a120c92aee12681031d4a18ba48ac91512320092374c1031f0a0922081c2490a62093207ac1030dd207743748b2d0e122b8447888f501ea30a430d90ff0b1a172c16990a722522f0c03d8fe1031a0bbc04e86cf0df21bf438d87250366076c0998155151215c40c241038206043c07a4389871216da3a3c76f0ef20e7c23c841e88370e141ff83e90b824542081c7090dd203d420d82ef0e8e040c55d81dd14412aee073818d03ba30f45ec821b058a1dce35c86ce88371ba420d45cb9a92172c59641038dd217fc081474795c21a84584410381ea0b4c38481dd17b22cb457082c50b9606341778103178612fc08780ff144201bc0738f510d9d1ba608c80f48d731bfc149462b8fde1a6a133c3ff0bd503d613380f50d710e8e0da8fbb0e3e11ec3a383a281eb099c07a821712cd03d637480f505aa2aea2e5c1ff03fa2b82133c77304ce1ba416a80f50c521a34347858d097a172c31547738836099e37482d501ea18a434690a70b1a099c3b985cb858601dc0fe818d0b9632d677381b48ee7099c07a86e905aa1a3c241847f0d1a16942ce858d214e18a438482ef0ee61be408a8cb48ee71c2443f88830ede33541268401044e142c64e834907c5099e37482d5214e18a43848ac100ee172c37586f11f961c7408a80f50dd20b54347868d0b1a1c2456088a3113e120c23f85a513fe133c178810701261dcc125813304ce06ca3b9c29f044e0c2464e85dd07d11ba63b986e90d7134860aa826e9a3b15ec0c347739b161dca64dc3ff216531fe3e483bd0fc300f481e477381ea1c243748bd9165a2b841628cbd00ee07f40c686f10e3a41f2374c6e9059203d43848115049a0a7c184821722b11ba65a990e916a61c2480d86eb1f960b2407a811513fe133c1788105049a088c58f80df08ba2d2a133c1f9157503d607a82670d7307744d6462b8e120774570441b83ba2cb2133c2670c4203d420d862b031a07f403b82c30c5a0b5407281dd17960bbc44486eb0de21cfc38e8f4a8c571c2457086a5160d106e59686a516a1) (ReplayFast.packedGroup 6 0x14d40be87370e2a1d9414184351192339c0708cca91930d14463835f19d6038466948c7984a038461042838a6a1cdc3cc87a30e26408c38883e702fa195c463828289cb143c2b142838cbe13bc6be8d85050608bc8168c3b06a63ac41b28d791ac600fc6138519066e19dc0cd8d81071a361c34384e4918f195c32f85350e6e1e643d1871504ea1c4c81184ef02fa084c46388c91886410c1ad8563186e30fc287803f0a32311a464c35f0506474c1178c26918f15a4621828300c208bc01381528f37197c6128ceb19e20d7c816453f830e15c429f443b855e0a940f782ab04da34ac6868ce31a9e356c132843b16391e2612f867f0cd22e5c2bec6a1176114fe09582ab054a09b40c385270f121a0c340829d091612443ee850b062e112c464867b0afa0c243cd88d3120e14fc6a788c71a6514fe465835919ca35346b9843b0a7d232e6198c2504be10ec46548c9830e122c248831708960aac152826d0af61e6c46988c9120f314c6c483591ae92326464825f04ca338a469cc2b1a2a0d6468848c9919618fc469479b8916124418b844b05560a9413688c9120e19146af8d2704ba33d23c4c6810a9a19e432a464799b641446dc4601a3aa180466e8d1519823494130843b047a2d6a300c66b04be18046798cbb19ce144411e85ef0f363d0a300c66b0eba1c4c3c486010876361c8288cca8c03097c33f80e117562d6c323860119b12c760e98b1c8fbb1a0c340812b062a14cc285415983a616040ac45678ace34346528d4c8acf0c5c34184950d020ac4245848502561f74757850b0a6a15542b38d711aea19ac81645678a261b8c2b3866b1b6d475e6d686e31add1f76296853123ae14f43ee8d24a3af1e548278db0a3ab14ec29e8d14a3a735f46b58359188500e602781d10071410e2898357208500e629e80388f8f0e143e351d1805e145c19551cf805e14ec82f8f4ea39b0aa4151826c8e1f1c3c10147c98bb61f228e4c17d2391472e0dd8c2ca39306ec6a04f0b8a923c2a35ac5410d69471e14a8297238b1f0413650f9a1f20c12844c2cb2111470e7fa84daa1a70b3c34641059fa6426c0824f678b5641f2736c2cf214d34a626c8e6c8b673d9c1b2835f1ec5105610a90d282730b642d940a585d234a201ac035027101b6052806c845b08b420a42ad855a001c2c6829b0391307e1618c1ea383156478351bf858603e28dec29504e146ee237845d06a1469e29291a6a373128c24f8962a36f14bc19d51b5885e09327f8c09d1fe1372e6c580b5016202e46e551b3891612541f44dbb818202fc6dd51b1802e00340434d078aba142a1ddc3bb1a0d3db624f849d15313d9e7b383591ed9344e7bd83591efd065628581951a25382e7058e0506ae381a8c0d181086546be2778350a34704ac8d14dff85a207146ff81c89bb3376480b51ad891612541f151ab87ea0fdc4d9508f8112051c8478b708c4b16b431251a989461e7a8d3c03d0e51469615d80f8a34704bc0e251a1893e12745df519f8d462eea8cec52d0b6d466e297905892db466c4b881ff12d9466e10081fd130145ae1fb916aa3333c04199852f049d465e8bb85e48497148c293824aa32b14943945193894212745e751918c8219145e9518f9e5606128c6c2f305ea3caa8c5c4a3093e12744dd499d8c8226728c4cdc51c0602fc70951879b9638cc1cd8e1ca2e311fc8b84abba1562aea8c2c4bd077942ae11290aa8fab13cc3ea50ab8556089c8555183825604b40c25179825645e28c0cf01049d45fe03c8946a2fb08040ff8862824713bc091517b8942128c24f89c2801f003c00680ac97670fd45d949c78942128c24e89c6a2f304b40bf5147a28e00c28bbc52b0665341e2958d068def1bdc082516f80f601dc4a94a57a2de295a8bac35109f6105a524c05920b929165228a4897c70fdc5f14a5793ca07f44fa4a4994ae07f4524517389f613bc317517189060f8a8b7c20103fe27828b6c54301c12cce1fb83f5166545ae1fa8a8e8be709342f98daf820636ba522c20103fe29128b4c4c508790e8e0c683a28c473b3484d8cc68c2b185431151678a0e13d431a507d897241f27dfc0e501ae3efc76643a789720e9c347424181ae090476642438c12090a8b2c21d229d458e29085290cf9456e16683088c6314c43185123a2b6448c5c5515b8c0e456a32ccfc50cb2142a3e9c50b002a054a0e6c161039a1f4a8b0ca7b14d609e4544515fa18a0544296868c8bf33f6c2fc84988cb3196401080ac8b6716cc30e868ca2bb0874134c2e904d13eee25c8ffa9eb30afc2548f588e83039407389588c4f189c12640fb81ca3eec3a080faa2b332a48ac4ee785d63b9a064c09d01911b3e17786cea2b718145c0515982de09ca8a9c2cf2115454610e824282eb0b3c09b4159824a05d40ac4eaf8ab23aba055c161041a02aa6c7c5791b1d021616b8084a29f063415e86baa29b0b043444d218df21bf435d8725043634840ed46379d4a18da7f6c13d1fd9342613c8d08a29704fc0c051458af2061a121c2bf04863b3289fd09b19f53f1600f801b01590a46148821b1f89448e3048c0a9f6b0b9c7da510d85ce433610e86f29fdb020c0e14d9d857e3b347f68d9ca19716b461e868ca02b081c80a4fe99fd22da48668b5c9fd33fa486690ca9fd32f5c13d8b949ddf11fc77745fd840a))) (q (q (ReplayFast.packedGroup 6 0x1a041938395036e32fc285831703550c9e0608d2e836f12541f784850b1a0ef427184e9005e0e5419487550eae3fe43d987c50f4a165419285390ad2197c0db8d871b72112446341b78c0a181c0db4325818234ea0dbc4eb09c6183c5bc8b6f0cbe18f422788c71b5219c46af41438052000c0bb81790d06125434084850256310c6198c3b062e157402e87dd0a1630dc286852d0a6204fc0a18c47189e19c42b487a50f460f9c7fc87b7064e312c1e78c3f077a0e541928341036e16521a0c67f068246ec60243418c16163c5644327985e310c62385b90a6e16042f283d120e63072014c327000605e40148c430a760d0461b8513091e00a46128327000605e40148c4300aa3af21a0c003067a1a0c24a868109160c542998f0907c601860018177053a0aac1b98060864f000c0bc802918860cf40bb829d05560d4c1ab8eb1186e30fc030c3271ea500a619e800302ee05e414e82ab005201841a9835d23a63d4c6c68327885e09342734061800605e4014804b064e1d9c36880610056334a193c3270fba14d485a4327864e000c0bb8179005234ec6aa804b1ad600bc03086c90d9a3ab481183410756368a1a0c04b0d02155c78683410a8a10d46d487d70cb90c9e00181790052012c32f83270a6a15143ee8da91ad6231c01784350ec60182193c65f000605e40148d5500960c9c29885331b4a35ac332802f0d950c9e32f800302f200a46aa804b0a7e35ac01783271b4a1994365cda9118e10d47214327805e000c0bc86830d0219fc318862f0276106403086cb1ff247441938d9f071a16da29fc65f000605e46aa86810cfe1f742ad874f1b5100a602580030a760d7c46487dd0ab600a436e904f0ad219ac29f8db88053000c46487dd0ab60d7c29d804b1abe00a481348cb805e1e947fc8c45071a02ec05a8c6d0cb6327a464c8c906be012c8e748c986be14ec0258f0d0ece1b44030802b1991231e340855b0ca51f4e1ab851a8f97156422486528f4307042db479b9a6e1ce43e5879a89cf139c613479b9b2a35e41f08caa89cf00fc157829d09cd146628785111b62365c1b48d8689cf139c28c81c88ebb1fa46d147138d061a0418b90b28e2300ec0dd865a8dbb0d7c02586dc8c031a0c24a82b1091612146ba8d63062e3aba29fc5330d0219fc217862f0cbe336c015905f0ad107d63359067214500a633f865f0cc635742179172800714fc0be8003186634346aa80490a7a00a46af81f50c0235347a786bf8f5609d41a24601986605f46aa81f500921a0c24a82b10916121409583150a663abc6a786dd186605f46aa81f50a7a1a0433f86bf1aba180409d81bd0c62356432f90748d7f14f481a4601984e0a7433f82ab0cee10bc2f941f586ca0d7c6a68d4f0ab21f72014c003186634340248ce30a7e05f46aa829d055641a438a8275005207d41a983651a9a309c2a3d1b51ea507d667f8cc4805314fc0be80031aaa343467190690f321e8c3888ff90a7a30cc0de81bb1ab231b40148d4d03ea0d4c7a9842f1aba198c27241f58a1e343467190690f321e8c52940298052143c35f405387360ca2001c53f02fa1a0c340812b000618ec02986011a36012485187110e2a09d43ae8d6b061a00bc03091d306c60c5c6c6875f045e1d940fa813f0e26142a0fac547024a07d40a98da50a1a14b42f78d9f215a16041e78da28ecb00ec64080af07a232ba3afc6690f151d760be8d1b0c761a0433f85330fba1c4c613822f0f16197c3a7c6651b4a10bc317471382fa06ec64080af017a32bc6c683d107ae157a300c0030d2a1802373c3d11965192e68c8d111a2a0da468f4601800614e429f805305560a9413682130c02337469180470bae174468c8d1f06ce143c2b287ab04ea192a300c66b0a72012485187b10f320d4c1b2835f0f46158c2868601045e1e2a300c6830d0204ac3008c270fa615546b8464780921b9a300c63b091612442258d631ea61064217860080a705f46218c2b184a41a43cc87a300a619ac29e87b10ac60d4c2898511186e313c2178f5285070f3c62540038a7e05f415582a504da1a04001828301c2314a141c6810506349c070c55901c10a0e024802d0ab236a467a875d0e2a09d41a28d7505060d4c7a9842f0c8d0d161b28f1c805b012418b86830d0204ac3ee850b0a1a14c41a2871301c233d46dc867100591c4e3408712868b1a041a2871381c236a21a2c68106ca35d4070c4490cb9000e29f817d05560a94136868101c21f74001890711a6474c32e91d5086a231c0aec35f06ca358a001cded0d020d140018c431856314c61b825d0caa144c32f815c80070d14001875e868b1a046758cf519ce33948ea865d0caa10d432f834520de410a001c25d00061d3c3ae8d7c80071a043898715209609d40018061086a00bc32e8d748ebf1a0468d8d151a4e344432a8513005e197c3d040e19bda14fc0be82ab054a09b429a80e11a3630ac68a8d2706be1d7c36482751d5a1eac1a2904f086a349433b86568ebf0d7c325c06100563302070cded0a7e05f407085531b52314c67a8d8906be1d7438a8275050701840158cda81c337b429f817d05560a94136855f01c209746128ceb19ce0d7c14186570dba1e6a141cce706be13bc29a86810cfe10d432583450ebe1d947fc87ab209e33cc317842f0832339428990a081c3) (ReplayFast.packedGroup 6 0xdb675686830d02213c285855b1e3234421b4ca971522182c5324345952e1a7c2708a9283ef2a2434f8a8c82bf0aac126415d8d2a352a092c84f152e142c34e856d152901360018353009a0494293815d1e0205ec48381f7068a174c0af86951895057e1a9815d1e0207dc092804d068a000c29385d302f6057c4834345868a0d741ac8d66868b30fc1aa8c3683ef0d4c0ae8f01009a0494001852702f6241c61d8d6306c635e42e981b78d2a36120afc3590d2a35c20aec125009a0d4c0af8f530006149c0bd817909c206dc33d829d055609347a8815c836f122c248844b08e105e60018495090a0efc12883bc82bf049429383530006057c2bf854b02ba09446a081bb02f243942f34179824a000c1a9815f02ba35040dd829d0a4e15fc2a5854d0aa2013415282ab11a6241c137830908a61e2421d415d80061254242815d185a0efc2ec83c482bf049400184850922057c73b8fd682bf0a74155862682bb0abc24a829d090a16bc1e185df03910496092804d06a6000c14e82ab23a6151c73b4125809a0d4c00181251cee3d4c092829d055646d2092c15d18760d5c61b40e382ee3c02026c0e3009a036c18b80030d061254158848b090a04ac0928d6b0a6639dc1a08eaf1a36057c6d441778006125424285a723960f0a0afc22f0ebe3552092c04d06a60d9c092806180c205147a9866709160c5c09584850d06125415885331d5e10bc3368db8828b197c34081430f9635d20a1c66b1a99018618b833d00061a0c24a82b1091612140958143185a14cc73b87dd1e023d4c0cd83411d5e08bc29a8555071a10640a2815f1b6e10bc0308db482bf1f7429a856300923c041c68003185a066c3d287a307ce1e6461c90c1067a000c0af8d910b4e1e6a0afc3690dcd05163258d230b02165c27241438006359c0a18d73028a34447fb87c104aa0f3c21a84491ae235d429b85630bde42120a2c53d079e35c42b187a30f3230e42474143862e0cf43418681025614c41a0850b0c023534688853503e904960268317067a0d4c0018683092a0ac414e848b054a1214155812b0a1a143c1a08eaf0c9604946b386011ade17741378d4d061234bc12f830314e104967a9842f0a31038e02680db06a6000c6218c37185a3c04071850f0b5e311a071c12b009a30dc299848b062e1214341849505623abc62980db18860d4c7a984190fba14d40018e77045e10bc627866300c317bc30787c30f4a158a026c12b0d021a0c18b804d0a16155429a848b090a12541588eaf068201841b083650a26000c15782a5187e30ac6298c4b06960f440fb8c1d03b2013c0718c2f0e7229743cc863f2055038e2ee8c470b020db2033cc4b18560abc15281ef00ce30ba026c06106c20d941a98c3f001314c42968513061a0a9415583d10012010c02e8c251856311c6278c1d0a7a0f3c625858103b2013462980e184da0012026c1250bde0994276871702bd00262778351086a0f3c1e885310a5a144c1868c47189e30746258449184a314c02686630bde00241308c3280c3036c0308c4281b704ac293871280c30d8c0308d8c80cf074c52a406186a600a66aa80030d020a9433f82ab19d6103c68d826d04ba00146d487650052197c332863f1b4a29e429884530c5d00a633f800314fe29f43c58467045e29dc862860b1b49001634080e080070abc15282ab000605e40bb800506a600a42ae87c10fba019c06d8c4306c601846c640db86a61f0415782a505560d941b08061187d019e1a987c1055e0a941558c371ad60d9c6b38061a01e11240714029800a00a40018179187635f41b383651af201846b1400580ce00a40018177028605e46be8d4f036e05140028c8301b615a43d58275035713ac67340db8d0219fc32f86710c62361a002c0670052050c00181771a6602ec63b803b016a329c0db81791afa144c0178153207a196c11780f1071a332c19487570eb6400436880db000a0d120a2c0670052050c00181771a6602ec63b803b016a329c0db81791afa144c6a7802f0a6204fc6c3865b0ce20e34792856880cf06dc0d58143000605dc0bc82ab092204ac18b805d068214c409f814509c634ec05d80b51902019c65744e3862e13a405d80b50a8a14fc2718d528a8b0aac2488c8d1972019e03390768a7f19c42b487a50f563fe413a851b197613ae023834489d334ac6a38ce10ce2011c35f856889c7232c37183cf1ab506de0db81ab028600a400181771ac6359c69780b5091f0f4465141b7835600a4001812b0a660d040308d788357050c014800302ee04ac0d5853109c506ae0a1800302ee05e409581ab036e123c2ae83410fba143419285650f4a3fe42738326891f050c014800302ee123a273c02f20c506de0a18029000605dc09581b70a66138e1a0848f818234ca0dbc143000605dc0db852d0757030469f41b7836e06ac0a1802900061a0c33f812b0682353c6c38d63209e00bc13b87a518ee3fe4753838d0f4236021a0c6830d020c5c68341b78052000c0bc86830d0204ac6be8d9f062e15741a041ab828600a4001817702f21a0c340812b0a6a1f740d581b71afa367c18b83418a5a142a0dbc00302f205dc01481430a6a1f7409581ab0a720304014800302ee1a0c24a82b1091612140958d331a9634fc18b852d1d5d06ae24a83ef090a16341de85350d06)) (q (ReplayFast.packedGroup 6 0x428783cf06de15840268003054a0aac6ad8027081e09b46788d2314e6098401640278aba156469186471b6d00260fa80010a1e013429b8027001234bc61785650f5609d42758ce0801307d401381490a6e0004287804d000619fc00480331ff20dbc54b8061005e31142c98a4b042a1a8454040338a6e143c02690b880130004287804d217230dc000850f009a000c7fc8033183200246664149800200dc6b18d330a6e143c0268003053a0aac7a787a51ff200cc63b81bb0dd2052a013c1f5004e07e429b80010a1e013400182af054a052461b85650f461e640a7832b1a21053e0e9837480130dbc0044149809a1b8c3d187b703ea009c29b80010b02000c0a485bf039e074c62a8c2a8293000c02681f500021b8c01380b50f461edc29b858103f20abc15285bf07a2403c0e98c551931009e01b804d1ac61b8c3d58275035630ea000c0370002358c6c08c3b0bb235f402680270dc6173c6c240278006094463b804d0671000600180db0002367c12885dd190234ec05d8c4280030f3c15282ab000217746d6836f0d2a033422491c5000900061b48149000234fc0ae8feb004d000600180011b5a094464480bb1895000602686e30f4a1eac7fc8275004e000c000814f06de00241b6c4eb19dd0006026803b188e00046424027809a000c8848345004e31d21b4c037009a04ac6b78d711a5e14b41a086011a22050c3c68049186d0526026812b0292475c29683410acd057602686e31a85052618b8683092a0ac42458485025605246a18d3f0a5a3abc0ae41498f461e6409581491b5a14b41a08d230e720f4465b41498f4a3fe42898317009a000c34184950d020ac424584850cfe04ac1b685591d5e43dc29881491b62311c850841906de0da21b6c7a70e5a066c00182af054a19fc1b681ef0d2a349c0e98a610d42080a1b6c003055e0a94195d00f18a907d601b8d7901b636340fa8d970656359c02685690f4a3fe428d8cce83eb00dc6bc80db1b1a0c5c6b38683092a1a04158848b090a04ac29883411d5e142c29a8d9b1a32144c6a981f5187d0d16341867f23390cae3388d52824b346c3398d0c8207241449085770d3a2472029c6830cfe14b40de85b6806f0d1401b8d6702f2000c341867f00a635bc128852d0b6e31cc0de80bf1a5d014e1a280371ace05e402680030d061a0433f812b0b1a014c6b5853b0a1e15943d18125109e2a5c54785930732292c63981bb0bca0cac1b68f091aea040c688432b809a000c242867f092214c40a4843306d235ca092c053068a0cf41bd41039d5a1e647a186451e15014e02680030256149c09240518a9646b201bc34502f2013400186830d0204ac02883ab0a4e00dc1ca8a8f10a2143201bc3ab0a4e014428b8103006e0d1402680030256014c1f3841906561d6c3688753187d0f9e340867f0cf618ba029c6830d02121424884331b2e014c20e88530a190eae0288103006e0d140bc804d0006121424883ab0a6210cc1f3853b089e365c20e8fbc889f418c7f584e287cf36346d28395083a2a621e2c30903ed0eae028858d020600dc1a2804d00060f141f383aa878b01441a28179067a01340018d8d072a0dec54743ab8a2e14ec2b287a51ff2418c0198c7c80a3040c1a28179009a000c3418681053a0a9433f812b00a2364429685b7037a34dc0928d8d0a763ef420c841d1b2e18bc32f848f1aa5049634186810cfe04942bb856f0a16218434e885c80a3040c1a28179009a000c22784e509d20f141d5841d1522214c28c8d9f190a00ec028451980061a0c340812b04a214b4640850d8ade142a1e2c003072e2a6420e83c51b4913a629d827702060d140bc844f09ca158419e804d00060eac20e837b1521139602680030d020a74152867f0a6218bc32f867b09ca18442748d59190a33342478d3e89d301340018683053a0a9433f82510b6e31b40de848f18cd139602680030d060a74152867f1b3e35542db81bd091e34ea227c103068a05e40268485092210cc272848b092a0cf41f1812b09161a0424a86830006013419e8531089e14341f287cf09d2118c28c44e980060a9415584e9155618ec322826f14f914664278c9c889f113c427850b0b8a0f8a286c65f0a620cf40018683092a1a0424582a5055613a431d863f10aa190453c826f1e120f8a276cf09235913a6298804d00061a0c33f84e904a216dc0de84ed192202fc6a544ed8d023f7c46386531a76346c2a9875c89d3367c7ef80cc89cb106429d8fbc89c714ec7a743ab800636c41288c8c80a3149c001805104a233341d58c4680a719fc3438a96806700cc029448f861210ee18181f7150211a454540518006306464280510182319a1e2cd5d000621443418681054a0aac09585270a1615442a6826f1a4a36e412f8a748207040c1a28ccf091e05e40268003090a124420c843308760f14669448f80060e541cb8cd704a2316221dc67b151e2a7c2278a9b1fbe18fc66d43c58a760f1413b8c58878b144c026800304a2335c1ca903f0f29040e1a28179199e040c00186810cfe0f14317865f0cf6334c3088c5904a20f9e66685ea878b0d146678003053a0aac12681510076308405e8c588207000c14e84850cfe0aac248852d0a62040c66b8cd908660e5454c8aa10c16299a1a2c401068907de82481f6868b0134001867f0689) (ReplayFast.packedGroup 6 0x356117802681330b6c07f4095897a370a016c14911ea13d400a8027010205140bc814b1106054c087883b01ce0b8c016827f046609e449a8859119e11744968095114633ec8a786f8812b058488a8679030900b60a488f5004e05140a5810f10760b8c0bc88830402020427a801502a60adc3fa830b062a0c143a48fcb03561174233892d124a133467d8cc701aa03640838099012a1af438a81b7083a00b20dbc8cf114621640ab8161222a19dc7aa41ab82ee23d20a2c14911ea11bc2328935124a035c41181450d5624f20bcc027029223d4484814b021e021441d891905c605dc22e8467125a2494266831f081212940bc823d04f2216420f88cf0eee3f2c0838cfb0126228c102901e82f3242418b83151c1e3ddc1af8d130af221620bbc6a51269052e013814911ea0c6418d88230242035c075892508ce24d4355893d097219fc26b8498829313d400a814b126a046408a8149004e20ec492822f08ca114c484892d029e057446782f302ee054c805815082ef208c0138317062a400c441870902ee01dc11c8e691b820d64735417790460c5c18a88830e1201dc0afce8b1b8a0d64746415d843a09ec3218268829f085c42c414b88ce24940a4c11903d2009a0a2c08109ea141c31a8c28828720a486a87fe824b0c6418a91168207007400a8f21034d038e1038fee81b71a7c481406791c20c7c4734061896644aa029c4d119bd01461b28e26809b088c024c2d121e900e61048fe2806f0b24739403389a23f6a017c0791f5900b611e823f1e7d00a6377877b0841009e04088bc801316cc70540058d3e2aca001c69f17e5000600180011cee0a74155800506e6151a002c005004e00246cb4027800214cc0018681053a0a9433f842f0c5e3d4c278846902ee0f12004c001000639dc14e82ab0bfe0932002c00500021f74299831500061a0c24a82b109160a9424282ab025600240138c3b18660d047578555185609bc629825f00cd009e0048028800b00140008003004e472c2d38c47017a3212013c33d07de1a0c00083150d0214cc27680010fba009c014833d07de01446214027809a009c0148c2f18561fa46254029800a000c06080bd1a7e09446334027804e00a40608d0a8053000402587dd0aa601340608d4b0f6234aa013c0010fba154c0268c2b18a6015c3d88c32801300041f7817709e211940714005800200242c683ef000a118c2788177080900160008009000a000c73b849505620a7424584850cfe009c1978aba804f00046388009853a00047a9842f0006057c73b40058002116c2298f528003000c00083ef004e001462a805d0052009c06d800900020c940958027000a0d04298802d00120004026802f09ce3fe43d280c11a8e15a43388d2a805f00041938008800b00b401380db001200040268005064a143c0178d2f1a2200e40248ca30f3a0f846b8402f800200b40268009004e036c002832509ce3fe43d28566800b001401380db001200041f78179016e02f4657871119010016016800900020fbc0bc804d005e344429e804918ba1e8c3cc8737000a0e646398711016e328a002c255004e00041f78179009a000c5478005028a35d454f864508b22a6a017c04d001200b400084e71ff21e9462e802701b604942b4402d801200041f78179005e00b46b78397190a030469f8711016e32ca016c02f004e036c18b800900020fbc0bc804d00061a0409582510a5a014c1a290f7068215540168397190232246338c610a26124a016c12b004e14b41a0800107de05e402980db001200dc0268d6b005a18046978d11028601243c6402f804e00041f7817900060abc152812b005e35bc016852d00a616e41a08d2f03de34440e98a5a805f018401380db062e002400083ef02f200bc6cf80530a3202ec69d402f801200bc0138001009a144c753875b1ff21b443d281030dc200ca081c36d0011018600083ef02f201340018a8e804f00041f78179006e01340018d63004e0dec0308d8104a231dc1cb8a8e80c300dc6b1802700020fbc1bd8179009a000c1ca8a8e804f002401b8d63005e00041f78179009a04ac29380271b02145c1ca83290eaa1ecc081819b218201846c24103806e358c00080271b020e54004802f009a145c19487510f32149c00186830d0204ac85e80150a1615342a88d891a2a428c6a740618d061a042a5850b0cfe040a013c03701b6358c293800107de05e402680030d061a0433f812b04a2173463b8d85072e040c285854d0d2a3622004c009006e009a004c0371876000400180091886311c61b82510066306429b827680670c5c00080030d061a0409582510a5a142c29a855504ee3222016c3170d061a040958d6f1ae214b42aa850a80531f440f291b2801300242c6831700020fbc02680030d061a040958c43189630dc2aa850b0a62313c014802d20ea1e947fc851b184100b6621853d185601743e885ea805319c461940098002310c61b8537001230bc0148277183100a600085b907de05e438891b2801300042dc858d07de43aa000c03700020024621802781b630ea004c00103ea00dc0048d7d0a4e00dc001837902f6174c0db8d88801300040fa80db06de00a2000c00903ea000401b82831875000600481f5000200dc6a78d85009a000c14e82a50cfe175c69983090ce610ea000c00903ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d400a859b0af205440c9401d8066009c0308215059613f400e831b2116050c80691450649050e03082cb211600b427e82f503223fcc6ab4103842e422a030c061028600cc081802682f3470c7c840618066009c08c82af02ea081c16781150286018473984fd0a06141c27a865901aa009c1f7802d062e0c5423784c702f2136c85887910d1e3fec376867b0bba0ca410542af8066009c1928143842e050a105c8651f2220120a1c14309fa007410582f3201a0abc8a2830b80660c6c01342af803a13f40a1820b05e6403417b829500c213f4281850709ea1964016831721623fec2ec81868417082c27a801506120b240a990fc841700cc0138309059e0c6a0fac0e705e21dca0a1c1430066009c7f982cf0af20c6a0a1c20b09ea00541858ff280c300b418a8061062e0464384909280c300cc01382af06820182048c3df0c2d01861578317062a050c0308fa11f260d141ac8e3280c301841578033005a140c27e84f5062e005428385b70bb60b3c0fa857921161954184809106d20bdc0a9862908e2196421c43698a0613d427e85b7059e01842ed81f521160074048900d02fd07d615780610a0613d42db82cf005a13f418b905b22e21a3a030c2af00c2085c0fa884e868b241443980150042022c81d4143805a16342f0858d005a179c2c682af09fa13d410b857f02860c6633d90d28287085c0a142af862e0c541bd803308de009c2bd81038d462172048c20f005a140c27a85e71ce60b3c2db4061805a17a2029c35b06ce386a019c02d09c2014a016c02d004e046c016802706320c540198407096601841df85af0e1100ce04882af0066040c10b88508207024401680270206137c26e8fdb054a070e14e830880670da41a28091005a009c28184f5002a0c5401084df09ba02240e185b7228e3f6c03c8315006632141ca8c7286d30d14048802d004e005401082af09be13740448369038708540e143699052140c27a83150b6e1ffc8a3859300f632147ed42af805a100c0134091805a009c00a802101222384408808900f2019e27e8507062a11b422b846108d623f4476865300ce18fc74a41c3803a069c7ed829d055e00040e14345805a009c26e84df003a0054010867f21aa3f6c047829b034e17447fd414390a221842c9884681230244016802708da11ac0a183f30d4a24320a1c6a5123902460108015011200b401386a1006600b40138091102e248403b90d510f10246016802700f201ec0a1403389c231ec63e84df006500b6353802d01220d141b4836d00420054044831511c2204403c8e93036e11bc233806686db0da40a5c14b01b50da62e48119005a008400a80890d3e0d140488317003a045405687b906d2036445589211052210c03c809d1c950da60488317003a008408a80ad0f721a7c1a284c7005a0c541b4910b0b9a0dec0fa817886d322ac490888f08ee210a1abc4c709b5019e03388da868b00b4351834108de0fd448e434187ea0fdc482433987ea2382197c1c9064f0a8418440918b920c9c06d85cf036e1ed42eb83ef005a10041e983d7012106de35386a311f9024606d867f02063f6c25c90ff09b206dc238916703ca1a3414a80910d4e238441a887111320cae2638476836f131c3538811036e22ca193c5d70b9e174c01684fd062e007400a831500420c9c08c82cf0b921004044830905420bcc0e4900d030e212c4278329908e07f4004432788020ca4192869f0bae174c27e8317003a0c542e48009030e22ac80681fd21160b2c447402d87fe00b2185c2c902a60622016c30b005a0c9634f8860861700b4351830b064a15e419381f506531a7c48843278d4611bc18540db8d4e036a192c69f07de00b418d83f708de244218dc6a306171a7c4a14283902221c461188e084ef1b14083427585920c22119d1c31d99081e251849d103507d618b831503ea38c41ab820586be38720fac317062a3e1c0288f9e83df136c0f4c7710f25079616c814f0b5a3eec8b341d39f96331a0e7c6d909b506de25184db0f221bb4766846711cd032617680c883573f2c7f8417990e6241441b8477113505de2d590fe829f0b642d6868c824b0b64857402782f2052c01340d58b6a3102016c4bd0249009e41180d511ea05dc0138179005a052e16d90ff214e16b416d84c1002a008404580fe805b05e40a5861f124a117449684090bfe00b4411814f03533b343be84228297052c0bc8c2910460afc016814f01ee1bb43a586ef0ef61bac3bf87e70dea035447a82e501ca1fd418581a908de2164484857908ba19f4496863b0812108c21084cb0d36180c3068235063e11f421e85410e7e161403283828353208c06a88f5060a07e441180d511ea05e428184fd09ea0054283802103fe29344518d6d032216d416c85ad011207220bcc3b301aa0464411414f8952052e23389248293426c7664145897203662d6910a81ab053c06c893d059e051445180d5117a0afc01681490b5a442c24d814b01ed052644181451146063406c893d059e035445e82bf01ca39b4184891905ba0bcc61190cd119d03660a288a3005a053c7e986eb1f96052414a80d882971bac7e5814986120bdc367883a828b0bd410780d981aa22f415f80f1005a13d400a8309059e0b2c49e888302a61c242578fd300ee1bd43f28e551ca6394411d81a90d11) (ReplayFast.packedGroup 6 0x78600981f902c607841da432588361a7447c41e187661074436811705de063428284ff09ee142432c8831013a1b3c37c86fd0e361c9409581e1064a23721d9c6a11129069e0d3857923050bde2c690ba823b04740e141a78766069c47841638d4e0bda054c163015207c20f5c1eb0f81108e324822b04e1103e25480d708450f7e29185210d1506fe00081be80a30d8402843d38126372a0cec21503390eae00090a88617000467c430789de0c2a173c2c31f7d03ee16180fa852319fc86b428d851a0a42157c2e71f9d0aa617c82ae802b0a0c00a420b855242aa0e5c2891f09067616c9142826313fc105412b858a33f207ec2f322b502b610b8308810f021c251849d015a3db40bb8964815b021c056861f18523d9c8dc40ad810e128c05680fd02ee25a207ec08709461abc0bb8e6d12c102b6251849f12c62a7c08c86af1505021e25080870d462aca045c1fd08ed021e250849d08ce2a9a011c2e31a12331a00fc07908ed004e00982d9025e04ac2d681cb21fe0f4a009c013003e008c045808701fa429a011d0990cfe0f7c01182cf081e0c1c7f28487221617741078fc5182d008e01180ad01320482011c10f0756008c1ef819d03f20834098844d089e0b0c15c880c889f0fd422686a7101a22bc44a80e50f2e46a4177818d0d8e024c149821d205e230a098c6a711b9008e1ef81f9015a004c00d8023003e020443f89151172113c04c88f1025a04c4090881f10ae117c60f82790f76233222fc13105be0b8446690cf113d113e056821710ad1136353886c88770afc24643dfa2f2023c1d5c0ad10ae1a9c42640ad8236047c86a83d3033a0eac1ef80ad08da13dc284880d11f222bc21d863511c6035c3048e5a887702b41e9819d0756237486a846d07be23e427f85090806117c226865311ae23a431f83f31d39067616a819c87bf10ec1ef43ab88da12d427b85090b56101c1e08c8b0d1509b603d9118815b11b40968131090a0a5416a80ad04da113c4688279117d02b624282b508da435414a80ad0916045c1d583050e923f2c2478491041a1a9445286cf1079124623686a510b5123e86a8295015a0f4c8bc87af1cf1122e2428295025a04c41364485896a11b434784f70a1204c40958461049218d2207c0eb0cfe103a23bc34f013a1b12231c41d1271113e13f827d115902b60fc80ac887701dc7dc4433a27e32f2213c409035102b6056917c883b11b420d41a181ca1d243a5873f0dda06848df441b8d4a1a8449f43bf897a43821d5c2e305be20ba17bc69f11fd0ace03b80f2834f0eac49886ab127102b6096812f19a1023e056808f052a0676098812b049102b6056819d22f2069a0cec46d22f2070c056c08f05ee02b48bc882a815b023c17a801b003e0bdc05680e705e60b740ce83bf023e0464213841b0d9e087437c914f05650efe073819d011e0bd400d801f05ee02b417980130232021c21383bf10d6107440444278026007c0438867100e10760fe809d1c8d0efe073821d077e1be436743bf811e0bcc16e841d229e05d41df419d811e0bd400f82f305ba004c0958863114e224444982bd043a109c0ba8119113a2004043888900ee035c0ce442785ea2294351811f113d107646a888b22ca230220dc8d10d4623320cec6eb1ca2067472943bf811e0bd417b8867105a218c43d87fb22aa3b32159c8850d4621fa0e1c69f10ad023e0e1808e834f1a7442d408f802604bc00d8131003e106c16783bf0566001c0d3858d0d22023a20dc41b22f2211408f82cd025a04bc3fc885f10ae12bc7c886eb1f96045441584c91fe2107220dc12f0262106c159441d99a2212220dc0130036007c0748087034d103e17b82cf1fc901161658013025e04ac00f8215008a468a134c64504d10f9e10e8d9c87bf1fec03d881287a7004c00f80870b6a30d21e2c1ff21f10efe074867f05b63f921ddc29504d90ece1d588ff0d5223e21d5c6ad0d5e24fa1d3c27922b90e5e241858a870709e48a8413d827a05fa1bacd8b1b9636ec6ee80bb1c95005e00b800d01110dce253874486df0e7c23c84208133130404c436d863e129421343698e7a0a121a7c4c91fe10d1603b8cb50f2d0d0620484db1e92108a19dc2d50d1d06a625480d7035106fe0dc81bf05650ce62c3855501a90cb60618fc101f10ca62bc85e8864b16e452c431b89921bdc26d4195807a0eec19d852f0d25005600a8194862f00541d34315802a1852185c01522b10abe00a8cb0855b005420d4283802a327212dc0151b05082e00a834e840f005412d41e5802a2d5a0dbc0150659064e00a90f682db00542e14151802a32a20a5c015225d050e00a912881df00542cf40ed802a449a06dc0150e09035600a850a804b00540124067861e1ad2030c4ef0ca500ce00a82f90322088c6fc80ed01de0ab45b88025149205b2013c2a705320922010c6a30d4e2f1200ac033004e1a9c00a401d85f6432200ac01d002a046c0a58026802b007440880150042035404488e100c201e40338467036e009a06ac0db004e11b406a830a81b7007406a80da80c3007440888e709520054010808911c201e40338027036e036c19c84c709b61e443768ecd0506166c459402d8946136a00ec061042a0b2c010801d023216b4736802d03ca423c197402d803a39b403085ad005a105408c82150596)) (q (ReplayFast.packedGroup 6 0x220403e83a4876703fc256802f08262204092814f097217fc1d98922882703fc256802f061a0c4403e8f75074a248c2c6907c877b00bc07188f30d4224ec1db839d126603fc072831306223d9c25e85ab1246370c34584a9117617fc3b4844e876f00bc1ce893309961174495416d8cfe03ac1c283ff213212f42d590a709320ef414a8413007a05b21cec02f073a038e01780ff01c612bc49d84ad1cda245a071c02f076e0c44189802f01fe039422a87690dd6020445d82bf01f201bc21d89171f22220423e87010d9e038c4504455805e133c1db444f8eee0eca21fc2991ad10fee2c48ffa8487087413d8242876f045441c43b381fe0c3418980d708490e7635288f2862f0fec68142d79c3a3b7405a8f6481ff0c5c16b80ff073a1a8c08c88eb08ba23ea1cec6a7062f0b5c017811911e60c5c1d9802f023223cc16d839c876700bc08c88f3021e20e426780e7061a0c4c18889230d4224ec61485ff02ee1294227439d805e1a9427143178d4224ea187c10b08950b5e187880f005e208418b882705ae20541fa849f061a0c4c16784c70d4620940ba88190766107c2ff868f073a1a321d9c02f0dbe20821cec317104e00bc41080ff103a1a8c4128175098e0b5c40a83f5093e0c3418983110b1a16b41ce87fd011a1db403d876918de11641db4317805e1a7c41042d7861e39b440740ff81fe0c5c40782d7022a1fda16bc0ff062e203c16b802f104213140738493090a0ecc06f863b0df2202c1798271052e422c1078cfb10050c5e07f830f805e1a9c41042d781fe00bc41084a1104e0b5c407849f1cda205216bc0ff005e208424e8819093e205425088270d5e3d9c41240ff805e10fc16b845501fe129408c810f11e620e404082e311760c3c3a4911f126609fc52690db11010c3e01782db061e1dfc18b84e281ff00bc48b80ff005e043c41c80e709c903fe260830d06221db407f91330749115621f845502321a9c46f4455887e131416b83f5093e0c34188845f01310b5e24a811905ae131427686ad11be0fd41898311021e136c419878f01ce1da216bc119092a1154017810f010220e407384cd08ce13a207fc02f00de01ec07f82d71101125648f802f1276127c26283f5061a0c4427a84db0f221dbc1cf807b111a0b5c07f84bb021e24a424a884089eb00bc49d849f098a0fd4186831108bd13b601784a10956245a252c02f09da248c252891689db127424f891289d300bc49184e9117510fe0bb84ed098a10fc27a84f701ce0c4418984a10e8a1e4408c86ad09b60fdc23288d889ef13b408c86a7120113d627a811909ee13b221fc4ed087e13d408c84f7821e1ab441944f5821e210221fc4ed087e24a424ac0e7093a1314186831306221d1424287690f221ddc26d841f07ee1984487846f128110fe07384c5094210fc24280df0c761254356811911ca13a4458449581ce0c4418984a108fa1c0408c86ad118a0d3c24a44ed805e24ec01781190d4223ca275c201004513a618683130622129c305844e89cf07a41cf44e3826e24ca0cac2db0982065404c445f80de07bc1cf4455805e23cc3558932805f047c017442181ae1082017c02f08aa117a24ad0c3112d1156073802f09c61154254849508da23ea272c3130622132c3b444e3805e047c23088e4890b0c4c1878484892b115c01788eb06260c3c18884cb0c7e1e0a249c4cb087f0c4c187843e805f1a94017428b98520b6c14544918c260472017c02f092211b448d449188da11ac230848f0d422502247c385080e12cc2d59099230a1a2c245c03d1fa112161d98efa866b0cd4199800d235d118e19991770a5e1a2a017c4850d4a11b4235883f12160fcc0178462890b133c35286a1090a039c1868313062212943b486eb0eee107c2ff846d12824354614888718462092242c46d08c21a9449344758c1206a2234c6ed1afd118e0898824887f0ecc3c0843e88bf045c419402f861a0c4484b84ad005d115608d811f101d113e810876a889b084c09f85750311107666a86a719aa1a7c3518bda88372f8c60143eb8446443a1dac191041204748408c3c87670c44189874486730ff43e6432585f2444a18bc47508e618fc21e431580b61efa183c6a715710bf68918b891812182c60a42ad875e45da071c5af01c50aa614f8fe6852313441fe83ea82af074402781568027004c19c4033802600ca141c0130e250056009801484b7004c2fc420780260c5a0f2c0130629078600983068387004c15441a780260ab20c9c013050505b6009825a82c7004c103415180260a420a5c01303c9050e0098192823b004c0b640ef80260542076c0130295036e009814281ab004c077408f802603b2022c01301b5009600980d480370094009c01b22f2004c02281a71099011642f801b011e0474022412f8bb643fa011c2b7004504b603e8f1b1845006e0b185c903c2083c00984ff0036070c1928403025a0bf4143412d8026058c10781e1038604bc104886d0b9204b441880930c2e1be43768cbd0236203217ec46908aa0d42097c163041e004c20e81c2825b04b409782fd21b907860b18013041e0eca0d3c85f0d5a107442b4163834e085400981c302c6078447f846d0649078635084628387058c87441a7834e085c009885f0386047c0d3c0130432078447f841d034d0ece47f816308c5) (ReplayFast.packedGroup 6 0x15342a8806d1ff60b543528c07170a2fac06b845e80db153427e85510a7616342ce917700da1a946038b8517d60fcc781406d8aa2425c378871d0a7606cc09982d5049e023c29d812d00da154484b86f10e3a06cc099804104920894098412d8aa204b43528b4c8a7f287c29f809d07a62cac1068a868aa31a944e5454d8d4a2ff22a3c1930bc1151674c86951d3914fe5e08adf13562edc25683f30f3d14f6100853b8d4a2c0a29bc5a301dd04de16c81368a6b046c07a453380320d42189c11701eb07cc07a831302ee0482189c0f503e605e62d584bd0a2a0ffc830803d01d6135c0418177207a069c34540f582f22fec07a831302410ed616c85ad029e04e430983b4862705e44e48bd1062621d45a54313a12e1bb43a5808117061a9460782e50de21b5c03c82b703fe0c1413c8ba9205e024c06383f308de2fa207ac17917f62f440408b8303e6043c51c90db1602080403d80f51696172429983130d4a303a189c17917f62c0403d8bd1040207cc07690ff0b1a0c4a299c2e3056e1c6438d8fcb0e96185c182809304f22ea488e8aa8862715b40d98133155207c61068cc281eb436c580818d040243fc2c680f51d6a1b3a0bcc17903e6429c14d82b5097a16ac34581770b6a0ffc28a906100de46c401e903d034e135c0f885c91aa20a1c2f0820d062642920f8c6a71356287c59584a301f2426c1a741a7870a3a940d341798d4e05e20f7c3ab03e105e60f98bc103de26ac26383f5051e1a8c5e9853302f22b7a299c3f50b362d9c298d1c30875142e2b68c6a83df1a9c0f741e9893e0c7c26d81e9074107be0f984c1024a2f0456f83f500f6043c50f84c9093e1a8c5e981ef0a1514b63518b848a17447c87f8bc90b1a0e8418f846f176d101638d82b705c2063411b914e865301bc04c428f8946127c4de41f3851e07cc1948405160a142c0fc81fd169e0bd408c89cd0f2e1bac7e58534880b07cc194828f080a0b2c7f98aac880b07e455684050a17047c6084405969e045451e82cb099e0d3c37c8fcb0dda1e3c08c8309139a128c2028bff0b5e1c2c844806f027603e415f8b86880b128c206432983e60a3c0fc8bd503fe2d3c5568329080910ae8c88b92876f0be488241f383e6047c35083b7085513de2bc90ee876f11b40f9c69f051e07e41db84f70a160bd45808119139239cc08a8299197a07cc51c450b8d3e2c040fe8b4a89ef0edc16584f70d3e27242858e731695142e08a8a390d9e020437c8b830dda10ec2858bfa89ef04641dbc6a109ed0a3e147811f0a5a0a3e14783b7160a30442028533139a1e5c3758fcb0a620bd41078535822a411c51e4531960a27343cb86eb1f962d3c1a785308a6704642024531822a28f21dbc3b7023e0edc296c28f17aa1a942368c12876f10141658e73076d11de15f80f8876f101410a82cb051e30445a78115147a0edc08c8309139a0a8400f8bff0b5e0ef40e48bed00de0fdc23b401f87ea007a202c28f080a304228dc49f0819143e26486c1069d0a3e147811f0d420a3c236842a8a074294143428f8d42140c27b869f202a2c0408c89c9197a1bac7e5820f05ea39cc14c8115051e28e2276c74309d913a627484ec8a07140c28784f68a332c0c3208ad28a2726744e5450f8d3e2d2c08a8a390a162c0408c85991391143610e81f48a170b2c2d7821502320c244e482a109c7072427186ce8a13084c8a545079fe2141684d87968a0713dc08a81190d3e2d2c5fd89c9147213fe8aa913c89fb13f403d807912e913f65798077137913de34f8bd086531a9460985c908060ca20acc681205100be0178158828300bc0a0400b805e002a27ac02f0d6513b6017878689d300bc35e44e58b5e3542271c4690df112ee21487c6877b08541de44a58e0e43b4809449585960c42249c4a70c164532242c07b031a07f40da445f87e6395a095c1fd031a04aa22acfc30e19113e362861688571a745e94413863a107a062c0cb03aa031213ac21504e910361fa84da880b1a9c5ea43bd8b5e10121dbc6a30d3e304a1d9c9eb03fa27f21d2c4c101b10d262c6812c810716b426b867f01d63bfc25e9099070a0ffc8c28ea50a5e10ac0418193002a1ca41a48436862715dc3df4311842a422a186c2d90b6a0ccc8bb852f0d1903fe297833281c715b406d402f81fe00bc25183110626038c20684c701ca1da43bb83b30dea0e941db8e6d12360c341de440d8d4600ba1decc23110e03640a784b90bfe107c49343b7876e1a7c01743b781c600bc3518940874b00bc35380e3005e1a8c47d40e3874a00bc07180ff06260c4434f912d07661be437a8797111a045480a8841069e22a21d2c3a50dea0ece07f802f094603941898311098e11f21d2c0e302ea03fc1d28e6d1226308c43e859b087622d21d2c0e31cda03fc01784a306220c4c26380e50ed21ddc8968791061a136c20f85ff029e0e947c88876874b0fd401740e381c603fc01784a301ca0c4c18884c70d3e1da448086eb08ba23ac1d988e5074a121432288c4876703fc25c8f67024a237c611886e874b03fc01784a306220c4c07287690eee1bac1868ecd083e22c42ff83ea83cb079433e8573081a00921cec22b1925038e353802f876e00bc1ce893301c623cc07f80e5061a0c4c18886a112760ef448b84ad0ed21bac3b68777076622ec3da859b0b1a))) (q (q (ReplayFast.packedGroup 6 0x1dc56846159f222be2308c69f1461180634f89c28bcb1a8c51744418c8a11022ebc3f50a1d13e604984f8882b1a7c20a45b38d3e2f522d3c6a317a5168e37f87ef1dcd159e3518b8c8ac30a9c75445578396453a1f5c62107d50ac655f8c23130d058e8c8863f172d00ce0b182b10065152e10690808a5f1a9c34f8ae48a4f14ac29790d28a131a8c4f744f9841a171c7a044f78d4e1a8c57144b7a1363e42226c69f0d462c2a225c07b12dd0c4e353831288731a7c4d844158d46274a1f4c2cf1ce50f863518b4085af1a8c16b43dd8d4627021dac6a315ed0eae611807d19690e7607286f31f210e2e0728f9105861bca1a6c3f103dd0d2e1779164868f45ec0ba918a868b01ec8bf4321898a0c821a0c2171a390cde10984f6865f166c1da40f580fe03d2191c6490739078627c81e083430b0c0d04321893a0d02017c543005d0a8e161834480670b44019422d8c4a2642108c2d90b5a1a4a047c2d5011e1a3a101c69f17310706251849f130505ae191832109d1002e800800a82af0c7c76e413d8d3e2cc2096c37d07d1041e0c98eee81b31a8c4d740b1957201ec593408982a600ec04c407f825a405403f40878d46262a03fc07f010e16d422e800480071a8c001407f810e04b410890e7010e04b42da82cb04220c2426982dd00fe0454049908b08ba16e483583e10a12159c208844b0c7604c426481070dfe18aa03fc0870b6a04b422e838509a60b2c108830905420a8c1528fed096e16bc1ff870b0bd613f431c807f0aea18cc1a6801b0ace11241164087825a04642f2811508ba0224043914901b20012043c087025a116c044845d0162001206cc2cb0b5a0cba058c0d9029e1054858852302ad0226044812d0232045426c900b05ba0a842f2845d0596024c8a481c908b616b48bd81310992041c7e5878f09b60fd41fb8be10d52106a044c12d0232045480582dd05961794845808708ba0c040cd845b089a02248c68347050e42c4006801702d60fbc06c8337087218048bd8131213a1764264850f09b6161c3c780091f96080c083872b016a02c47fc8dcd1b8e36f46e887d31b91022609680870bca1134269811920160a94003818702fe04f42b88015082207042ec860101120e2c24c83ef093601bc2f290f3025a046408a845d08a60d2c26484db0f1e1e447e586ed0d4615821a5c6a30c2216ca0e0c5e703820dd21a3d18d0aad0b5e34f8b54800b1a8c0024157869615fa043c45b025a117404385e502ae045416b854b0afe175c08c914885af04b404385e5000e0f741eb84d30b8a17ac2d681430d02104424c84d90232114c26141578596422c8358115001e0c2408c82a1202e07242e68186810f021c2a585e5000e117409682cb09a60c2408c82a1054a174c2e690890392149c01d8017032602241d58411071612641f2849b068e3e742bf84fd0b4e04b408c811508ba0c040cd85b705ae114c22485a30cd23c8c7728f7302ae3d5a2d1c5b30b4618442878b47063e2d02308c95b0b1228d22d1cb370a1e28a2043c12d0596179484585c50b82184409681150bca0b2c30a83ef0b9e0c2484482a1010e072401d85a3029e023c8af4615825a04542f585ad023245ec22d916b0b4518462f2812d0b8a04640c3900d002e18042e783748c1f1a7c602460185960724150900a8bf301e474945e5842a04b2140cffb0d1a12e48924007800e0a042c689d68bbf182451b440b8cfe12e420545d78a423d2a2e1c0b51dc516de76a8f5d016a384a2abd031201a155c21c415783a2097438781568ac316cc23b8560868f0d1c3dc45b3962e143c50645a787ea0fdc3518be08b47167c28785988b3f1a7c4ef45998d3e29822cbc69f1405165634f8a2a8b1f1a7c5a445878d3e2ce22a6c69f152d1286250849f168514262ba8508825b136422e812d0b6a1072096c58f0b0e18a422e86a7024a45040a7861b032600541a591710802008424d85ff0b5a43fc8cf86a307ea15345e6831f098e04b426d458f8d4e161c09284b90b5a43fc22e802107ea1a8c5b589af179a162626381ee8b0f11742c2c4d9083915be59886a9165d07be2518232838b1a7c5b641478d3e2f1a08ec3f5238500e608e820903220b4401c81c51bfe178c00b814703dd159e269801503260d2c2a845658426421a2b1c2d119d115864c5834f12b50fee2e2801482a30fec0a8455d8942128c4d84555894612744d44553976a26947668b608aa30e141ff83e28a9b2f1403c89ae8a7f1a7c5e7453d8d3e2ef229dc3d9088d0f9e13c83e68a6b3a7471b80af1dc914b60578e9a844b089451a44fd8276084c7e3447988f22dac5ed860b179911e68228b6d0c0a2d92102ce3100a208147c3445f87ee2eca1cfc479073d0f4e351895a86271a7c51242258c16181450641318d3e1a8c521412d8e8e1e4207ac0f502621a8c55540f5826207cc03680d9097208542d680910b6a0a3c167908b20160a840e2813b025a03d45ce8b7b17fa090c5fa40f587ea03d41ab413183e6053c03682150b5a0b3c2cd81390c260c241508c3d0af2064c20a412d8d46272a07ac7910dda10ec2964091823201b60f980f5096a435403685ab02ee1a2c2038d0f09a214540d387e120c101b60f980f521aa14d404684b508060c4c236846b08c201b40fc83d30a7a2f0456f89ab0122287a036c4fd0a7e) (ReplayFast.packedGroup 6 0x18560c680fa8827191420945f1a2020482282c5f1138d0b4e2828cfa811f130487f859d011d070e16980e904460be40e190f08be304648c940e385aa188434784810d1a19f46bb80e2868b0d148b789e68497092c2bf45bd86b2107a2d9c5dd0d19156e03c861e8a7f1a9c29f453d87ee0df2283c2c3196a46fa18bc385062d10e6353853c86fb0df401643f18d4e10e21d9c2d51a62036c3da41c39d3e070a147c55b1e0d075634f8a16812b03d403f8095056200740f981191cda0a3c26381d51fe21be47e586ed0f1e0ecc3cb827d0d462ba42378b02876725d419589bc83ab27ac4ab83b303aa1a8c2c687b5147501fe04a83f1003a0ac403f849f0bad01fe03f849f0232117426386a313de256c61186ed0f2209f422d8a2887e30fc42648095056201fc28385b3023245ec34f89c31fe2426c30a45b380fe132408c862908ba1a8c32586268a0f01fc08c8e6d08ba132420a85070899169e351869f1761161634f86a3181915be0fe904087e3025400e83f08a3715b42ea85db08830e1c01243f188ba0fc42f240d58bce17a42b680d487e339b40984095803a0254220851b0d4e287c5e084c90b660b54310859b220218a4346846f15be26ac5e4858d07e22eda28dc6a70b4e110622e8441012a0ac4010807f065613da220c6a7003a0dfe3518a22812b0dfc22086a7012a16ca220c37f08821abc3568d01182511061bf8bd30d5234045ea437f88ba0dfa215c3f70a1d0dfe680858486230ffc83042b1803a0ac44f984c906220dfc28d8b1086ff0ac43538b0f1cda1a7c58c431185621a9c5878311162600744f9878f0f223f2c3768cc7161a125408c8ab50f2e25f2188c45d05621a8c58b42b1862200741bf82b10b36125413a80f505ba119c34f8a03164611045a442b18d3e15bc21582b1158a128c7c886ed0f22132426d85bb87ee161e2378586856310ac08c809508ba0fac23782f109461324599831b005a1e4437687970562037c55b442b82322634880845d07d610ac4c3897f05e211022b7ca0313c244043da8175012a131c4a4858d13f627e403e81e908de27da2b3c2e90aab037c18d451d81be127418d442b931a05d44c2437f8d3e0c441bf859b08550dfe18884670622007428e837f0856132416a86210d1e1ed425e858d08de0c1c3538b2913022c9c59283f180fa07a61f881e88a3b0c44880842b8d4e2cc21bfc6a713e90c4600e832107020b5c08c84c9059218a4736816d07c21a8c1fa84db0f1e1e447e586ed06fe0c4407a8cc716410e063518a0085630ac459e43218d461a9c597416d894612744c2413d8d4e04f200ec01d0d4e05b408a8b0e82db0454190816d0d3e166c598416d864205b45938ab90162043c4c0869f18462cc437887b50c521dc42c68b2908de4244592416d822a05b4680856e86ff262c3cb8ac286fb3fd43cb43218d462cba0b6c095027900760b6807f003a1a9c08a81c516ce082c26385ad026e16d40a790db027215545b28b630bfe184c4c7840907ea00b43c88779083e0c7c00a81930a162d820b6c01d0d4e043c08a816c85131a8c566421b8d4626520b6cac7131e07f43cb81d501ca128c37586ef0dda163410581c50ef61e4483e84c716ca05b45b38409005a1da41f783f506fa2d8c25e918504361a2a0b6c4c70f2e1bb43c884d7094605b42068b6284171a8c5b5416b8d3e159a08ec69f16ed034e34f899680ab1a7c5674041849e0104217919a8093058c215401d8d4e012408a85bb0946039426c84c705de047403f82d101ea007420e86a3029e429c31288f70bfe00845e683f5081200b4190878f0f22034c3f3877f0ed21bb43bc869b0a3a45a41c0837f091a107c2de8055051217c40b5401d8c7600740b1411d898e16ec25184d9083a13dc16a90a70f2e04740104049822a1a9c2dd84a301e2039426c84c709ae1a7c31e807f0b36119c036853f081219e40a384c307ea136c3c7876906fa082c0248a8c8cf3166c26c83ff0b5e15940fb463d8c7a0b5485386290f6a11bc2c6867905462b7233cc45f005a1e44376876f0f2e2b6c64b8ad88c7b14bc3cb86ed0f2200b41fb846f1779186683585508b7704542dd810f01b116ee0878439012a18a43da846f134e26a42cd89a5233246ac4b8808d12da0c7c03d8e7b0bba3a4a209c63f13410a8e0fe81d484fb0fdc26d422184fa2d6210dc5ff082507560c682a2813f133c176818d057a308c3758fcb0fce1cfc30b821b0442087c138863b0d3616f42dd81d5013d05360a68eb30bc50eee160860b094e0eec20487de8b23024c14643bb8c1635ea1d5c4b90249084625c86190421028614b83ba813f063415e83ab0c7a185c2c881350142027c27441cd85e23f2c3f386170126447489c81cc8ce329ac10e8a7a8cdb037c8048cc6880b1bb420280f28cd71c9c82046678cb629aa044c2db0982440c04446659736037c5f446618af244c2210c4090841110606f84408cb709fc5574475881211d2093c12702521cfa207cf590efa103a32cc343085e1a2a091cd57024619562b685e28c97426c7f845a38b46331a0d4c60b0351192630d80da8c8f45dc21885ea84d3087413443a78c8a0e9a321c18d0c6104ae3678eb5025518f603e9007184518c6256807d01f6307a0dcc4ad234901a60348ea4804f06e4013462797f22bdc44489c08c3f)) (q (ReplayFast.packedGroup 6 0x2b7476686eb1f960d3c0e089e4812f131c353814900fa0af40fe818d012e032c04689a707ea127c03d832b129e119c4d481291332147c7da847b18f210044d2831f09ce1272094d02f0126073a065c07d012e0fc435385ab0d220efc14d8d290382253a04bc18d03fa0af417784c70d4e052403e84d909463e4403b82a3073a1bac378858d0252087410f8fcb0e421b5c38e834f035e04cc09a823306ae41f40908345171e2e441fa834d0de6025c06543578626080c1a2c2fb0b2240ba119c14900fa08cc34883bf0b620a6c30981c113aa15e41ff8546846701f426c8313046607da0e0c4bd038108ce2bc84a300fa0ffc11982d787ee1aca119c4d70de6024c817918f0c71052603e832100fa13dc26c841d029205dc010832b0d461a9c0878a228383135c0d3c625034d052603e84f701b201dc0c681fd057a128c7c886eb1f960d3c072814900420fd437980930d461a9c7da8a23205e2e5a0a4c0d901ca13dc0c682bd09b2107435186a71f6a288c5cb8625205d036635380d8810f1a9c35f407d845e08cc03e8149028a0e940a780f50bfe021c0b6c14f0c2604e42d682150ab60a8434981930e09021e04384270d462d1a0a4c11904660d140ba807d02920704167811506ae040c1fd83f508ba131c26d87910dda0b5c4a4816d130d0fee4c18b3b13f22c6c311845d16790d5e03e81490382296c4af83f508761bb43c8835687c30fd41c0c4c706f90d1603e808700fa04541c084c902920d141f083dd87ea0df21a2c6a3158501f6119814900fa0f740a283a5029e16b42ff83450272184c1fd8704868b03d4262918b068a04541fa91c30876143c1e943dd846601f40a48119011a0b3c0818217022a0c2416e83dd02ea0d1c21584a107ea12dc2878946896f0fd40fe832b00f6318c73f8955129a131c1a58791080212744a844a192e6254c4cd82bd031a1432215c2d709421bac7e5834f13ce27a41fa858887bb023425b83dd085607f4195807b1cf21b8c13d895a896f128c25083b508761bac7e5834f0a1112860fe818d00ee03ec73c407d84660b3c117807d064f08541938692868b0f7421386a317f101f608c807c85af10ec3cb866c80fb0b5c119811502920d1c0ba845d098e01f41a2894508ee1bb43c8840d13b101f61a3807d09420fd437444a1869e3f2c3c789bb093a11bc4d9407d869e1be437686e700f90b5e08c814905ae045436844138826144a16bc2d707ba0cac215c6a312f10b5e1a786f90dda128c23b86a32049007e00f82d7093e0f7216bc01f0bae0f7200fc2d3003e0ed2119c14908560b5c2508587022a165c11980f52016125416e846f0ad22ccc2aa423388560b5c22e842b05ae052408c858f094208cc7c886ed0f2212dc0f94587885616622b4c69f164512de13e85868857046408a814922f6167c21582cb01ea040c25b846f0ad21b3434f8a2b146210ec2d3cff504f915a607a917b069e1be47e586ed0f1e09f42b48719043a0afc2d186450e2607d22b4c6c908761a7c5d144b7826210542d3834f02ba1be4376843b0c1d10ae0a4917b0b3e085c18085bb096e15e421585bb031a0af48bd86010d9a0754072910d1f2110ae8bd84b70cbe07f4046825508ba07cc21586cd068a3e4473c8e810dda0a143c8902304fa1ea42b444b78262105425b834e8b3f04540a481190b3e0d3c37c86ed0d3e25ac21d8aa08c03039c1a7832b0df21a7c1a58ba28b771b84117834f0df21bb434f868715f110ae169832b0c0108ce34f8ac48293046408a842b1cda1c2473681490466163e34f898c846739b40a4842b09461c442c785bb046505262158e6d0e22271c0a486cd19f63f2c3c7827d0e291c6634f89b88e2b39b434f846f1371052673689c70e2a131434f814913e214f42378a2a82930b4c67d814915fd1c5616582150ab60ef42d782a1039201bc23b86eb0dda3f2c3c8834f0b2a09f6262827c8e27075c174471188ce10ae736841505ae10ac08a813088570d3c37c86ed1d9a161425184650856000a387c46f08371a7c20d470988ba07ca382c21721011b7e25186de8e030d3c04e82ed0cd51bce7e1847682db05d40b686f28def06341ce4233898a08ca30fc0e70c3d14c61fa85308de7159c4bf46e9a316143a373c2bf091a0b4c336cecd15e1156e165821506110ba610e82e90cd905062ad8140832f0adc0cb46e38d462852370c69f13e101f6766847715f601f45fa46df84662f3a36ec29723791b663518a0c8da31a8c4ee46cd8d3e2572365c69f12d51b2634f89a28d8b1a7c50746c1801a403235fc6a315151af63518bcc8053102406b80291ee9071635381c48d7313640fb46b589b2119c20e46b388de10e20d4c40903511abe0f4846f14311ab630590c68cb31a7c598834b17310db606b860906d908b624f917b045a462a24ec49d04f9090615f8240891312e432c4163886a058a0a8c48902a101fe21a807e8d530ac458a4095845e0252187c4d3061d1a4e16c90ca82a3120c0a8468792f610ec567467987ea0fdc573463d8946127c4b945279cda149c199444b831a07d20a0c44b1335026e10681cc812f025c04d81408c4f2f3418f8bba86df1dbc3bc836e8c4b0ffc63f451b87fe12f42d590a70d1617842d890e30532184c28d461f843a1ae46634537897a19dc2d885370d15106e26c83f50835) (ReplayFast.packedGroup 6 0x39b4002801f00fa00dc00e8119012a13142f283f507a60df4284819d02761b4200fc01f000605b4002807d022a278c02a8119129501560018115000a01f473683e1140d007e002807d022a1b62002c0031cda01f40028629006e025415881192316007c2cd846f0a1e46ac1698678803f000c73680050c5200dc08c918b00fa0ac404a82cf003e45040a785ad024a085430d8309054237fc28783ef020d007e8c5801f03fa175c1da4005800600140b6811900fa000c16780051ce60ac4736834700aa175c5644055869e1be4376832b0f2e2642002c0031cda01f40029015024a0ac424d850f07ea1a8c5bf400582320014001807d04361e5c3758fcb069e0fa4158400580fa0a22001c30100fa01541648003006e025400e82b10262119c28280d304ea125410a829f0542075408c86cd023a001426283f704fa1e3c3c887930fce1dfc37687790dae1c3451b8ee70c8a102412680c5087a17fc2de411d80de01e40e485af0c21034e03e8055006e007400181190dc201f402a8037003a000c36683010262119c28280950f2e1bb43c8827d000b11bc2ca40038232001402a82c900fa39cc06982b1023a04dc08e870f0005047602a800304ea0a8403e82c91ce60ac41a78fcb0f1e025418084670a0a09f41de85af09fa1532002c055000601f41648e7305620d3c7e5878f012a0c04233850504fa034c2378aee8007034c03e8055059239cc158834f1f961e3c04a844d02321054251827d0006368400240d380fa01541648e7305620d3c37e8725013a0bb404a81fd031a0b4c0ed81550232105436582172289015602a811500fa1b1202ac07d02d607bc02a80f5202a046415880d3069e128c7e5878f023907be03e81ef0232034a0f7c07d0f2e1bac7e5834f0562083c0d7ce73053205962e48fb70126185a08ec27d08de047209bc34f1f961e3c264850f005a08b431e412382d2025e0778272810f17242d584bd21c6146c31283ff041a418428185e080fb01f404b8087024604dc88f817721fe03b4087858d065211bc22e806d0d4e4684263845f09b61e3c7e5816503de07a450c81af150107be50d8a83035f13e430b416588be468450e82f1176a09f418d878f01be2a1404d8b90826f01f4091813589b241e206cc0ef1959021e0918097010e13dc07a814f0b5a04942ff90ff09721a9c09a40878246025c03e822f033604dc010807b010e036487f80890b1a04f4091807d041a1724696849f07ea131c26d87910ede0e8435186a70c4d04f687f859d05b6083410381650ae2060a06cc123026e0362043c123010d036601083f50702036209bc123012e01f4043820d21c5048e03e83e9012d035610681ae812f136406a841d08de025c06a853f09b2107403e8439024604dc09e85790b92043c846854b0626051c2c684c903d2127403d878f0a5e3f2c07a85fd039f331c0a4413d81aa1ae209bc07d01aa136410681f682470fdc1f881ef099221d418940d5839e1c2406a807d041e073c7f982cd05360a6417a900b0af2025c11784d9086a172484688690a9617a47db84c302ca05843ea83d50796197433e91630c6d03560e7807d05ea39cc09e8297053203540f9864f041e0bd42e484d310d2048c7fb855081ab073c03e820f026e035403e820f022a39cc14c8119027a025c4e3841b0b9208cc7db8093043e131426d40d5839e01f41078e7305320bd42e483ff211a21a406a8fb70ada108c69c42338d9a08cc0588aee846713140f7853d13d1087e83d878e840717240498fb6839f001404b858500fa083c08c8115082a04c476684c90b9234b437680030f2212720d7c579211905263538202812f025c35a41478d4e051a04bc1190d4e025c09e83f10aba136420e80f500fa08240a4814708761bb43c8827d026e10e20a4c07d0412139209ed01500f9025e04b845303e504de2bb85c9190d04a632282e8812f025c2338414812f119c251844d1f221bb43c8827d08ca000a03ec07d012e03d40948321027a436c09b814f0bfe1a9c4c08427165104a6353809701ea131403e8129029e16b409285b50bfe43fc24d84b9026a04e430981490812109c4d3840d0f221de420f831f002a064c28589a4829326a45df843b0dda1e4413e8bb5032615dc63541358d4626bc21386bc8253025c03e81350d6a464c042814707ea143c094413580fa025c07a84c507e2157409a8531028d04d603e855d07e2136420e809701ea131434f813505ae1b7a09ac0970b5e03d403e8c9b062e01bc21c85a708ed025e3538096819709e40cb40b1898a0df204bc07d012e04f40a484c70196447c0bb90ff165202c4593858d03d211bc59240cb80fa025c1838981098e032c1ee8b26819701f404b830709463e443768791098e04f40a483bf1ece17fc5948427093a01b422c8b24812f1a9c03e80cb0a5e025c0a4911f02ee2b6c1fa91a10a1e043c4f240cb8d4e025c0a4807d0196447c0bb90ff0b1a04d408784c71436287403d86ae826b43fc2c6818d03fa0af41a786f90e360ca40da40cb812e01f434f80cb178e0cac09440cb812e01f40658129821e0c4a065c2ef031a07f40a4807d01ce0d3c04e87010df21bf42dc86590e4a0ffc0ed815504ae052c1394097898e1a9c03e809712e2128c065853115b5032e03e86a7012e25c429781490b561a441df8f670536)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee2037c0030b1a01bc0624089883a000c040809108b6114c087808f0132022414590ff02ee316c001858d00de062410685dd018b36cc06286a504c62c1a071c0030d4a2fba069c0030cce2a22064c003152503160018bcb165a28845dc8bc3013a0fcc0ab40b18b6e02e40608dda811f046404740a5814a2a9c3038a68814b18143048a6e811f0204048845d0236023a04ac2251485023e86d841c8103000c047811b0101023e08d801c80ff1a743528a8c804317ec2e38652803f134424c401d80060074010801f00fe2d7408c8b690d422e2c86d80ed021e2b2c0448a0b016245847e68fc880ff000c03f81191c9d007e001802117121a9400f40218232023c3508020811f000c052801d0042023c04a8bc30006035454440958006406c00184ab172a2a241068579021e172451082f10c8a0252052c01d011e000c6c78a88812b037c10e85e30b1a45343ec8fcb0e6202947a3826a811f0084042c68508390086001801d0042023c0428095175e0e9c86c40958006363c55840858006008400e8085012a043c04480ed0ada02c44ed8003018a29ea058c56d03e1023e087800317b2008400e8a21011e2e54058808901da15b4062c0030c8a09a4174916102aa08340c040b180062f6404ac021065e0072047c00317b20216010801d00ff07840764021821e000c03e807f1fd200843528a3f04d22eb203fc00321b60224265801d00fe0b943528a3f160e000c042865b041a05840bf40858006172452687491f9633b4049911d155d01fe86d801d0112021403f408b82c240da042c003027a2a2203fc2f905b6130461490ff224a11442948045004a17dc138407d80063522010c003172a2f5c0ae8a20803b046c001801d00fa0464087801d0072000c5b486a10006282c5b48cfb0df21c6c0ff8b8b02ee436c87f8b7d00422b2a03ec0810d51015600190948073000c040401f82322da200ec10f003e1a8400e401f8236046400f4033800629ea011c0030e69007e001801d1442007c0018b2d013a008c57081fd00662e540c682ed01ce0b0467d812b0df21bf45e187db0e4a0ffc25f90410b7200e428a858d0296124c6908bcb052a345a01cc71b031a07f4160806f036a163412b4037894e10243568393077500ce17680e70582037c10e8645014a042437c86fd0df61aec392873303ae0aba011c0031fc2000c5968cfb0df21f6c3bc84cd01ce102430584a709260dcc1c880851785007e0019065003b046c001801f003a27fc5a986a516a230a487f80ed21b614a42ce8ac109d62c7c0918a5e803f046c001801d05c20adc21a801f148207fc07384cd013a33ec01186f90dfa3f2c5d7871b0e4a1d241828ab104fe30542bc8033161206348a7856f005a08c42dc807b03620bdc60140338006084c19b8579010a00cc2d085a901de19f4233846f236e2fc423781870f820022019c003042615e404e85650bc643ec1f78401079e3b3c0648bf106be3b2a00fc003003a1a9400f8a3f02ee447c87f90db145a28cc2c689ed00f64464237871f0f0a289a00fc00303fe0b6c2608cfb00461be48538c2921fe049438d858d0a52167400f80ed0066048c5cf826d15a900ce0018a9d04da293a00fc003180209b4583401d8232007c00e402d8e36155a00fc003023605dc5ec401d8006046c5108bd917862cb436784c10df21c6c87f81250b1a2b8415e8484800b0e1485f4003800a000c09a801c800b043c3538005000600cc0168d0106fe286c2cd910108ba0fd44f2801f129d0076353802d012a131403e801d00663404002800306fe286c2cd910107ea27941be894e805b01f40168005000601f43538a04806701f40018005062600b643a801c8043163415c8ca0803f02c40364005800600141f783f5003e00840168d0108de1a9c22f402d800a0fd400f83f700061aca010c01f000601f40e280210d4e2d8a010c1770b6a16ac1df85b1010e184c0c98256803f000c03e84d9083a01546808020800b040400184d9005a007c2f8802d003e3404001807d0042127c00284f7029e16b409291410c3643fc243850f00720ac2002c6a7005a001487f858d003e34043148195011e000c010807b09921af40f48253233d007e353802d000a43fc2c6807d0006015401b911f003e0cbc01984c916c62d9403d81e908de2d8201bc07d00060154016801f065e05dc0434033800601f401b401f80fa00b41588033003e066c86d8136803f01f415880330d4e007a02ac6a7041500ce016800300fa16d401980378d4e2b1a019c34f0df21bb40168177000601f43cb86a7131d00b600184d9083a1c2401b8003005a051c24f807d038a136420e84c900aa136c297878f04123f2c01981ce806f000c0168147093e01f401b402d800601f40e284d9083a00b403f852f01ea437c2338209138e00cc2b3814880ff00b400184d9083a1c2402ac00300fa071426c841d09920df402a83f105c6070c23381490a3a14fa02ac00300fa071426c841d09920df41f881c308ce05242828566805b000c03e81c509920ac41a78fcb0f1e015429790df005a0fc202ac00300fa071404a82b105a6022c7ea83f0806f143c158401f800601f45b1832b158d0016694800380fa000c167801f006e01fc00283eb1b861ed431080e3090e446c2b0829f044e0ecc184913b0ab217748b840058006) (ReplayFast.packedGroup 6 0x71216fc27905be032c52681ff04220cbc0e2407d85ea134c03e42f589a60e841a381150362046401c839304d2090c0ae831708a60bd2269c4d5022a068601c8269068e0ac4097839303420e9c0ff80cb0e961bb476684d2834300e4158812f07260d1c16f84d504d234d412b81a109a5135601c81b1097e04641c98347007209a422e82f50c46134e2338316899309b41008288898f1a941a644c5809e1e6422c424d869e08041314109821201ba088c41508ee093203dc47700f6044416d405580aa09b2039c07309e9101607282b700ee1012261c69d0459130601c843b04d90e7e01c839e897f04bc09044bd8c7e1462052c0a509462aca25bcaa50d3a2a9a030c4f300c1128e34280a5154a182c53644a18d3a07aa24fc269093b1a74135401f89660e1400f4487818a01b2170c2e1090b00e4097907885c300e409783bb044e121413682e1090d12160378227031a0eec1708484890f08a40c6806f090b18c40f0447b859a3fca23bc07b00ee081a22fc431232d11662a187ac88a31a745e3444d80ee269a0a3c439028e2ef221cc6a10d4a2fca215cf791efa0d64709442585ca0bbc0df4357830219041ab441f8d5207fc136441b855e07fc0e7441580f201ec10843e58316063464a86a88263055c0fe816a818b115c01c80c481d71aa40e28ecd06410316087811508ba115c22d845310ea107406280eb07ca082c14f82af064a09b415f813109190f9600183bd85ca1a940da83bd04d503ae33f810f09aa03ac1c283ff010612f4223862507c910462548bdc881f2dfc13c8ba087eb090c19043bd8576011435283bc878b03dc2548336877b0f1418d439f84da082c1a7832504860a7a07bc2bb212e03dc13e80d7066d090610586a10725086e19286a1062d0816151821b055d065e7ee819682731a841d340538316063464a81be802b16b409c814f0c2600540c9865480a30904102805100a50cee224836b18bd0b9e223917484830814120836306aa38a2120ce1f06ba3e220d0c279043a090425482e70342032a17bc4b50675018e03184e8843712a41f9831f00f20e7c2124211842225c410d86a512f1086e236821a8423047c10d420f841e085c11341c189664182095c2ed013a19ac67d4095825602520acc4070bd5028e1558001049100de23380370649011617b8211007201141de82bb01ca0fd462b812105f602ac20782e103fe0704208841d05b216d4092839108fe123408686eb0d8e024c390828d0526062c0ac80a288231a94108440f836a09fc35441c184220b9401c83f5008a0484055809918ae0ef4352841d04d608b40c68631072207041df43bd83e209fc0f542118422034e01c80d28423084417bc0390779084610880ab059310340904211881a00e4136820b053e103c16482fb04da0844051c213014615c42ba801484230a7c11582710ca20bdc20e847504220c92164c1bf04160afc16486cf0df21bb4246869d055e16d4158440f837e0bbc10580e50466026403b818d005a03ec37c84af095a0ac41578625205e1b3c164440d807204ba1fdc5250a5617aa1f8c3f105d10f261e4849887f31a740eb43f7813a0bb47c88dab0add000e001909e87eb000c33343f1800619921f0c0030ce10bf600182fc87bb000c64743d5800645821e9c0030e810ef60018fe88777000c68243b5800624da1d9c00315810ec600189fe874f000c5a943a5800624ba1d0c00318290e760018c028727000c4e84391800630021c0c0030d610dfe0018b1e86fb000c4cf437380062d721b6c003173d0d5e0018b9a869f000c5ca434d80062eb21a3c003175d0d160018be4866f000c5fb432b800628ca194c00317490c960018bca8643000c5a2431b8006302218bc00318150c4e0018b00861f000c5f443078006272217bc00317a10bd60018c1085d3000c51342e38006256216dc00314590b5e0018a1285a7000c50542c98006288215cc003147d0ace00188ee8563000c5ec42af80062f0a151c00317710a7e0018bd68517000c45b428980062b2a13ec00316f909d60018b8084db000c5b4426b80062e22134c0031715098e0018ad484af000c5844253800627b2126c00315e908ce0018ae0845f000c57e422d80062c1a114c00314d5089e0018a5e844b000c527421f80062ac210dc00312ed082e00189ac8413000c4da4207800626fa0f8c003132507be00189c483d7000c4e741e980062a8a0f0c00312cd076e0018a9c83af000c55741d580060fe20e7c003167d071600189888387000c5a541bf80062cb20dac00316a106c60018a408337000c5f8419580062f7a0c0c00317dd05b60018b7282d7000c59a415780062baa0a4c2c30565051e34e8bba814f1a043418024814740bc05380a321de006c11482fb01d606240df90fa827b3c040f58f52826f0f6c22341358c8a0bb430f87130b4500de204860b01ae039401b840e82631df41b6412f8102024422e8122825704ac5048605141d04ae30385de8247046c022411d87623a82084c0031ac1041e7018f5d017a39e2074c0b71d91026600185ca8113000c4ed406f80062a22022c41d00060224040809108b6114c087808f01d219fc26082db01320a2c61490ff02ee04bc22891250b9a036c2ec804520b6104403783251fd2031407a830f016103d67018f5b06c63d72062c00301c6)) (q (ReplayFast.packedGroup 6 0x1102014c0130806179a00ec22505c2076a009c685028a11b400480130aee15b42bc85cd0baa03b483e91530052005400e4029802619ec1df401d821210c404681111cf639fc741839503b5004e009801d02be434a00ec68508da002400e90a70a6e1b7200ec145002617ac00e8213041a11b4342800903f243fc1f585b902be109422e806d08de41f4345868d0cfa11fc24d8297052a18ec8e381210f7604340aa809300ae014418e813f0052077c1d940298ade1aa419081c50052073a09fc7250fda078a02bc42502da0a8c0ab81950266190c0b5401d8d0a11b4004801321fe05142f5801d043204fc0f3868d052e420a00ec68508da002400990ff029e049433b847f02420bec13987cf0219004e342846d001217448a985a50b3a03bc2d685ab07d6051422e806d0cfa0074309813f011a044400981b7013239f47448e811ce239fc73c805706b61ec20bcc39b07323bc20a2c14502bf184c30e8192828b173c87f868521a6415c00483d7205e048209fc61d092104d62b6864d0b8e05bc2af412d97c204b409a813f026504b65f0818101ce0c0426784d10b92100c09f8133095a425c22b84610dd61bd40368be71f96102430b847d012604b209fc11b030104d618090970dd63f2c3528181166e33ec22b806c82670824099846d136d04ce104811f0d4a2692098cf530491034e07b80d281170be404540238cbe008a091c1f106fa0b8c0ae81ea81ef04cc09882cb042a422c05a80f7024504ce08a82cb042a422c05a8131001204cc15c81d70d9e13fc80586f9072211a43854133826203de23380f682630b2c10a908b0012045401c808f016a0b8c1be81f103d60b0473981c5026a117418340f7859608548458009022a00e4099813105a639cc2ad80f70d5104ce08a82cb042a422c004832b1ce6156c19080f7854203dc2714131859608548458009058e0454766807d01ae182c37586ef0b1a3f2c3978e73211204cc122821d05ae1b3c1bf4123a02a06d207bc2cb042a422c00481150b1a16bc01c80f700fa0cac27f833681ef0b4c27f827c816b1a74004407d9d9a1f8c249405f80be02d417e807d0c16048c4e98ecd0dd63f2c55980f70d9e2d5207bcecd0dd6083426781cd1762188c22b8c1280fb01f460640b5971a01f602f86a108f1017e08f82fc80471a740da400980fa0024011803900be0b6419380b481eb0dfc0da83f50d5102d603e8009004600e402f808f019602d40fc83bb03221a4a065c0cb04da0aec0f840cb856e0afc10540b5801201f4011803900be023c1ea82290066076c0f0806f032e123202fc039045208941f081db057a0b8408a83e90112112c1134053823204ba011c07d1cda103403e8009004639b409040239cda00e4097805300460efc2ff81e1045207a41c18032804739b401c83d51ece03140118657010604247b081730431014e736806e801301f40048179005f01f40048e6d05910026029807d05920c0410b811907d200bc32f8579040a119c046811108ba11bc29391451e560024098815f07021fcc39e828500ce01e406f8dbf1cc63984732805f189901e612981fd0761019e0e181fd0625002600483f11cbd00be03e8053059200e4167821706120b741f48119005e023408880670cae02d473c8079019619bc743845320a9032e0f5839104d608b42568614816b0b2410b811900ce195c088808d0072001c1f480cb0169019e088808d0072001c1f4806701963a4401180b587d2371406080b51d1e392420083cb07a204c4205852702bd032e03c81fd04c60a2413d822c80cf04440468e791d1201e43348695057207ac1c8822d095a0fda017c07d00a60b2401c82cf042e0c2415083e9023205142d6819d029e07242788281027e415431a8017206640342f68341005e019c7b08357030e03d42e986951ebd019e01c807900ce027416b82d304f60ae2033cebf03a23b42017d00d068213c401c8217005e061c03c80cb01ee019c0e8c25f0cd20d3207bcdd71d8e1a540608ec50ba63b0a065c0b5013a07446fe82db06560c7c174407986fe06d413d86a880cf3a8c7638de301823b942e984711dd210d48b68eb6805f00bc05a8217030e386405885d30d2a385a017c2171da63b6c76b8ec10a2e061c05885d31db200bc1328eaa80a701f408a80c500da020401c805300ce081c1be81f104f21a940f5820505be023410884150e960804634834b05e9019e01c8115018a032c12184a901ee0934102807906da019c13e424d807221d41de407980f21bb43a586eb0efe1f9c03684a90576039417280390af2081412684c905120dcc18284cb0c8a3b9c2dc8275041a1aa40c6873f04b23f6213ac3e50bc61634283424d85ca019c131824d0c62062c0c6901d06fd090e01c8275066e0ca484b86a500ce0c6c102c2130029032e08a82e5007212e40928467019613241448045183e0f72065c4b9022a049423383dd098e425c033c6ed0e96032c43a809880a700e403e8115018a01b4040834f055e09b4105821d01ca0afc26082eb0dd61cfc0338325097204941198053031a08340df4067822a00e4136834f043a0abc062806d0102082c26086eb01ca0afc175873f0fce3b9c2c186ef0ef61bc43b8877f0c8a132c159841901ae090c204839f07021fc4102860d0c06019c21e420588de081217ace79041a) (ReplayFast.packedGroup 6 0xac235802b001611bc79a8f2d031219cc0eb402b80163cd40158071027a37da015c4e100163cd40158f3102ae37da015ccf7008e3cbc01583a9075a0c2c22387c10016060c7938f351dda3bf4796905104ba3cec019907f067609ca023c00b1e6a00546fb402b9bee3bf40058f3502ae005409e80471e623cbc03887591dda3cec01580cf0a22012c19a811d055a115c22e84491cce3cdc79e83cf07a214e433185ef1e723ae41d2858100c5012e1858cf7085a10a41e683c8801737dc086805d1e62034c0388379028e3cbc7768f2d0016012c79d824f047a014c0f8404b86f210bc06e400b81a601c402e8f3106f2051c79790e500160ebc0e38eed1dfa033c796810d0056399c025807300ea037601c867b0c66149c02240759e5a3bb479d824f047a01dc14440739e5a10642178f3b049e08f414580dd051201cc36d400b80ba3cc4069807106f2051c7978eed1dfa033c796810d00564394733804b08621d6420c842d0852460479d8053047a0a2c0f8827d01ba01d4005410d821a034e02e8f3102a20ddc79785770af602dc75c80bd1cce067401c81a718921d843ba816b071a014c04680d31e59069e2a085491e721f3c793419d80ba3cc42358150821b1384038405d821a3ae402e819c821b01740388371061633dc02d810d1bee057c79785251f3a02f4733419d80e202dc6fb405d8ba63ce40ce8f2700ba404434a8f3c833b0f442e985d91e6e3ce42c08eb9009f150c0ec85bf0f7a1c5c027419b9b5e13ec12541999c763ec40a88fa8832f047c0c04195816602f46ea4193a27e3e420c0c115042e085411281810112083c04e811920f6091c0f04191886e1544143838f20e106060bc8e6d042e087a0bcc115023205e410a8217023e083c0f08225011212b48aa8f9082f3085c08f81da81870274061832d0da611cc0d54177865605dc08f8a1c82ef05dc51b80130d4a28d20bbc17708da0caa0bbc6ab146905d616382c5042105be256801d084105b63508ab282d70d4c0ea401586ca00520b4c3f30029057e1b1801482b30d8400a415786be00520a8c35d0029053e1ad8014828f0d6400a414586aa005209fc33f002904f61b38014825707f4095403f86ee00fa043c177010d04d624b8150809f013c22c40a3853a028a099c2f70071027e072809e8137133c04d40a7814e096a096c6a50d423012090c6a50d422d52089cef902f2395a083c4a7095e07ba074cf53005100fe23084308003000401f8c3106d604f2058c0b10b6e03a470140c9820e03248c44097882a005418a811f012e08042264097823e2b6c1818096821b153c09b8350818f077406391571c9103e63528a5081df025c00a402380460e9a076c4bd0c8a2b5a071c049040212f452840d99c463e540608f688193030405d8e8e810b021400440c7816e02cc6e2409788564484707835d1eed01461fd872880530dec0288014803b0c7c00ac029012e0a8c230809700520a8c00a811714310056014809705461b9404b8029176a007406380c90029031e04b80290df2185c04987810fd6102417884cf054618fc34d843d0b720cf42018286803b025c0148bb5018e04cc25482a30dda3e4400e80c98052025c23682a2812f047c0638133012e01dc16180c90df21bb4386848d033639b40ca40c9823e032410b811505d21b3c0d7816a818f0464014811b0545025e07b815680af16bc0ac40298052015a043d0d5080e16ac68783bf096a13440d3402988da00a202bc6a5002900a6350819b0026038a00ec0150d4a051c86a8ad8802b007400a8bba803b047c0c0401583020054099801d022628a200ec439002a04cc0bb812c802b060421c90d501e200745148015166e021c0964015830210e486a8aed096a0b940fd818d002a2dd43188be12132123c2d58489062100560c0843921aa2bb425a8301002a0b545f083491ff5007608b8180802b34040a340138d0a004c2368008802711b400a80130b4a167407791530bb619f42ff85dd02ea16ac1f5801d08ba11bc8bb82730f820144099816d068a109c187401d8232005600a83eb025d005609080130b5a16ac2ce85a505f6025c21180db02d20072009c01321aa125487f814f0bfe0054109907d07d6117403680258452078421381e88027015c00a8013005239b42d890a7052e0a5414c838701b20092014c01503f243fc83e83eb0026023401485e107de0434063861d01de03b47fd849b096a044407c820f0e0a045409f8e590d2a397207cd0ff01da3fec25a810d00ae031c30e8025002600a42f0801501f2051409a816f07a20aa20a2c0ef216e086207cc02501b20bec09040ed821a015c063861d004a005414b8295059e036607780d904de05a410c40c7802600a42f083ef21fe00540fc907d07d616cc82b868b21a611fc241849b08de044415a845d238e0fb404980c70daa1b5c376874d01da03e410581f103de081c1728305063e1d1c11e836e821b004c01485e1002a04342d9868b05320e5a086c013021a120c2c582a7054219dc138413f8452078406b86f3013a0caa086c013087e3fea076c1330aa603e40dc84108053015c00a80130ae615b42bc8025063200a202bc61306461204345402984320be40cc858b09061a2c7fd8675052e09c200ac01322a6178c2bc8015005200742b6857300260efc85386130532))) (q (q (ReplayFast.packedGroup 6 0x1c343758fcb01ee013436786170766024c039ce730532019a026c70d0dd61f9c7e584af00d639e408a811900260bc426786170d9e18b407d80930316019c01085b90b82171434d863b04c20dfc0f2845d009a07ca010c70d0de21c7474287050d2a1634010823b036501ae07b80391cf2045408c8013043e0224114822503c212bc38686eb05e23f2c07d86cf0c2e062c101822680cf17247db4059807239e408a811901ee004c2bc8eb30016022410f8229044a0784118823b095e0bc41c581a318c9013e2618256809704dc18a403b80fe00de0b68a8a805f02d40f540218e1a3194375858d0fce44dc3824007800e11ac22d846f004e0084001800708d611bc010803900aa001c235846f08ca116c013802100da00dc01d804b03ae0c6c6c981a9005d012e23a81e902ee364c0ae8328807700e420f802503fe07140da847506410096105829f08ea0c92010c00708b6009c232846f08d607e407b802500ce00e401d81fd004100ee01c8023038a454c07a4025804a00ea010c22f045a0084108403b800e116c1f481f2804b001c22d8027006e07e4235803908de119407b803b1b26454c10f84a3004900ee0258008804311d414440078042114c22e803b0072001c07b803703f2013c08c915305fa18cc03984c303fa008c031806b00b21272039c25703fa0e9c1f481b120da087a035c1e920da05da031c1e120da0b8a02cc1f900ee035c03e8e5b0b1a3544046404f8042114c22e803b000e03dc01b80090232012e0838039016a07ac116831b04d60ae41a6807d05e208740314021800e00ec0fc804b00421a14167908b0011008607b804f098603dc02781f3004e00e401b81fd004600840918cbd0dd63f2c02c8cc7016a0ae202cc0b50699008607b804f03f200841fc404f83e600e401b81f9074209a412b81b102ba07f41a383a70042087a025c027007600e400380f7006e07e4233801303e6012c0fe804d043e002433083a6809b00e4083804d04520b4c35481f1228a3e440b086eb03a60dca026c04d03c20714171914502aa0584094837c809b32f43758fcb035207a40bb8321228a331c0b0832880970a2411782570352084201dc11f000d009e0408090800f009c08d846d08ae118400381f90096138403a8571009e01ac02c817f009a022c8d88d3d007601ca045d013011501360fc857100d600dc86a90f3009901660fc900d00b20dd400b91b121aa16bc2b180b080d73d4c8ca86c102fd013e0fc8007004e01d426e84e1009611b422b84610cae01ac02780a9014a00fc7a9919502fe00f430c837481531efc2e480a8809f013c03640a5811e030404bce25028a38ba047cf971f4a051c71b408b8cae13840fc808d06ea0324181809700923912035c027000e07e403a85710aea1384236845708c200dc86a806b0b5e050c199804d02760b4481c404d8c6602c418a804c80d7009c0fc84e120a501360678479012a1a9402f404b804e001c0fc8075000e009c22b806d023611b4230803703f215d402680a501a625b452b804b09c21374178808f011616e42f3806b06ea02c42d5808c80d70c54007815302ce01aa069c1f9006e001c013804d014a115c236846121aa18cc27080b1062a003c8ca80cf08f207fc09040cf83f2036405c80c1028e3e8a05cce2d028a38d2058c63303f202c41818479019e38d405c8de0819f03042e140a588da115c010404d8ae2115c036811b08da118401b81f9009a00840fc896d14ae012c27082f1011e022c2dc85e7013202940fe8ae30d3a2b92052cb2f0d3a2cc204cc6490265023e10081ff0d4a2b0a045c4cd011607f43678ae30dfe18fc315408b95722cbc444863f078d01d622b846109c2015e0c381890f8203a2003c057004e046c2368461000e138426f824f1ea604cc0fc8075060602c40648dd904a2418203aca8b0d3a2a3202bc027023611b422b846100ea29b402b869d14dd01d6045806d011e01d486a84b7084e25ac3558968811f2a1421389608117029402b808b150a1824545408ba1aa01d610080f880af298c10090d5148d001e0038027806e0b22003c03708c2115c236811b09c201d40038027224a45cc86a865709c207e407185c71a0217a422f808d06ea374c04b8e9c804f07e482d8eea800f07e452282ff21aa18cc8b982d120b617ac02b8143004e001c698407588da115c230808b011e0b441118075026243542f9819b04e63154014408fa24a18cc82d8f07061a09cc3e08028811707e452282f900ea4494319905b1e0e17ac138822b01b501d617c90c3051e4172017c037005d01ce26880731e9a4062039c4d10c7240147824021811644540108c1a8097012c10081ff1579012e56e81fd165100de08b811500e6012c04c83bb00ea099c0258099011e07fc105807300260ac401c841f0836031403684cb006d01d60258073002604e40df40738096045403981b50d4a06fa039c04b022a00e420f810f013207fc10580c5053e01b423a832507561072011c0230369012e08b804a80bb18fc3228a7c809f012410080ec80970454025804f01560212025c11500960174009811501561a840d0405d822a00e402981f9009e05cc02e4063833e0e2a02ec03904da02ac1a7821d05d6082c07280cb055e07b4246404f822a012e69a8108808f1604027402b817a02dc6b280f28017) (ReplayFast.packedGroup 6 0x379a05fc065004a194a038c67b0c65011e03883951d763ca40238f44817b195c0b18020817737cc6f781591be902c65d080b1178902d6056840e816327045fc8c0507ce2dfa056c27f044102ae5038177143628441c189528003084c0c380010311027e03881951cdd027604e809f1d3602ec71a409f818202fc6e8409d9d0e3dc405e8e0c8137393477180bd1bc101568b9873a8007015400140958382000a049cffd000500fe01f8002810f021c001401f803e000a044c4a500050216247800281070a44001407b8672000a03cd057000501de383800280df4354001406788c2000a032c4570005015e258800280a711ac001404f823e000a026c117000500e61fe80028067137c001402b8966000a012c46d0005008e26e8002804300840118e3702b238f2011c01502be3eca008c003070a12cc0088331004a31446298022804b000c1c284b3004a369c6d48022804b000c1c283fd096604f46cc8d9b00470b9c00f40219f36389409e8f968027053c0ab8e36801705a48c3400989c2000a002d0130007009408a80090006014c0268083000a087a004c003000a0fe2001c45d004a045400981f3000a008400185b90112168c0194003800a00ac0128181000a01bc01c814d0bce16340108009002607cc012800500de00e40c080070232002c0018175011200cc25782f1099e037c66381050df21bb43ed8cbd0d1208fc1444021804a00140c0846f0046022401085e70bd21484845817b0db9008e012818100de046400285c90b8a008c3e7817123620dd4015c0210111008e179904c800b00940c08065000a15e422e846f08ce015a002c02300f2116c002402380ce01e4041802500de00e40c081f3099e013c07e8103000e000c15a829900ee01ec01182ed19f60274219818d01861be413b826903ea1c6c11b802a80f717241db406780ce021203cc06701aa01360048685004a01bc01c818100060f4c05a8175095e0ae4135822d069a0bc47c884cf043a1bac363804d05263f2c011818b02c9019e08a802480cb009408a83ff004a00840378253010a0194003806680cb009401083ff05b6019403782530b2612ac03d82c500720b4c1f78181059a03f423d80ad05ae0ec403c82dd043a0e8a042c0650d3a0ae2032c00904aa0194041c083004901be07b8024808b05146f840258072009425f804501090096233802480cb06c4022834680bf04b42288bc4800b017c00282cf2116065c02f40058072001c02f80f708a6117431982fd032e04648458d471a8a000c36e804f00ee11242228e87019202347b483b90009017e06282c880b3017c04a4055a1aa004c81240218806008406a80028043100c1ff805900aa019434280f70072001c07383ef01e20b1c088808d08aa1c340108093013a1bac24f80230b923edc0c5806f05e202d439f821d069901be7db82992115019607b80390012454c179811904d20e741da8257000610ec04f86eb074e026c10f40558806015202cc3ff080605e402ac1010591011608a80b1008a075c352806e808b02c420e8065097204943148055008a032c14f822d000e043c05582e5000606d402c8a4c819702c420e80650972049431480550d4a02ac21281bf04660634087800300ee039415e800701961c8c376871b229e08dc0a440cb8466043c001800705f640bc0498625051a0abc25686f68163119c03240838302454a032c115004b00e409782c900ca01540418025090d020e1648039000e04bc065848500ca0154022842500060c143a586ed212e0f140758ecd080a086c041822e80cb00e4009821b00ca09a4350826c80cb004c2428425007204bc00180e50196001c2548ecd0dd61bbc376877f024e1dec3a580b10af20364182845d00da10240d483a709961da421385ff0c1a180c11a846f0cfa1cfc31d8065031e10f40b7813f09d9036601c812f0006004c158845d035201b2058c01303ed02a605480b081ab046c029c03900a5034e7ca8e9b0736033e0d6802e817302e47b240c99ede051c70640b181623e4a05cce09028e3daa058cfa1028e38ca017c02f15b502a6054814502a23882054cf8b02be38aa052cbbf0952269a048cde9029e3792045c0910116057c0ac8e1481233de470980151f01022e707813d1ef5020678f815f1e2501f60a38f1480c7018c7d18e35028e3e5203acfaf02be38e2039c159002a38ca035c1a5049e45cc2bf406380c63e340a88e2280c7057c05c402f8d4a2bda001c02f0006004c1204003800600be07b8063005e0784108800700ce0354035811505c501ae031837d038a00e40f8821d00120b0407b844b0421018e0358063072501ae0cb915280c712841798197092a422c1088297022a001c237864f07a60b8c033830705e2018c0e28cfb013a01aa031c11500c501ae1ff830700260e4c0ba8211038a06340958d210b72052c8e3819080cf065c23b808d00410166202874a809b192c7c8402d84721b0a010cc631cf2016401683010cbe39e40108009070209541b487f2805b00e408a811901ee0b8c10881f105e201340e286cf005a1be2026c5c91ce617a414c83ef00ce024c22740218072045438686eb1f96008416986170d9e024c03986a880431c34378871d095e046407b817500d639e408a804d04a6072c01085c907620bbc37b40219d0a1a5c34c8020809b)) (q (ReplayFast.packedGroup 6 0x20a002c03300460194002804d000600bc03380250016176c2ea800d0aa20a1c01f8f3300fe028413982230be500367fd80791fbe1b72005c033009a000c0178067000200a400583850786174403a400580ca009c0038003005e019c0128001009a013c01980051ea6002c00691950a4a426400880a30082093c124862f053617d400f4011805e019c012800100e201643e4809c801b195c01e8013009601cc024841304c22e9c06b86a116be34045d8400b804a118c01f80ff23320202002c657008a00a40778035011e09842ed8413174e0f040058ba0800700bc03380250002019400880270066000c002808b002a195c010841304c22e9c005856b1741002e0b4801d0bf1001600b805b000201940338019004600cc0278c1706ea000c00887c1004a09cc050807d0ab2441c0028499017e0f6409a85e10faa084c01d40038022000403280050a9e005c0278033009a009c02d8043001a1f040178067004a0dd406385db0baa00c4005806f0006024c03b8ffb22223f7c050801b02d201540238e9d005a39d200dc0b51789002e1ba85db0baa009400d8657001606942bf9135204a015c2a2400b86ea176c0128071016201640b4800b0a5a026a00dc02504e602840308fdf02f643c402c8038802f01943df83510ab2004401080650f7e3d3402f806d004e0d442ac8011000200143e0802f004a17a42f0801504e6005c0458261174206f40a081690a89004603287c100ce009400083351ea6022484c800d03e61efc19d8011002f0614139805c80030094033802f01aa013c03d801b001a005c8d885af00c600ac8ca8001006d018e06a801b002e46c42d7800d00ce00bc03d804d004a01a40318059049e3d4c0dd8007006901a6012907f0c6645cc014856320b5018e031919500d5006e0328067005e0354027806d00f60134012801b00d20d0c7a9848b0bc2093c7a6808180b201ae0cc806b02ae053c71a406b9c5a04f47d14069804a00a400a808b0f820d442ac802104e609842be80bc80370194033802f01aa013c03d80330046013401291a70f7e01fc00381a5006a4724035824f0bfe01140778067004a018c7ff862f20b2023c2fa80d104c2020435b80690035020601290d10dba15f4024407f804a01c402c806280f701bc042808c80ab05a40894039813a026c0be85db0426027c01880d3007202dc6e8402f8cbe014c019806500ce002402a807b0f8200bc03f854f0f7e00340498027002e0c54027806d010209cc0488057010e19a47c1409380de0f7c03b868b02a615fc2ed817e8123197c048824f034a15fc0be83748123197c23c863f018e14d40b480ac81030194013805500a6019c004807b00fe1efc00b8315005e030c02780330cbe01840ad817b238e1a3c040866f018d020632f809d02fa176c109809f0062015c069407f805e0154029806500ce002403d87c1009e00cc011865f01021564030815b238e194c8e6868f0a02029c1ec85e10bd20e240de807e805f0154029806500ce002403d804d009e009c01780650cbe4704040c05301860202017c5ff00f61f0403687bf062a153c291800d002e416c7ef8273005e19a4063402f8cbe021c01780c6810f015c29a402f8cbe01bc03b815302fe14d41068169015a00bc0558b27134e02940c9407b80f600a4077866f0cd2018c7ef808e80f703fc218809080ab00cc026804f00120194013805300ce021c049807b010601540078fd1232a0242049c7c1010e024c7a9807f0f7e00348ca407f830a01fa049c56b012a16bc8d883510f7e1564040c08b0cd2008202ac65f005203bc040866f00aa018a048c03d0ce619bc0cc40818cbe00a4077866f0cd215d40318fff011d01de04c80928097012c03b8df08097012c78b813d1e2901f615582a501c101160228f1100fa37ca022c04502a2057c787403d807a02047be813d1efd02060ab81511f0101de6fa814f1be501ce04880731dea054477b407580460f8a039c091018204f4779401380263ecc71e81511f55005605d8081002a04f47884045808a37ba007c5c9001d017e0cb85e8809705440ab8f1e807b384c708814f1c2900d601a80b880730e640674035806a05140af8e06806b38140a88f62806300d401880090152019c2189195007a01da01ac009006200d47158e33029e38e201ac035027a05447d340359f5e055c7d04031801200c401a807300e900c60048035007200cc0184039988e057c6c84031806200d402580391bbe38cc18e802b00ca1efc06a80170166373a02bc16900bd00e603280350062012c0af8ee1063a00ac3df80d5002e02bc74b402b80560c4201ac03100ae025c01a8039012a0e14011802b0976111c062403580ae00d404bcd9f1ade149414140358012030c04b83db1dbe00d405b8f92812f030c01a8f9300ae3e6404b8315016e3b7a04bc0310066111a02bc097006b38846238031006a112406680330a761a5471f4035988e00c406487c11c02311c0188f01066a37ec6f58057085e10a4011810b1c8212646ef803507b21c0c2628e3e812f025c09e8031018600246c880cb0886007a065c031018600246c880c9818a10a400f40c580ee007c01e872909e613bc29984168187019c0328334812f04f40048f92812302446f34013802638bc09e8fa4811f023c04b815f02a23e3a060c157029e) (ReplayFast.packedGroup 0 0xa6002400180670002001c026800506ea00d40288647001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29781 : (runProg 6 (evenMask 217) (s29781,get4 s29781 0) p29781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h63 h64 h76 h80 h103 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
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
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1215 8),Z5232,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5808,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2953,(R Z6813 u68 68),Z2953,Z2953⟩⟩,⟨⟨Z291,Z4351,Z291,Z291⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5363 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6976,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,Z4547,Z724,Z724⟩,⟨Z1606,Z5494,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6372,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7312 u75 75),Z3467,Z3467⟩⟩,⟨⟨(R Z1037 u92 92),Z5104,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u45 Z1880 45),Z5633,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3718,(R Z7706 u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4171,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1261 29),Z5263,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2158 u44 44),(R (R Z5964 u68 68) u74 74),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2985,(R Z6843 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z317,Z4403,Z317,Z317⟩,⟨(R u93 Z1490 93),(R Z5388 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6130,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7029,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4616,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1729,Z5529,Z1729,Z1729⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3536,(R Z7373 u75 75),Z3536,Z3536⟩⟩,⟨⟨Z1101,Z5135,Z1101,Z1101⟩,⟨Z1947,Z5677,Z1947,Z1947⟩,⟨(R u120 Z2764 120),Z6658,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3774,Z7771,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4247,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1328,Z5305,Z1328,Z1328⟩,⟨(R Z2212 u44 44),(R Z6006 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3006 63),(R Z6875 u68 68),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u8 Z372 8),Z4462,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),(R Z6184 u74 74),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R Z7096 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z923,Z4723,Z923,Z923⟩,⟨(R Z1787 u39 39),Z5556,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6478,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3591,(R Z7514 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z1140,Z5162,Z1140,Z1140⟩,⟨Z1973,Z5719,Z1973,Z1973⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6717 u68 68),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4308 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1370,(R Z5338 u20 20),Z1370,Z1370⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6052,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u64 Z3053 64),(R Z6922 u75 75),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z533 u12 12),Z4520,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6248 u75 75),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3418,Z7147,Z3418,Z3418⟩⟩,⟨⟨Z967,(R Z5077 u20 20),Z967,Z967⟩,⟨Z1830,Z5598,Z1830,Z1830⟩,⟨Z2628,Z6534,Z2628,Z2628⟩,⟨Z3645,(R Z7641 u92 92),Z3645,Z3645⟩⟩,⟨⟨Z1172,Z5208,Z1172,Z1172⟩,⟨(R u103 Z2022 103),Z5758,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6745 u68 68),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 Z1231 120),Z5240,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u45 Z2084 45),Z5844,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2962,(R Z6821 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R Z295 u72 72),Z4360,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1469 29),(R Z5368 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3183 u61 61),Z6980,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z750,Z4572,Z750,Z750⟩,⟨(R (R Z1654 u92 92) u128 128),Z5501,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2519 113),Z6402,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7335 u75 75),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z5110,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5644,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6596,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3737,Z7735,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4184,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),Z5274,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2164 108),(R Z5978 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2989,(R Z6850 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u103 Z345 103),Z4415,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1494 93),(R Z5403 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6138,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3276 64),(R Z7056 u75 75),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4667,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6450 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3545,Z7491,Z3545,Z3545⟩⟩,⟨⟨Z1108,Z5141,Z1108,Z1108⟩,⟨Z1951,Z5693,Z1951,Z1951⟩,⟨(R u120 Z2773 120),Z6668,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3797,Z7784,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4258 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5316 u20 20),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2223 108),(R Z6014 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3029,(R Z6890 u92 92),Z3029,Z3029⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4476,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1527 93),Z5434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R Z6196 u74 74),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R Z7107 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z927,Z5059,Z927,Z927⟩,⟨(R u103 Z1797 103),Z5570,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),Z6486,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,Z7540,Z3614,Z3614⟩⟩,⟨⟨Z1145,Z5178,Z1145,Z1145⟩,⟨(R u103 Z2004 103),Z5732,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6722 u68 68),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4319,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1383,(R Z5345 u20 20),Z1383,Z1383⟩,⟨(R u108 Z2285 108),(R Z6057 u92 92),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 Z3059 64),Z6949,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4530,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5467,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),(R Z6262 u75 75),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3430,Z7168,Z3430,Z3430⟩⟩,⟨⟨Z971,(R Z5085 u20 20),Z971,Z971⟩,⟨Z1845,Z5603,Z1845,Z1845⟩,⟨(R (R Z2653 u20 20) u56 56),Z6546,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3665,Z7649,Z3665,Z3665⟩⟩,⟨⟨Z1184,Z5215,Z1184,Z1184⟩,⟨(R u103 Z2027 103),Z5774,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z6758 u68 68) u74 74),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1238,Z5249,Z1238,Z1238⟩,⟨(R u109 Z2121 109),Z5855,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2972,(R (R Z6830 u68 68) u92 92),Z2972,Z2972⟩⟩,⟨⟨(R Z299 u72 72),Z4370,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1477 29),(R Z5375 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6096,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u128 128),(R Z6990 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),Z4584,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z7354 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1070 93),Z5118,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z5656,Z1930,Z1930⟩,⟨Z2753,Z6612,Z2753,Z2753⟩,⟨Z3759,Z7742,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4210,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1309,Z5283,Z1309,Z1309⟩,⟨Z2179,(R (R Z5986 u68 68) u92 92),Z2179,Z2179⟩,⟨Z2994,(R Z6857 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u8 Z356 8),Z4427,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1498 93),(R Z5410 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6150,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R Z3290 u56 56) 64),(R Z7062 u75 75),(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4698,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6458,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7503,Z3572,Z3572⟩⟩,⟨⟨Z1117,Z5146,Z1117,Z1117⟩,⟨Z1963,Z5705,Z1963,Z1963⟩,⟨Z2777,Z6680,Z2777,Z2777⟩,⟨Z3811,Z7805,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4280 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1358 u74 74),(R Z5324 u20 20),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2271 108),(R Z6022 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3041,(R Z6903 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4502,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1531 93),Z5445,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6210 u74 74),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3359,Z7116,Z3359,Z3359⟩⟩,⟨⟨Z933,Z5063,Z933,Z933⟩,⟨Z1815,Z5578,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R Z6502 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,Z7544,Z3632,Z3632⟩⟩,⟨⟨Z1154,Z5185,Z1154,Z1154⟩,⟨(R u103 Z2010 103),Z5738,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2870 120),(R Z6728 u68 68),(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z3857⟩⟩,⟨⟨⟨(R u8 Z249 8),Z4328,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5352 u20 20),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 Z2289 108),Z6062,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3067,Z6959,Z3067,Z3067⟩⟩,⟨⟨Z671,Z4534,Z671,Z671⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5474,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),(R Z6280 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R Z7249 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z985,Z5091,Z985,Z985⟩,⟨(R u108 Z1852 108),Z5611,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2661 120),Z6556,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3675,Z7664,Z3675,Z3675⟩⟩,⟨⟨Z1197,Z5220,Z1197,Z1197⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨(R Z2916 u61 61),(R (R Z6770 u68 68) u75 75),(R Z2916 u61 61),(R Z2916 u61 61)⟩,Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1248 u72 72),Z5258,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2136,(R Z5956 u68 68),Z2136,Z2136⟩,⟨Z2978,(R (R Z6837 u68 68) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u8 Z305 8),Z4380,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1486 93),(R Z5383 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7012,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4604,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5519,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6420,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R Z7365 u75 75),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1083 93),Z5127,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5661,Z1940,Z1940⟩,⟨(R Z2758 u56 56),Z6622,(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3765,Z7754,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,Z5298,Z1321,Z1321⟩,⟨Z2208,(R Z5994 u68 68),Z2208,Z2208⟩,⟨Z2998,(R Z6869 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u8 Z363 8),Z4450,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1502 29),Z5420,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6160,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,Z7083,Z3320,Z3320⟩⟩,⟨⟨(R Z907 u20 20),Z4702,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1762,Z5549,Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6470,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3585,Z7508,Z3585,Z3585⟩⟩,⟨⟨Z1128,Z5155,Z1128,Z1128⟩,⟨Z1968,Z5712,Z1968,Z1968⟩,⟨Z2787,Z6704,Z2787,Z2787⟩,⟨Z3823,Z7844,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4296 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1363,(R Z5330 u20 20),Z1363,Z1363⟩,⟨(R u108 Z2276 108),(R Z6036 u74 74),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3049,(R Z6913 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z479,Z4515,Z479,Z479⟩,⟨(R u93 Z1535 93),Z5454,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,(R Z6224 u74 74),Z2435,Z2435⟩,⟨Z3399,(R Z7124 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R Z958 u20 20),Z5068,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1822,Z5589,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R Z6516 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3639,Z7625,Z3639,Z3639⟩⟩,⟨⟨Z1167,(R Z5199 u20 20),Z1167,Z1167⟩,⟨(R u103 Z2015 103),Z5745,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2878 120),(R Z6736 u68 68),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u8 Z262 8),Z4336,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1414,(R Z5357 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6069,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u108 Z3086 108),(R Z6971 u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R Z695 u16 16),Z4542,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z5479,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6356,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7267 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z1019,Z5099,Z1019,Z1019⟩,⟨(R u108 Z1861 108),Z5618,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 Z2672 120),Z6572,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3708,(R Z7689 u92 92),Z3708,Z3708⟩⟩,⟨⟨Z1201,Z5226,Z1201,Z1201⟩,⟨(R (R Z2051 u39 39) u56 56),Z5799,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u113 Z2933 113),(R Z6798 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4126 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5233,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5809,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2956,(R (R Z6818 u68 68) u92 92),Z2956,Z2956⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5364 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2315 109),Z6082,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6977,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),Z4548,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u64 Z1624 64),Z5496,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2516 113),Z6378,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7323 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R Z1038 u68 68),Z5106,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1894 u39 39),Z5638,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2694 49),Z6586,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3719,(R Z7709 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1281 93),Z5265,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),(R (R Z5966 u68 68) u75 75),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2986,(R Z6845 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u103 Z341 103),Z4404,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1491 93),(R Z5398 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6132,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z7051 u74 74),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4655,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z5530,Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3538,(R Z7375 u75 75),Z3538,Z3538⟩⟩,⟨⟨Z1102,Z5136,Z1102,Z1102⟩,⟨Z1948,Z5678,Z1948,Z1948⟩,⟨Z2768,Z6660,Z2768,Z2768⟩,⟨Z3793,Z7773,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z88,Z4248,Z88,Z88⟩,⟨Z1330,Z5310,Z1330,Z1330⟩,⟨(R u108 Z2217 108),(R Z6008 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3009,(R Z6876 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4470,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1508 29),Z5428,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2381,(R Z6186 u74 74),Z2381,Z2381⟩,⟨Z3333,Z7099,Z3333,Z3333⟩⟩,⟨⟨Z924,Z4724,Z924,Z924⟩,⟨(R Z1788 u39 39),Z5557,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6480,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3594,Z7523,Z3594,Z3594⟩⟩,⟨⟨Z1142,Z5163,Z1142,Z1142⟩,⟨Z1974,Z5720,Z1974,Z1974⟩,⟨(R u120 Z2817 120),(R Z6719 u68 68),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1374,(R Z5341 u20 20),Z1374,Z1374⟩,⟨(R u108 Z2282 108),Z6053,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3054,(R Z6923 u75 75),Z3054,Z3054⟩⟩,⟨⟨(R Z536 u12 12),Z4526,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1556 29),Z5461,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3420,Z7149,Z3420,Z3420⟩⟩,⟨⟨Z968,(R Z5079 u20 20),Z968,Z968⟩,⟨Z1831,Z5599,Z1831,Z1831⟩,⟨(R (R Z2650 u20 20) u56 56),Z6536,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3647,Z7643,Z3647,Z3647⟩⟩,⟨⟨Z1173,Z5209,Z1173,Z1173⟩,⟨(R u103 Z2024 103),Z5759,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6746 u68 68),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4143,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1232,Z5242,Z1232,Z1232⟩,⟨(R u109 Z2110 109),Z5845,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,(R Z6823 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z296 u72 72),Z4362,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1470 29),(R Z5370 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6090,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),(R Z6982 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4579,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1659,Z5506,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6404,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R (R Z7344 u75 75) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z1042,Z5112,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5645,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,Z6606,Z2731,Z2731⟩,⟨Z3741,Z7736,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4190 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),Z5275,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R Z5980 u68 68),Z2170,Z2170⟩,⟨Z2990,(R Z6851 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u103 Z346 103),Z4416,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1495 93),(R Z5405 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z6140,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3277 64),(R (R Z7057 u75 75) u92 92),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4675,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5536,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R Z6452 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3546,Z7493,Z3546,Z3546⟩⟩,⟨⟨Z1111,Z5142,Z1111,Z1111⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R u120 Z2774 120),Z6674,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3799,Z7785,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4260 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1355 u92 92),(R Z5317 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2241 u75 75),(R Z6016 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3033,Z6893,Z3033,Z3033⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4492,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6200 u74 74),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3352,Z7109,Z3352,Z3352⟩⟩,⟨⟨Z930,Z5060,Z930,Z930⟩,⟨(R u103 Z1808 103),Z5572,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),Z6488,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z7541,Z3615,Z3615⟩⟩,⟨⟨Z1146,Z5180,Z1146,Z1146⟩,⟨(R u103 Z2007 103),Z5733,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2832 103),(R Z6723 u68 68),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4322,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1386,(R Z5347 u20 20),Z1386,Z1386⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6058 u92 92),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3061,Z6950,Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4531,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5468,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2496 49),(R Z6272 u75 75),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,(R (R Z7180 u74 74) u75 75),Z3451,Z3451⟩⟩,⟨⟨Z972,(R Z5086 u20 20),Z972,Z972⟩,⟨(R u108 Z1846 108),Z5605,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6548,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3668,Z7652,Z3668,Z3668⟩⟩,⟨⟨Z1193,Z5216,Z1193,Z1193⟩,⟨(R u103 Z2028 103),Z5776,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z6759 u68 68) u74 74),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1240 120),Z5253,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u109 Z2122 109),Z5860,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2973,(R (R Z6831 u68 68) u92 92),Z2973,Z2973⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5377 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),(R Z6106 u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z6993,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z807 80),Z4595,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5515,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,(R Z7356 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1076 93),Z5122,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1934,Z5657,Z1934,Z1934⟩,⟨Z2754,Z6614,Z2754,Z2754⟩,⟨Z3761,Z7743,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4211,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1310,Z5293,Z1310,Z1310⟩,⟨(R Z2187 u74 74),(R (R Z5988 u68 68) u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2995,(R Z6858 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u8 Z357 8),Z4428,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1499 93),(R Z5415 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6152,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z7063 u75 75),Z3317,Z3317⟩⟩,⟨⟨Z883,Z4699,Z883,Z883⟩,⟨Z1759,Z5542,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6460,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,Z7504,Z3575,Z3575⟩⟩,⟨⟨Z1118,Z5148,Z1118,Z1118⟩,⟨Z1964,Z5708,Z1964,Z1964⟩,⟨Z2778,Z6682,Z2778,Z2778⟩,⟨Z3813,Z7806,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4288 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5327 u20 20),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6024 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3046 u127 127),(R Z6905 u74 74),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z466,Z4504,Z466,Z466⟩,⟨(R u93 Z1532 93),Z5448,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6212 u74 74),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3392,(R Z7118 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z934,Z5064,Z934,Z934⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z6504 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,Z7559,Z3633,Z3633⟩⟩,⟨⟨Z1155,Z5190,Z1155,Z1155⟩,⟨(R u103 Z2011 103),Z5740,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u120 Z2872 120),(R Z6729 u68 68),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3861⟩⟩,⟨⟨⟨Z255,Z4332,Z255,Z255⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5353 u20 20),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2297 45),Z6064,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3070 64),Z6961,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4535,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),Z5475,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R Z6284 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R Z7257 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z986,Z5093,Z986,Z986⟩,⟨(R u108 Z1855 108),Z5612,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2665 120),Z6560,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3677,Z7665,Z3677,Z3677⟩⟩,⟨⟨Z1198,Z5222,Z1198,Z1198⟩,⟨(R u8 Z2043 8),Z5786,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2921 113),(R (R Z6771 u68 68) u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4164,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨Z2145,(R Z5958 u68 68),Z2145,Z2145⟩,⟨Z2979,(R Z6839 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u8 Z306 8),Z4384,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1487 93),(R Z5384 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6121,Z2329,Z2329⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7013,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4611,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5523,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R Z7366 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z1095,Z5129,Z1095,Z1095⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨(R Z2760 u56 56),Z6624,(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3767,Z7757,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4236,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,Z5300,Z1322,Z1322⟩,⟨Z2209,(R Z5996 u68 68),Z2209,Z2209⟩,⟨Z2999,(R Z6871 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z365 8),Z4451,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1503 29),Z5422,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),(R (R Z6172 u74 74) u75 75),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3323,Z7085,Z3323,Z3323⟩⟩,⟨⟨Z920,Z4703,Z920,Z920⟩,⟨Z1763,Z5552,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z6472,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3586,Z7509,Z3586,Z3586⟩⟩,⟨⟨Z1133,Z5158,Z1133,Z1133⟩,⟨Z1969,Z5714,Z1969,Z1969⟩,⟨(R u63 Z2802 63),(R Z6713 u68 68),(R u63 Z2802 63),(R u63 Z2802 63)⟩,⟨Z3824,Z7846,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4302 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1364,(R Z5331 u20 20),Z1364,Z1364⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6038 u75 75),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3050 u127 127),(R Z6914 u74 74),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4516,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1536 93),Z5455,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6228 u74 74),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3412,(R Z7126 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R Z959 u20 20),Z5070,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,Z5592,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6520 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,(R Z7633 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z1169,(R Z5203 u20 20),Z1169,Z1169⟩,⟨(R u103 Z2016 103),Z5750,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2879 120),(R (R Z6737 u68 68) u92 92),(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u8 Z263 8),Z4342,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1417,(R Z5358 u20 20),Z1417,Z1417⟩,⟨(R u45 Z2310 45),Z6070,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u108 Z3092 108),Z6972,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z696,Z4543,Z696,Z696⟩,⟨(R u93 Z1591 93),Z5488,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6362,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R Z7285 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z1022,Z5100,Z1022,Z1022⟩,⟨(R Z1867 u68 68),Z5619,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u120 Z2673 120),Z6578,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3710,(R Z7691 u92 92),Z3710,Z3710⟩⟩,⟨⟨Z1203,Z5228,Z1203,Z1203⟩,⟨(R u103 Z2057 103),Z5802,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2934 113),(R Z6801 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1228,Z5236,Z1228,Z1228⟩,⟨(R u120 Z2068 120),Z5814,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2958,(R Z6819 u68 68),Z2958,Z2958⟩⟩,⟨⟨Z293,Z4358,Z293,Z293⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5366 u20 20),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2316 109),Z6084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,Z6978,Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),Z4556,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),Z5497,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R Z7324 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5108,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5640,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2700 49),Z6588,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3733,(R Z7725 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4179,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),Z5266,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,(R (R Z5968 u68 68) u75 75),Z2161,Z2161⟩,⟨Z2987,(R Z6846 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u103 Z342 103),Z4410,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1492 93),(R Z5400 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6134,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z7054 u75 75),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5532,Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,(R Z7390 u75 75),Z3540,Z3540⟩⟩,⟨⟨Z1105,Z5138,Z1105,Z1105⟩,⟨Z1949,Z5688,Z1949,Z1949⟩,⟨(R u120 Z2771 120),Z6664,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3794,Z7774,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4254 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1332,(R Z5313 u20 20),Z1332,Z1332⟩,⟨(R u108 Z2218 108),(R Z6010 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3018 63),Z6888,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4471,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1509 29),Z5429,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R (R Z6192 u74 74) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3335,Z7103,Z3335,Z3335⟩⟩,⟨⟨Z925,(R Z5057 u20 20),Z925,Z925⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6482,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,Z7527,Z3595,Z3595⟩⟩,⟨⟨Z1143,Z5173,Z1143,Z1143⟩,⟨Z1975,Z5722,Z1975,Z1975⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6720 u68 68) u92 92),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4316,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1380,(R Z5342 u20 20),Z1380,Z1380⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6054,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3056,(R Z6926 u75 75),Z3056,Z3056⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4527,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5462,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2491 49),(R Z6256 u75 75),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3422,Z7150,Z3422,Z3422⟩⟩,⟨⟨Z969,(R Z5081 u20 20),Z969,Z969⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨(R (R Z2651 u20 20) u56 56),Z6538,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3649,Z7644,Z3649,Z3649⟩⟩,⟨⟨Z1180,Z5211,Z1180,Z1180⟩,⟨(R u103 Z2025 103),Z5769,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2889 120),(R (R Z6755 u68 68) u74 74),(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u120 Z1234 120),Z5244,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u109 Z2115 109),Z5850,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2966,(R Z6826 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R Z297 u72 72),Z4363,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1473 29),(R Z5371 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u128 128),(R Z6983 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z776 u75 75),Z4580,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z6408 u92 92),Z2522,Z2522⟩,⟨Z3496,(R (R Z7345 u75 75) u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u29 Z1044 29),Z5113,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z5650,Z1924,Z1924⟩,⟨Z2734,Z6608,Z2734,Z2734⟩,⟨Z3756,Z7738,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),Z5280,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2173 108),(R Z5982 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2991,(R Z6853 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R Z347 u72 72),Z4422,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1496 93),(R Z5406 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6146,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3280 64),(R Z7059 u75 75),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5537,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6454,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3547,(R Z7501 u92 92),Z3547,Z3547⟩⟩,⟨⟨Z1114,Z5143,Z1114,Z1114⟩,⟨Z1961,Z5699,Z1961,Z1961⟩,⟨(R u120 Z2775 120),Z6676,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3800,Z7789,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4270 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5318 u20 20),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2269 108),(R Z6018 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3034,Z6898,Z3034,Z3034⟩⟩,⟨⟨Z406,Z4494,Z406,Z406⟩,⟨(R u93 Z1529 93),Z5440,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R Z6202 u74 74),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3355,Z7110,Z3355,Z3355⟩⟩,⟨⟨Z931,Z5061,Z931,Z931⟩,⟨(R u103 Z1809 103),Z5574,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),(R Z6496 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,Z7542,Z3617,Z3617⟩⟩,⟨⟨Z1147,Z5181,Z1147,Z1147⟩,⟨(R u103 Z2008 103),Z5735,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2867 120),(R Z6725 u68 68),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3854⟩⟩,⟨⟨⟨Z244,Z4326,Z244,Z244⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5349 u20 20),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6060 u92 92),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 Z3063 64),Z6951,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4532,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5470,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R Z6274 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R Z7203 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z979,Z5088,Z979,Z979⟩,⟨Z1847,Z5606,Z1847,Z1847⟩,⟨(R u120 Z2659 120),Z6550,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3671,Z7654,Z3671,Z3671⟩⟩,⟨⟨Z1195,Z5217,Z1195,Z1195⟩,⟨(R u103 Z2029 103),Z5777,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2893,(R (R Z6766 u68 68) u75 75),Z2893,Z2893⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4155,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1242 120),Z5255,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2128 109),Z5866,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2975,(R (R Z6833 u68 68) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u8 Z302 8),Z4378,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1484 93),(R Z5379 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6114,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6999,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4602,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5516,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R Z7362 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1077 93),Z5124,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z5658,Z1936,Z1936⟩,⟨(R Z2755 u56 56),Z6616,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3763,Z7745,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4212,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1311,Z5295,Z1311,Z1311⟩,⟨Z2189,(R Z5990 u68 68),Z2189,Z2189⟩,⟨Z2996,(R Z6860 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u8 Z359 8),Z4443,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1500,Z5418,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6154,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,(R Z7064 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z900,Z4700,Z900,Z900⟩,⟨Z1760,Z5546,Z1760,Z1760⟩,⟨Z2575,Z6462,Z2575,Z2575⟩,⟨Z3581,Z7506,Z3581,Z3581⟩⟩,⟨⟨Z1119,Z5152,Z1119,Z1119⟩,⟨Z1966,Z5710,Z1966,Z1966⟩,⟨Z2780,Z6692,Z2780,Z2780⟩,⟨Z3816,Z7810,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4292 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,(R Z5328 u20 20),Z1360,Z1360⟩,⟨(R u108 Z2274 108),Z6030,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3047 u127 127),(R (R Z6906 u74 74) u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z469,Z4506,Z469,Z469⟩,⟨(R u93 Z1533 93),Z5449,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z6214 u74 74),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,(R Z7120 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z936,Z5066,Z936,Z936⟩,⟨Z1819,Z5584,Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z6512 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,(R Z7585 u92 92),Z3635,Z3635⟩⟩,⟨⟨Z1158,(R Z5197 u20 20),Z1158,Z1158⟩,⟨(R u103 Z2012 103),Z5741,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2873 120),(R Z6734 u68 68),(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3866⟩⟩,⟨⟨⟨Z256,Z4334,Z256,Z256⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5354 u20 20),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2298 45),Z6066,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3080,Z6963,Z3080,Z3080⟩⟩,⟨⟨(R Z693 u16 16),Z4536,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),Z5476,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R Z6288 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,(R Z7259 u74 74),Z3458,Z3458⟩⟩,⟨⟨Z988,Z5096,Z988,Z988⟩,⟨Z1856,Z5614,Z1856,Z1856⟩,⟨(R u120 Z2667 120),Z6564,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3691,Z7680,Z3691,Z3691⟩⟩,⟨⟨Z1199,Z5224,Z1199,Z1199⟩,⟨(R u8 Z2045 8),Z5796,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2927 113),(R (R Z6773 u68 68) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4167,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),Z5261,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z5960 u68 68),Z2156,Z2156⟩,⟨Z2983,(R Z6840 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u8 Z308 8),Z4394,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1488 93),(R Z5385 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6122,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7014,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4612,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,(R Z7368 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z1096,Z5132,Z1096,Z1096⟩,⟨Z1945,Z5674,Z1945,Z1945⟩,⟨(R u120 Z2762 120),Z6654,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3769,Z7761,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4242,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,Z5301,Z1323,Z1323⟩,⟨(R Z2210 u44 44),(R Z5998 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3004 63),(R Z6872 u68 68),(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨(R u8 Z366 8),Z4452,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1505 29),Z5424,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),(R Z6178 u74 74),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩,⟨⟨Z921,Z4704,Z921,Z921⟩,⟨Z1765,Z5553,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6474,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3587,Z7510,Z3587,Z3587⟩⟩,⟨⟨Z1134,Z5159,Z1134,Z1134⟩,⟨Z1971,Z5715,Z1971,Z1971⟩,⟨(R u63 Z2805 63),(R (R Z6714 u68 68) u74 74),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4304 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1368,(R Z5334 u20 20),Z1368,Z1368⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6046,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3051 u127 127),(R Z6915 u74 74),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4518,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6244 u75 75),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3413,Z7129,Z3413,Z3413⟩⟩,⟨⟨(R Z960 u20 20),Z5071,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R Z6524 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3642,(R Z7635 u92 92),Z3642,Z3642⟩⟩,⟨⟨Z1170,(R Z5205 u20 20),Z1170,Z1170⟩,⟨(R u103 Z2019 103),Z5754,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2882 120),(R Z6740 u68 68),(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z3875⟩⟩,⟨⟨⟨Z267,Z4343,Z267,Z267⟩,⟨Z1420,(R Z5360 u20 20),Z1420,Z1420⟩,⟨(R (R u45 Z2312 45) u61 61),Z6072,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6973,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4544,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1593 93),Z5489,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6366,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,(R Z7308 u75 75),Z3464,Z3464⟩⟩,⟨⟨Z1028,Z5102,Z1028,Z1028⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨Z2674,Z6580,Z2674,Z2674⟩,⟨Z3715,(R Z7697 u92 92),Z3715,Z3715⟩⟩,⟨⟨(R u8 Z1204 8),Z5229,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2058 103),Z5804,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2942,(R Z6808 u68 68),Z2942,Z2942⟩,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4138,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1229,Z5238,Z1229,Z1229⟩,⟨(R u120 Z2070 120),Z5840,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2959,(R Z6820 u68 68),Z2959,Z2959⟩⟩,⟨⟨(R Z294 u72 72),Z4359,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5367 u20 20),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),Z6086,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3169 64),Z6979,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4568,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1640 80),Z5500,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R Z7334 u75 75),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z5109,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u109 Z1905 109),Z5641,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6592,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3735,Z7733,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,Z4183,Z35,Z35⟩,⟨(R u93 Z1287 93),Z5272,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2162 u44 44),(R Z5974 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2988,(R Z6848 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u103 Z344 103),Z4414,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1493 93),(R Z5401 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6136,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z7055 u75 75),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4663,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5533,Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6444,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3542,Z7489,Z3542,Z3542⟩⟩,⟨⟨Z1107,Z5139,Z1107,Z1107⟩,⟨Z1950,Z5690,Z1950,Z1950⟩,⟨(R u120 Z2772 120),Z6666,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3795,Z7782,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4256 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1342,(R Z5314 u20 20),Z1342,Z1342⟩,⟨(R u108 Z2220 108),(R Z6012 u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3023,Z6889,Z3023,Z3023⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4472,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1510 29),Z5432,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6194 u74 74),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3337,Z7105,Z3337,Z3337⟩⟩,⟨⟨Z926,Z5058,Z926,Z926⟩,⟨(R u103 Z1796 103),Z5569,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),Z6484,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,Z7531,Z3613,Z3613⟩⟩,⟨⟨Z1144,Z5176,Z1144,Z1144⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨(R u120 Z2820 120),(R Z6721 u68 68),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z5343 u20 20),Z1382,Z1382⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6056,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 Z3057 64),Z6947,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4528,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z5464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),(R Z6260 u75 75),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,Z7165,Z3427,Z3427⟩⟩,⟨⟨Z970,(R Z5083 u20 20),Z970,Z970⟩,⟨Z1837,Z5602,Z1837,Z1837⟩,⟨(R Z2652 u20 20),Z6540,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3651,Z7646,Z3651,Z3651⟩⟩,⟨⟨Z1181,Z5213,Z1181,Z1181⟩,⟨(R u103 Z2026 103),Z5771,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z6756 u68 68) u74 74),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4147,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1236 120),Z5245,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2116 109),Z5854,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2970,(R (R Z6829 u68 68) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z298,Z4364,Z298,Z298⟩,⟨(R u29 Z1474 29),(R Z5373 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6094,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u128 128),(R Z6984 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4583,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6410,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R Z7353 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R u29 Z1057 29),Z5116,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1925,Z5654,Z1925,Z1925⟩,⟨Z2743,Z6610,Z2743,Z2743⟩,⟨Z3758,Z7739,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4206,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,Z5282,Z1307,Z1307⟩,⟨(R u108 Z2176 108),(R Z5984 u68 68),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2993,(R Z6854 u68 68),Z2993,Z2993⟩⟩,⟨⟨(R u8 Z354 8),Z4426,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1497 93),(R Z5409 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6148,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3283 64),(R Z7060 u75 75),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4697,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,Z5539,Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z6456,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3566,Z7502,Z3566,Z3566⟩⟩,⟨⟨Z1116,Z5145,Z1116,Z1116⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨(R u120 Z2776 120),Z6678,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3810,Z7803,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4276 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5322 u20 20),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2270 108),(R Z6020 u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3035,Z6899,Z3035,Z3035⟩⟩,⟨⟨(R u1 Z408 1),Z4496,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6204 u74 74),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3357,Z7112,Z3357,Z3357⟩⟩,⟨⟨Z932,Z5062,Z932,Z932⟩,⟨(R u103 Z1810 103),Z5575,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),(R Z6500 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,Z7543,Z3620,Z3620⟩⟩,⟨⟨Z1148,Z5184,Z1148,Z1148⟩,⟨(R u103 Z2009 103),Z5736,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2869 120),(R Z6726 u68 68),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3855⟩⟩,⟨⟨⟨Z247,Z4327,Z247,Z247⟩,⟨(R Z1408 u92 92),(R Z5350 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6061,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 Z3065 64),Z6956,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4533,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5471,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),(R Z6276 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R Z7207 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z980,Z5090,Z980,Z980⟩,⟨(R u108 Z1849 108),Z5608,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2660 120),Z6552,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3672,Z7657,Z3672,Z3672⟩⟩,⟨⟨Z1196,Z5219,Z1196,Z1196⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R (R Z6769 u68 68) u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u120 Z1245 120),Z5256,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2133,(R Z5954 u68 68),Z2133,Z2133⟩,⟨Z2976,(R (R Z6835 u68 68) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u8 Z303 8),Z4379,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1485 93),(R Z5380 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7011,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4603,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5518,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6418,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R Z7364 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1082 93),Z5125,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z5660,Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z6620,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3764,Z7746,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1315,Z5296,Z1315,Z1315⟩,⟨Z2205,(R Z5992 u68 68),Z2205,Z2205⟩,⟨Z2997,(R Z6861 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u8 Z360 8),Z4449,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1501 29),Z5419,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6156,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,(R Z7066 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R Z906 u20 20),Z4701,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1761,Z5548,Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6464,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3582,Z7507,Z3582,Z3582⟩⟩,⟨⟨Z1121,Z5154,Z1121,Z1121⟩,⟨Z1967,Z5711,Z1967,Z1967⟩,⟨Z2785,Z6696,Z2785,Z2785⟩,⟨Z3818,Z7835,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4294 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1362,(R Z5329 u20 20),Z1362,Z1362⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6034 u74 74),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3048 u127 127),(R Z6909 u74 74),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z478,Z4514,Z478,Z478⟩,⟨(R u93 Z1534 93),Z5451,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6216 u74 74),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3395,(R Z7123 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R Z957 u20 20),Z5067,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z6514 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3637,Z7610,Z3637,Z3637⟩⟩,⟨⟨Z1161,(R Z5198 u20 20),Z1161,Z1161⟩,⟨(R u103 Z2013 103),Z5744,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2876 120),(R Z6735 u68 68),(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4335,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1412 u75 75),(R Z5356 u20 20),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2299 45),Z6068,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u108 Z3081 108),Z6965,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R Z694 u16 16),Z4541,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z5478,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6354,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7266 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z1016,Z5097,Z1016,Z1016⟩,⟨(R u108 Z1858 108),Z5615,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2671 120),Z6570,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3707,(R Z7688 u92 92),Z3707,Z3707⟩⟩,⟨⟨Z1200,Z5225,Z1200,Z1200⟩,⟨(R u8 Z2048 8),Z5797,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2928 113),(R Z6794 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1260 29),Z5262,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2157 u44 44),(R (R Z5962 u68 68) u74 74),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2984,(R Z6842 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z314,Z4402,Z314,Z314⟩,⟨(R u93 Z1489 93),(R Z5387 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6128 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7025,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4615,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1723,Z5527,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3533,(R Z7371 u75 75),Z3533,Z3533⟩⟩,⟨⟨Z1099,Z5133,Z1099,Z1099⟩,⟨Z1946,Z5675,Z1946,Z1946⟩,⟨(R u120 Z2763 120),Z6656,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3773,Z7770,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4243,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,Z5304,Z1327,Z1327⟩,⟨(R Z2211 u44 44),(R Z6000 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3005 63),(R Z6874 u68 68),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u8 Z369 8),Z4458,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u29 Z1506 29),Z5425,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),(R Z6182 u74 74),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3326,Z7095,Z3326,Z3326⟩⟩,⟨⟨Z922,Z4722,Z922,Z922⟩,⟨Z1773,Z5554,Z1773,Z1773⟩,⟨(R u49 Z2586 49),Z6476,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3589,(R Z7512 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z1139,Z5160,Z1139,Z1139⟩,⟨Z1972,Z5718,Z1972,Z1972⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6715 u68 68) u75 75),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4306 u20 20),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1369,(R Z5335 u20 20),Z1369,Z1369⟩,⟨(R u108 Z2279 108),Z6050,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3052,(R Z6920 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z531,Z4519,Z531,Z531⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6246 u75 75),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3417,Z7132,Z3417,Z3417⟩⟩,⟨⟨Z962,(R Z5074 u20 20),Z962,Z962⟩,⟨Z1828,Z5595,Z1828,Z1828⟩,⟨Z2626,(R Z6528 u92 92),Z2626,Z2626⟩,⟨Z3644,(R Z7639 u92 92),Z3644,Z3644⟩⟩,⟨⟨Z1171,(R Z5206 u20 20),Z1171,Z1171⟩,⟨(R u103 Z2021 103),Z5756,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2885 120),(R Z6743 u68 68),(R u120 Z2885 120),(R u120 Z2885 120)⟩,Z3876⟩⟩,⟨⟨⟨Z283,Z4350,Z283,Z283⟩,⟨Z1426,(R Z5361 u20 20),Z1426,Z1426⟩,⟨(R u109 Z2313 109),Z6078,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6974,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z722 u74 74),Z4546,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1604 u127 127),Z5492,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2514 113),Z6370,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,(R Z7311 u75 75),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z5103,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u45 Z1879 45),Z5622,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2678,Z6582,Z2678,Z2678⟩,⟨Z3716,(R Z7699 u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u8 Z1209 8),Z5230,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5805,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z2946,(R Z6809 u68 68),Z2946,Z2946⟩,Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29781 ok29781)
