import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s21637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371657643955939688476) (lf 57349) (lf 57349)) (node (lf 97318524510351) (lf 1130517864806744072) (lf 97318524510351) (lf 97318524510351)) (lf 12544308438262509879316) (lf 13798732086116386390102)) (node (node (lf 7453250302387237781643) (lf 9371756724247253647390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 1130537658029604902) (lf 101717107957911) (lf 101717107957911)) (lf 14967038111) (lf 17249067233)) (node (node (lf 117110136348821) (lf 112163608428616) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523358271) (lf 9445624753240890982408) (lf 8523358271) (lf 8523358271)) (lf 1621353597059760200) (lf 3260743)) (node (node (lf 8191210140077751713934) (lf 9372026952319524274228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 128107132035271) (lf 62129856913489) (lf 3441023))) (node (node (node (lf 2483200005) (lf 8855247889082935050268) (lf 2483200005) (lf 2483200005)) (node (lf 4362477615) (lf 1130533258238197772) (lf 4362477615) (lf 4362477615)) (lf 1761493) (lf 2105589)) (node (node (lf 96217938911367) (lf 116558836432926) (lf 96217938911367) (lf 96217938911367)) (node (lf 11511056563710617616408) (lf 1130534360702631992) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1925351) (lf 3350935)) (node (node (lf 118209782161559) (lf 1835104) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543153) (lf 9076861015148939018260) (lf 4362543153) (lf 4362543153)) (lf 68727060930667) (lf 3318163)) (node (node (lf 99517413499013) (lf 8855355995265201438784) (lf 99517413499013) (lf 99517413499013)) (lf 15772262603) (lf 141303419363561) (lf 86871619387416))) (node (node (node (lf 2617319431) (lf 9298077833243826683932) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 1130500273425743892) (lf 12282405043) (lf 12282405043)) (lf 104576584825608356753915930) (lf 114852675792889672121417788)) (node (node (lf 3288440841) (lf 112161729380396) (lf 3288440841) (lf 3288440841)) (node (lf 1564861) (lf 1130538759688732742) (lf 1564861) (lf 1564861)) (lf 15638241445) (lf 3178789)) (node (node (lf 31337759285257) (lf 7084369473998944649260) (lf 31337759285257) (lf 31337759285257)) (node (lf 125907840344261) (lf 9076861025044543668262) (lf 125907840344261) (lf 125907840344261)) (lf 132507057823917) (lf 3309929)) (node (node (lf 126456052375686) (lf 9298167929425630068808) (lf 126456052375686) (lf 126456052375686)) (lf 130305886822541) (lf 9445818463007429755056) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 1130517865746268182) (lf 134702591025317) (lf 134702591025317)) (lf 8389369941) (lf 9445881521099197104318)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 1130538762238869612) (lf 4094074909) (lf 4094074909)) (lf 6912794663) (lf 3522871)) (node (node (lf 1946329101) (lf 9298023799943902789678) (lf 1946329101) (lf 1946329101)) (node (lf 126458200121478) (lf 9076861048134287851600) (lf 126458200121478) (lf 126458200121478)) (lf 140203907735783) (lf 3252619)) (node (node (lf 95119232770189) (lf 9372026969911710318676) (lf 95119232770189) (lf 95119232770189)) (lf 7584096337) (lf 13724904574675183108148) (lf 138548666662936)))) (node (node (node (node (lf 1138821) (lf 1277980) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 1130537656016338952) (lf 131403519221903) (lf 131403519221903)) (lf 134704470204565) (lf 16577880247)) (node (node (lf 95118293049483) (lf 7527136360068471586846) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617327796375) (lf 1130512369932877872) (lf 100617327796375) (lf 100617327796375)) (lf 8657838161) (lf 17249050817)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 9445669789237164769288) (lf 8523341855) (lf 8523341855)) (lf 132506789404873) (lf 3440973)) (node (node (lf 794655) (lf 9298023804341949300790) (lf 794655) (lf 794655)) (lf 128106595147913) (lf 62129722695761) (lf 85772107743256))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 1130485979371716622) (lf 7583834161) (lf 7583834161)) (lf 1843413) (lf 2105529)) (node (node (lf 95668115988614) (lf 139648580960286) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107974297) (lf 1130517868833275972) (lf 101717107974297) (lf 101717107974297)) (lf 1876069) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 141300197695665) (lf 7674638258362913259556) (lf 141300197695665) (lf 141300197695665)) (lf 68727060930605) (lf 3490145)) (node (node (lf 125356406571173) (lf 138551351017536) (lf 125356406571173) (lf 125356406571173)) (lf 59928820162629) (lf 141303419363505) (lf 9371657641756916432920))) (node (node (node (lf 4764852231) (lf 138548935098396) (lf 4764852231) (lf 4764852231)) (node (lf 1089971177462849682) (lf 1130517865612050452) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 2056413) (lf 9445872513899808129212)) (node (node (lf 5436219405) (lf 112161863598126) (lf 5436219405) (lf 5436219405)) (node (lf 1564851) (lf 1130534362313244752) (lf 1564851) (lf 1564851)) (lf 16443547845) (lf 3326245)) (node (node (lf 10268893321) (lf 9371810775139363586092) (lf 10268893321) (lf 10268893321)) (node (lf 1026937276696404100) (lf 7674737355146901635140) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139104127590573) (lf 3162479)) (node (node (lf 11611234443) (lf 116561923440716) (lf 11611234443) (lf 11611234443)) (lf 8707854109071898132620) (lf 16443662547) (lf 98966247473176))) (node (node (node (lf 110511187370119) (lf 7084333437505344225310) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702322458773) (lf 1130538756467507222) (lf 134702322458773) (lf 134702322458773)) (lf 14832803997) (lf 70927023841377)) (node (node (lf 83417800140907063963435012) (lf 116560447045686) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953559213) (lf 1153059509289091182) (lf 12953559213) (lf 12953559213)) (lf 15638257831) (lf 3359035)) (node (node (lf 990895282651873428) (lf 112161863598126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 40136939708425) (lf 9445840980998586548332) (lf 40136939708425) (lf 40136939708425)) (lf 1144046262788374758) (lf 3449251)) (node (node (lf 103915728511117) (lf 9372081028500401651824) (lf 103915728511117) (lf 103915728511117)) (lf 123159329734856) (lf 16980549861) (lf 8855446045267516456984)))) (node (node (node (node (lf 1204363) (lf 7084324429206577840156) (lf 1204363) (lf 1204363)) (node (lf 131404458745999) (lf 1130485979237498892) (lf 131404458745999) (lf 131404458745999)) (lf 65426780905495) (lf 16577781943)) (node (node (lf 112711552966797) (lf 8855301933377975222302) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 1130534360165761072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 876645) (lf 141303419248833)) (node (node (lf 47832447049751) (lf 1671244) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114341567) (lf 7674638245168773726220) (lf 17114341567) (lf 17114341567)) (lf 1925227) (lf 3424597)) (node (node (lf 532509) (lf 116560447045686) (lf 532509) (lf 532509)) (lf 15638012101) (lf 70926084153425) (lf 7822122132363240767512))) (node (node (node (lf 11074117765) (lf 8265006121918684200988) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607919) (lf 1130511268139532302) (lf 132504104607919) (lf 132504104607919)) (lf 1843353) (lf 1024123)) (node (node (lf 3288457229) (lf 9371909846634584522782) (lf 3288457229) (lf 3288457229)) (node (lf 12416639129) (lf 1130537660042870852) (lf 12416639129) (lf 12416639129)) (lf 7047258149) (lf 3195157)) (node (node (lf 1677910037) (lf 139653010145376) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231151792) (lf 8560226089090658467876) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 110016382146554406048989228) (lf 3228003)) (node (node (lf 1368103) (lf 9372026958916594040896) (lf 1368103) (lf 1368103)) (lf 59928551661581) (lf 132507057856689) (lf 109961363914776))) (node (node (node (lf 9597689991) (lf 9298122869240100470812) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 1130537656821645332) (lf 64325255864341) (lf 64325255864341)) (lf 2056403) (lf 69826975227999)) (node (node (lf 663601) (lf 138550143057966) (lf 663601) (lf 663601)) (node (lf 2056363) (lf 1130533264412213352) (lf 2056363) (lf 2056363)) (lf 7449944167) (lf 3309863)) (node (node (lf 12416393365) (lf 9298239971626505338924) (lf 12416393365) (lf 12416393365)) (node (lf 1468229558448218118) (lf 9445777908613570691140) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 8855504637150434525356) (lf 3408241)) (node (node (lf 1053937981860438154) (lf 9298113888429124780108) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 53331750395977) (lf 9224480056519836713138) (lf 105563317338136))) (node (node (node (lf 900803497552822404) (lf 6715425577628246376478) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002839869819446395028) (lf 1130500274633703462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9298167940976408625308) (lf 70927023611969)) (node (node (lf 117108525670547) (lf 139650191573046) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058205) (lf 6493884492663606050824) (lf 12685058205) (lf 12685058205)) (lf 16577781959) (lf 3178821)) (node (node (lf 2080563215) (lf 105565196386356) (lf 2080563215) (lf 2080563215)) (lf 57729796874309) (lf 1144046262788341934) (lf 3391869)) (node (node (lf 8707709976289488486540) (lf 1130481580922486792) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1080987069898653896) (lf 16443416757) (lf 86871887822876)))) (node (node (node (node (lf 1409359877) (lf 95667980976156) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 1130511268005314572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14430036119) (lf 2105591)) (node (node (lf 918828892453707914) (lf 7822338308443889827870) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653868811560468630) (lf 1130512370469748792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1594336947366314084) (lf 3219847)) (node (node (lf 87421443301523) (lf 131955086458956) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 9076734911060837531662) (lf 12819226783) (lf 12819226783)) (lf 15906726059) (lf 3424599)) (node (node (lf 794649) (lf 8855337980866691924032) (lf 794649) (lf 794649)) (lf 14027399305) (lf 132507192107241) (lf 6420178589958019465240))) (node (node (node (lf 13221798021) (lf 112160655638556) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564880044) (lf 1130533258372415502) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 778323) (lf 2056435)) (node (node (lf 5435940873) (lf 9372080983420424912926) (lf 5435940873) (lf 5435940873)) (node (lf 12953526425) (lf 1130531063107223622) (lf 12953526425) (lf 12953526425)) (lf 7852564517) (lf 3211543)) (node (node (lf 3825410071) (lf 95669054717996) (lf 3825410071) (lf 3825410071)) (node (lf 46734412161093) (lf 9076734923155465437220) (lf 46734412161093) (lf 46734412161093)) (lf 132507057873069) (lf 3178857)) (node (node (lf 10847144912193109417990) (lf 9371864833728054919240) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 100344827939109294114897932) (lf 141303419314353) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 95668115193886) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573477) (lf 1130500273559961622) (lf 134702322573477) (lf 134702322573477)) (lf 6510321749) (lf 141304358887647)) (node (node (lf 12013707411) (lf 112162266251316) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 1153059508886437992) (lf 4362575917) (lf 4362575917)) (lf 7449927751) (lf 3457325)) (node (node (lf 1286299) (lf 7822239238048180518958) (lf 1286299) (lf 1286299)) (node (lf 126458200129735) (lf 9445777909713082318918) (lf 126458200129735) (lf 126458200129735)) (lf 69826572574767) (lf 3277173)) (node (node (lf 90673421238059478307651596) (lf 139652339056726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510223437) (lf 68727329169461) (lf 112160387203096))) (node (node (node (lf 1006739467) (lf 98966650126366) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508519) (lf 1130517866820010022) (lf 65424767508519) (lf 65424767508519)) (lf 8523604055) (lf 17249067261)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980091037) (lf 7674638242969750470664) (lf 16980091037) (lf 16980091037)) (lf 1908841) (lf 3293509)) (node (node (lf 855771350710796430) (lf 116560312827956) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912455614661) (lf 70926084202605) (lf 3506557)) (node (node (lf 61026184060967) (lf 1130500272620437512) (lf 61026184060967) (lf 61026184060967)) (lf 64327135158341) (lf 69826975260727) (lf 7895918118056491204636))))) (node (node (node (node (node (lf 155653) (lf 105563585773596) (lf 155653) (lf 155653)) (node (lf 105015240155303) (lf 1130531058946473992) (lf 105015240155303) (lf 105015240155303)) (lf 16443416773) (lf 13798732086116386390070)) (node (node (lf 1155085) (lf 7084369466302363254814) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1130538757541249062) (lf 101717107859607) (lf 101717107859607)) (lf 17114587295) (lf 17249067201)) (node (node (lf 7822122132367603810436) (lf 1638472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228309039) (lf 8560226073697495678984) (lf 4228309039) (lf 4228309039)) (lf 1621357445551800392) (lf 3293511)) (node (node (lf 253981) (lf 9372080995515052818484) (lf 253981) (lf 253981)) (lf 114912455614601) (lf 62129856913457) (lf 3506559))) (node (node (node (lf 4630683653) (lf 9297969746852769595420) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 1130534357749841932) (lf 7583703087) (lf 7583703087)) (lf 1843415) (lf 2007273)) (node (node (lf 86871016292486) (lf 123155906297886) (lf 86871016292486) (lf 86871016292486)) (node (lf 1405154423445291032) (lf 1130537659237564472) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1990887) (lf 3449251)) (node (node (lf 118208171532435) (lf 1966192) (lf 118208171532435) (lf 118208171532435)) (node (lf 70922862534705) (lf 7674584207470803320854) (lf 70922862534705) (lf 70922862534705)) (lf 68726792478797) (lf 3375457)) (node (node (lf 125906229502117) (lf 9371864829330008408128) (lf 125906229502117) (lf 125906229502117)) (lf 13758980235) (lf 132507192074449) (lf 8264852997332330070040))) (node (node (node (lf 4764803079) (lf 116558702215196) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 1130504671472320532) (lf 12148170899) (lf 12148170899)) (lf 1827037) (lf 9445872513900345131228)) (node (node (lf 5435924489) (lf 100067235512366) (lf 5435924489) (lf 5435924489)) (node (lf 1548467) (lf 1153059506604736582) (lf 1548467) (lf 1548467)) (lf 16443613413) (lf 3195173)) (node (node (lf 3825410057) (lf 105564659515436) (lf 3825410057) (lf 3825410057)) (node (lf 1026937276964864197) (lf 7674674293757002055728) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 139104396091597) (lf 3342697)) (node (node (lf 1035927981531652230) (lf 9298239987019668127816) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8707854109071898132676) (lf 7986913395) (lf 7084360455804573614104))) (node (node (node (lf 13356032135) (lf 139648580960286) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 1130531059885998102) (lf 134702591025301) (lf 134702591025301)) (lf 8389369933) (lf 9408965512754617893054)) (node (node (lf 46731190542357) (lf 109963377180726) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 1153059509154873452) (lf 8389107765) (lf 8389107765)) (lf 16040927463) (lf 3178809)) (node (node (lf 103914386137229) (lf 9371810776238875213870) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 9076861061328427384936) (lf 1646665) (lf 1646665)) (lf 140203907735727) (lf 3277175)) (node (node (lf 103915728511141) (lf 9298239994716249522262) (lf 103915728511141) (lf 103915728511141)) (lf 132505178579145) (lf 13724936101521842143284) (lf 139648178307096)))) (node (node (node (node (lf 1204357) (lf 131951865233436) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 1130538755527983112) (lf 96218744414351) (lf 96218744414351)) (lf 9003002017000365523092) (lf 17114783975)) (node (node (lf 112710479093899) (lf 105563719991326) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968418967) (lf 1130517867491098672) (lf 135801968418967) (lf 135801968418967)) (lf 12987084341976450695248) (lf 141304224686273)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575607) (lf 9445777875628221857800) (lf 12953575607) (lf 12953575607)) (lf 15638257865) (lf 3457357)) (node (node (lf 6510092319) (lf 9371810780636921724982) (lf 6510092319) (lf 6510092319)) (lf 14027399365) (lf 62129722695729) (lf 6641530511643681980440))) (node (node (node (lf 11074084997) (lf 9297978754052024352796) (lf 11074084997) (lf 11074084997)) (node (lf 11216124835161333678124) (lf 1130494775464869902) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1745097) (lf 1908921)) (node (node (lf 783713206178758790) (lf 8855392005370522796062) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416639157) (lf 1130531062973005892) (lf 12416639157) (lf 12416639157)) (lf 7315726437) (lf 3260681)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 869299194305118384) (lf 7674674287159932289060) (lf 869299194305118384) (lf 869299194305118384)) (lf 68726792233005) (lf 3514795)) (node (node (lf 125355869642884) (lf 139650862661696) (lf 125355869642884) (lf 125355869642884)) (lf 44535388872717) (lf 132507191877809) (lf 94568200896536))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 1130531059751780372) (lf 1482805) (lf 1482805)) (lf 1827027) (lf 9335178535360133824700)) (node (node (lf 401417) (lf 1425454) (lf 401417) (lf 401417)) (node (lf 1564843) (lf 1130537660848177232) (lf 1564843) (lf 1564843)) (lf 16443547813) (lf 3162407)) (node (node (lf 12416393367) (lf 9371846803936382615596) (lf 12416393367) (lf 12416393367)) (node (lf 1026937276964839556) (lf 9445624786226239815748) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 139104127393965) (lf 3285391)) (node (node (lf 15772000427) (lf 131955086458956) (lf 15772000427) (lf 15772000427)) (lf 8707854107422429315212) (lf 16443662515) (lf 7896017195049270280216))) (node (node (node (lf 83572078723204) (lf 7527055295275178770462) (lf 83572078723204) (lf 83572078723204)) (node (lf 6936804533563976614036) (lf 1153059503383511062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16980353229) (lf 70927023841345)) (node (node (lf 83418980840614172431630340) (lf 117659958689846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953559197) (lf 1130538762775740532) (lf 12953559197) (lf 12953559197)) (lf 16577847527) (lf 3350935)) (node (node (lf 990895282651873420) (lf 117659421818926) (lf 990895282651873420) (lf 990895282651873420)) (lf 57729796874311) (lf 9372026984762366017710) (lf 3187075)) (node (node (lf 130304007577741) (lf 138002668584987) (lf 130304007577741) (lf 130304007577741)) (lf 131955422757064) (lf 16980549845) (lf 9298239960631389061144)))) (node (node (node (node (lf 80273610948740) (lf 94568469331996) (lf 80273610948740) (lf 80273610948740)) (node (lf 7010555477762724118670) (lf 1130494775330652172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12617996332616565440534) (lf 9372058511608756486326)) (node (node (lf 774704907278172292) (lf 9298023791147809767454) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925142) (lf 1130538758212337712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 942181) (lf 9482770506746634698944)) (node (node (lf 84022336846697872777953286) (lf 116561923440716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292335) (lf 9076861010750892507148) (lf 12819292335) (lf 12819292335)) (lf 7449976939) (lf 3473749)) (node (node (lf 794653) (lf 131953610063926) (lf 794653) (lf 794653)) (lf 13490495625) (lf 70926084153393) (lf 8264843990133075312664))) (node (node (node (lf 13221601413) (lf 8855301932278463594524) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 1130512367651176462) (lf 132504104607917) (lf 132504104607917)) (lf 1646745) (lf 1040507)) (node (node (lf 5435940877) (lf 8855446048566051340318) (lf 5435940877) (lf 5435940877)) (node (lf 106115288703129) (lf 1130538759554515012) (lf 106115288703129) (lf 106115288703129)) (lf 7852630117) (lf 3277077)) (node (node (lf 13745439023113) (lf 138554572243056) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231119024) (lf 8707800041680603316260) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 110016824881924623630434348) (lf 3260771)) (node (node (lf 1324114369164197927) (lf 9372081002112122585152) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 100344237589254090412032012) (lf 141303419347153) (lf 112160387203096))) (node (node (node (lf 10134560903) (lf 9371909845535072895004) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 1130538756333289492) (lf 64324987297813) (lf 64324987297813)) (lf 2056395) (lf 115457138711704186634616894)) (node (node (lf 1204243) (lf 139649654702126) (lf 1204243) (lf 1204243)) (node (lf 2056347) (lf 1130534363923857512) (lf 2056347) (lf 2056347)) (lf 7986815079) (lf 3326247)) (node (node (lf 12416393353) (lf 98967723868206) (lf 12416393353) (lf 12416393353)) (node (lf 12027736550504451858438) (lf 9076861041537218084932) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 9298226494919463764140) (lf 3482023)) (node (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (lf 62127843418185) (lf 2007157) (lf 8265006119719660945432))) (node (node (node (lf 109961364447366) (lf 7084360459103108497438) (lf 109961364447366) (lf 109961364447366)) (node (lf 9002857885867424645268) (lf 1130504672680280102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338135) (lf 70926889525345)) (node (node (lf 86321931657349) (lf 109964048269376) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980091061) (lf 7674476113383164837896) (lf 16980091061) (lf 16980091061)) (lf 16577781927) (lf 3195205)) (node (node (lf 86441664369572064459407374) (lf 8855301945472603127860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 44535120437257) (lf 1144045712696983726) (lf 3416479)) (node (node (lf 8707709974640019669132) (lf 1130484879457419272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5839167571) (lf 9298262528114529304756) (lf 6420178592157042720796)))) (node (node (node (node (lf 2483101701) (lf 9297942725255005323292) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 1130512367516958732) (lf 1450033) (lf 1450033)) (lf 16577650839) (lf 17249001657)) (node (node (lf 918828892453707908) (lf 8855355976573503766558) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515577) (lf 1130517868027969592) (lf 1515577) (lf 1515577)) (lf 1892581) (lf 3260675)) (node (node (lf 87421443301511) (lf 138552156323916) (lf 87421443301511) (lf 87421443301511)) (node (lf 17114325167) (lf 9076861011850404134926) (lf 17114325167) (lf 17114325167)) (lf 16040943787) (lf 3539287)) (node (node (lf 794689) (lf 9298059838636526469184) (lf 794689) (lf 794689)) (lf 128107132035209) (lf 141303419363565) (lf 6641539518842936737816))) (node (node (node (lf 1105927) (lf 7822338307344378200092) (lf 1105927) (lf 1105927)) (node (lf 131954281685166) (lf 1130534357884059662) (lf 131954281685166) (lf 131954281685166)) (lf 778315) (lf 2056427)) (node (node (lf 401423) (lf 95669054717996) (lf 401423) (lf 401423)) (node (lf 516157) (lf 1130533262130511942) (lf 516157) (lf 516157)) (lf 6778560549) (lf 3277079)) (node (node (lf 31337759301641) (lf 8855220876281263800364) (lf 31337759301641) (lf 31337759301641)) (node (lf 11953940565911115726917) (lf 9445669804630327558180) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 139104127639757) (lf 3211625)) (node (node (lf 127005875364007) (lf 8855401035659521736776) (lf 127005875364007) (lf 127005875364007)) (lf 130306155323589) (lf 132506789224625) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 1130504671606538262) (lf 134702322573461) (lf 134702322573461)) (lf 6510321741) (lf 9445881521099734106334)) (node (node (lf 12013723795) (lf 1474612) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 1130534364192292972) (lf 4362575901) (lf 4362575901)) (lf 7449927719) (lf 3506477)) (node (node (lf 1302683) (lf 7896026214343152943150) (lf 1302683) (lf 1302683)) (node (lf 117661167575174) (lf 9076861042636729712710) (lf 117661167575174) (lf 117661167575174)) (lf 13503584177088541573222) (lf 3309941)) (node (node (lf 97318390292645) (lf 138554572243056) (lf 97318390292645) (lf 97318390292645)) (lf 7583965261) (lf 13724936101522781798484) (lf 7822338305145354944536))) (node (node (node (lf 9597722763) (lf 7896017198347805163550) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508503) (lf 1130531060959739942) (lf 65424767508503) (lf 65424767508503)) (lf 17114603743) (lf 141304359002353)) (node (node (lf 117110136316053) (lf 131954281152576) (lf 117110136316053) (lf 117110136316053)) (node (lf 9298023808193998979228) (lf 7674728314962298044424) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13282160193960349040712) (lf 3342661)) (node (node (lf 999886538786652302) (lf 138550545711156) (lf 999886538786652302) (lf 999886538786652302)) (lf 13490512069) (lf 62129856946257) (lf 3359103)) (node (node (lf 61026184060943) (lf 1130504670667014152) (lf 61026184060943) (lf 61026184060943)) (lf 64327135043605) (lf 65428660084791) (lf 8264852999531353325596))))) (node (node (node (node (node (lf 1161938600137375748) (lf 109961632350236) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318524477583) (lf 1130533257969762312) (lf 97318524477583) (lf 97318524477583)) (lf 14295802005) (lf 13798700558169410289718)) (node (node (lf 3020005387) (lf 7896026205547059920926) (lf 3020005387) (lf 3020005387)) (node (lf 135802102669479) (lf 1153059504457252902) (lf 135802102669479) (lf 135802102669479)) (lf 1843297) (lf 141304358904001)) (node (node (lf 7822230218758660702340) (lf 116561655005256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341879) (lf 9002947931467330224136) (lf 8523341879) (lf 8523341879)) (lf 1621357445551784008) (lf 3342663)) (node (node (lf 253977) (lf 7527136373262611120182) (lf 253977) (lf 253977)) (lf 15638012103) (lf 70926084202545) (lf 3539327))) (node (node (node (lf 4630814725) (lf 9371756723147742019612) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 1130537656284774412) (lf 4362477613) (lf 4362477613)) (lf 1761481) (lf 2007225)) (node (node (lf 95667109314694) (lf 131951999451166) (lf 95667109314694) (lf 95667109314694)) (node (lf 1405158271937331224) (lf 1130538758749208632) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1990891) (lf 3547567)) (node (node (lf 118208171532423) (lf 2080894) (lf 118208171532423) (lf 118208171532423)) (node (lf 8657575993) (lf 9076861016248450646038) (lf 8657575993) (lf 8657575993)) (lf 68726792478765) (lf 3408225)) (node (node (lf 125905692565637) (lf 116561118134336) (lf 125905692565637) (lf 125905692565637)) (lf 1679437) (lf 132507192074417) (lf 8855148807692109463576))) (node (node (node (lf 1543626759) (lf 117658213859356) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 1130511268542185492) (lf 12282388627) (lf 12282388627)) (lf 1810643) (lf 9445872513900345131196)) (node (node (lf 401421) (lf 105564793733166) (lf 401421) (lf 401421)) (node (lf 1548459) (lf 1130531063778312272) (lf 1548459) (lf 1548459)) (lf 15906676933) (lf 3260709)) (node (node (lf 101715094462613) (lf 8855301941074556616748) (lf 101715094462613) (lf 101715094462613)) (node (lf 954875284611965060) (lf 9076861030542101807152) (lf 954875284611965060) (lf 954875284611965060)) (lf 139104396091565) (lf 3195245)) (node (node (lf 3154485291) (lf 9372026963314640552008) (lf 3154485291) (lf 3154485291)) (lf 8117504253868195217548) (lf 7986896979) (lf 7379508360984463310872))) (node (node (node (lf 1122313) (lf 7084324430306089467934) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 1130533258909286422) (lf 103915996881045) (lf 103915996881045)) (lf 15101304989) (lf 2105473)) (node (node (lf 46732801155093) (lf 112162400469046) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 1130537662861443182) (lf 8389107757) (lf 8389107757)) (lf 16577798375) (lf 3211577)) (node (node (lf 846763051944411276) (lf 7527172397661583638574) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120453701) (lf 9076870070726705397868) (lf 44535120453701) (lf 44535120453701)) (lf 140203773485231) (lf 3309943)) (node (node (lf 97318390243469) (lf 9298240000213807661152) (lf 97318390243469) (lf 97318390243469)) (lf 132506252353741) (lf 16980549875) (lf 8855392002071987912728)))) (node (node (node (node (lf 1138823) (lf 139648446742556) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 1153059502443986952) (lf 131403384971407) (lf 131403384971407)) (lf 1761367) (lf 17114783959)) (node (node (lf 95118293049477) (lf 7822284265248361283614) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 1130531061630828592) (lf 135801968320663) (lf 135801968320663)) (lf 17248821457) (lf 17248952513)) (node (node (lf 30238650343447) (lf 138551887888456) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575599) (lf 9076861008551869251592) (lf 12953575599) (lf 12953575599)) (lf 16175145189) (lf 3490125)) (node (node (lf 237593) (lf 9298059833138968330294) (lf 237593) (lf 237593)) (lf 128107132035269) (lf 70926084186161) (lf 7084252369413516525592))) (node (node (node (lf 13221568645) (lf 7527136358968959959068) (lf 13221568645) (lf 13221568645)) (node (lf 106114751783085) (lf 1130500273023090702) (lf 106114751783085) (lf 106114751783085)) (lf 1745049) (lf 1153056760913526968)) (node (node (lf 1006739465) (lf 9371900839435329765406) (lf 1006739465) (lf 1006739465)) (node (lf 106115288719513) (lf 1130533261996294212) (lf 106115288719513) (lf 106115288719513)) (lf 7852597349) (lf 3293449)) (node (node (lf 7896026205551422750854) (lf 131956428636256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9445602264933595545776) (lf 7674728330355460833316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 110016824881924623630630988) (lf 3162467)) (node (node (lf 125356406513796) (lf 9371954901322555981888) (lf 125356406513796) (lf 125356406513796)) (lf 59928820162573) (lf 141303419347177) (lf 98966247473176))) (node (node (node (lf 4764917767) (lf 9298113862040845713436) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 1130533258775068692) (lf 31339638464533) (lf 31339638464533)) (lf 1827019) (lf 2089087)) (node (node (lf 663561) (lf 117659421818926) (lf 663561) (lf 663561)) (node (lf 2056383) (lf 1130538760359821392) (lf 2056383) (lf 2056383)) (lf 15369543845) (lf 3211559)) (node (node (lf 101715094446217) (lf 8855355984270085161004) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630279) (lf 8560226106682844512324) (lf 1630279) (lf 1630279)) (lf 9298240007368016167116) (lf 3309935)) (node (node (lf 11745452171) (lf 139651667968076) (lf 11745452171) (lf 11745452171)) (lf 8707854109071898083468) (lf 16577880275) (lf 8855247886883911794712))) (node (node (node (lf 900803497552822404) (lf 95668115193886) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857885867424759972) (lf 936838892849070116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832738461) (lf 70927023743073)) (node (node (lf 86321931657363) (lf 131953610063926) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980123837) (lf 1153059509691744372) (lf 16980123837) (lf 16980123837)) (lf 16040911047) (lf 3522881)) (node (node (lf 8117414155484147122316) (lf 138550143057966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 44535120453641) (lf 1080995317913796782) (lf 3219847)) (node (node (lf 130303739076749) (lf 138004547862555) (lf 130303739076749) (lf 130303739076749)) (lf 131956429430988) (lf 16980549813) (lf 9372026936926361485336)))) (node (node (node (node (lf 1089541) (lf 9297933718055750565916) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 1130500272888872972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12618104422856248672278) (lf 17249001717)) (node (node (lf 918820095354028164) (lf 9371810767442782191646) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076626847213796245654) (lf 1153059505128341552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 942183) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 117661435084876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292319) (lf 7674584203072756809742) (lf 12819292319) (lf 12819292319)) (lf 7449960523) (lf 3359063)) (node (node (lf 6510092317) (lf 138550679928886) (lf 6510092317) (lf 6510092317)) (lf 128106595131529) (lf 62129454063665) (lf 9297861658262689251352))) (node (node (node (lf 11074183301) (lf 9298023790048298139676) (lf 11074183301) (lf 11074183301)) (node (lf 105564995961004) (lf 1130517865209397262) (lf 105564995961004) (lf 105564995961004)) (lf 1008923978503880856) (lf 2072827)) (node (node (lf 122889) (lf 9298239963929923944478) (lf 122889) (lf 122889)) (node (lf 12953526453) (lf 1153059506470518852) (lf 12953526453) (lf 12953526453)) (lf 7315693637) (lf 3293461)) (node (node (lf 31337759301653) (lf 139654083887216) (lf 31337759301653) (lf 31337759301653)) (node (lf 1153027620096901296) (lf 8781587017975575740452) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 110016824881924623227781164) (lf 3309923)) (node (node (lf 1324114368627269638) (lf 112163608428616) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 100344827885064449117683724) (lf 141303419347121) (lf 1245208))) (node (node (node (lf 11208302727) (lf 8855446047466539712540) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740181) (lf 1153059503249293332) (lf 101716973740181) (lf 101716973740181)) (lf 9224371956932425629850) (lf 115457138711704186097745982)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 1130537662458789992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7047274567) (lf 3375405)) (node (node (lf 828746454143238280) (lf 7084369475098456277038) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1468229559387742214) (lf 8560226107782356140102) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1957999) (lf 3178869)) (node (node (lf 26941055082509) (lf 138552693194836) (lf 26941055082509) (lf 26941055082509)) (lf 5436448841) (lf 68727329415253) (lf 8855301930079440338968))) (node (node (node (lf 109961364447364) (lf 7379508364282998194206) (lf 109961364447364) (lf 109961364447364)) (node (lf 1499191) (lf 1130511269750145062) (lf 1499191) (lf 1499191)) (lf 8523620447) (lf 70926889394241)) (node (node (lf 99516339658901) (lf 112163071557696) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992669) (lf 9076437670186895654920) (lf 12684992669) (lf 12684992669)) (lf 15503777959) (lf 3227973)) (node (node (lf 105014031999119) (lf 9298023803242437673012) (lf 105014031999119) (lf 105014031999119)) (lf 57729259970569) (lf 1974385) (lf 3441021)) (node (node (lf 1433647) (lf 1130485978969063432) (lf 1433647) (lf 1433647)) (lf 1089988771796639890) (lf 2023543) (lf 6641539521041959993372)))) (node (node (node (node (lf 4630585349) (lf 7084360458003596869660) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622125) (lf 1130517865075179532) (lf 35737416622125) (lf 35737416622125)) (lf 135804116066455) (lf 2023657)) (node (node (lf 3154370575) (lf 9298077834343338311710) (lf 3154370575) (lf 3154370575)) (node (lf 35737953558581) (lf 1130531062167699512) (lf 35737953558581) (lf 35737953558581)) (lf 1925349) (lf 3285391)) (node (node (lf 100615985504407) (lf 139651667968076) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325151) (lf 7674584206371291693076) (lf 17114325151) (lf 17114325151)) (lf 9224444023324234301610) (lf 3359067)) (node (node (lf 1315106069726666756) (lf 112163071557696) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 15638012041) (lf 132507192107217) (lf 7084261376612771282968))) (node (node (node (lf 1006706695) (lf 7896125283639350624284) (lf 1006706695) (lf 1006706695)) (node (lf 131954281685164) (lf 1130538755930636302) (lf 131954281685164) (lf 131954281685164)) (lf 680011) (lf 70926889558125)) (node (node (lf 663567) (lf 105564659515436) (lf 663567) (lf 663567)) (node (lf 499755) (lf 1130534361642156102) (lf 499755) (lf 499755)) (lf 16443580645) (lf 3326231)) (node (node (lf 1677893641) (lf 7084360466799689891884) (lf 1677893641) (lf 1677893641)) (node (lf 11953940561512800755716) (lf 9076861023945032040484) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 139104127639725) (lf 3228009)) (node (node (lf 100067236438150) (lf 9298122893429356281928) (lf 100067236438150) (lf 100067236438150)) (lf 114912724033677) (lf 141303419117745) (lf 139648178307096))) (node (node (node (lf 13355835527) (lf 105563719991326) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447573) (lf 1130511268676403222) (lf 103916265447573) (lf 103916265447573)) (lf 8389402717) (lf 9445881521099734106302)) (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 1130537662727225452) (lf 8389140541) (lf 8389140541)) (lf 7986798663) (lf 3359023)) (node (node (lf 1269907) (lf 105564793733166) (lf 1269907) (lf 1269907)) (node (lf 126457260597382) (lf 9003056057440805912656) (lf 126457260597382) (lf 126457260597382)) (lf 13503521126143666995246) (lf 3162487)) (node (node (lf 97318390292621) (lf 139654083887216) (lf 97318390292621) (lf 97318390292621)) (lf 62128917192777) (lf 13724936101522781798452) (lf 123155503644696))) (node (node (node (lf 11476787339) (lf 8855247890182446678046) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 1130533259983028262) (lf 65424633159703) (lf 65424633159703)) (lf 15101321375) (lf 141304359002305)) (node (node (lf 99516339626117) (lf 138551351017536) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592311) (lf 9445615746041636225032) (lf 4362592311) (lf 4362592311)) (lf 1621357445551800420) (lf 3162439)) (node (node (lf 999903581552459926) (lf 139650057355316) (lf 999903581552459926) (lf 999903581552459926)) (lf 128106595147973) (lf 62129856946225) (lf 3383707)) (node (node (lf 61026049777679) (lf 1130511267736879112) (lf 61026049777679) (lf 61026049777679)) (lf 12544308438262509879364) (lf 69826975162423) (lf 8855148809891132719132))))) (node (node (node (node (node (lf 1106053) (lf 112160655638556) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 1130534357481406472) (lf 131403519221927) (lf 131403519221927)) (lf 16443416725) (lf 17114783987)) (node (node (lf 5167751181) (lf 7379562407478526738462) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669463) (lf 1130511270421233712) (lf 135802102669463) (lf 135802102669463)) (lf 8657838173) (lf 17249050865)) (node (node (lf 7822230220957683957892) (lf 117661166649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341871) (lf 9076734907762302648328) (lf 8523341871) (lf 8523341871)) (lf 16175145191) (lf 3391821)) (node (node (lf 532511) (lf 105565330604086) (lf 532511) (lf 532511)) (lf 13490512009) (lf 70926084186217) (lf 5829873772398985314328))) (node (node (node (lf 9463472261) (lf 7084369465202851627036) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 1153059502712422412) (lf 7583703085) (lf 7583703085)) (lf 1761433) (lf 2105577)) (node (node (lf 95668115988618) (lf 138549069316126) (lf 95668115988618) (lf 95668115988618)) (node (lf 1405158271937314840) (lf 1130512371275055172) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 133056612319460) (lf 3178761)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (node (lf 96718788228421268288241712) (lf 7674593222366639472676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68727060930637) (lf 3440993)) (node (node (lf 98967590576260) (lf 131954281152576) (lf 98967590576260) (lf 98967590576260)) (lf 59928551710789) (lf 141303419363537) (lf 9297870665461944008728))) (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 1130512368053829652) (lf 16308953267) (lf 16308953267)) (lf 1810635) (lf 9445872513900345000124)) (node (node (lf 663565) (lf 109962840309806) (lf 663565) (lf 663565)) (node (lf 2056381) (lf 1130533262801600592) (lf 2056381) (lf 2056381)) (lf 15906676901) (lf 3309861)) (node (node (lf 10268893333) (lf 9298023798844391161900) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878649892996) (lf 9076861034940148318264) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 139104127590605) (lf 3244397)) (node (node (lf 11745468587) (lf 9372081006510169096264) (lf 11745468587) (lf 11745468587)) (lf 8707800064226900869260) (lf 16577896691) (lf 7527082313574408159256))) (node (node (node (lf 9740205143286557491204) (lf 94568603549726) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702859460773) (lf 1130534358420930582) (lf 134702859460773) (lf 134702859460773)) (lf 16980353237) (lf 70927023841393)) (node (node (lf 46732801187861) (lf 1490998) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559221) (lf 1130538762373087342) (lf 12953559221) (lf 12953559221)) (lf 15638257863) (lf 3277113)) (node (node (lf 990878240020267148) (lf 109962840309806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 9076897092324469669996) (lf 57729259987013) (lf 57729259987013)) (lf 140203773452463) (lf 3342711)) (node (node (lf 130304007577765) (lf 9372026976508780085344) (lf 130304007577765) (lf 130304007577765)) (lf 132506252353737) (lf 16443662517) (lf 9298113859841822457880)))) (node (node (node (node (lf 1204359) (lf 6715389547731715719196) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 1130484879725854732) (lf 131403384938639) (lf 131403384938639)) (lf 65426781003847) (lf 17114783927)) (node (node (lf 112710479093893) (lf 8265006123018195828766) (lf 112710479093893) (lf 112710479093893)) (node (lf 7010591510958326464662) (lf 1130533260654116912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 843877) (lf 17248821441)) (node (node (lf 47832447000599) (lf 139651399532616) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575583) (lf 7674584201973245181964) (lf 12953575583) (lf 12953575583)) (lf 1080992019110461640) (lf 3391829)) (node (node (lf 6509797401) (lf 112162400469046) (lf 6509797401) (lf 6509797401)) (lf 114912455598217) (lf 62129722499121) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 132503030849709) (lf 1130504671069667342) (lf 132503030849709) (lf 132503030849709)) (lf 1843401) (lf 2056315)) (node (node (lf 122893) (lf 8265105202209998159902) (lf 122893) (lf 122893)) (node (lf 12953526455) (lf 1130534361507938372) (lf 12953526455) (lf 12953526455)) (lf 7047258181) (lf 3326217)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151800) (lf 7674737337554715590692) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 110016824881924623630630956) (lf 3195235)) (node (node (lf 1026919682631049348) (lf 9298239982621621616704) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 59929625468997) (lf 132507057856721) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 8855401011470265925660) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 1130534358286712852) (lf 64325255864357) (lf 64325255864357)) (lf 2056415) (lf 70927023792239)) (node (node (lf 5436219401) (lf 131953073193006) (lf 5436219401) (lf 5436219401)) (node (lf 2056371) (lf 1153059507275825232) (lf 2056371) (lf 2056371)) (lf 1892455) (lf 3260711)) (node (node (lf 10268876937) (lf 8855392013067104190508) (lf 10268876937) (lf 10268876937)) (node (lf 1468229559387750471) (lf 9445669822222513602628) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 9298240007368016167084) (lf 3375473)) (node (node (lf 15772016811) (lf 8855392030659290234956) (lf 15772016811) (lf 15772016811)) (lf 1712209) (lf 16577880243) (lf 7379517368183718068248))) (node (node (node (lf 109960357789828) (lf 7822203200455068467230) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759956) (lf 1130517866685792292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980353181) (lf 70927023743041)) (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058221) (lf 1153059509825962102) (lf 12685058221) (lf 12685058221)) (lf 16040911015) (lf 3547567)) (node (node (lf 1302559) (lf 9298239972726016966702) (lf 1302559) (lf 1302559)) (lf 57729259986953) (lf 1144046262788374702) (lf 3375485)) (node (node (lf 6936768500368374268044) (lf 1130480481410842632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 131956429430984) (lf 16443547829) (lf 9372080980121890029592)))) (node (node (node (node (lf 872488965) (lf 9371720694350722990108) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651726) (lf 1130504670935449612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16577650887) (lf 2023669)) (node (node (lf 918828891447050372) (lf 8855337962174994251806) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 1130511270958104632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 942187) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 123158993305676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325175) (lf 7674638246268285353998) (lf 17114325175) (lf 17114325175)) (lf 16040960235) (lf 3408215)) (node (node (lf 532505) (lf 9298239977124063477814) (lf 532505) (lf 532505)) (lf 15638077641) (lf 111225898279995991998988336) (lf 9371648634557661675544))) (node (node (node (lf 13221666949) (lf 9371810766343270563868) (lf 13221666949) (lf 13221666949)) (node (lf 131953275027628) (lf 1130531059349127182) (lf 131953275027628) (lf 131953275027628)) (lf 761931) (lf 2089211)) (node (node (lf 3288457225) (lf 9372026940224896368670) (lf 3288457225) (lf 3288457225)) (node (lf 12416622745) (lf 1130517868967493702) (lf 12416622745) (lf 12416622745)) (lf 7852564549) (lf 3162391)) (node (node (lf 1677910025) (lf 139654889193596) (lf 1677910025) (lf 1677910025)) (node (lf 1613893) (lf 9002947946860493013028) (lf 1613893) (lf 1613893)) (lf 139104396091627) (lf 3342691)) (node (node (lf 1324114369164140550) (lf 8855355999663247949896) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 100344827939109294114947084) (lf 132507057660081) (lf 116558433779736))) (node (node (node (lf 13355786375) (lf 9298239962830412316700) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 1130494776001740822) (lf 99517816152213) (lf 99517816152213)) (lf 1810525) (lf 141304358953199)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 1130538761970434152) (lf 4362575925) (lf 4362575925)) (lf 7047274535) (lf 3391789)) (node (node (lf 253979) (lf 100067235512366) (lf 253979) (lf 253979)) (node (lf 127008023060679) (lf 9002947965552190685254) (lf 127008023060679) (lf 127008023060679)) (lf 69826572574827) (lf 3195253)) (node (node (lf 59926672416781) (lf 139652204838996) (lf 59926672416781) (lf 59926672416781)) (lf 62128917192781) (lf 68727329415221) (lf 9298023787849274884120))) (node (node (node (lf 1138699) (lf 7527082316872943042590) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 1130512369261789222) (lf 31339772698647) (lf 31339772698647)) (lf 6510338079) (lf 70926084087873)) (node (node (lf 117108525703317) (lf 1572928) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091053) (lf 7674584199774221926408) (lf 16980091053) (lf 16980091053)) (lf 9076870068535266164902) (lf 3260741)) (node (node (lf 122606218043535) (lf 7896107282434980642868) (lf 122606218043535) (lf 122606218043535)) (lf 57729796874249) (lf 62129856946281) (lf 3473789)) (node (node (lf 26941189316623) (lf 1130494775062216712) (lf 26941189316623) (lf 26941189316623)) (lf 1744981) (lf 69826975260759) (lf 7084261378811794538524)))) (node (node (node (node (lf 4630618117) (lf 98966515908636) (lf 4630618117) (lf 4630618117)) (node (lf 3288719405) (lf 1130531059214909452) (lf 3288719405) (lf 3288719405)) (lf 9076798001593970114710) (lf 2023609)) (node (node (lf 96217938911371) (lf 9371864810638310735902) (lf 96217938911371) (lf 96217938911371)) (node (lf 1405158271937331252) (lf 1130533261190987832) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 1990885) (lf 3318163)) (node (node (lf 118208171548823) (lf 1753174) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581121) (lf 7674674278363839266836) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 3440987)) (node (node (lf 1315106070263537668) (lf 7822338327135587500096) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 8560226109437932765320) (lf 132507192107185) (lf 7526983234382605828120))) (node (node (node (lf 1543577607) (lf 8855355975473992138780) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 1153059502846640142) (lf 3691421747) (lf 3691421747)) (lf 614427) (lf 114852675792889672658288700)) (node (node (lf 106505) (lf 109962706092076) (lf 106505) (lf 106505)) (node (lf 94905178124558540946620442) (lf 1130537660177088582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15638241477) (lf 3359007)) (node (node (lf 3825410069) (lf 9297969755648862617644) (lf 3825410069) (lf 3825410069)) (node (lf 11953940565910847266820) (lf 7674737338654227218470) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 139104396091621) (lf 3260777)) (node (node (lf 126455515504774) (lf 8855446071655795523656) (lf 126455515504774) (lf 126455515504774)) (lf 130306155323533) (lf 8892402629997261095088) (lf 6641611576436974796824))) (node (node (node (lf 11208417415) (lf 1294366) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 1130512368188047382) (lf 101716973625493) (lf 101716973625493)) (lf 6510321693) (lf 9445881521099733975230)) (node (node (lf 7748434236364146507923) (lf 139650057355316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 1108015261108060268) (lf 4094074925) (lf 4094074925)) (lf 7986798631) (lf 3244337)) (node (node (lf 1269899) (lf 8855301942174068244526) (lf 1269899) (lf 1269899)) (node (lf 1035945575462789254) (lf 9445777915210640457808) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 140203907735787) (lf 3211639)) (node (node (lf 130304007577771) (lf 139654889193596) (lf 130304007577771) (lf 130304007577771)) (lf 6510223433) (lf 13724936101522781667380) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 9297969747952281223198) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 1130534359494672422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17114587351) (lf 17249067249)) (node (node (lf 117108525670533) (lf 139650862661696) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592303) (lf 7674737322161552801800) (lf 4362592303) (lf 4362592303)) (lf 13282160193960349040712) (lf 3211591)) (node (node (lf 999903581552459918) (lf 9298239976024551850036) (lf 999903581552459918) (lf 999903581552459918)) (lf 14027399367) (lf 70926084202601) (lf 3408255)) (node (node (lf 91277957943850287122169870) (lf 1130512367248523272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12544200348022960848916) (lf 69826975031351) (lf 9297870667660967264284))))))
set_option maxRecDepth 524288 in
private def p21637 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x317e01b8c5e98c713840db4c61802a007400c8b1d165a101425f8c5f87220d2262ec1f70369304e3818c5303693046103869c967f081c0df4659982219641b18b3f15ee1bb45958c3d166e015459380531646001c00782770272315460f8b1d0d96053c202876b020a1b8c12582a2967f02d41b78b1500ba2cba32cc03b0cb22bdc02b8055165e2c9c59f8c128ddb054c03a4659966602d40658b151652016c02e8059164e2cfc62e876b0e7213fc2ba85770b0e2cd459d82090cb21bb40534c5d96461b2c60f8c3b04ee2ce430f8b2a98b70c74241817c98b3170c3024c578e82140261ccc390da5315613b8251179a307a627c007099230b62018348982300ec5968c1115ee00741ba80b5162a016c02e8059167e2cbc5918c4f026e30b20eec1e903ba0b52131c40704c60412629c7210da1304601d8b2d00ae2cbc02a8b3f18222c9a628c44d078530461b38c11189f0d9c2804c4d800e00342558b33095e07ac59683c1012d312e2558500989314045ed8738988f07a40b1c163181d31160fc81b49887018c5cd45c78b8e13242534c41809a0d9c2088c33986230cc08b4c3f82722caa61ec4c908062f72001c03f022e000c0334c3b84fa307a61cc6eb0e8613f261bc36306f614042578b2c986b006c00b8b0e98672e543804c3189ba10441a94c2f982a010c616c74100ce30ae39086ac985305245eb429789e2015c1af4295852a0b2414b4c27804e3002612c279036e2f8c2814c238ada15cc33f865e984310641af4be9836a2fa40334c1f89ae012c0db4c1d81aa04d413b81b7022e1b3c5cac74b0d7524fe1ce807484e701741ae427184e60b0c138493d80c62e52300c4990c021cbc3b6875e85af0b5c4ba82e512790b5e16e82d705b224fa498c931183719d43388936926324bc33589309833009c035800d012d305e30783168eef00c40d346d98c62118c04383b90a5607643bb87530db11f663ef83db0fb1305626a850098271404608c7390ed61bf45f94c0f80f6024a094c0d70251303633687a89147228c605c19903121e82451c7dd030a228a604c6370151301e5ff8504980b2ffc2804b3f89aa135c59f4c0380f60292600c07b012d22ce0cd87e983321f422e7c5cf04911f4e3e987e903121e923e9c185033222ca0e1c4f303851e8e05281c900f607ca3c9cbc90fa61e4c0c187a28fa706140c687fa8f3b30043e9819b03121e723e9cc010f46061c3e94c01830a06640cb888e97ff1ce45fecbdb06a105ae0ac816a8f571eac3c6c19b0332064c3c6409580f602525fdc73b17f31db43ab40a380f6028a32bc6570ad12fde0e4801297eb09e40db4bf389c20d425f8c04f06a52fbe3a5875897db090416a4beb89de129a5f4c56f0d4d1d862778055037d196632c80a88dbf1d8436f4be789fe2f960da8be38ade1ce25f0c00f0022028a5efc37706d627fa388c7690e212f761c9802d0691215625386390b9a1152402c80503262422193c855030622ca17fc2ff064d2f6e3b586fc97b309e44714bd780a601b25eac0bf019a032c58845c98c7217225e9c4af06e20cf22e4c5c908a92f4612684b1179f00840cf4bcd85461b2c3b586e28207035c08146ed82fa0c7418c80a88137120c18e866081330264004809a886f0c5437643b985ca14ac320417d82b605f21dac3b5086e0ee25b9c4630a4e2dca5e5c3110cc12f260cc8787832606243c347ab8f561e4c0c887d28f5706340cb88308c9311ac32444c38c6a191c32485c70986129a19ac7ab0f120bd40b24333866a0b04199407580ea001c0394bc780a601ca34cc03706891a5e00286990d2d2f060308bc0978b18dc303865f089617425e1cb710e452dfe1168b7e978310742788360977f13042874bbd8b0613442814bbb896206725dcc4f5037d1ad614181c0862f0c5c5c4469f8d8e03a434f86b48d3b13a40df46958dc61b9c34a869d0eba1cfc5dbc605092614025dac03702092ece36186e49763094459b4baf8ed61ce25d6c0d70255198e31b866297571d2c3734ba98072004a5d3c25904ce0b525d2c76d0d611d263b5874897471a7c3ad4ba1899a00e41a346c38eda1b0a5cfc41906fe0d6a364c4e706b91a8620c837f06bd057e35086c88103057c0404b9d876224025cdc4f506b903fe17a80f681e303fc078801281ef11a407b4b9989ea0d825c6c15917192e2e0ac8b8a8d671d2c35947478ec21d1a5cbc6350c911bce3b686f2972b13d40e04b93867a2e463a387610de92e3e39187158efa1c5236bc7730dad1a8e3518718970705645c14b8d88da2e2e175816a812311b40484169893205a43784b8388de2e0a5c4c6370cb92e1e00084af067a14045c2c6f30eda1cea5c1c2f902d51d3e3a785968ef7126c24e85688e9f1dec3be874e97032dc43b74b7f85d20caa5b7c2b316dd2df604f80d70142004a17ec08f02d509fe17e827e82ff02840bf441587e610525bdc24116f3071c17782d48e5b0bc407a8b6a84ff08fc13f46ed82b604740be457189920d222b7c76b0d9502a62b784a10ae1029e053800d01511a9635286ec8dbb1a54396849883ff07fc3a7877d0db92dde06b801296eb056c0bf4b738b2e19043a887718ee61dc235fc77d0d7d2dc63be877a96df0b9c1954b6d89321ce40b4c76b0e5902460ac809105ea05aa07bc15901ee05a25b5c15902d1) (ReplayFast.packedGroup 6 0x30d63108b3683871d5c5948af7186a010401f803d164e2c8c58a8205038530d63a284f10a33146457b81430d331d143ab8b2915ee01a4033801d003230d45968b1d06f6101434c835f0782313432c45198e8a1d5c5948af700d21abc28c86eb0076010401f803d0e862c9c5918b1509ea08141af81c30c9914663a28757165201a435786ad0dd61c843a186d10a3201846378b3909a62fd461b8b2718eb13d41af4c6f80d213c420e8c3709a2135c59a8c6f164d146635687210da21abc37587430e8a01a4591871f164e018c27a851906be19363268b388e3f135c64845198e3e1d120efc51903bd1d165978af718ea1c0c39087410e8a02fc5874c7595ee010c0348c4b89aa0d423a2c0690e8a305459b84af165a100c0198c4a98e7189459b4c6f840e070a634c14518e9319e64281fd1825070e02f828d038531861038c86989701a426a8c15189612a46468b32983b185c59b4bb78e861d9c5db471f89e21c7a373c6e718cd30462c98502976309d413e893d164d2cc6276835e94df00ec0208b99164d1da6030835a8e3f018c1b0471988821c643b4871e91bf010401f8b2716461f2e141893c8ebb135c62e4759895e13442c184fe8eaf032c57b4745895a3052399c4f318dd195e03485750b16164c2c18b3316762cd428b86568dcb2c7400c86c9827a019a358cb85182919362698c368a23162c27f406980d218ac598414d829a32821c2c06107091076030841d06bd10860258c1c80e7139c288406980e62cc4273806906c61084288c05706b910862108b27165601cc5988af70a22018459182770276193459c804117ea1b2c3b586e3054a189c639464d8c3a2cc2288c07300d20d8c3648b3088432cc403984e700d20d8c031835c80e72cc40398c6886ab1694287407380e6108457b8055164e014c5918277165e138401d8b310c3a188c59c8b370822170c30287630e961c041aa442180e600ec0038b2f00d20d8c5988369165a18ac30e8623097e0df41a48b2b16722cdc58e8271085a10840a08251062e1f2c593841100be2c8a18bc14104a21972101c76d0e8901ce598862b16562cbc034836316621874313862316722cdc26e85c304062bdc0398b2907122c7413882510d3a2cb415087550ed61d7418b84e909c62c9c59a827919050c5e3118b3704a22cbc30e8b3909ba189c18b8b27009e09e430e8b390c462cdc2e184b705421d643aa874b0ed61ccc367875d093206e464186030a2207d459a864d0b4a15aa18bcb3b167230440e08b35062e193c4be40739662188c59b86271676187459c806906c60c8c3588b2709d201ca358c323009e09e45fa86cb0ed61b8c14f825107122c72039cb310c3a2ce43118b370b8601a41b181c1071209d458e825100e60a84596869d805a12fc5ee842d00e10a8625b83fb0bc101ce5988623166e01a41b18389163a09443ab876d0dca0a84097807284072cdc59d8b39165601a41b18b3100860da46308b2d097e0df458e8271028209443588b290cba080c593465d84f22f345fa420396762ce45988a6f18221a7459a82030c9e197446f46b182820c8c15386e50eda1ac405b80c1162a2ec45874c5f83ae12d41d88c9a86fb12fc1be4bb1806601ec1a4801307ee100c0698bb101d51ba60278c8a86fb101462f42bf8efa1ba415f406986fa01a402b8af700ba323a4bbc27d18f51f3e18886850661097612e8bdd165901a6598837d0c562cbc652805300aa01a45938b2b164609dc1ce861d0f9d01a60298b2300d225da652cb2f15ee329402c8c8e994b2cac01d8b230c3a188c59c8b3709ba104413d8c310b8631ea651c4a50ad930ce208827b1865327613b8c628713053c650437d86fa2bdc5988c9d09ce0e241ae47cf852a04e43e74c9d86fa2bdc598862b073a32740a48b2b0c3a188c59c8b370b8601c400a802d00522cb458e84b704a20fec19f8ba30bc132761ce8b23165632740978135163a32860148070993b327403880290c461f1658e8b2b166e09c412887c4993b2c8c5978977965618743118427029e2ce459b8271163a10441288976826304c458e4c99827e2c72645cc6317ea09d46458b388d6f1dac35b437d86fa2cc2648c277036d32361e0834a991300cc6464c818926123c2088c3104f631ee3818c7b0c090976202840719022cb2100c20105a9095612e825505a931ae63580669907189c30e862316762ce459b864f0b86180a1becc8319120df46344c89808200f464c8b2686fb3224597837d193a019c35687210da2187459c8bf519222c9a644c0430c3a2ce46488b2704f2318c365876b0d4e322264fc1f911a5327609d83851645326e289853082d3144c0b4438589ce0e121bec4e7003a0df21c2c3851841326658a8c97840a1a7264ac1f50149324e13e8c3118c6314e62987029923320c34e8205191f02d458a4c8d87820d1a645c41b02553226630814300cd321e59a8c8589b20d42641c0cb1651077e10081df00fa0742640c4b7166d31fe30384a698fb1bac3b3472f8eda1cbc24c4c7b8e421d925d1cba30df131e63b5875c8e9b1c0c2ae87210e9931de3ab85dc98eb04f458e4c73864a2cea638c04117eb137c5fa4c6f850a0702636c01d067d31ae35786eb0e0a2fca5d6c5170ad905160a28bac98d318ac5954c6786420a92632c1cf05a90df6596837d06b9)) (q (ReplayFast.packedGroup 6 0xa5e001811700aa02b4131c4f5029b0e1c1ae411796462c9c08b82a4826315dc27d41178006012c0568057070e045c001814d0261045e001804b015a0a5c59c827d02a601a426b8c1f0da61b3c375874b0ece1aec365811701a6035458e802904c6316459b46cb80060e1c02b8699881a0d6a152cb23164e2cac13b8069183e1b2c3b586e3009602b40018297052a30fc1528699029e2c741928c55186a2cea34ccb27165609dc3d7469589da0d7214bc387082e0a5a12ec4d50d322ebc60a40ad800602b412e83630dd90976056870f00d22cbc26a800304ba2c7434a8b230df22cb40118625166e0fec19f8bfd0de11a5605686e50d2a2cba09cc31316f502b60568b2b0dce0d8c64c8003165604bc3b481388dcf1b9459580ad165e1ba464c46e5815a04bc0348b2f00062c9c02a87450dca2c7412ec069165e135412e8c04827304e459146e5964e01a459784d50e661b9438187210e822c9c034870f09f61b9c00180690b2615fc5948b350e87081c3b046e580061bf459c8055015a04bc0348b2f09aa0d4c618840d16460a0c3724733815a04fc595470f800601a425684af166e30f459646fd80aa1cca356c6eb0da51a6636586fd036e0d4c13a840d025502b60568b2f0006053c387836300d20d9c596840517ba13143b48b23166630f459b825d09aa1d9459386ad165618a430f8b3b167218f4208827d0b861a6430280d30ebe2ed43b6824b18ed1ab603484d50e1e0d8c1b38b2d080a000c61e8b3717ba13143b28b27029e1da45918b3304ba00a413b871f0da61b2c375876b0e861b8c27e82a30b0e092c59d81050c32034c3568b388ed300a45eb47658006053c01483588e1f000c0a780290e1e2c9c3748b2b0d2a2c8c02980d718521094215814505560412374c25d0006053c03484d50a021ce43b586cb0e3e2c8c02980d70dd11c3e00180550c07053c014806a84bb000c03484a9095e097228ccbbd03f22f92056c00300d22cbc3018367165a30f459b80ad0e1e2c9c58e84d50df22c8c06a85190d33170c208827d0d311d6e0fc858317cd180e056870f164e2cbc3018b230d2b01a426a861f0c4a2ce459b85c3082225dc6184603965e2c74056800300d213543b48b37095a1be4596802307f60cfc378876b0dfa0d4c00186f9165a01a4314861f0d2a2cec59c82750c051be601683931851180e2e184ad09aa008c1fd833f0df21c843a0875b0eca13ec2ed86670c051a56206800300a6054c095800b0d2a30a23b4c62501591d5e095801101491c3e00180ad00aa2cbc03481530e1e1d161b1836700e200b4596470f815a2c74597800300aa1ccc59c806909aa1d1459180d5082230c438187010e421d2c3a086bb022e09d40e084ef0e1e2cd23a2c00302a6015403484d5050607042778b350dca10341a987030e421d04387c625166e12b427d857f0dcf18a459d46e5800604ac005806a8d2b000c1c98b2d02a618942158b3707f61eda056cb2b163a01a45978003015a0d8c1b38b2d187a2cdc34a814916461b9462a8b268dcb000c01686bd80aa01ba356c5c304f6104434cc1170c0a31f435e4695963a2cac0018069165e0d9c5968c3d166e094413887ac86b3015403840ad80d22cbc26a8003015a2c8c0a48359165a19662578c048caf2fd4326cbe30a010d660018c3d07261f12056cb2b163a2cbc00180d518662ce43268b2700aa02b459784f3038206fc13a820518c22c5438081710e961aec08940ad963a0354595800300d22ca43268b270cae1ec41c98b2d095e0d6459c84f3015a07043a582750dcd195e595806916520c8432c8b390866195a32cc4d504f6104434a82a48caf2cac594832111e61864199464d80d2324c62a8c1d16710d6613d8c40815b01a426a873f0cae13fa001caf700d2000c1b1836f165e02b401d8041007e2c9c59184f5184102b657b806900060dd4596836f165e0d8c3ab8b29015a101401b83490952126c26284c916662cdc1ac840d082e106459c8b2309a62ec42e186050ec61d2c367873f183e13f4593857700c62cfc59a40ad95ee01a4001836f165e0d8c05685c988321da2056caf7163a01a4001836f165e0d8c59180d5026602b4206841716722ec408b86bb0e961b3c60f8c43164d02b60348af700060dbc5978375165a0d8c2e4805d189e2c5459b84ad015917260348af700060dbc597836306b502b632c80ad098a3224587435f8ee61c3a06ec5c908aa03741fa41c3840a300a001caf700d21d140e1840d082e106459c8b2317620d7c37586af0d7a04dc001435f89a62eda0e1c74515ee070c46f81c30e8a2bdc034864d16460d7c34c8b3909a61b940308069028a09d41418b2714de06da34cc35f0e8a1934591806103862bdc278828718d21a621afc7450c9a2c8c03081c3029601a435786ad06be1bac3908b270e861b4426b81b704ea04ac0058501186e12a425684af166e30b45964c2587f60cfa326c1c300d2309459384d70c9a2ce461d8a6f8da61bac3a18501095a31ca326caf70c9a1d142788a6e984b2bdc326874509ea29be09b86988c9b070c03486ad0e421b441af8b271876146630f8b3886bf1abc375874303861d14034806309ea0d7c49e82850c99070e3a28af714de01a459581c31672134c3a2851909ea13b45938b3517ea30942bf86d316761bac3a18501095a) (q (ReplayFast.packedGroup 6 0x1b8c3808b950d3e2c8406a804882272d4c5b080211682015403b8b1b0e862d9435c8b5b0dc61c0c3a084d904ea070427483cd16c50126097804902e2044a35cc021168213d402a814c871f07940d5402180421a7c590838f07260e1c1cc839d16a62d6c5b08b6300461ad437f86f30d862f4c3b183a516261ae460c815302921c365a3876516491ae60e981e517762cf2282c3ab12010e3e01081b10dda2d1c03a8149164a0a54282402186c601d41c78b3d00422d4c25d83630dda2d1c34f8b21004609340cf86c10d6e01dc58d804702922c940b88277178d0e3e34f8b2100422d4c01183630dda2d1c03b8b1b008e00ac0378c2900ae2c945ad80d504ee05c41b38bc716c61ae42608697035601e40f28b1280430d8c3868b6100ee2c6c0108b3d17420ef40578b1280431a7c59083630e1a2d843768b47187a2d9c128802d00ee2c6c02380210972067c360856f02be2d8c25f838f00d22c4a0afc15f0e3e014c592471d8d2a2d92039c07316b51c3603b80bd16351a7e014814f0d3e2d6c02b86b3870e01c234fc14f00ea0e4c5a9839d16c601dc58d836316450d06361819e82bf00b4036812f187a0e240a4834080ef014403b8b53005a0e4c037407780ee00540158029004e2cf45908b1309760e3c1b18387073a0e645ad8b6316c213540af438f80ea1bb40978149168e2c94126816101aa1a7c0cf43298d661b1203bc05100de0d8c028807716c60e74037426385360a5413b88ea80ef1c341318b13003e053c0a9814916422d1c59280d506522d0414a804b0e3e1b3434b8077071e1412194c2630e3a0ca41cc8b60871f01441cc838716c22d6c3b18bd70de10d065928b2118aa2d9a131c02700a201bc131839316a5098e1a08b3d00a2009c0378363071e2d845f28be9161e2d04267826286830144013806f06c60e3c5b0807b03ca025c0d5849b0682098c5a98be916812fce07a82f108da2daa1c7c051004e0e3c0374b0f804a12c427f873b0de61b0c19e819d074a074c613438f80f601441b18383071e2d6c5a98b0f17ae070c5a04b0f895e2c3a5f2c05117c92f8e5f18b4497d3135c0af832900f601bc5f4876717cb16545f28b4497d31ce45eb838716b52f962c08b6517c708246014329818e2c4a0afc02b0052009c59e8b2116261d8c5db86fb0b0216442ca815f16ca2da45a28bd104120ca45a3476d89ae1db21e6c5810ecd0f1e1e3844707992bde2b78bd70d96004457b476189c2013c0fc876097af13840278b2f8ade32540da4745895e2cba107c20f0e892f2e26a8bfe978f035409a8112977f16046034bb7895e2cdc3b14bb58bca129a5d8c2ad06552ebe120826a973f13cc0df4b7f8c0a1b9c39f4b7b839e129a5b9cb85091d2cfe39d84fa967707ec2ae4b39886601aa204c40906952cde5c284fa966b0c3c1984b3387522f4a597c6b10ec52cb639d8c1486530ca42d4823a847b0ca411e4b2b8956162427d4281850204aa3b6c75d0b2a1db2594c6f1164f2f6c35a4b238092196626a8658963b0c742418b74962b12bc2804b0f8e72305257bc275025529be25685008ec7007c3b14a6d896e0cfa4bbcb85067525ae2028348927f0bac5b548df861e05e23b2c2770ec904464b5811112ad091612280de8a0b09dc471450385620a52247c505091e140a3e2c73909f51ede20485708f5b10b41a4477d890606023b9c3a301011db65f187668ed71d9c25780230e761bcc19f475d808e1d723b4c4d703691d9e25784fe8ecb1ad462986ca8ec70eac5e9475380921d4a3b0cc130d691a0625685048b43138c2d0850f0d021dea348c69106651d7e23e8b748eb709d430947538d6a13840fb8c128e97081c3a2c4ef037d001607486b300091cde0208be88e6b0dbc61746318c622dca399c4d70eb5144625585108e63135c28c472b89ae304232bc4d70cad1ca626c8c668d3b0e4434e465d80821972390c04d19011b6617286d88e3b016c037470f804e01aa386c05100d50d562718354862f010418b457d8afa317a377c04f19250ee60278c9c85fb18c41dc427f88da0bf20b9c29d04fd055e0ab817282ff0c640bf46538c66194a31fc6310c7d190631886408cab18cc32a46e18dde1b82385c72b0e511bae395870c8d5f1bac35747038e421c0a383c7530e151ba63b9870688831df422046e78e961d8a24cc73709311b9639a84988d371cc424c44418e3a1102002c69b00091b8e0248c848da7054c49f46cb809e318a35ac04f17e5192631a86488d430c345bf46618c6e2f2a32fc061173d196e02f86b48c970184350464789d22efa06fc15d01bd174631c85d08c8b18dc32d46438c6e197a28ec6370cc105960ac816482cf05640b3416d82b205b220ec63b0a390cd631a8646854b18d432242838c6a190a0bdc15b02f506060ad818082f3056c0bc413f8c6a192a08bc4f1083902b602d8c96813718dc04d4069877a0d1a001c0ad06c6000c08b80530d9601ac0168b2d084a01a2056c6cb00062f1c08b40698d960a9459780ad009e2c9c03484d50006045c0298a6d00d6002c014802702562c74587828302c22cac09f8b87010e0cd21a7c4d518920d3a365c1170292000a35dc11900250a961528003022e1936029841906b50a961c38002852f135c32681b684c7015410281be822f0a5c001811700aa2c8c0268263165d) (ReplayFast.packedGroup 6 0xfc0208b251682048c5cc464d800a04f4586420182be2d6c30182011635101e02e80a506c207d427a8406840300c402e807b002603640028b0d15c22b7c05180a50632032c5a28c470401180e00280b5161912e60188c2b0e8212e226dc1fd0ed10e060af8b5b000a2c3400d801d167a2d4c2668385047b0de4034415f800a2c340218b65004a2d8c2688381002a00cc018802f16a62cf459084af180e0014586804302be30ac364415f804a2d8c5b2857f16d2160c5a28575095e1b1c0af8bbb168e074c11e44078ed22d021c0c005161a0e0420344b996ca00945b184d103ca06ac254850087032d940028b0d008600945b184d106a20e045b0807b000a2c3402187050d5e12e40338137027a2c9459084bd80b22dda25cc005161a006c00e8b3d16a60e86266838b00d10e060028b0d00862d940128b63065212a425880cf167a0e3c5a2432989a22efa012c005161a00940658b44854f00dc3db4069806601a20f4c4db188902b6260825f035900960128073854e2c4a025c3a1083901261208292804b00145868049002a006c0128b3c80930e1403985bb06522d940028b0d015a2d0426d804b0d4e019c1b1804916b6139c139850f163613040fe8b3d097206d2025cb6509b618ac5a383850b760ca42b7804b036a2c940fa81fd046e2c6c0f281e900b21e8a056c62b168e0e1403985bb06522d940028b0d09d202b458d860300ce1a9c3558bdb17561b8c5ad8381127a191c2878275167a12f4151824f16cd180e27483630092191c2878b5b167a12a425e893d16ce09d4127819f17660a8a194c005161a010401e8b41015a2c6a075c32901d516563dc87bb0cce1ef2039c3cd00e512e60028b0d00361b44615806706c6012425c8b5a80930014586804906d200cc5a944b9800a2c342738273080f02d458d43cd800a050c586438596c20d6600280cd16190d0625f8b52854f001405f8b0c849b30945b341d5800a2c3409d8133168e097c59040738c562d1a024c005161a0d8c1b68369009100a60028137161900960f284d8800b01cc0028b5b00ae009c0128b4702a61aca002c073004e00945a38153000a13542708b6316820e741ac4005804a2d1c00286d316c500160128b4702a600145a286b9005201540288b4116361d742b78739049a0752014c073004e00945a3815300e21ae40398005168a0d8c1cc839316c22d4c12680290e722d042b7804f0ea606d458d81f5180509362ca836b09fd07565b0839900e901de3158b6280e72c4c0028b4500e60e640648b6080e700943768b46808b2cdc19e402d80a201ec5eb402986e200145a28595176e2c4c01387670e722f6c02a82a706a100960168b41008a2d8c1ce802509c201ca012c025095200a459e84b909760d02014c04516c600145a2802d168200ac03b81ad164a092c13b804b0d9e189c3014025808a2d8c0028b45005a2d040148b2504ee012c36686cf0d862eac0128b3d005613040d6862704960f345b44025808a2d8c0128b53187a0df45b38b2104a22f3a012c04516c600940cf824f00db188c5b34029808a2d8c0028b45005a2d040a4838516b6013c0368b1b18ba1b3436186f916a601dc59e815f004a2c840cf802901ae092c1278105080e2d9a0afc023049a067a03bc39d005630a2036c04516c60e145ad839d005a2d040278053029200145a2806d001200540158027167a2c4c0ea819d165e1b02025c04b192101160028b45005a2d0426b804516b6015c1c380770d7213f439c856f02be012c3268b248d7312bc256834196a630f45b3415f89ae06d40fc871c808b00b45a084d7000a2d14027804516a630f41c98b67095a0d041b58b6102be15bc39c84fd0aea164c5b4848d07dd0d060228b53187a2d9c2568393005a2d0402784d70a021ce42b7815e808b00b45a0804f09ae12bc1b38c04805b01540228b63005a0d8c1c3839907262d6c5b08b530e8a2c4c0138659054f0134592814900d500b60228b63054e01541c48b210d72235c016834100e2126c27a842d17ba2d6c1b38b528d7309441268b67167a00ac34ec4cb03590d0602a81c1037e0c4c0028b45008a2d8c153829b005a30a414982c306420cac46a402d805a00ac5a983411679011602a8005168a2b8456f839d008a13a41c4869d167a188c0e08b2116a612ec0128b6704ea094c0cf86270d8a180e5b48bab079b0c8c14f42a78c060a9c3118b62854f180c61e8b530496015414d84af06822cf401586b916b60d9c60a873f175601ac0028b45025e0c841534341895e01541e683410e3d180e02a829b0e1e180c138471f97362d6a1e6c02506ce0f340cf434186c60e1c1c98b5b16a6305401283410e751c3e02a802b167201ba35cc02b00aa0e1c27a893d185206fc120831305250d7624d835c8d3f126c0d540458056015402244d9898206aa1e6c6c3165901e65eb807b162501de2c1871c80932d845a984bf00d1011627484c1038206fc0d681390355008626681ac800b01dc58d804906c600845a0805500de009c589807900562cf403a812f002a1a7c59086ed02922d1c592824d02c2011406a8004809301245898077015e2c6a024c02116820154013806f073200845a08055004e01bc1c98048822713340d5404980422d0402a870f022601240a48b24809301dc58d802116821d0c5b286b916b6)))) (q (q (ReplayFast.packedGroup 6 0x742069c49f01a5080615c833283c31de4385848a83ab097c01a81ac83a31d3c32a41b58dd20eda0d4c30b055e0cba0cec10116d505d615a8332827b17b419a41338bd60cd208ac30d066103a62ff865281a712942a640ad806a069a055c4c1035101e6232816a80e70c2c156832e80db1304014c02b0355009627081b4803703641244005804a045400d8077000a0dfc5b04005822a01740128005161a030c0678be31625006e0028b0d04022d6c03c8005161a00a459e801b01a61b040ce81d30e7201cc0128115041e2d04270806d072e2d8c05580ad09fd034e5ad8025022a083c5a0806d164d01e60398005161a00a459e84bb09622d4c5b1838d040101ce012807316c6034c2d28b45000a2c3403c80cf16c1034e0398b6300f22d8401284e3022a083c5a0806d000a2c340148b3d0036143c48584a9097e2d4c1ed834480f3009427181150b46143c24e877b0ada08441f785a108f6190a039c06d004a04541078b4109c200a459e84b100f20164592835916c202ac1f58c15074a00a459e84b1004a04541078b4109c201b40028b0d00361cec03986f316260cf41de8b52815700a459e84b100da0014586801b004a04541078b41008215d42d584ff168a1cec39c86c30ade067410f876880f30e140148b3d096201b40028b0d003604540128079121602ac360819d03a602b61138b45041208da055c005161a009408a820f168201042b78bd70ed201f40fa8029004a04541078b4104462f5c5a2807b046e08ec17481f280f300a459e84b1004a04541078b4109c201b40028b0d0aea16ac27f8b450e72030403c406d822a00940028b0d06c601dc5ad836f00da2d8a03bc05d0d2901b601284e3000a2c341b68289026500a60128005161a075401483630d2a2d6c1b7836d16c62d8427184c1080d00a60ea802500522d6c276869500cf10941b0402980ce00a403b4067800a2c340568b21003200a45b184c1004a04541078b4109c207540208ae115be2d1c2e5814100ce1cdc35481f5174a01b4008800b01a6036c05581ad035605d412582ef01d101b60128115041e2d042708005161a01040568b2100322d1c0a080670d4e2f6c1a9840d0ade1b2c13a86a90de6172c0148b6303aa04ac09e8b5302ee01b209ec4c1007204f20bbc3fb14d904f61c887ac815b00a45b184c1004a138c0ea8005161a04541078b41008200d405681ad168e172c12b826501ae05dc35383cd027a019a0bbc0d7004a04541078b4109c20014586804115c22b7c2b78bdb0d9606d41a9827503ea1034096817502ee0b5428d8c2280530014586802903a207845908035033e097c5b381ad095a180a0f0c029004a04541078b41000a2c34020869e83a300a40128115041e2d0427081d5000a2c340208ae115be172c12e8b210032019c39b86a90d4e30ac0fa86f3174a15bc5ed874103a21b2c1a98275081a29bc5b38697095e2d4c01c81ad0356092c12c826703c200443268175025907860028b0d003204545708adf01562ea40ba80d301d30b5407481e102c22c4a34bc005161a00a42e5825d1642006439a464d801201f45d381ac84bb075408a8005161a067c06b8b67095a1cd409ec01d002e2d4c589807b175100a60028b0d0052050c5a34029800a2c34014825f027a2c82014c12f00522c9412e864d164109760ea8005161a009408a820f1682010401a80d7035a12a412e41d5800a2c3408a8059164a04dc08a805900ba2d6c0028b0d03aa2d8c1b785cb004a083c5a08697000a2c341b7804104be2c8434fc01918d51a5e0028b0d022a01745ad81d516c6001c0d684a90c0713345a9801d0e69172e0128115041e1c345a041d5804a04541078b4100ba2d6c02c8b25000e13040d6824b03aa18ac5a383b9877209dc5e6420f80b6083a25cc4d70a010afe15f86d503b110662518ca2880f168c2874381806206aa1a2cb29067902162668084868310641b042898b462d82134c035015909362408b748417172c12441d189521334265824d16a5067e01a84cb04d206b20b7c37b12d5058e26680390695057e28d81d082670014586836306d20d0428741158c062c6a085c01d00cd03ae268850081ab035c12f8104810b00e41a44073807e005c39d87390e821b0c5ed8c2b17760d4c033810b010a1a5a012c073004a2d8c0028b0d022a0d8c1bb836f06ea2d845ad8b5300660ef411e8ba1068a12a424d84c9167a0fdc202864b16ce006c5908b2504a604cc06a80eb033d04560028b0d02be2d6c0b7803f00822c945a087cb02be2d6c0028b0d02de01045a084f5007a2c6c01f8b25007600945b18115167a12c41c08b6509a22b8456f8b47080e2d142c1893d037e13fc189828904161cec16a86c317762f440e98b21005e058a203c005161a05bc01e8b1b00822d0401d81c282df05bc0128b63022a2cf4258838116ca13440028b0d00ce30ac62b416f800a2c340b78201819a2d820b7c15f16b6001458681370cbe2c9208ac38102be2d6c0028b0d006208045908115163600f40b78067026602e405b8b2516c22d1432581e50d3d05be08a8b1b16ca00945b184d10d4e30ac25c87490e822d142c184ff09222cea08ac201164200c41c0815f16b600945b18005161a01ec02e801301a6028c0b7864d0d56019c353856f0d6e101c2068123022a2c92355c005161a) (ReplayFast.packedGroup 6 0x151e2358546989f026c1048b1c8a8f151c5dac5e9050519262358649066a14ec2a38bb489cf139c253420d8d06190a03ec20d00f931363428b78989313040d64c4782320922010c03900413116118830d0659310602880a48ca700c434e413d85e604f22f1c67b16f1177e17982b50ca5124e2f184930bbd11a62b28468987f13bc2b4405b842e085402d80a2986f00340038096986b2c7418c83310412026a457c2f1070109ae61a802b04d50e0607a83810b951dce50685871409043e0e6808b0ee50436087810d115d30d6135843f0355153e263854e974709042f785e71745308631d8c6484e300bc018827094db0bcc2f68a6c97730c745f1415f800e029203ec07d02bd1bae23784bf1842145c04d46db8bda19e43604381887e0e04135443f84d6132c13743b781c21a9a15fc26d098e2ee20ecc1d9057e1b6c21f86eb076d30ce341860298630c443428602985f0c3c5ba4c2d8d1a08da612c155084e04b20dac3db04460c1c2ac81b498471d1c39e4c2196aa026c27584c2983f0c3c1974c1d89de15aa609c44d0112020257fc36715fd30460be805916e91f1617780fd011a05920e0c0550381183e3078b5488f311e41c645fd8bf217f436e87c4980f17b435c45358d0e2fd2299c5450d0e2d3a248c535092214ca5ffc4e3094d2d0604d855f16812ff62a3813e97eb150c3244be9829605f21eac3d517770ce41da4b798ac6026a1c2c44307091aee31d81cb05a9090e17781a30bde09b208dc11b0d750686028806e82bb05741218b78814302845dd40f9834203e41384be58b962f8e5ba807b17512f5e241843697a301f45d44b91972214c25e7c3fb0ed52f36092817c87470e8c5d44bbf80be06fa306cb550c1e18325ddc09f00250a861508176977309b4137803503552ece5b58bb302d52dee5bd82d489b300c426c4bb78062303a5d9c02f012d2ec60b58b6b005e30025d4c17d16ea2e9e02c80a48eaf00cc1a5460d89060c745aa817d16ea183402c8756974b0efc1f6466389060c7433144698ace129a078c46901e12e662958b98871f00c41c7419d85e206722d1c5270b452e8e253861103760a425cdc5d50e5d18463048611094d2e6604381d896ef0bc45b546bd87361af2194c36b06512c0e26b8b028e8b0dac3a24b6986e22eda3b6c3710ed919661b38658868713241a1438d860e0e3220ac473082904c626881308ecb12b43b2435180860d42347c2ed0d1d1b3623586cc84cb0bdc13244db8082136a140c0db05012d9e09a8c5481d30c140744b4f85e62d3a0e1c05b03852cee02b8b3a804b013c01241d188c207422e6c2ed0b9905de0118176833b11a40ce416f806e05ba026c04d18611d7e187875e84ff056413f417f82b605fa59ec2eb01ed096e12d8b3c8813132420441138072044a360c46f0d812d960318c7496c70c3c368434982d61be404b40f196d605ac03d80f081d311e40744343868611b41a44b618d0a19825adc5630cfe026a5aac483063a190a5a9c11d062a0a3a5a7c5ed05492d36176830f0d1d152e2a58648968f0c6c2b18b88968b182c63f4b41863a120c04d86430ac231fa3bec31d0ef92cf606c820a8ed301043b44b3b87062c32204c037081104c62558130967313b42b44329809e0ca2597c5f70e5d0a5e13b829687770eec2a64729809e1ca2596c0410e65146626b80410a312ca61d28b27895e0cf2592c37907762e820f6c03103d92c8e01c8b2085432e8c15041ed898e07b40d5411183fa04444364b2183ce169258dc62b04dd2c4e0fb8b0f82e221621a8c36906a12c36013806e82c305844044b03895613fa570c06317712b7e147827711852216442809d12b529b633c8334919707dc4654917885e245a4b5c5e50669235620683528f9f138c2b447cb83f6233a3dbc37f12151eb6027873286a7010c1a9476589a614023a8c39912050d1e262838b07760d1a3a7c1fd12d11d0e32789b88e6f15dc27e471f8c4609ba38ec3b106ea0cf2387c41705251c3639d84fc8d93066c36447058d0e0be423786c1172e179436a46f9970600bc35341258246049400946d9839a085a36ac53f0a6e129a093c3150902049c0be46d3862a04740bc411f8902047c0bd46d18902047c0be46cd8a860f2a1a4c4c9054e0d24047816c8d93064c0c487f68d8f2d34581836916a91b161b9837116151b0e5a78afd06ee2d42360c2f9066912fe23784be8d4f11bc35346b988de0be434383348d6f11bc17c8687172d1aa623786a888ff183423f86428b970bc42e542fd88b6078417e46b38ac61aae18d851c8d5303d4353c2f916d51a7e0e2821f0db11a5e18682368d1f0ae4329c689065d193615c868f065d14e615c85388c7f0bb45cb460385ce0acc197449d893a1dd22e6c3110cfa0cba2e5c0f502c9169626381aa8b47118c32045a18b9a0fd22a0c2b5065d14e6175832e8a37132c263813e8a1f0c341188330897f0be45cb44bb88c60bf2258c2f901ed1276388840088f7150429c84a687d70c0432943cd86162ec20bac68d02e9074617185d90c7d06d60e88597087606d43a843bd85d20994100439184661f3a1c6c5590ca90e1622683c886b313141a4434585720caa144c3110d060ba415c832e84cf0c44174867d066209965c1846f03d62e5a08ac2e9045a045212ec23304b31a3410042118ab2)) (q (ReplayFast.packedGroup 6 0x131c24d84af059a0b3c139835d00760184031805713ea27dc5028a0913e2135c4ab8a070a2607f424c8a0b0c3e0a3c64044998b8609f424c86ad0371001e1ad800714060d8c630435b8982139a003c37306c60b441668ac5000e187c56b865f14c6197449e8a7b04fa137c4ab8ad30d3a01741ad8601151a0854461c1f911851806206862515aa12dc300842307dd18062e185bd0b6e2b64568864f0a2618024abc63b0c6e13b464887af8b5615a234eca3714f60b441668ad3043207f44ab465d8c3e0b341678c430531001e1b1865f153a0b341678a6302761c3c53d828f04ee320456b84df000e18d447787af0cba10b412588e90d3a176456a4c818c7218dc2788c808e1f24f43878b64807f00fc09d810a99432e140bb4bcf953a2a5c5518a430b122f3a5cdcad515562b5c52585c317cd14b600e8b32878318ec31c83c08837080c5cd852c851b106c1464af58a461cba309c085080a2bd21ddc63b0c6a2a3c1dd8a8a851b18e431b84f3051a184a64ec6171565035601a80d499330dd4481837f019e29e264bc36702ed07a6257837518d901de545875d03d22b2455b80771469323e01c82d1058e323a64ac4ab095a2b745658b25157d2ef631d86371779324e5c284b88ea729ec546863b05a20b3431b8213146e15cc3a984ed1571324631d82d1059a18dc2768077042615ca647c3a1068e07c2646ca0301962a32601c0b7146d1ca653d8a8d05a20b3410a8ad30e5228dc02c80c11806287a11ec4cd151a322c50f823d019e2b12645c0c11519320e0a08a4a89cf18ec31c84e6987300c40f28c00949f16dc641471d8282042a34cc63b08a60b4c2278449156621545534379987231c218bcb150aea320c1bc8a77157601042558577157a13ac560865706c602142028403148e0c5c55f4379962a133431d845305a6113c224885509da0de4573857700090de658a84ed06f22b6c53f84ab0082195c1b1808502de100c527831715c90de619b85770b0232245638379010a05bc2018a4d062e2b7200bc01709561c72210c3b10679001e003803514961a642104c8994f229d453b8b2514f9321e0208656990718ec31a8c82967318ec31b8b38990b18ec31a85750aee2814641c1e70a9d042e1ba810a852f010431d86390c6e2c5425384a919063214640829714d1321631c86371909320e31c8637190632166408ad6990718e431b83751566320620b861298ff0dbc1ba8aa68e6f12ac39b4c7d956a0da45064c7b94162b041b48ab298ef27dc53b836914e905be266816e83071b240c1436b98ee0dac1b88aa698ef2adc1b38aa8977b13b42b94b158c7618e426684a68d0318ec31c8681094e133c2768b15177a2aba537cadb0eb22ab2340c4c7099629bc26b8a7d1502162c3404a6f8a2229bc56e4c7589aa135c53b4a3b98ea28cc51587ad147531d65ed856f0eba29fc3718a7698e72ae45558369140531be25784ad156131ae0278bcc808f011c0fb8bcc98d3015459a43eb8ce20faa619c4af06ce30525f8c2eb02c92f9e12882a0979b135c5f34b7d863205f45be8b74977f0ba4119833097270c74619420d8622083223ec47d061e05f2586c39916192e2601881e50356126c5df465384c2194a58fc1e5022513660f284d8963313845f8457d8762007c5c9857c939f07d4012425384a62c7a08bc11716ca0a3a4a7c94f0a56273a3fec1930ff92c1e4c085d913c10a9617682a495ef0c3c5e649558d1218fa141c5430cf60a0a343c2ed0d162fd2099c689026514ee18d8b88893b1a1c141404b8a76012a184c1d10bb212720abc30902ad152617b854891630bac60f489580b22bda131c10904c50c1618289549107220c074889488ef11d423b847311612bd6201826e817b033405e8af4816b2c1c05a8b18878313d425342dd87820b72136c2c9058209b2005c0110016025a633c46f027d267e22d8459133d3196263855297ab010c32c427184e23002578c46f170601ec1a447898332064c3c4483b88be116c22c883a8fe3064c0c487f081fb0bc407e803302c903160628bd5018e03445784029898e00a2631c45d08be116c420484d8336200e0c988028eaf117422f845910990b76262875685b70b6c16c82dd1029318602b8b35805601ba57cc02b0341209e0c98826918b134427f48bd87b220b2418c831118a087c45e485990ba088442c4af3833627460c4885c9177117422d845913a1223e242879c9063089411088ba83b307140ec46eb82b6036c0c04145828a1f72145c777015a059206dc0db05a90a1e17c86ea83bb0234079816481b70a2c06d414596aa0bac60f831d090605f41438c11163a026c0ac863701b60b5403e81dd02ca11fc0a240c597aa2bcc0628af882bf00240af47fb805601aa2a4c5490bd20a9206dc0db0b9d064635380ed166a1b4a0c3c4331205023e23680f3011d060e0c18191030e1fea0c1c8310306223a5e6c4811799317e013815498bb09943ee46978d2e0cba233c30b08cd31665a982050da504ce1768132811f023c0b34b358df202820f5c1eb04711b665c186f90692300436c485589e221521d1c44d07451f761758b34820b1a9c37c81048a970bdc2a5410d821a1f724b5c2f712d5315e263854c98ab082c007c011001e02922d1c2e30b45314e611853088cf0abc196413388ce04ca1a2c30f0689) (q (ReplayFast.packedGroup 6 0x60405989ff01962a22059c36300d2130409781b10302014c003861d18f60b4416382cd01660f9424686470c560cc463e8c77042a07ec0b840b380a601a4003812f0c4e31f416682c703020cc41b184c10362187463d8449016608ec048872d051508ee22782cd0c6e060c5f481fb140e27e44fd864f064626b40c9883683f718dc1b48aaf150e2a5c0fbc64f064623fa0d8c4e3080d060609784530892293c26c83ca82e3281c4fc858500e1054e50c80c1150d04be2298449078a07b41e14101858e0b3c2f88b1a80d301a4029800718e6280c55c836d158a0e84077c0bf143d01a6029800706c603bc042842d000e014c077836317420214214806881df31fc4ff836713f901a6003805300d20d8c05980ef02020fba088ca4f06550406166868d177d03be059800700a601a4229844f059a112408980ef02020f2c5db8b750f25040631d82c7059a18d4527854f0b660cc2077c0b306c60b1c2248b6b02d609fc045828b020210d457b88a281670b1c22782cd08921eac5b5809102d609fc045828b01de004c608879c80d32f7c500836f156d014e003836300d202cc03a805500a607ec52f40b3816600840158c49059a01a4028844f00a6060402a8363022201d4097823b14b904be16682d104260d9c5468a3714f607dc0a98376822302cc010802b1892069c034805100a601540f2811106ce28dc0578a1e82230d8c16682cf14ea29743768171152d02ce166806900a2113c029818100aa001c1b182d1059e1144097823d0166098c0d884c10c3a0d5414c841f043209dc1b28a3514f229840888ac884ef0b441668219089e060453a8a3114ba0444557426384e62e820d8c36b036102ce097800701661304266836b157102ce003823d00d20144519812f156e00ac0d581e50166286a11ec007025e08f41b5806900a201540298363058e0b3c03a838902a6053c38f423d86c60b1c1678085037301d407d8153037104be1b1812f00e908ee16682d1042629d45188b13150d04be097806900a6001c52f805503f729dc16682cf02e2054c54c4171853609dc14788e6825f01a4097824b00a601540b8836703f60a6c11e83b9058e0b3c11d8a5c847b0b1c1678a750477053c0dc41fb858e0b3c0a9814f152e06e661e826e82e301a4028805300aa00ec00381fb047a28dc53d8a63047607d40b882b7153905c6270827703721b3c5ca8171178e053c525423b94c629ec51b82cd089e060431d8637059e114413185ab0ad608ec27582b305322b5c20f8a9d082209e4442426394c629ec51b82cd089e060456981fd161d08f6034805500a20d8c16882c7059a13041aa85bb04320fbc326823a83f701a41668051089e014c0c08055000e0b441678451042608f41c484e509c60a6420f82b703f62a445168a71022229620fdc2cd059e0a64227818103f6295c4658a2883f707ec5158a2f04c628f20fdc3bb14e62a0c53f841104f607ec4ad43bb82222a8457382638822098a1c4c2cd05a2084c2278181146e2a3453d8a6303ee0ddc159817110b10dde5318a7b059a0b3c56f8a9c847b0b34168806900a20154109863b0c72129c26081a3151a2dbc41841b195560d94562406986c62cd2003c363000e3184034407183f2233a003c00706b60d8c0388aab1742021411e8b2304e62b440d884b308062b5211ec35b047909ce229844916462c7c1e441b180e20d6c0038aab099a0d8c58a84ed15a62c945688513089e112431d845305a6215456b808507ee133c010824b08062b542e185e10dba1d52038c00706c60ddc0388077869a18ec22982d3089e11240d88113099a008458a8ba1010a074c1e088550496133c27683a507ee09cc03b8ac915ce100c57285c30bc21d542b783179876197c5334077962a133c26683c1069a01dc27e87370aea160c2bf83bb16460c5c5718629153d01de0208ba1074a044c0e9873b0e72080c2b7807704fb144c2bb853080ef0d3413e8ac7164601da13ec44f089218ec22982d3099a215459280051876197c5324273991229fc289857718a61cda0d8caa904e62ac40d88a75127a018c5b282750d2a103420b8aaf156613441c485c316fd06c60d884d70082255c55783890e7215bc0db82750cbe320452e827d15650e2627e87370b060d765568a4f150d09ce1a6863b0c72132c31283c1094e1a6454b8a7512ae133c1bc8aaf0afe188455a4071800e0d341b1863b08a60b4c163844f059a112416784a909560f0442a8c8900e22aa46378699155a18943108a4f05222a5c55a832d150e09e419188e080e3008404285f1192901a6003835b06c6280c4fe8021010a01a425685f1141101a600389fd099a2c542768a07089e112431d845305a6215450584cf06c602141ad8a0300e228045928069140a1d1c289869b0b86100c504407186c602141fb8b15099e00841258581080628242e185e117f21c32034cb1509da281c5d083a50226074c266835b14060b441638b2500d207c45028c851935001e003837500e20f041b1837118c227dc31c863b094e13b4503844f0892114c16988551416280416682cf0cbe27d414c827d04e6321431b88f111da193c2de8a0c84e7281c4fb82d1059a085446189f880e3001c1b8837506c60b3416784cb00c22804565802b00ae01c4614838902a62984524870f15362d9c53c40618996) (ReplayFast.packedGroup 6 0x18841cc86930c5210ac18f812915a62b545018a9d022229ec1488c7104f21b3c47788e91756176414f4129804a18a431b83990c42016431d8c6f025206a461f8aae835318ec31b8c3f140e040c5504129804a188463786290732016400381a902523024550804f14fd06a653a804f152d04a60fa812913ee040c5394129809e27ec3b4856f0e7230ca088c63b0c6e30fa027c04f0cad03be2fa82c7089e0b342248637059e24d449687b91252063c2ff880b11da2dac0b58291052600d45c4805f16fa04a2012c059047618d431b80ef004a2aac569811115a209fc546827714f606a414582990c4a2b5431e89e9085e10944f289e30ce217fc4d782af132d0a6653d85f5059a0b3c54e829104f223b2145c3991406007425a80070516149c31e833d15aa1bc4312856f18e22a72145c6350c6e24dc336842f124106a65688007058e18d431b828b0532271c337866d1336270421181a9137a17fc4c64299800e114c22486370cce14a4293894b137207941e5428b800e0b1c16686350c6e27144e1866b0c7a266456a8625065d09fe11d8aab02222b442c6821b0476001c485839919190446003863b0c6a07b42638a4f0a9a287c1d2801f0222011419e4111951a001c16382cd0c6a18dc25b8ad5033e18945258a9d065a0c8c3908a6302ae280c0a08595086623ca022ca4f151a07b450f80070de22f6c02680c114c6055c501402581de016426e80070c7618d40128aaf095e044456d81ed098e293c2a68a2315220e9400f85930089044625784dd000e18d431b858709f61cec39c8bdb009a299c0ab8111140d09de31d8637040e3072012c4dd000e18ec31b80a90ef615a40fa84ef004a1ce413b8a75095e13ec2c3859314fa293c5384277800e1cac0df8c14840b281452789f8837f12bc255835c804b15bc0df84af004a29d20dfc00717b601342b784dd004a001c53a8a5702ae27dc0df8a71149e0e3c53e8a130b0e2cdc00b41bf803a164c27d873b0de6242c19e842f074a0fb20abc02b073230a2088c6f309ba0d4c00e893512660cf42fb8af481df016411d80070c7618dc56c8ae9156a12bc0778ae302222a542c580a90ad207d42778c6b150904460778ae30c6e1dec257800702220e3c51383b10d622c9a088c015003e06ac0f28a2681df12bc003863b0c6a18dc0f684c7149e15345138a95074a007c19e86f10ade02c451f820f0152273c542405981de044402c85830aee15fc54a8a4f15c5016611d8059093603bc08884dd0bea001c22486350c6e11440ab8c6f0c5a13ec39d86f303aa102c0df864f138a27a44f08433085e1fb44f3867513620ad44c08b0701ca29420dfcaed156a325c52a4157869a08ec02c849b01de04442fa855509ee1374003863b0c6a067c3128157156a2954257802309f61cec39c86f317b60cf402683a514d6153402f8ae30762289c5868bd51419055e00382c7059a18d431b864f138a27a421789e70cea0cbc4d841118cca03bc2fa855504760d3402c84f709ba0f3c0038453089e0b3422486350c6e123431086930c5231bc08881bf047a13ec39c8bdb009a1b8c13b89bf138a270c22e865109161c8c35f8157112e30bc0be820507e22e241e5427789ba31bc27d8739079e109426e862f0c6a18dc49a8933125a24a4328845d0916103c2fb87230dba144c28a89ed088108f616382cd065506fe6378577051503be2fa823b00b2126c00381bf0c4218a454e8b9b006a06ac31486370c6a123434982c7059a0cac11e81e501de280a088c2c7059a04420dfc0070c6e2b6432781bf15a207b45278a1f151a16144e283990182280a0dfc64f0af209da02cc63b0c72129c26e85f50476001c25484c70996016414585770a2615e456a8ad90b8618a454e8b9b006a08f4501827f09ba23540df428b8476001c5688aad15ba160c2bf85c3151e2b8c3148a9f17ce29340818c85047b0e640a78074820700740a1873480b308ec26584c70952137400382c7089208f45688aad15ba13ec39d87390de62f6c64b804d0dc629345328a39006a051c06b8059002601ec510801f067e0fdc0b58102847b001c11e8425121508f628984cb095213742fa823b000e08f456a85c304ee193c56c8629153a2e6c01a81bf04ff1cbc37f41bf8bea0b34167804d0dc6298c51b8059028e035c094812b014206fc14842778c6e24d211ec51309ba18dc27d873917b61b742e1823d0bee24d211ec9bb06a60e64504423b872e02ca0fdc64f0009060610a8171921e242c2ac88c680d318ec31c80688167001c48140698a0e129a029c50b094d001e1b1800700a601a426080b31742187463d817103f606c4313818118fa08f45038277140a08ec3118a0884ef18ec31a85af0a9908ee327823a847b014c1b180b3174205c4034800703f6189c63e8181098206c430e8c7b0c7618d41b48aaf0c9e08f455882770a9a2ab411dc579047509de2ba85af04762ab211ec62300d108ee31a86370c7a141c4f441fb83f60db41b48aa883f728041b289fc830301a426086390c76129a0b8c069098218ec31c817109d2129a0b8c05306c602cc5d0800700d2130430e8c7b13fe2a9c1b98ab703622af43138ac30c9e18dc63b8171149e16ec55d8579126905c655e82d1059a18dc10a8c9f151102ce03480b300420d8c042837d020102ce0348053000e))))) (q (q (q (ReplayFast.packedGroup 6 0x53c0728ac90b3604365678103865a0292072c0070f5a29e402a87fa814b0c8c056842f11e500ee0228035002e04bc31d82c7059a18d405283a9075600ec260826901aa07b4590854d142e28542d6832d144e0c8c47b40d58982001c31d863914420e3c54784a709d2138c53e876115b500ee0598017025e0d341cf814f07560ea401a806b0076014406a81ed1832079451c80bb151d035632c8a1e814b005c0978910809f2a8c31d8639059a0b3c26084a709d213941488a8115d609e44724045802e04bc52480a5009e011448986351236001c48086370c4a29442ec88d90c5210bc15a80ad14a9013e00b8a49025e112422883f70816132c311804f149502961d483ab149a07b4507404f8c7618d426a804f141e2da42ba85890a9a2932027c4af000e07b41c78a4d14820ea44bb8510808b005c0978a49008a290c16382cd009e18843118a55149616443a28a0f03da0e3c520832d0b820c8c47d404f802e292416382cf04de06b4015803113e6030c5074045858e112431a82cf08a2131c265843f149a294420583a91226246c2ec88d8802f013c05284ad09aa001c280873917b6005c0218c4a802f02cc21780170732011416382cd0c6a18dc506832f015b24c4088401781660e6405280170c322acc5ea8a0a814b013c02280170476001c31a863715ae186456c80a5121a243c31e86670cd219ac568890b121223cc5278690814b0a7c5018ad70c322b6454e8635085e10cc0908a4f15a218f40a187ba80bf16ac13b404f802e08ec0278ad50c2e2b5a027c017009e12bc64e8c6e809f001c02787390e822f6c615805f156202943a88a08814b13541a8405f808a005c00384cb00be2acc051cbdb0c7618e425384f30d6a29d202fc19f000e185c5528a5300be1d44505404f89aa013a02fc0430e39013e0038500808b005c31280450c3e2baa022c625002e08ec003861f15ae2acc26a8c6f053e282c3148aef009e13ec39d86f3192e31b452983f702a20354022404f8b0e164c0028a4f15250116559829f14160074312823b15ae31bc5348137053e1cd450540258b0e18a45774019921a24142ec88d6802f02cc02780250aea137411d80070c4a0e6400c80171406282425784fb0e761ce43798bdb192e01344f989f503aa054406a83f700bd005e012804f016600641f384dd0476001c02281d504be054405684a9098e0294051873b0e721bcc5ed8c6d009a0fdc06a8a65002e28440f280cb14b1029612f80ad02a2189426e85f5069a001c22782cd08a22b542e180a5083e298c02684110e021b9c314860502fa2efc447810c808b009402780b30032189411d800701ca2b5452584b70b8605dc1fd86f717de18a42ed8ad90c7a011456840e58086137400384af1796028a00cc3990c4a15d426e823b000e2aac55889fd18de13ec2e1873b0e722fe45ed804d14ba052c09483f701aa29143148ab5003208ec555873501ca040c2ee4129800e189411d8aab18de13742ba84fb073227f439d8bf91562170c2ed8629156a040e31e8aad03da293c0a940a5829610ac06a40a38aea001c27d405f895e001c24d84c70cb6017c5048add150231b45c28b0280bf12bc2e184fb0e761bcc5fc81e90676176c57a8a04809f04a4012823b000e013c0818a8d0146055c50180a507ce04842d985a700be2b445698031096a15f450f4121951a2a7416382cd0c6a18dc56c832d0646044613f88fe814b08ec027802502062a3454e8007058e0b3405285a715b20cb419188f2814b013c11d80250252028c0ab8a030206001c229844915a602940fb80310b66287c1e58b9d15a102965698a8d03ee16cc56884b505161944289848d0cca028c54e84dd079e18d402f811106a6029437f88e30bf21cba088c4dd0bee1b943818350814b2434484845d09161c941af8513096a13741a989070dfe0484379872f02221ec463685c502821002051ca9d0bea0d3422782cd059e1144531841f0526104413d88ea80bf2a342d98ad115a612d42be8a1f07c60a6404a807b058e113c224872900be028c0528b7d16d50a666018a8c851718dc48783990196280a0fbca8d153a0b1c166863715b20cb40fb4103953a17d400386370b7a16ac56c8ad30c9e243c219862d07321ef40cf8c831405013e09480250aea137400387670e722f6c026804f14b6055c1a889fa809f18dc492800709ba15d43b3873917b60134257804f053e1cec379828b0c9e0a640818a0c853313742ba80070ece1cec379873917b60134257804f05160a7c2d9829905350a7e00387508537001c3b3873b095e2814088862114110a6626e85750ece1ce45ed8350851712bc14582990b4e299c0ab8103140d0a665748a6b150a16ac0ab820f152a283405b8a3e8517001c16382cd0c6a1994145890d0cd60cbc479428b8cca0b1c16686350c6e0f9c1cc893104fe31141968a4f0b562b6c5338a7f140e2e2400b8a2284ff23e40d4c66911f904a601285f50476001c16382cd0c6a2a5c0948ab50352193c55785ab065a2a1c19188f311fa0f9c33488f883532a5c00381a90c5a067c52241a98c6e243c1cc843313fa05043de412984762aac01284dd000e16cc2de85a7155a2a1c55784ab0a221cec08886211561044628985c30e5d009601280b280b30a445ec4025804a01642fa823b059a18d431b82cf091a) (ReplayFast.packedGroup 6 0x12bc003863b08a618e4169844f089221540ea84a7159a292427685c302ee05a45644121802e2adc1ad8ac51552001c31d84530c720b4c227844909960f0442a84a7099e13b456485770c4a2b3453c84af059a0b3c54d829104f20de409b88e2821b2aa400b8ab706b62b14257812f000e18d40868a1d02522b1c1d881110de61cec0908acb09960f0448d88c114f214a45814121955212bc1d881210c6a246a09bc387140104a631d863518c9043600b8ab706b62b14554800703da00c43bb8ac70356092c2658acb0252097c52482a1021a170c2c38135959a186c5674129802e2adc1ad8ac5006206ac2658acb03da2b1c55484af13d604bc003862f0c6a18dc54d8121121a24dc48d8387085e10cc21583a7075e1094500892f0f76249c495847502760fe438c8412824318f456781210c322b32090c7650b86134c39c81211182148c36e41218a4a1b7206aca8b058e18d431b8c810c32119c06a410d895e05dc15086f3092a2cfa081cb910221039631d86350b321532054c63b05a20b3431b8569015213bc109404583ca01140d3872d0131034631d863518ad028e1d4857b139501364e589b50a12129a011c63b0c6a131c0f38552802f005c0118aa9009a034454340538ae62aba026c02300a628640f68aad009a291401a8017025e0794094812080a7008c0268a45006a005c554812f00a62a1c5908aad075a2442029c023002e0324554404d80460b1c22480e1009a2ab40f68a1902da0582026c0e1002e008c554812f000e18ec31c86350c6e147c01d8aab09aa12ac2c484ff0e7201344868901121614ac1d688bf143207942df805301462fac55980e714e9014e00384490c6a114426581a308160064558404d804600ec55584ab09aa001c00b8aa90b1213fc39c856f069a18e431b839f00a6126c265804d1566039453a86cb084a1d6a072cab1155612ac2c484ff0e7e2eac07086fd051a07045e78a5d04ea094409a82a2809b008c2658ab1093600ec55584ab09aa001c00b8aa90b1213fc39c8bdb01c204bc16386350c6e0b3c02680e714ba29d432d843f179e094446d40538076005c0118aab095613540038aa90b1213fc39c812f0c7618e431a863700a62acc07280e717d629d2073cbdb0ade1b2c58c85fb0bfe1b7449b85231239039625584d51552162427f87390e921cec55785130ab62cbc1a74053804600ec55584ab002e2aa431d8639094e13cc2758a7506522aba027c6190b8100ee0038903005b130431d863900a5008e00b812f000e18ec31c804f0046130401683a900a62402016c0230982013c00b80070c4618ec31c814f1595008e027803b0046038400b812f000e112431a8451005a132c20580e509aa039c56583fb124e244c293876a81cf2ccc5c2814081cb2b1456a83a907f6244a016c04f096a00ec0118017025e001c31d86390c6a18dc01680e5158a0ea448d891d067a246429084a70de215ec267856f15a61b745f584eb14f62b5c2fc86ca81cb00b40278017025e03941d485891231039602784b5002e001c072838f143a054c08840e589aa00b4027803b002e001c16382cd0c6a18dc545858b12161dac1fd8acb0c4a18842178069865a02b4567402d809e12d428f803b0046005c0038575005a135427f80690ed61cec1c783fb0de617045998621159500b60728575009e12d428f803b0046005c097834d000e18ec1688639058e2b1456c83a912020cf41cf86f10dea00ac3a381ab03a6326c56985a917d607c43a9802d14f503962ba804f0a3e00ec0118017025e001c31a86370cca17041c78069158a0ea4480891b123a19a448b4069896a135427f873b0de62ccc0888a1c809f00ec00b812f000e18ec16382cd0c6a18dc0278ac7098e154c2a681e70aea2a2c0348ac509aa1dac1fd8acb0c4a18840868a9a81ab0294567404f8076005c0978007026e040c0ab804f01ca0fec48280e301aa2b42071c63b0c7218d40f684c7143e129c284854c809f0384163844901060eac0b68913100e0fec07380e315aa23643d982b7009d055e01d8017025e040c0038745186632840724103800e0b1c16686350c6e132c31286210c46055c3a2819f153e2884571838f02062a3a0cfc0070c760b1c16686350c6e07b42a98a17144e079c0818a1482af001c31d82c7059a18d431b8ad1153a2b642a981e702062a320a9c6f30e7630ca01dc1370075050626a85890ecd04de21580b281cb2b740f68a24808b079460c403b808a00d400b812f069a001c01d80e5140204dc50e8141073e24041d88ac7164203045454141833e2b2c003863b0c7213040a08ac7029f014c0a74141898218ec31a80690a9904de0cf8017159612dc09780070c760b4431c82cd0c6a07b45638121151604dc2608141094e13a42718a79042a2b240fc88d0829f18d448681418c7a189c5674137869a18d4562839f09aa162c482890d120213fc2ea852316d9048600b812f069a001c31a838f03ca13041cf890d120214ac45f40e58076011401a8017025e048454580e5143a0794094c1a7183203d404c40e58076005c097804501ca2b1c0cf8acb096e001c1d8811112021bcc39d839d18662b12090c017006a053c0358051017702ec51a4111803e1082072c19f159612dc01a80070c760b1c16686350c6e131c590854d03aa2a2c54d8069158a)) (q (ReplayFast.packedGroup 6 0x170c36e4029802e00b426080070c7618e42538a99059a0b3c27284e91582016453b401f80aa02da00cc0b7002a005c003863b0c6e12ac00f8029154e2abc59c801909da15d44fe857303ea02cc06a4029803e02dc0148017007a0a7c4ff403d803201845034029803e02dc00a8017000e18d40148abd007a017c3128abf014a18a4561863d1265029631a86370b4e2b0c31e890d126e10bc30f8425015a2b0449582af0bfe23ba02fc01715322af400382c7059a18d431b805f0b56169c544832d014a2b0a02fc0070c6a18dc48589351266017c5618669085e24b202fc007121618d431b848d084a18642198693158203bc11e403d802a12ac00b80070b0e162c5618a8900be29dc02086291532195c30c8ac08053007c05b80150956001c0148625007a2b9405d85870c522ba205dc01d095618d431b80bb14fe135c0208b030e761ce4379856f06fe187c59381b7121a243c57385230bf902ee49e8275050a2b9c26985c309f61ce463c837f0c0a10345b2403d8c7618dc27685730ad200f40fa8575021a001c0598c9914e102ce0208bcc8053007c05b801509560dfc014837f09f2001c16682cf154202cc325870f051e299c53f88e304f60a5a059c4f509e229fc6438ae6807b18ec31b84ed0f5d007e05b801f007a01561bf80b2807b015426880150aee12ac00b8007154e2a244ff803d166e001c0888a1b03ca194c3bb8abf04be05dc523403d803a13442bb84ab000e2a643b3873b0e821bcc6158111164e286c1d28c39146600f40a1810a80ab005c00c83990056155400382d1059a31a40d08a77146608640fe89668033001c00c401f816e007c05d80b7003e134400a85770956001c02a89fd09fe1ce42b780c101ab043453a40c183f21da202ac0070eb21ce43a480b7003e134400a85770a26032c2ae81f503f22b844fb401f802a15542558017000e2a9c2be8a1b0eb21ce400f80cb13fd007e00a84ab000e2c3402880551475005600b8015154e2aec0f68a1b003e035455c8a4f1512045c55e80c113fe131c01581ad000e0b1c16686350c6e1d6439d86f3164e02c41d28a3301a201442d98af900d62b0c1f380ad05660cb208bc1ed1436007c06a8ab9095e293c54480070b3a03441d28b270de61cec0588a33041e12e453b40c183da286c52780c1151103565278a8903da286c26385af01aa03044ff40eb8f9e2af206ac00705a20b3431b802b07361af40d88181157900561ad801515a207b45278a1f151a030450180bb8706318200ac01500c30dfc014cc4312ad005600382cd0c6e0b3c00a821b149e06fc56d837f121e00a456e8061000a187c20b81171901018631b890f09a21d942e1864f0e721b7457185570b7a242a014ca4f0c76114c169844f0892132c310885503f62b8a00cc3831205005606a801900522a3c05d8b85002900a60308adb03da00a451180c1140d018600387590e761d043798c2b002a001c07581ab034e126c2658add02ee293412f837f0c962a7c030803f807e2992075c02b0062281405f8a20802b001c2d28129002a2ca206ac00705a20b345568aaf150e131c1e08a75042a07e439888c700820e0c4fe4019800e006405d8a6f098e0f0434040bb895e001c0758a908033001c31d845305a6113c22486370e761bcc00c8a91151e07b42638a1510aa007c5498b27074a03442d980d51529006639c856f0c76114c169844f0892006456d84c70782215453f831715cd006600385830f6e1cec37984af000e18ec16884530c720b4c163844f089218d405d84f110aa11ec26581a303e22b7459d8a0518da0fdc1bf80188177160c39e86df0e7215bc0e982d1059a18d431b810d042a02ec541800503f216cc46988d1045619ac577410d86fe310a05dc2d1058e0b3410a80bb0b6607c453e8b3b03f21da450240bb800e18dc05d8a8501ab193c1bf890e817718dc0fc876911a6231c3278383141902de00b80070c760b44229863905a6113c16684490c6a18dc0978ab715520d6c562810d016e2b1c263854d004611ec1e088551516133c2768a79042a2b3456481f90eb2234c463873906ae15bc46685ff036502de08681d31552005c55b835b158a12bc003863b08a60b4c22784490a3e048456580b71592144c2bb84d102621cec39c82030de614bc0888a1d03ca16fc36e85c30bae2b3446e81a310a902de00b8ab706b62b140868aa9095e001c31d863709da02dc2ba858b0ad62a2c0f28207143a29e46498110816f043400b8ab709da0d6c56280b702422aa42578007091e1cec39c86f3022228740f28a8b01aa135c53c820f0175035654d80d515362b145658aa9095e18d456685c3026a24f453c865704f21b745c3852311dd04d616682cf05220a4c0318340816f005c55b835b158a04845658aa9095e001c09a8a79127a018c13a8285159a170c269813715921d2c1078a8b146a162c27d873918f218142068b31070e02dc500413789a6170c257851316da04c209ac017156e0d6c5628121159604340e98aa9095e001c26b8137034a04ec0a08ac90a2615dc098873b04061cbc29785c30c7a04d20a0c35b158a12bc003844f09721cec3798111143a0794545858b008e28d402e807b177a004c5be8be0827704dc1ad8ac509ae12bc0038637149205dc379873b09f604c42ba877b159104de1ad8ac509ae) (q (ReplayFast.packedGroup 6 0x13345ee8013879e000400a8017002628144fc81ed019227ba00bc013019e2a3c0f680c31429004e1e78001162a133428f80cd002e004c00f8a030b12007400c89fe803b27e416882cd078213b44fb85bf140e085403840198002044c28f82d1058e005c0f88007099a2c540668013003e280c2c484ab004601ec267834d003a27dc00c8c6b09d607d450586ef174e27d200ec013019a007c50185890002147c00b83cf099a18ec31c8beb0039008e4fc8a03079e18ec1688639059a27c402389f717d616fc50382170f95007e00080070726240a009c001002e033458a84cf0042001c27c835b09c613a40098019072a021403a80fb020100664ff89f9140e27dc28981f90e9a1ad200bc001079e005613981630856098a009c58f0af62a342718a908003004c00084f500c6019c6214001802e004c1ad8001002a001c00c801f0b1212ac0118a8714ea0104059873303ea2ef45574023802a005c003800100260d6c00c801f0b1214b4379873b16061a04538401f819e2a3200cc01900260d6c0008015079e04bc05c80c3146e30e450f4019802e000400a83cf025e001c31d86370b1212ac00c8a7509ae010458180b30e7207d42b781b7003e0eb450c838f1872126c51884db00a5007e13a8013002a0f3c09780070c6e240448e8c81156617fc21289148033001c0008017002a16245b9852c802f000400a83cf025e005c00c8aad075628840678a8f187202e451c401d8b7e248a00cc01700260d6c0008015079e04bc003863903da131c01180d1025211ec1e084ed00320eac50f8a23142a284c2578b2c8033004c26383c1002a0f3c097802306b600040038aab007a2a1c28c8a74802f004c00a83cf025e0b441668017155a00f426380230aaa0f04543821514ea07e44644017802e004c1ad8001002a0f3c097801915a2008c64580e28033000400e8013002a0f3c0978007095e2f4c37d86f30d5e1cec00c80d1009e15d44624019895e001c00c84b914f900660098001000e0f042658add0eca001430f828d007e2a7a00bc015079e04bc0038900802700040328015079e04bc00b8007154e004c1cf8019157607b42828a1a8033005c5538013002a0f3c0008065073e04bc00383a91201004e0008017154e007400a80070982006455d84b507520cf437a87470026074c014801f157900a62bd8c9a8027005c553801500322aec1d48001003a001c25a833d0de215bc260863b0c7202ac25384e509d200b45608a77157e31c41308a98800300541e7812f002e001c31d8639000213041ad8aa70026006455d83a90099007e31d863917fd006600b835b154e130400a83cf025e001c31d86390c6e07b406880e5143616b455e83ab1586129c27285090e862b02009c01700020d6c0098a89002a0f3c09785750b1e034455d40138002005c1ad89ff00da074c55384c1002a0f3c09780070c7618dc011838f1576286c25a83a902221bd43a380130aea15ec07540138c7618e464d8bff1579000600a8017000227fc00980c71435004e009802b002a0f3c09784490089004e00a8017154e2ae400f8abb00560f3c0978007058e11245448019143600a453b876d146601440094029802e00545538ab9003e2aec1e7812f00522af42df80a28053005c00a8aa71572007c55d8a8907520f3c09782c7059a083c05485c10c5200a454c40198b1212bc2be80b100322af41078a32803f005c55384af002a0f3c097800703da008c0688a1b151215d43b186f30e7602c45198019041e231455e401998ea2da2000c015079e04bc0008019003e28144fe81ed01a2013c4f7857509a22da2027c015079e04bc31d863903da131c06884a70aea133c2768b69144500f631d8639155a2abc26384ed094d00660008015079e04bc003863b05a218e41668ad11556280c0f684c70046287c1e084a7151a0eac53d84ed15a608540fc838712c900060038019000100a6195832111e9007e0038019870e240a000c0190a3e00541e7812f000e18ec31c8a03140e27f4255858909da0ea425384cb1412007c595873b0e721bcc63c8b330676000420d8497005227dc5e681f5177900a6276893d00c609d41b0840d082e1814505401f9406135c26989f71416018c3a5804f1231006600a80070032280c4fe84d1003e27e401489ef007a1d8a014c01513fa0ea42aa83cf025e001c16882cd071e30e424d89f1136a10941b0806313ee08643a7401f802a00644fe83a90af6155428f83cf025e086c2df8918803300542bd85550a3e0f3c09780070056007c014821b0b7e006410d84ab00ae15ec2aa82d1058e0b3422480550026085c5188ae1008e29d2009c07b012a01ac00980ed16d5015610d851f05a20b1c0f88a19075a075c4a640298052015201ec6f3007900661d4801880ab007c01580150af6155428f83cf025e06ac02a81e5150e16fc1d489ca80ab00ac0d581d309560054003805514320eb402cc131184609f202ac02b0356074c26884ab002a001c1d4827d040600f639d8b2a803f00ac00a857b0a26147c0038aab096a0ea400f8a8d005206ac1c781d30206287a014c0570936053200fc555002a0f3c0978007043616fc00cc387136d005600c80b7002a005c003863b0c72007c5538ab9096a130401482690c4a291c55f81770de2129c016c4cf09c6139455e8ac10a26) (ReplayFast.packedGroup 6 0xc3c0e0c68d0a71016e117805a837f036422580ed048906f617a81dc83730ae435041b785720bac1a28c2d183d06ce33483d90a4e03c20d8c095170207420a5c089029506b6118825883571a1435941a588da2e34047893f011603b408d80d88347076c0f182d4834315b4331419f8ce624820c0c0f3011a2fc20bbc5590a4e0f6c11186310b2e0af415d81fe8203087c0e28100821f02840874065846201920b7c3d905f905b6341811482d30c44341854082c7090462c41438d06050a017c6a7005e2e0a020c46f008105061758b1d09060c7431b815b0d0a005c5b088b1028a30d403e825502810176278805c817f14fc152405d86c22f0402e877c816729b45a782f30bda1114221853f0a6e030c5a282c90ba202fc3224051861e0ab4369811d00e60ccc0aa82c3046201440598b5282c317d4106403785f200dc1a18161007903f6264834b01fa17ca01bc037054e0d64086416185ba04320abc481003e0c3c5c186a7005e05f20a9c68d04661f720a7c5f50cf22d520a5c11b0295036618c80a102f100fe3ee830f05d6056425f8c5d007e077c11b82d501b2028203bc48300ed032e175830f019502ee17c846f017600f401b840906961314086414d8d1a00aa0a5c30f025e24fa0a1c02b0289050618e848317c62fc209fcc5b17061a9c0178b1c81630ecc05883fe827704ec5a8836916b104ee1ba836f169504de17c846f0db104d617c8af080ef0c44176846b00ed04c617a816a825f110c0be41298b7216c425f405f8d86017c5af83751611048622e81e103a1006600c817c822f12942a841138c12091c14941118bd61ae2086c2f918cd042e33886690fad040e155810280570b9c015401586e2005204ac66d0129035633d80d4800b19cc002410386262e8a080c2e5173102f633f8b4080ef19f405e807681f70c44341847e807f1a2c34382ed08de00fc5d940f188ea028a026c2f908de0132077c66901d103ae235828281cf11d432a40e58c3e2d5201ec46f0079038e15c82eb00d9035629b80d50a3a110c2268b97058a107206ac2c105962e5c223841c81a3028458e40cf84820aa413740cd876610f41ff404b839e012a016c4830059032610e82fe817b02f4321407985d6119403c80c916d5032e5ba8c1101e1032623e802f0ebd031e28f895481870cd42218b450c8500be03d802f0979030617b896b0a922e5c29e84a6817b13ac5cb8517098502d605e80b4817f158436a40bb80660b741a584c9027d02e61f980b788c20c22059cb9f052606f2058c7110e1102b634482008157120c03b40a98d12152a052c68918b9028e11183070421025623a838c810b08cc345820080ef19f433040758d122d3a038c28105a901b634b833280d711740f0800480d30c34118832a80cf0bac1e640658d1a1f72031cc070209018657e8b0106ce2c2a02fc6c50d85015e188805680b30dbc57d40578d0614e202ac543097d014e0998104809f17b434486c080930c5408e8048809b1b042da813e808f151435b40458a861ada021c46f05f212fc5fa854506910106345803f8a8a18fa01ec2f902d900ee18e86d080731c1c1da402d863a2ea2015c30f0a8100a62d5809a804b17d4011c47507d500865e1848a803f0c3c126401d86321b4200cc44316d5005e1748390802b0dd457f4013893612842a8400785d6143a002c2e50a52117432040018002008416382cf000a001c1c58612800f00ec0098ac50026005456584ad000d0056002801300020b1c16686350c6e100c04281630c4210bc1398068800f00140098001162a133c01084cd000e0b1c16785d304de05bc2028ab717ba28040218c04800b004c0008b15099e008426680070c7618e4130801717d600540028acb159212b400c813109f62b1c2c18b23151500660028013000200841308acb002a2c5400b84f3159a12b42e184cd04961cec5fc85e107ee058c5ee82731402032c5454005802a000458a80170c7618e42668beb00420984267824b0072001c1a3838b0c5202141fb800515b62ba457284ab0c7a161c27d8bfb09250016000838b17420e9401c8347002a2c5400b84f3099e044c0e980070032001401284ab04fa308c27d4019800e0004010826100720d1c1c5862917420e9400a811303a618dc00c8aed15c612b402c40198c9e243a00ac001162a005c2748013022600546478ac4802f004c0008113002e323c00c862b1589006630f80130002044c00b8c8f159a00841308acb0b8629e42668a8b162a133c1258007095a12e439d873917f215bc5ed85e10eba30ec1fb8a3514c202145ee814b06f6280455b8353081a225200bc61f00020084130821b164618ac00a8017071618a45d083a500321bb40008b15099e044c0e98007141a081450487730c7a12ac27d8c2309210066000802104c2187c3158015002e0e2c0098b15066e006427b834d192a01da00cc0010042098430f862b002a005c314838b1646001c31a86370b560064571890b121a199c487401980020084130861f0c56005400b862b002a16ac0008b1f071618a4003890b0b0e02fc513401780022c8c0098b15099e008412580070c6a18dc5658a7904c609cc5638acd095a170c1bd8163156e0fdc2f080e70ea900560008b1f00262b1450f829f017e280a009c00100420b1c1678013002a0e4c0dc40158002)))) (q (q (ReplayFast.packedGroup 6 0x8423c422f8f4a19cc3d34215842a1f5433987d683db085c48f41e183261ffa0a9c153134d068e339867713510606024818910d9059622e800507ba0782065c72d089203d40ac82b305ce0c2c120806703462eba04fc18903261fca044c02101d101260cd8049013e254c4ae81930112206204fc04903d9006e0ad81bd05ea006421b8c111772027c065816505aa198c00d849f017a1062040c1810102046c46f422b83262072114c03f020b00440824225930219a44bf421d8cda2092024c04911b5084e4be866912f501260cd804903de2e4c47b406b902601ac424414d83260682024c1ef0336064c10e808910960224114814d16c60c3c301866500921a3c48f842d04261e0c38581a1044908a60a6830f046e2dba112c4730eae122a044c30f0c060acc39680890443110c108c211185d07960f2848a843b20bc07a8b7708860bc415b808917ca0b241c041e58e461c945b8877101d207944c2421b812a211a10cc1990f91085e21381ee83b7076c41c42158cee19d43f54213812a264c074884e83430f84423417b82be3002016cc5b02322c7401d84830c6e056c236842d005a01fc22a83f5093e128c2528607017a0682046c81701d2203a024c2ef056e056c18a82410092090c35d8610811303d42e58b77011a0224221811b02f631040aa42118c4204f2106c193109104f65f982710b95037e235813c80fb056c31b831d01362d5458e807d18b5036e16180de80fb01f406d42078b3e16d404d4205870a0f1c2e3864283af0ad403ac2ed0bbe17b403a41b5863619e42a381b50c920b0c0eb84690096129a0ebc6790bca2f120dac4a10ace075a018c2f908de146c0184169848222ba060c31b0cf2030206ac3d31775030606084430d56190c2b280d4815f118c2938169015e06d20eac82d0cee20fa0bbcb4f0bda0bcc29982b502ee177a0e5c8330ce620d2061c09b16aa13ac24182ed0c6a0c3c0ad860f018603540ea8bad03961aec1528c550dd5080e4488673112502fe2f480be80eb05dc03a41ff89060c745e88b1c815719fc5ad860c80e3120c18e8c1118b62c740ad863705da02ac2e6807d00e1030e17786790bda2d3c2a4853d018507f6074882883f711cc4ec41f98d1204f20fbc7df0cda1f8a0fac31317d907ce338867713b907c624287d283df06643da41ed83321f020f4c80d0cd221220f3c1930f29076e1eb8846835f318c099883a82ef0b2415f403f969a00fa07ec0bb01f905a63338176806b00d40d740d58cf2076a009c0d5002503c633680f0816719e4059411185ce05a205fc68b017d030e33c80c280c7044403141e5931212ec4a040c985b203220d7c943043e089c4af403d9352267434f8942806b08a41108225127500c60d78035006200f20bac2db02ea0b5a065c5cf0195078e127825283bf110c62841dd87be240a0e4c1c9126a19a449941c98ce619b449b41b190c619a443041a98f7a19a43dd4081839202020bac2e305c220d20abc1a91355054e33a89da8277269c33689aa826f0f844d3409d813a222a078c3e101e104c61ec8838824f117c22c8842824b04844d4409d813a2572014c5bd0051048e1f083d9134101661f083d913950056363801500b22d2208bc301060e0c12030c13b00c1034e1ec89cc813f0b2c6088bf680830f644ce402f8566177c2f68075015a079c136401f803e1fc400f802f0082223c08a86290d4100be02081b9005d010600f802f013e034c0208485033206243e9866d0ce61ea413387a68083010400b819903121ea433487a681a7007c017809f04ba062407d80a301a622dc33988b881a719a433688b4813f00bc00f81990312027c2138799012206240cc879f090a03ec02787a90f4e06cc3e9823302e9032e5fb82d4813f06240cc801f0f4200bc04f80a38d120ef204fc02f04ba2cf407d81890122007c04f889d10d6226c44f88770362226204fc01f005e03ec12e8189114e062443688a5036622a2017c1890336222c00fc15b0902049c08b82f50122007c18c81c716ea05f404f802f024a02343e28165026200d422481ef03e60b5411780d30035007e09b830f16c6045c0ab82f50332007c332832f177e028c0a280cb0fda19cc3f740cb8cd219b43f5401f833204dc00f8b6301f61f8a00fc199026e007c08b40a389020c3c0be81231822056c3e28bf717c62e2c5f8844904a9007e23a8481061e05f40918c11003e2d8c0ab809105ea056c0a987e101961f145fb8be317162fc422482d504ae1e8c28f87c10fb2028c3ef40cb96c6024406587c70f9a06cc3df40cb96c61f0424080cb16c602440ee87db03661f920eecb6303a21dbc5b880950fbd02060448081088e04c209bc4271165045e4268b630f1101b6056826505720bb403640d784b6006c086849f022d004e2378012807f1be4237893f0c6a1a24099804f007e041406b88de81ab19ec06a404d809a1b04086859b026d03562b180d50d66110c5a3860b0c0e075c36a8bb483b715245a241d7968a14ea0eac6790a92026c0ea8b548027030418d82f902b218d436d867903ae1b0425f85e50bd2004c2348b7b182e096c124800b0079075e17c86790d82151c32485e503ad030633c8549018225ac0ebc4690c1614ea0eac60708d1073e18c81c705ea06f400c80d90142046c6098b74803304640768018838b) (q (ReplayFast.packedGroup 6 0x66c4b8401d80a200b200cc00f003a00640db80258336269200ec019001e014400e891f000a008c45d89d7004a25e417180330336009c4d28065132203a43bf87710c82168c4a7402780a2244a012c019001e00144ea802380a20c640ad86350d4e11bc0c882f901da2ecc0e682d50416013406b4019801e008c0188019006a0094013406b833626a2012c02500b2066c0e28040804b012423a8459091604843918b7101d2265421b811d062a1b4c158844302f62ec45c582c300d600941494035801e00c409a811f123e1b4c35380e10032008c5a6808d022e0fcc23a845909161c8c3928b7106be03a4073840107fe263c2e983390d7210cc0b840198062008c00c800f003a247c18c847508b200d4019819b00ea070402c848b02421c8c5b880e9132901d623a804103c900ce21b811d056200cc22180f318be059a01ac00511b5006600786a70df2051c00c40318062003c0118051033606dc0288049006a01ae23a8124806b10cc0ee4031801e008c013847507e6066c35380e1000a00c45c18051009211645a68045006a08e409b848b0e4a0d7c20085d3021a0efc001824f02a22d0a028c08f00320464087811a80330c6406c817d01da006422580da8047003c028819b00462d8c08f801d134625244b181350d3e26ca011c051001e247c2398023009201ac069807680d7066c035402387e611cc22c800501a6122c392835f00ea008c03bc12113bd01d618c815b0c6a1a9c37c8b8303220be40708097080207342e982d50d72035a028c00f084e11b448f83f303360144024806b1356277c49f80e1016d01ae5a689aa80a306944d54033886e04740df4023800a25f2007c1931086064c0288049004600ec007883b00662d3448f847300d60f6403d406b908204c4090403398b6042401d8bd7123e01d4035814f006501ae23984150e361a8c370872702e622f424540518326008c62d81090076120c007883b00d6313448f81db00a101ae01d8101123e01ac019c077006501ae62d81090bc6053c0ed8415171e122a011c0230326210a011c193001e066c035804900fa20bc5b1883d10a60f6423a802280fb066c0078473105e20e45a68813109208ec17e406b803a07ec0cd800f105e01ac5a681ad03b601ea035c005103d008e5b18121169a2142007c1270326210c0078c5b021200ec241802300d601dc48f81ab0d0a01245aa85f5082a03f438b4077800a0bec33f807c80d70c7462d84830c6e056c23585e301d60e8c06e402398b6042401d8bd70906008c48f8033029a01462398160806700ec48f8473000a0324025814d0241008e62d8109000a01dc064891f08e601d40a784150e361a8c370872702e6122c1f08832801f210c0028023006601ac36981ad02be003c083868d00a101ee090884880d72d8c343891f109606b402481fd0efe1dc40e8820c8067008c5b1891f004611cc5a6806a8047008c013c427123d008e00280c900d211d41f98103011210dc369811d08861134011804b024207442ec80b7079e1dd4070871107fa0cdc1e2807b0126009c15881548047022421b844d08860c5408e86d30a86008c019815f07c6303c3668571093903260cd881c8097066c41a4023811210dc2218315023a1b4c23a854300660f3c245872316e2008c2fa804a8113022403a83cf01d217fc3bf87810ee21a8c20a8109022601240e8812f1036032441a412f8a8604bc0194113879e001418c80330a3e150c0ba86410419040e0348475029a122c04487230e4a10dc369811d062a2dc43b88443004617d4081806100970ac402541038336040c4084023804620ba025c113052a0a4c10781bb0586012c25385e917f9058e1c689da82c3122c391871502c2105207ec77103a22122064c77f0f0a1dc435281d101fa20ac14e80c8825f0b0429a410188e62112030c21b10310016030800508be117422b8101033a04bc0cc81f90f2904be03088b282030184002845908ba0404459804f03321f9a080c45908be06643c84061800a115c396842d024d00160028061116503f640a8195128d033e239816480c300140c4824b02d21aa45f9806102f2033c0c081ed08e603f4392808d091503f636b819b1126040443240cf97e6172c61b800b01ea0adc067823c80c32fcc2e5872d0886067415b824b00920c640978b7504e2309c2f380fd086618842e4862300c2058a0bcc19b111105a6002884c811311cc044807482c7066c479408d83360102019c17d006605e203ac19b104d01a60c9819b106d00160f782e704960acc03a8169061e01243688c1f16de01a40b18111000a08843964005923e023400282118326211a002c91f000a1de4385847304210236239808d0f061c2c108c14d091505a60b487f080eb0acc03a872d0886090410888b0848305a403ac075169a083203ac189056601d40f0408d83260232081c835000a20ca067c0f505e2056412083130206033a0b4c2b701ea2fc45f98c37001605a411ecc25004e10cc037406b829a01ac423412d8b962fcc0058c370259077e2f381de8293052462d423b832604c20d1cb7101dd054e0d1815282af306c0ab410b82161f8a072c62901c907ee23a81fa83bf17bc11d8469013505e60bc817d181e0e12019c3850066077a081cc21020508ee2f785e70c2a11a433142338092302a118c47307c2) (ReplayFast.packedGroup 6 0x158c02d4007800e05b4001800f003a050c3c4400783321ed414480070286000c0078788800f1a0c003831100260bac11b83308027000c0078786800f00540038685002605146054015802a001c0554015800e2f22009c003002e0012003c003002e003a001c013000607cc00380130276000e0cd8189000e000c332801500460a1c36d8872804700540098189000e000c03882030092077c03e82b7039e04f458e4015800e005401180250182250a012c007000601243644023802a18dc0098189000e000c0388203012601ec02481df063202c40ae82b701f2034200ac0130312001c0018665090a074c00a80250046037c04c8193106607543fb8227010e012404d8b1d04120fb45884023800e000c1154015805a004e009819b0029004e0118c070025005600388028027005400940238046005600a80b300510056015867503120054453402b802a0624003888a804b0f8400380030cca048c06f89728047001c0ab4013800e000c4be867112e1001e33280070026008c0c4802500560222012c025002600bc01281d70025009600381c900470444009c189000e00c40998013004a2d3411480070026008a012c00310fa19b444040138062062400180330026066402f8b4d004900ce0c48003009221e2018c189000e000c05680970286064c04a40238006064c05740078cca001c0bb81890332000c011879b00a20194012c1930f15008e0c48003000e2d3443c4007804600cc012825d0006008c0198049004a085c3328031000e000c0118033009206240c9808e80670b9c332850e80630acc17380f50c0601cc0968155059209aa011c0070006084a003c029004619946188007004900a600a8003031221e2011c015000604440354015800619945bc8048801b1b041af85d30065000e006866d0cee005400189aa801b008c338800d0006005409d4023801a000c4ee401583320054006800303ed00560068665002a01b40144015801a000c0e4400d80061994018800d002a00440cc810a802b0034018824b002a011c0cd81890072008c42e40398312066c01880151706020c3538665097e147c360804700aa04d4258800d0912121c00180390da601144c3823f135618cc4ce895d12860b7c10f81d8807303842e98489090e00f40bc8427123e10cc1f98038802b000c0ab800d806219940068011000606640d4800d831200c417586650912000c07b8073040209740e2804b0d0e12fc02186f908661c1405d8129084e04d42db800d00de240c48f801509e2218c42d85ff0169012e01881c50312000c0d840118022010a018c003006206640c9878f005300a45a687f0806301a433888028053000c0c981e88023004403140038cca121400180290062012c0608013036a1b243c683ed0132313c0a480c4809706240cd8489006200a40018665090a012c09f846f05f212fc0b580b7014e224404e81eb174a088c58b404b8326066c014882e806300a400181528053000c33280fb0052012c0618030809700a40a18003005b0844339820c80530c44001866500520bac02b818903320cc4117801304ce08da014c31100061214016819f00332f24347807680130f841ec889a8007006402580bd017e012c3328b79017a143400c80fb00ba026c2af8b5509d6120c0a0815b062218dc12584850912005c0558ba917c62c746088259057210b4004801100fe00a41038107034e1684001845503c611c42198205100a01bc5ab8b0506de2d72025c019003b1fc402b8c0a8033199400c819b15e60a1c4014019803202ac44780198032012c4e8801d1005012e0c5804b003a023200cc0191006012e33a81950095006612584850912006457940b78312066c434401982b218dc3328b79017a0c7462d849f03fe006416a82f5046a20c407280b7064a23da05bcb4308660fa2038c0b70cee01c205bc9730cea25fa058c18f042902be10e8820815b0894339866d1305025e43f867310f902564108673104501ee03d86770cea2542049c1cb0cee19d442b408f900219a43ff405d80ba2d52046c675114d02260cc8c0d03321e9203ec199042901ee4a28673128d01c64ba867312e500e620089030e260ce401c4051804a01243cd4045822e258c181898a806f199c0574031969a01c2016c075064d00961258232801f10b40c48025005a003c0c488a0805b10cc016800f000a01ec02b8031006e0704185807d00a2240c0c4804480a30144481407d884e11da028c05708b206241ef887f110221c423a848b084e247c0d18722806f109c0c48005001e01ec018802d00ae11dc01b8903008b0f7c0908860806f06240284031805a1a2437c8b83006e02b425f807d008a04a42db8c3700de00c203ec02d0d12038a03dc00f0fe101de0c481e080eb06243fe406b8312017e0c987f480a321ec43f887d019e21d2026c189111100f60c4888c807706244494035911a00d4443402d805a23da01ac45b07a20ce401a8725091610ec21c80b0806b1ba41af80cc80670edc200403180be240a016c18b001e217a013c87d110202540c04025801e219a00cc11d188d003e216800f0032009c0a18024804f009c0078019003a00ec09f8143123e00b40cd803c805b11cc4b4893902de25b2013c00f003200ec48f8473003a04fc0a18b5b00b2009c090806a804f00640078143000a))) (q (ReplayFast.packedGroup 5 0x3c04082e900ce01cc21b84431716070c30c801c8013052c5f84007800200a4001800f012200040028189000e097400440078312000c0078091003e247c22e80070016227c435823104ba226a005c1890006003c07f8007001622b443781b304ba22aa005c003001e0974001845d001e007c48f847309161c8c5b8801b0312001c01380cb001622dc077899280170624001845d001e007c48f847309161c8c5b880070036009c2e580830e4a1ba429383d5030d0006002882f0006003c00f891f08e6117400380ff0122002c0e7803d009a06241ec80008017000c007809101fe007c48f89d10092010400540018036122c000872316e2220a005c01b134900160018199000a002c00881e7004620d2008c00500161e240028003001e0214002882f0017002c00c800b0006003c12e89a88017004c00880130fd1001600a80051092002c00cc1990fc1002e23a8003001e03fc048801f1176247c005802900b2122c391801916e2058c4b74019800608c44b6400b8006003c00f891f012203fc45d89af007600ac1188960800b066400a802d000a1e3c5a680750016027c186801880170624001800f003e1fe405481af046100160168015004a2e0c002808b007e302a002c003005e00145c1800b00a500be0178689022900be23780a5033206240f88799018e03c2016c015105e06643e886a701c22e0c04181890006003c07f8091003e247c016802b133e000c4d3823112b900b60018889086600d2015c003039e003a00ac00713be06240cc8007002a01a43cb8b4d1001005600a81890332001c01287a9007e04cc0278104804b000c051800e8003073c0e382f502b2009443980f505522ebc00081f48053000c0dc800e804b08b4033402384ba003a00ec11d0a0500463448010802f001c4eb4015800e26aa009c003008e003a006c84b000f000c2428007002a0074002800d16b6004c0c185cb111d0036006800700922bca00ac00d0c6e000c00e8005002a056c241831d0092316c58e817f02ba04e4050801f02560adc0ef80f8802b0074003819b090a060c0018005111e172c041801f123e11cc354809105de005c45d8015007600f4026852707ae122c39286e901aa061a00ec19b000600340038023003a009400781990f8500960068049039e086200ec00d000e0072011c193019100760cd818910e500360cd81930019006e239800302410036003800d105d005e07b888e801b066c10b8007001a005c3f4400d800e247c2398003111e003c04880ff133e010401e83f30242122c01d87250cf2003200bc31d0906092c31b8003001e073c00d401583122242009c1c70636) (q (ReplayFast.packedGroup 2 0xe21880019242066c0c981ef0006003c00081b90002000c0078005000e09740d0800d00c2000c007801f123e11cc22e8020800f00040018005001e007c48f80ff037a0244003802b0092002407080b900162724001800f003e247c12e800300221dfc3b885a313a5004600b89d301de00dc4ac400b8006) (ReplayFast.packedGroup 1 0x80030f6a065c47b400180020014404818d000d001600280030f6a061442f400788621ed2002c0790001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21637 : (runProg 6 (evenMask 217) (s21637,get4 s21637 0) p21637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h80 h84 h103 h108 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have good : Claims4 f s21637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5072,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1177,Z6000,Z1177,Z1177⟩,(R Z2159 u44 44),(R Z3020 u60 60)⟩,⟨⟨Z244,Z5246,Z244,Z244⟩,⟨Z1389,Z6440,Z1389,Z1389⟩,(R u109 Z2421 109),(R u124 Z3296 124)⟩,⟨⟨Z504,(R (R Z5373 u20 20) u84 84),Z504,Z504⟩,⟨(R u29 Z1557 29),Z6855,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2652 u20 20) u60 60),Z3647⟩,⟨⟨Z776,Z5649,Z776,Z776⟩,Z1850,Z2846,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5123,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1209 8),Z6084,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z343,(R (R Z5285 u39 39) u103 103),Z343,Z343⟩,⟨(R Z1436 u60 60),Z6520,(R Z1436 u60 60),(R Z1436 u60 60)⟩,(R u113 Z2511 113),Z3328⟩,⟨⟨Z548,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z548,Z548⟩,⟨(R u16 Z1623 16),Z7285,(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2736,Z3756⟩,⟨⟨Z926,Z5721,Z926,Z926⟩,(R u109 Z1905 109),Z2871,(R (R Z4929 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5163,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z6188,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2312 45),Z3182⟩,⟨⟨(R u8 Z365 8),(R (R Z5318 u20 20) u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1484 93),Z6596,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2552 113),Z3488⟩,⟨⟨Z579,Z5443,Z579,Z579⟩,⟨Z1750,Z7625,Z1750,Z1750⟩,Z2773,Z3799⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5781,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1969,Z2892,(R (R Z4971 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5206 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,Z6264,Z1348,Z1348⟩,(R u45 Z2335 45),Z3261⟩,⟨⟨Z459,(R (R Z5352 u20 20) u84 84),Z459,Z459⟩,⟨(R u29 Z1506 29),Z6684,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2591 49),Z3579⟩,⟨⟨(R u16 Z682 16),Z5540,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7810,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2818,Z3854⟩,⟨⟨Z1127,Z5849,Z1127,Z1127⟩,(R u8 Z2050 8),(R Z2970 u60 60),(R (R Z5034 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,Z6020,Z1184,Z1184⟩,Z2182,(R u124 Z3029 124)⟩,⟨⟨Z281,Z5259,Z281,Z281⟩,⟨Z1400,Z6460,Z1400,Z1400⟩,(R u16 Z2455 16),(R u124 Z3303 124)⟩,⟨⟨Z512,(R (R Z5377 u20 20) u84 84),Z512,Z512⟩,⟨(R u29 Z1569 29),Z6862,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2660,Z3674⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5661,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,Z1854,Z2852,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5130 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1221 8),Z6108,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5291 u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1442,Z6540,Z1442,Z1442⟩,Z2522,Z3352⟩,⟨⟨Z560,(R (R Z5404 u20 20) u84 84),Z560,Z560⟩,⟨Z1650,Z7504,Z1650,Z1650⟩,Z2749,Z3762⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5730 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1936,Z2875,Z4936⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5170 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1304 u81 81),Z6204,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2316 109),Z3208⟩,⟨⟨(R u8 Z369 8),(R (R Z5331 u20 20) u84 84),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1489 93),Z6616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2556 113),Z3496⟩,⟨⟨(R u108 Z600 108),Z5463,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1762 u97 97),Z7733,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2778,Z3818⟩,⟨⟨(R u93 Z1076 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1974,(R u113 Z2927 113),(R (R Z4983 u39 39) u103 103)⟩⟩,⟨⟨⟨Z176,Z5224,Z176,Z176⟩,⟨Z1353,Z6288,Z1353,Z1353⟩,(R u109 Z2362 109),Z3267⟩,⟨⟨Z480,(R (R Z5356 u20 20) u84 84),Z480,Z480⟩,⟨(R u93 Z1528 93),Z6700,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2605 113),Z3589⟩,⟨⟨(R Z720 u80 80),(R (R Z5551 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1822,Z7848,Z1822,Z1822⟩,(R Z2834 u103 103),Z3861⟩,⟨⟨Z1135,Z5871,Z1135,Z1135⟩,(R (R Z2078 u72 72) u103 103),(R u124 Z2983 124),Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5091,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1194,Z6040,Z1194,Z1194⟩,Z2209,(R u124 Z3034 124)⟩,⟨⟨Z293,Z5264,Z293,Z293⟩,⟨Z1408,Z6480,Z1408,Z1408⟩,(R u49 Z2491 49),Z3310⟩,⟨⟨Z531,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z531,Z531⟩,⟨(R u93 Z1583 93),Z6974,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2681,Z3710⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z5680 u39 39) u103 103),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,(R u108 Z1858 108),Z2857,Z4914⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5143,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1236,Z6132,Z1236,Z1236⟩,(R u124 (R u108 Z2287 108) 124),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z356 8),Z5302,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u124 Z1449 124),Z6560,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2526 49),Z3413⟩,⟨⟨(R u16 Z566 16),(R (R Z5411 u20 20) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1656 u80 80),Z7540,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2757,Z3769⟩,⟨⟨Z936,Z5749,Z936,Z936⟩,Z1943,Z2879,(R (R Z4942 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5181,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,Z6224,Z1323,Z1323⟩,(R u109 Z2323 109),Z3228⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (R Z5338 u20 20) u84 84),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u93 Z1497 93),Z6656,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2576 49),Z3505⟩,⟨⟨(R u108 Z607 108),Z5504,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1788 u33 33) u39 39),Z7758,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2783,Z3827⟩,⟨⟨(R Z1091 u81 81),Z5800,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2041,Z2942,(R (R Z5004 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5235,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1357,Z6404,Z1357,Z1357⟩,Z2381,Z3274⟩,⟨⟨Z492,(R (R Z5362 u20 20) u84 84),Z492,Z492⟩,⟨(R u93 Z1532 93),Z6719,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2615 113),Z3632⟩,⟨⟨(R u16 Z729 16),(R (R Z5600 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,Z1830,(R Z2838 u103 103),Z3874⟩,⟨⟨Z1145,Z5960,Z1145,Z1145⟩,(R Z2082 u72 72),(R u124 Z2988 124),(R (R Z5057 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5107 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,Z6064,Z1200,Z1200⟩,(R u108 Z2224 108),(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R Z297 u72 72),Z5278,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1412,Z6500,Z1412,Z1412⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3320⟩,⟨⟨Z539,(R (R Z5386 u20 20) u84 84),Z539,Z539⟩,⟨(R u93 Z1593 93),Z7150,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2714 113),Z3719⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5713,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,(R u108 Z1862 108),Z2867,Z4923⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5157 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1251 u72 72),Z6152,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u45 Z2302 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u8 Z360 8),Z5312,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u124 Z1458 124),Z6580,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2531 49),Z3424⟩,⟨⟨(R u16 Z571 16),(R (R Z5423 u39 39) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1723,Z7544,Z1723,Z1723⟩,Z2764,Z3793⟩,⟨⟨(R Z962 u17 17),Z5760,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1950,Z2884,(R (R Z4948 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5194 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1342,Z6248,Z1342,Z1342⟩,(R u45 Z2330 45),Z3245⟩,⟨⟨(R u65 Z440 65),(R (R Z5343 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),Z6672,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2587 49),Z3531⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5525,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7786,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2796,Z3847⟩,⟨⟨Z1119,(R (R Z5827 u39 39) u103 103),Z1119,Z1119⟩,(R u8 Z2045 8),Z2965,(R (R Z5021 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5239 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1369,Z6420,Z1369,Z1369⟩,(R u45 Z2394 45),(R u124 Z3291 124)⟩,⟨⟨Z499,(R (R Z5368 u20 20) u84 84),Z499,Z499⟩,⟨(R u93 Z1536 93),Z6821,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2628,Z3639⟩,⟨⟨(R Z771 u80 80),(R (R Z5625 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1845,Z2842,Z3878⟩,⟨⟨Z1155,Z5984,Z1155,Z1155⟩,Z2144,Z3012,Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5077 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1179,Z6008,Z1179,Z1179⟩,(R u108 Z2176 108),(R Z3021 u60 60)⟩,⟨⟨Z247,Z5247,Z247,Z247⟩,⟨Z1394,Z6444,Z1394,Z1394⟩,(R u109 Z2424 109),(R u124 Z3297 124)⟩,⟨⟨Z507,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z507,Z507⟩,⟨(R u29 Z1564 29),Z6857,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2653 u20 20) u60 60),Z3649⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5652,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,Z1851,Z2847,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5125,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1211 8),Z6088,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5287 u39 39) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6524,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u113 Z2512 113),Z3333⟩,⟨⟨Z551,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z551,Z551⟩,⟨Z1624,Z7312,Z1624,Z1624⟩,Z2742,Z3758⟩,⟨⟨Z927,Z5724,Z927,Z927⟩,(R u109 Z1906 109),Z2872,Z4932⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5165 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z6192,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2313 109),Z3205⟩,⟨⟨(R u8 Z366 8),(R (R Z5328 u20 20) u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1485 93),Z6600,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2553 113),Z3489⟩,⟨⟨(R u16 Z582 16),(R (R Z5456 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1759 u97 97),Z7635,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2774,Z3800⟩,⟨⟨(R Z988 u81 81),Z5784,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1971,(R u49 Z2895 49),Z4980⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5207 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,Z6272,Z1349,Z1349⟩,(R u45 Z2337 45),Z3263⟩,⟨⟨Z472,(R (R Z5353 u20 20) u84 84),Z472,Z472⟩,⟨(R u29 Z1507 29),Z6688,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2602 113),Z3581⟩,⟨⟨Z714,Z5541,Z714,Z714⟩,⟨Z1818,Z7835,Z1818,Z1818⟩,Z2822,Z3855⟩,⟨⟨Z1132,Z5858,Z1132,Z1132⟩,Z2068,(R Z2972 u60 60),(R (R Z5035 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5084 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,Z6024,Z1186,Z1186⟩,Z2187,(R u124 Z3030 124)⟩,⟨⟨Z282,(R (R Z5260 u39 39) u103 103),Z282,Z282⟩,⟨Z1402,Z6464,Z1402,Z1402⟩,(R Z2456 u44 44),Z3305⟩,⟨⟨Z516,(R (R Z5378 u20 20) u84 84),Z516,Z516⟩,⟨(R u93 Z1580 93),Z6873,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 Z2662 124),Z3675⟩,⟨⟨(R u16 Z787 16),Z5662,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u108 Z1855 108),Z2853,Z4908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5136,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1223 u20 20),Z6120,(R Z1223 u20 20),(R Z1223 u20 20)⟩,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R Z352 u103 103),Z5294,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u124 Z1443 124),Z6548,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2523 49),Z3355⟩,⟨⟨Z562,(R (R Z5406 u20 20) u84 84),Z562,Z562⟩,⟨(R Z1653 u80 80),Z7514,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2754,Z3763⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5731 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1937,Z2876,(R (R Z4937 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5171 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,Z6212,Z1307,Z1307⟩,(R u109 Z2318 109),Z3209⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u93 Z1490 93),Z6620,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2557 113),Z3498⟩,⟨⟨(R u108 Z601 108),Z5472,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1763 u97 97),Z7740,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2780,Z3823⟩,⟨⟨(R u93 Z1077 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1975,(R u113 Z2928 113),Z4985⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5226,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1354,Z6292,Z1354,Z1354⟩,(R u109 Z2363 109),Z3268⟩,⟨⟨Z483,(R (R Z5357 u20 20) u84 84),Z483,Z483⟩,⟨(R u93 Z1529 93),Z6704,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2612 113),Z3613⟩,⟨⟨(R Z721 u80 80),(R (R Z5560 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1824,Z2835,Z3866⟩,⟨⟨Z1137,Z5922,Z1137,Z1137⟩,(R (R Z2079 u72 72) u103 103),(R u124 Z2984 124),Z5052⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5094 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1195,Z6052,Z1195,Z1195⟩,(R Z2211 u44 44),Z3051⟩,⟨⟨(R Z294 u72 72),Z5266,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1409,Z6488,Z1409,Z1409⟩,(R u49 Z2492 49),Z3314⟩,⟨⟨Z533,(R (R Z5383 u20 20) u84 84),Z533,Z533⟩,⟨(R u93 Z1590 93),Z7029,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2682 49),Z3712⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z5683 u39 39) u103 103),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,(R u108 Z1859 108),Z2858,Z4916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5144,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1242,Z6136,Z1242,Z1242⟩,(R u124 (R u108 Z2288 108) 124),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u8 Z357 8),Z5303,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1451,Z6564,Z1451,Z1451⟩,(R u49 Z2527 49),Z3417⟩,⟨⟨Z567,(R (R Z5413 u20 20) u84 84),Z567,Z567⟩,⟨(R Z1657 u80 80),Z7541,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2758,Z3771⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z5752,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,Z1946,Z2880,(R (R Z4943 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5182,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,Z6228,Z1327,Z1327⟩,(R u109 Z2325 109),Z3234⟩,⟨⟨Z406,(R (R Z5339 u20 20) u84 84),Z406,Z406⟩,⟨(R u93 Z1498 93),Z6660,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2577 49),Z3506⟩,⟨⟨(R u108 Z611 108),(R (R Z5513 u39 39) u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1789 u33 33),Z7761,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2785,Z3830⟩,⟨⟨Z1095,(R (R Z5819 u39 39) u103 103),Z1095,Z1095⟩,Z2042,Z2946,Z5007⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z5236,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1359,Z6408,Z1359,Z1359⟩,(R u45 Z2383 45),Z3278⟩,⟨⟨Z496,(R (R Z5363 u20 20) u84 84),Z496,Z496⟩,⟨(R u93 Z1533 93),Z6723,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2616 113),Z3633⟩,⟨⟨Z750,Z5604,Z750,Z750⟩,Z1831,(R Z2839 u103 103),Z3875⟩,⟨⟨Z1146,Z5964,Z1146,Z1146⟩,(R u45 Z2084 45),Z2997,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5113,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,Z6068,Z1201,Z1201⟩,(R u108 Z2225 108),(R u124 Z3085 124)⟩,⟨⟨(R Z299 u72 72),Z5281,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1413,Z6504,Z1413,Z1413⟩,(R u113 Z2506 113),Z3323⟩,⟨⟨Z543,(R (R Z5388 u20 20) u84 84),Z543,Z543⟩,⟨(R u93 Z1594 93),Z7165,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2720 113),Z3724⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5715,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,Z1863,Z2868,Z4924⟩⟩,⟨⟨⟨Z88,Z5158,Z88,Z88⟩,⟨(R (R Z1252 u72 72) u84 84),Z6156,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u45 Z2303 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z5313 u20 20) u84 84),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u29 Z1468 29),Z6584,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2532 49),Z3427⟩,⟨⟨Z573,Z5427,Z573,Z573⟩,⟨(R Z1733 u33 33),Z7545,(R Z1733 u33 33),(R Z1733 u33 33)⟩,Z2768,Z3794⟩,⟨⟨Z980,Z5775,Z980,Z980⟩,Z1962,Z2885,(R (R Z4950 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5196 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z6252,Z1343,Z1343⟩,(R u45 Z2331 45),Z3258⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),Z6676,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2588 49),Z3533⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5526,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7789,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2808 u39 39),Z3848⟩,⟨⟨Z1122,(R (R Z5833 u39 39) u103 103),Z1122,Z1122⟩,(R u8 Z2046 8),(R Z2967 u60 60),Z5022⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5241,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z6428,Z1370,Z1370⟩,(R u109 Z2411 109),Z3292⟩,⟨⟨Z501,(R (R Z5369 u20 20) u84 84),Z501,Z501⟩,⟨Z1552,Z6840,Z1552,Z1552⟩,(R Z2649 u60 60),Z3641⟩,⟨⟨(R Z772 u80 80),(R (R Z5630 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u108 Z1846 108),Z2843,Z3880⟩,⟨⟨Z1158,Z5988,Z1158,Z1158⟩,Z2156,Z3015,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5078 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1180,Z6012,Z1180,Z1180⟩,(R u108 Z2177 108),(R Z3023 u60 60)⟩,⟨⟨(R u8 Z250 8),Z5252,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1395,Z6448,Z1395,Z1395⟩,Z2435,Z3299⟩,⟨⟨Z509,(R (R Z5375 u20 20) u84 84),Z509,Z509⟩,⟨(R u29 Z1566 29),Z6860,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2654 u20 20) u60 60),Z3651⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5654,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R u108 Z1852 108),Z2849,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5126,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1215 8),Z6092,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5288 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6528,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u113 Z2515 113),Z3339⟩,⟨⟨Z556,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z556,Z556⟩,⟨(R u16 Z1625 16),Z7390,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2743,Z3759⟩,⟨⟨Z928,(R (R Z5725 u39 39) u103 103),Z928,Z928⟩,Z1924,Z2873,Z4933⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5166 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),Z6196,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2314 109),Z3206⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z5329 u20 20) u84 84),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u93 Z1486 93),Z6608,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2554 113),Z3493⟩,⟨⟨Z594,Z5460,Z594,Z594⟩,⟨(R Z1760 u97 97),Z7680,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2775,Z3811⟩,⟨⟨(R u29 Z1044 29),Z5785,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1972,(R u49 Z2907 49),Z4981⟩⟩,⟨⟨⟨Z141,Z5211,Z141,Z141⟩,⟨Z1350,Z6276,Z1350,Z1350⟩,(R u109 Z2359 109),Z3264⟩,⟨⟨Z475,(R (R Z5354 u20 20) u84 84),Z475,Z475⟩,⟨(R u29 Z1509 29),Z6692,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2603 113),Z3582⟩,⟨⟨(R Z718 u80 80),Z5542,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1819,Z7844,Z1819,Z1819⟩,Z2828,Z3856⟩,⟨⟨Z1133,Z5864,Z1133,Z1133⟩,Z2070,(R u124 Z2973 124),Z5038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5087 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1190,Z6028,Z1190,Z1190⟩,Z2189,(R u124 Z3031 124)⟩,⟨⟨Z290,Z5261,Z290,Z290⟩,⟨Z1406,Z6472,Z1406,Z1406⟩,(R u108 Z2478 108),(R u124 Z3308 124)⟩,⟨⟨Z518,(R (R Z5380 u20 20) u84 84),Z518,Z518⟩,⟨(R u93 Z1581 93),Z6876,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 Z2665 124),Z3677⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z5670,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,Z1856,Z2855,Z4910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5139,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1229,Z6124,Z1229,Z1229⟩,(R u124 (R u108 Z2284 108) 124),(R u124 Z3100 124)⟩,⟨⟨(R u8 Z354 8),Z5297,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1445,Z6552,Z1445,Z1445⟩,(R u49 Z2524 49),Z3357⟩,⟨⟨Z564,(R (R Z5408 u20 20) u84 84),Z564,Z564⟩,⟨Z1654,Z7523,Z1654,Z1654⟩,Z2755,Z3765⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5746,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1940,Z2877,(R (R Z4939 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5176,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,Z6216,Z1321,Z1321⟩,(R u109 Z2319 109),Z3211⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z5334 u20 20) u84 84),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1492 93),Z6624,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2558 113),Z3500⟩,⟨⟨Z605,Z5477,Z605,Z605⟩,⟨Z1765,Z7742,Z1765,Z1765⟩,Z2781,Z3824⟩,⟨⟨(R u93 Z1082 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1976,(R u113 Z2933 113),Z4987⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5227 u39 39) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1355,Z6370,Z1355,Z1355⟩,(R u109 Z2364 109),Z3272⟩,⟨⟨Z486,(R (R Z5359 u20 20) u84 84),Z486,Z486⟩,⟨(R u93 Z1530 93),Z6708,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2613 113),Z3619⟩,⟨⟨Z722,(R (R Z5564 u39 39) u103 103),Z722,Z722⟩,Z1825,(R Z2836 u103 103),Z3868⟩,⟨⟨Z1140,Z5934,Z1140,Z1140⟩,(R (R Z2080 u72 72) u103 103),(R u124 Z2985 124),Z5053⟩⟩⟩,⟨⟨⟨⟨Z35,Z5100,Z35,Z35⟩,⟨Z1196,Z6056,Z1196,Z1196⟩,(R Z2212 u44 44),(R u124 Z3079 124)⟩,⟨⟨(R Z295 u72 72),Z5267,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1410,Z6492,Z1410,Z1410⟩,(R u49 Z2496 49),Z3318⟩,⟨⟨Z534,(R (R Z5384 u20 20) u84 84),Z534,Z534⟩,⟨(R u93 Z1591 93),Z7087,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2693 49),Z3716⟩,⟨⟨(R u16 Z793 16),(R (R Z5685 u39 39) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,Z1860,Z2859,Z4919⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5146,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6140,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u108 Z2290 108),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5308,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u124 Z1452 124),Z6568,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2528 49),Z3418⟩,⟨⟨Z568,(R (R Z5414 u20 20) u84 84),Z568,Z568⟩,⟨(R Z1658 u80 80),Z7542,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2760,Z3773⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5753 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1947,Z2881,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5183,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1336,Z6232,Z1336,Z1336⟩,(R u109 Z2328 109),Z3235⟩,⟨⟨(R u1 Z408 1),(R (R Z5341 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),Z6664,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2578 49),Z3527⟩,⟨⟨(R Z612 u80 80),Z5521,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1791 u33 33) u39 39),Z7770,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2787,Z3842⟩,⟨⟨Z1107,(R (R Z5821 u39 39) u103 103),Z1107,Z1107⟩,(R u8 Z2043 8),Z2952,Z5008⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z5237,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1360,Z6412,Z1360,Z1360⟩,(R u45 Z2385 45),Z3280⟩,⟨⟨Z497,(R (R Z5364 u20 20) u84 84),Z497,Z497⟩,⟨(R u93 Z1534 93),Z6746,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2617 113),Z3635⟩,⟨⟨Z767,Z5606,Z767,Z767⟩,Z1834,Z2840,Z3876⟩,⟨⟨Z1148,Z5968,Z1148,Z1148⟩,(R Z2133 u97 97),Z2999,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,Z6072,Z1203,Z1203⟩,Z2235,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u8 Z308 8),Z5283,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1414,Z6512,Z1414,Z1414⟩,(R u113 Z2507 113),Z3324⟩,⟨⟨Z544,(R (R Z5389 u20 20) u84 84),Z544,Z544⟩,⟨(R u93 Z1595 93),Z7207,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2731,Z3733⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5717 u39 39) u103 103),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R u108 Z1864 108),Z2869,Z4926⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5159,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6164,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u45 Z2306 45),Z3169⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z5316 u20 20) u84 84),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u29 Z1470 29),Z6588,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2550 113),Z3430⟩,⟨⟨(R u16 Z576 16),Z5432,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1735 u33 33),Z7559,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2769,Z3795⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5777,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1963,Z2886,(R (R Z4951 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5197 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1345,Z6256,Z1345,Z1345⟩,(R u45 Z2332 45),Z3259⟩,⟨⟨(R u65 Z447 65),(R (R Z5348 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z6680,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2589 49),Z3536⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5534 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7805,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2810 u39 39),Z3850⟩,⟨⟨Z1124,(R (R Z5834 u39 39) u103 103),Z1124,Z1124⟩,Z2047,(R Z2968 u60 60),(R (R Z5031 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5243,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,Z6432,Z1380,Z1380⟩,(R u109 Z2412 109),Z3294⟩,⟨⟨Z502,(R (R Z5371 u20 20) u84 84),Z502,Z502⟩,⟨(R u29 Z1554 29),Z6847,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2650 u20 20) u60 60),Z3642⟩,⟨⟨(R Z773 u80 80),(R (R Z5631 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1847,Z2844,Z3881⟩,⟨⟨Z1167,Z5992,Z1167,Z1167⟩,(R Z2157 u44 44),Z3017,Z5069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5079 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,Z6016,Z1181,Z1181⟩,(R u108 Z2178 108),(R u124 Z3026 124)⟩,⟨⟨(R u8 Z263 8),Z5258,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1396,Z6456,Z1396,Z1396⟩,(R u16 Z2451 16),(R u124 Z3301 124)⟩,⟨⟨Z510,(R (R Z5376 u20 20) u84 84),Z510,Z510⟩,⟨(R u29 Z1568 29),Z6861,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z2659 124),Z3672⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z5655 u39 39) u103 103),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R u108 Z1853 108),Z2851,Z4904⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5127,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1217 8),Z6100,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5290 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6536,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3351⟩,⟨⟨Z557,(R (R Z5401 u20 20) u84 84),Z557,Z557⟩,⟨Z1628,Z7493,Z1628,Z1628⟩,Z2748,Z3760⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5728 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1930,Z2874,Z4935⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5168 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),Z6200,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2315 109),Z3207⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z5330 u20 20) u84 84),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u93 Z1488 93),Z6612,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2555 113),Z3495⟩,⟨⟨(R u108 Z595 108),Z5462,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1761 u97 97),Z7725,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2777,Z3813⟩,⟨⟨(R u93 Z1070 93),Z5788,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1973,(R u113 Z2921 113),Z4982⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5214 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1351,Z6280,Z1351,Z1351⟩,(R u109 Z2361 109),Z3266⟩,⟨⟨Z478,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z478,Z478⟩,⟨(R u93 Z1527 93),Z6696,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2604 113),Z3585⟩,⟨⟨(R Z719 u80 80),(R (R Z5543 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1821,Z7846,Z1821,Z1821⟩,Z2831,Z3857⟩,⟨⟨Z1134,Z5865,Z1134,Z1134⟩,Z2073,(R u124 Z2976 124),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5090,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z6036,Z1193,Z1193⟩,Z2203,(R u124 Z3032 124)⟩,⟨⟨Z291,Z5263,Z291,Z291⟩,⟨Z1407,Z6476,Z1407,Z1407⟩,(R u49 Z2490 49),(R u124 Z3309 124)⟩,⟨⟨Z522,(R (R Z5381 u20 20) u84 84),Z522,Z522⟩,⟨(R u93 Z1582 93),Z6951,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2677 u84 84),Z3708⟩,⟨⟨(R u16 Z790 16),(R (R Z5672 u39 39) u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,Z1857,Z2856,(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5140 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1231,Z6128,Z1231,Z1231⟩,(R u124 (R u108 Z2285 108) 124),Z3105⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5298,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u124 Z1446 124),Z6556,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2525 49),Z3359⟩,⟨⟨Z565,(R (R Z5410 u20 20) u84 84),Z565,Z565⟩,⟨(R Z1655 u80 80),Z7531,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2756,Z3767⟩,⟨⟨(R Z934 u81 81),Z5748,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1941,Z2878,(R (R Z4940 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5179,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,Z6220,Z1322,Z1322⟩,(R u109 Z2320 109),Z3216⟩,⟨⟨(R u8 Z372 8),(R (R Z5336 u20 20) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1495 93),Z6628,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2575,Z3503⟩,⟨⟨(R u108 Z606 108),Z5490,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1786 u33 33) u39 39),Z7747,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2782,Z3826⟩,⟨⟨(R u93 Z1083 93),Z5798,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2030,(R u113 Z2934 113),Z4992⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5228,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1356,Z6372,Z1356,Z1356⟩,(R u109 Z2365 109),Z3273⟩,⟨⟨Z491,(R (R Z5361 u20 20) u84 84),Z491,Z491⟩,⟨(R u93 Z1531 93),Z6712,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2614 113),Z3620⟩,⟨⟨Z724,Z5582,Z724,Z724⟩,Z1828,(R Z2837 u103 103),Z3873⟩,⟨⟨Z1142,Z5956,Z1142,Z1142⟩,(R (R Z2081 u72 72) u103 103),(R u124 Z2987 124),Z5056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5101,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1198,Z6060,Z1198,Z1198⟩,(R u108 Z2223 108),(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R Z296 u72 72),Z5273,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1411,Z6496,Z1411,Z1411⟩,(R u49 Z2499 49),Z3319⟩,⟨⟨Z536,(R (R Z5385 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1592 93),Z7110,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2708 113),Z3718⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5703,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,(R u108 Z1861 108),Z2864,Z4920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5147,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6148,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u45 Z2299 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u8 Z359 8),Z5309,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u124 Z1455 124),Z6572,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2530 49),Z3422⟩,⟨⟨(R u16 Z570 16),(R (R Z5417 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1712,Z7543,Z1712,Z1712⟩,Z2762,Z3774⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5757,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1948,Z2882,(R (R Z4945 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5188,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,Z6244,Z1341,Z1341⟩,Z2329,Z3242⟩,⟨⟨(R u65 Z434 65),(R (R Z5342 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z6668,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2579 49),Z3528⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5524 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1799,Z7773,Z1799,Z1799⟩,Z2789,Z3843⟩,⟨⟨Z1111,(R (R Z5822 u39 39) u103 103),Z1111,Z1111⟩,Z2044,Z2953,Z5010⟩⟩,⟨⟨⟨Z194,Z5238,Z194,Z194⟩,⟨Z1368,Z6416,Z1368,Z1368⟩,(R u45 Z2386 45),Z3284⟩,⟨⟨Z498,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z498,Z498⟩,⟨(R u93 Z1535 93),Z6798,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2626,Z3637⟩,⟨⟨Z768,Z5611,Z768,Z768⟩,Z1837,Z2841,Z3877⟩,⟨⟨Z1154,Z5980,Z1154,Z1154⟩,Z2136,Z3011,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5119 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1204 8),Z6080,(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2241,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z340,Z5284,Z340,Z340⟩,⟨(R (R Z1435 u20 20) u60 60),Z6516,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u113 Z2508 113),Z3326⟩,⟨⟨Z545,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z545,Z545⟩,⟨Z1606,Z7240,Z1606,Z1606⟩,Z2734,Z3737⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5718,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1867,Z2870,Z4928⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5161,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z6168,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2310 45),Z3181⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z5317 u20 20) u84 84),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u29 Z1483 29),Z6592,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2551 113),Z3460⟩,⟨⟨(R u16 Z577 16),Z5441,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1736 u33 33),Z7597,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2771,Z3797⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5779,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1966,Z2889,Z4966⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,Z6260,Z1347,Z1347⟩,(R u45 Z2333 45),Z3260⟩,⟨⟨Z455,(R (R Z5351 u20 20) u84 84),Z455,Z455⟩,⟨(R u29 Z1505 29),Z6682,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2590 49),Z3547⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5538,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1815 u97 97),Z7807,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2815,Z3852⟩,⟨⟨Z1125,(R (R Z5837 u39 39) u103 103),Z1125,Z1125⟩,(R u8 Z2048 8),(R Z2969 u60 60),(R (R Z5032 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5245,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,Z6436,Z1383,Z1383⟩,(R u109 Z2420 109),(R u124 Z3295 124)⟩,⟨⟨Z503,(R (R Z5372 u20 20) u84 84),Z503,Z503⟩,⟨(R u29 Z1555 29),Z6848,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2651 u20 20),Z3644⟩,⟨⟨(R Z774 u80 80),Z5648,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u108 Z1849 108),Z2845,Z3882⟩,⟨⟨Z1172,Z5996,Z1172,Z1172⟩,(R Z2158 u44 44),Z3018,Z5071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21637 ok21637)
