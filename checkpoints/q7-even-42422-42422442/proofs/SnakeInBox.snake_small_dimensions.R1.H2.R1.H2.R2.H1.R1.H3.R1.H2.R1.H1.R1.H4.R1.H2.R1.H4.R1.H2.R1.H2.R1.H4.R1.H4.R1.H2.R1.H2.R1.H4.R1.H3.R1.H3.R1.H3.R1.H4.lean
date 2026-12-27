import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s16687 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 819749696624312364) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 9002803816279254106120) (lf 97318390292621) (lf 97318390292621)) (lf 48933972254741) (lf 3482023)) (node (node (lf 9597722763) (lf 139650191573046) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 6789194543922755797030) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8389402717) (lf 3375437)) (node (node (lf 1237015) (lf 1130511267736879112) (lf 1237015) (lf 1237015)) (lf 1007679) (lf 15638257863) (lf 10940039198)) (node (node (lf 1466531) (lf 1130534361507938372) (lf 1466531) (lf 1466531)) (lf 12953559225) (lf 2007157) (lf 12214255632))) (node (node (node (lf 7158066364012550996100) (lf 810743596881182766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 9076861008551869251592) (lf 25841409253391) (lf 25841409253391)) (lf 1761367) (lf 3473689)) (node (node (lf 85771370446980) (lf 622664) (lf 85771370446980) (lf 85771370446980)) (node (lf 9002857885867424645268) (lf 8560181064089500958776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 17114587351) (lf 3440993)) (node (node (lf 1543675913) (lf 1130522263121756172) (lf 1543675913) (lf 1543675913)) (lf 9224227824150015983770) (lf 9224444023324234301610) (lf 12080144436)) (node (node (lf 88859811120685952352403462) (lf 1130538761970434152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 97926681115941660810297348) (lf 1135041811574325428) (lf 17046683664))) (node (node (node (lf 1105927) (lf 11677728814) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651726) (lf 6493929531958414721038) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53332287348809) (lf 3375401)) (node (node (lf 11745353871) (lf 14362001484) (lf 11745353871) (lf 11745353871)) (lf 135802505339063) (lf 1990887) (lf 3211631)) (node (node (lf 1286299) (lf 1130531059885998102) (lf 1286299) (lf 1286299)) (lf 12685058205) (lf 1957999) (lf 138546787221571)) (node (node (lf 3825524745) (lf 6789041405042750504968) (lf 3825524745) (lf 3825524745)) (lf 48933166964745) (lf 1024123) (lf 954848889352650780))) (node (node (node (lf 13355901063) (lf 1135006070466150452) (lf 13355901063) (lf 13355901063)) (node (lf 12953460909) (lf 6494001593950499291158) (lf 12953460909) (lf 12953460909)) (lf 104576584825608356753915930) (lf 3506491)) (node (node (lf 1220629) (lf 1144031961552781398) (lf 1220629) (lf 1220629)) (lf 3825655861) (lf 16443613413) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 1130531061630828592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12953575607) (lf 17114718439) (lf 1144052852273938499)) (node (node (lf 3154485291) (lf 7969732104954111623176) (lf 3154485291) (lf 3154485291)) (lf 1663119) (lf 1148555360443678910) (lf 1144001175227007006)))) (node (node (node (node (lf 1138821) (lf 94564443029548) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 7969822176946659196936) (lf 103915728511141) (lf 103915728511141)) (lf 134704738771155) (lf 3244303)) (node (node (lf 7453250302387237781643) (lf 12885524544) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 8560118003799113007142) (lf 134702322573477) (lf 134702322573477)) (lf 6241755165) (lf 3391829)) (node (node (lf 5838921751) (lf 1130533257969762312) (lf 5838921751) (lf 5838921751)) (lf 1548467) (lf 16040911015) (lf 878300894926897196)) (node (node (lf 99517413499013) (lf 1130531063107223622) (lf 99517413499013) (lf 99517413499013)) (lf 565315) (lf 13724904574675183108148) (lf 6443040784))) (node (node (node (lf 4630618117) (lf 9371765740242601426990) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 6493920523659648335884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 103366625961301253300994070) (lf 3473693)) (node (node (lf 94568470126724) (lf 1135024762163740744) (lf 94568470126724) (lf 94568470126724)) (node (lf 30239992635415) (lf 8560181070686570725444) (lf 30239992635415) (lf 30239992635415)) (lf 17114587295) (lf 3539297)) (node (node (lf 5972877321) (lf 1130531059349127182) (lf 5972877321) (lf 5972877321)) (lf 8389140541) (lf 13429788191944845590604) (lf 105564055797824)) (node (node (lf 819750800901554310) (lf 1130538762238869612) (lf 819750800901554310) (lf 819750800901554310)) (lf 1026937276495052932) (lf 140204310421719) (lf 783712103512260636))) (node (node (node (lf 1543626759) (lf 819754094670823476) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 8560036925811680657422) (lf 35737416622125) (lf 35737416622125)) (lf 6510288981) (lf 3391789)) (node (node (lf 26939175854089) (lf 139646433230924) (lf 26939175854089) (lf 26939175854089)) (lf 100617327796375) (lf 8929278100447367282850) (lf 3482023)) (node (node (lf 1286173) (lf 1130511269750145062) (lf 1286173) (lf 1286173)) (lf 16980091037) (lf 1648378493627318318) (lf 14362001475)) (node (node (lf 7046832165) (lf 9002650693891923230728) (lf 7046832165) (lf 7046832165)) (lf 57729259970569) (lf 2056435) (lf 1134992876326617116))) (node (node (node (lf 73735) (lf 864791190456238134) (lf 73735) (lf 73735)) (node (lf 3557187603) (lf 9076861016248450646038) (lf 3557187603) (lf 3557187603)) (lf 2056413) (lf 3473729)) (node (node (lf 5704687637) (lf 16912449632) (lf 5704687637) (lf 5704687637)) (lf 4362543157) (lf 16443547813) (lf 13086851088)) (node (node (lf 8191210140077751713934) (lf 1130538758212337712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819292335) (lf 16040927409) (lf 1144000075715018768)) (node (node (lf 11745452171) (lf 6789149491433807593480) (lf 11745452171) (lf 11745452171)) (lf 1958031) (lf 8523849825) (lf 963857188119035934)))) (node (node (node (node (lf 1138823) (lf 116559775957036) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 7969876220142187741192) (lf 130303739076749) (lf 130303739076749)) (lf 121510599237781) (lf 3440913)) (node (node (lf 24740957921293) (lf 117660629778496) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 7231952435987167510576) (lf 134702591025317) (lf 134702591025317)) (lf 16980353181) (lf 3424599)) (node (node (lf 118208171532435) (lf 639588121155059724) (lf 118208171532435) (lf 118208171532435)) (lf 1564851) (lf 1908841) (lf 107213927055404)) (node (node (lf 1026919682631049378) (lf 1130538759688732742) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1614019) (lf 139104664461525) (lf 622608))) (node (node (node (lf 10000343173) (lf 11677532206) (lf 10000343173) (lf 10000343173)) (node (lf 97318524477583) (lf 6493992581253686394892) (lf 97318524477583) (lf 97318524477583)) (lf 9076798002144061571270) (lf 3408159)) (node (node (lf 9961448974183116652550) (lf 139646433230920) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 9076861042636729712710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 876647) (lf 3342691)) (node (node (lf 5973155849) (lf 1130512368053829652) (lf 5973155849) (lf 5973155849)) (lf 4094009373) (lf 13429788191944442740780) (lf 13087801408)) (node (node (lf 8486322024707295297670) (lf 5239505895649074839560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217821732469624815622) (lf 140204310323383) (lf 864776896805077020))) (node (node (node (lf 4765048839) (lf 954862082686812212) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 9076861011850404134926) (lf 35737416622097) (lf 35737416622097)) (lf 14564376788) (lf 3359023)) (node (node (lf 1225005488064806924) (lf 9371909876321398472788) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 135802505322663) (lf 7047258181) (lf 3162487)) (node (node (lf 10478164998020038606868) (lf 1130533259983028262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 4362592287) (lf 16040943791) (lf 786499)) (node (node (lf 3825606665) (lf 6124994647185017716744) (lf 3825606665) (lf 3825606665)) (lf 1663115) (lf 114852565098911132447113276) (lf 94568603549726))) (node (node (node (lf 598025) (lf 12214435894) (lf 598025) (lf 598025)) (node (lf 16308936883) (lf 8560036937906308562980) (lf 16308936883) (lf 16308936883)) (lf 2056415) (lf 3195205)) (node (node (lf 99516339626117) (lf 1130480481410842632) (lf 99516339626117) (lf 99516339626117)) (lf 106115288719541) (lf 7986815079) (lf 774708756574732316)) (node (node (lf 12886196380) (lf 1130533261190987832) (lf 12886196380) (lf 12886196380)) (lf 17114325167) (lf 1908913) (lf 11543085072)) (node (node (lf 26941055131685) (lf 8560036922513145774088) (lf 26941055131685) (lf 26941055131685)) (lf 16040648847) (lf 1729451534465105984) (lf 1134993975838244894)))) (node (node (node (node (lf 1204363) (lf 1135001672419639340) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 8560181037701221892104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9003002018649834406084) (lf 3211543)) (node (node (lf 80999653353768227677749252) (lf 1144019866924875840) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759972) (lf 8560262124484747264048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510338079) (lf 3539291)) (node (node (lf 118209782210711) (lf 1130500272888872972) (lf 118209782210711) (lf 118209782210711)) (lf 2056371) (lf 7449976939) (lf 11678277678)) (node (node (lf 1368103) (lf 1130537661385048152) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 1135041812513980596) (lf 786448))) (node (node (node (lf 13221601413) (lf 954858784957300782) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 7969786150348663422988) (lf 131403384938639) (lf 131403384938639)) (lf 9076798002144061472918) (lf 3195173)) (node (node (lf 10671480971) (lf 963886874261880908) (lf 10671480971) (lf 10671480971)) (lf 101717107957911) (lf 1925349) (lf 3195245)) (node (node (lf 1261056277933621256) (lf 1130494776001740822) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 12953559213) (lf 15906676909) (lf 139651063988296)) (node (node (lf 7046750245) (lf 7969624018563054534664) (lf 7046750245) (lf 7046750245)) (lf 48933166964805) (lf 1144050111280365750) (lf 963856087936237596))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (node (lf 4362477585) (lf 9002803822876323872788) (lf 4362477585) (lf 4362477585)) (lf 778323) (lf 3359031)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 9076653869361651925142) (lf 15906709733) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 1130504673351368752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8523341879) (lf 2089199) (lf 16913031292)) (node (node (lf 10920724719606016802824) (lf 9076473698983914684424) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 12249052438445024641036) (lf 9335178535360133824700) (lf 819742000042917918))) (node (node (node (lf 1122438) (lf 12214599734) (lf 1122438) (lf 1122438)) (node (lf 1482805) (lf 8560081973902582349860) (lf 1482805) (lf 1482805)) (lf 9224371956932425629850) (lf 3162439)) (node (node (lf 954848892909928580) (lf 1130493675550572552) (lf 954848892909928580) (lf 954848892909928580)) (lf 12886417588) (lf 7986798663) (lf 107212853313564)) (node (node (lf 319523) (lf 1130512371275055172) (lf 319523) (lf 319523)) (lf 11806208975238779568176) (lf 16443662547) (lf 1144009971319816208)) (node (node (lf 90673421184014633310388236) (lf 7969786148149640167432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 16309215443) (lf 3293443) (lf 783720899605282860))))) (node (node (node (node (node (lf 90119) (lf 100067101294636) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 9076590792574226530312) (lf 95119232770189) (lf 95119232770189)) (lf 64327135043605) (lf 3514795)) (node (node (lf 11476770955) (lf 105559559307328) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 7969786164642314584102) (lf 101716973740197) (lf 101716973740197)) (lf 6510321693) (lf 3391821)) (node (node (lf 2080563219) (lf 1130512367248523272) (lf 2080563219) (lf 2080563219)) (lf 417835) (lf 15638257831) (lf 10603749406)) (node (node (lf 1351717) (lf 1130537660042870852) (lf 1351717) (lf 1351717)) (lf 12953559217) (lf 68727329169461) (lf 1144014369366392848))) (node (node (node (lf 1089541) (lf 98967723868206) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 5460875833932270125068) (lf 61026049777679) (lf 61026049777679)) (lf 65426915254343) (lf 3375389)) (node (node (lf 94567463469188) (lf 14227767368) (lf 94567463469188) (lf 94567463469188)) (node (lf 1499191) (lf 8707908139066776682552) (lf 1499191) (lf 1499191)) (lf 14967038111) (lf 3473761)) (node (node (lf 3825393685) (lf 1130531059214909452) (lf 3825393685) (lf 3825393685)) (lf 4362575925) (lf 1941613) (lf 12215148598)) (node (node (lf 100617059360903) (lf 1130534364192292972) (lf 100617059360903) (lf 100617059360903)) (lf 125358554259650) (lf 2023543) (lf 711654509474201628))) (node (node (node (lf 1543577607) (lf 1135002771931267118) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 6493992582353198022670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6510288983) (lf 3457321)) (node (node (lf 783713206178758790) (lf 1144031961552699468) (lf 783713206178758790) (lf 783713206178758790)) (lf 101717107859607) (lf 1892547) (lf 3244399)) (node (node (lf 1302683) (lf 1130538756467507222) (lf 1302683) (lf 1302683)) (lf 16980091061) (lf 69826438324271) (lf 14227767363)) (node (node (lf 7046897703) (lf 7969633025762309292040) (lf 7046897703) (lf 7046897703)) (lf 57729259986953) (lf 1040507) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 1144013269855109172) (lf 13356032135) (lf 13356032135)) (node (lf 105564995961004) (lf 6789149499130388987926) (lf 105564995961004) (lf 105564995961004)) (lf 1827037) (lf 3350935)) (node (node (lf 29139004465171) (lf 138552827412566) (lf 29139004465171) (lf 29139004465171)) (lf 4362543159) (lf 15906676933) (lf 3178881)) (node (node (lf 10551960982613777399822) (lf 1130533260654116912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12953575599) (lf 17114718383) (lf 1144052856904466556)) (node (node (lf 11745468587) (lf 8560027915313891016712) (lf 11745468587) (lf 11745468587)) (lf 1958087) (lf 1148555360443547838) (lf 86867861667870)))) (node (node (node (node (lf 1204357) (lf 11543314476) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 8560117987306438590472) (lf 97318390243469) (lf 97318390243469)) (lf 119311307530389) (lf 3326223)) (node (node (lf 1155085) (lf 1135012667535753280) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 8707691956389057855526) (lf 103916265447589) (lf 103916265447589)) (lf 8389369885) (lf 3424597)) (node (node (lf 47832447049751) (lf 1130534357481406472) (lf 47832447049751) (lf 47832447049751)) (lf 1548459) (lf 16577781959) (lf 864785697394393132)) (node (node (lf 125906229502117) (lf 1130533262130511942) (lf 125906229502117) (lf 125906229502117)) (lf 581699) (lf 13724936101521842143284) (lf 589840))) (node (node (node (lf 2483200005) (lf 864786792409727022) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122137102) (lf 6789068428839538032652) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 135804250415303) (lf 3490077)) (node (node (lf 1171471) (lf 1144031961552699464) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 8560262135479863541828) (lf 65424633159703) (lf 65424633159703)) (lf 1585320401457348696) (lf 3162467)) (node (node (lf 5973155863) (lf 1130485979774369812) (lf 5973155863) (lf 5973155863)) (lf 4094074925) (lf 13429788191944845590572) (lf 107215269396544)) (node (node (lf 1035927981531652258) (lf 1130537662861443182) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1026937276495052932) (lf 140204310421687) (lf 95667980976156))) (node (node (node (lf 4764852231) (lf 864790090944610356) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365777) (lf 6789194530728616263694) (lf 26941189365777) (lf 26941189365777)) (lf 5973385289) (lf 3440941)) (node (node (lf 26939175837705) (lf 16912449612) (lf 26939175837705) (lf 26939175837705)) (lf 135801968418983) (lf 1876069) (lf 3195253)) (node (node (lf 33537050976269) (lf 1130512369261789222) (lf 33537050976269) (lf 33537050976269)) (lf 1564735) (lf 1648386740300103726) (lf 14362894422)) (node (node (lf 3825508361) (lf 6124985639985762959368) (lf 3825508361) (lf 3825508361)) (lf 57730333745161) (lf 2056427) (lf 138548935098396))) (node (node (node (lf 139273) (lf 105565330604086) (lf 139273) (lf 139273)) (node (lf 7717953587) (lf 6494001601647080685604) (lf 7717953587) (lf 7717953587)) (lf 1810587) (lf 3506497)) (node (node (lf 29139004465157) (lf 17046683744) (lf 29139004465157) (lf 29139004465157)) (lf 4362543157) (lf 15369543845) (lf 1335312)) (node (node (lf 12953313437) (lf 1130511270958104632) (lf 12953313437) (lf 12953313437)) (lf 12819292319) (lf 1958065) (lf 86867861291024)) (node (node (lf 15772016811) (lf 7231871349203642138632) (lf 15772016811) (lf 15772016811)) (lf 16040681671) (lf 8523849793) (lf 117658348077086)))) (node (node (node (node (lf 1204359) (lf 963864884700430380) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 8560172030501967134728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 134704738771141) (lf 3457297)) (node (node (lf 42333143965709) (lf 9298122889031309770816) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025301) (lf 7305739412282139934768) (lf 134702591025301) (lf 134702591025301)) (lf 1826911) (lf 3539287)) (node (node (lf 118209782145171) (lf 666609718919331852) (lf 118209782145171) (lf 118209782145171)) (lf 1564843) (lf 7047274569) (lf 954870334929666092)) (node (node (lf 1026915284114751620) (lf 1130531064315183192) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1630403) (lf 139104664461493) (lf 14227767312))) (node (node (node (lf 11074084997) (lf 1135002771931070510) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221927) (lf 6789140486433576091660) (lf 131403519221927) (lf 131403519221927)) (lf 8191327264458147414166) (lf 3440927)) (node (node (lf 9961448981879765196810) (lf 16912449608) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93696104703966975552176150) (lf 9076861052532334362712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 942183) (lf 3178857)) (node (node (lf 1261038683465875464) (lf 1130522263658627092) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 8389107757) (lf 16980484331) (lf 13086851144)) (node (node (lf 3288653861) (lf 6124949611188743929864) (lf 3288653861) (lf 3288653861)) (lf 15503909063) (lf 140204310192311) (lf 105563585773596))) (node (node (node (lf 9597689991) (lf 98962489573428) (lf 9597689991) (lf 9597689991)) (node (lf 4362477613) (lf 6125057704176870785044) (lf 4362477613) (lf 4362477613)) (lf 1777878) (lf 3457327)) (node (node (lf 1225005488064806920) (lf 14227865684) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 135801968320663) (lf 7315693637) (lf 3228023)) (node (node (lf 10478164998020038606860) (lf 1130534359494672422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8523358271) (lf 17114718439) (lf 1597536)) (node (node (lf 7046897713) (lf 6493929528659879837704) (lf 7046897713) (lf 7046897713)) (lf 42336231399437) (lf 1139548161054703804) (lf 783713203023888414))) (node (node (node (lf 9195012228) (lf 954863183003811894) (lf 9195012228) (lf 9195012228)) (node (lf 12282388627) (lf 9002758795676143108132) (lf 12282388627) (lf 12282388627)) (lf 1728715) (lf 3227973)) (node (node (lf 117108525670533) (lf 1130481580922486792) (lf 117108525670533) (lf 117108525670533)) (lf 105565532897460) (lf 7047274567) (lf 878296495806578716)) (node (node (lf 1573022) (lf 1130534360702631992) (lf 1573022) (lf 1573022)) (lf 17114325151) (lf 130857723297968) (lf 1144008871808172048)) (node (node (lf 59926672416781) (lf 8707610875103090622472) (lf 59926672416781) (lf 59926672416781)) (lf 1071978770662473870) (lf 3187075) (lf 1144001175227203614)))) (node (node (node (node (lf 1335435) (lf 1144008871808598060) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 8560262102494514708488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8117540287063797563540) (lf 3375385)) (node (node (lf 95118293049483) (lf 138551351017536) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 9076861030542101807152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6376054815) (lf 3318163)) (node (node (lf 118209782145159) (lf 1130504670935449612) (lf 118209782145159) (lf 118209782145159)) (lf 1400987) (lf 16040960235) (lf 13087653934)) (node (node (lf 3691372583) (lf 1130533264412213352) (lf 3691372583) (lf 3691372583)) (lf 46734412161093) (lf 1135041812513849524) (lf 138546787385360))) (node (node (node (lf 11074183301) (lf 116559910174766) (lf 11074183301) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 9002839847275296391180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9076798001593970114710) (lf 3211559)) (node (node (lf 11745222795) (lf 116554675683404) (lf 11745222795) (lf 11745222795)) (lf 135802102669491) (lf 1990885) (lf 3244397)) (node (node (lf 237595) (lf 1130504671606538262) (lf 237595) (lf 237595)) (lf 12953559197) (lf 16980484269) (lf 116553870311459)) (node (node (lf 3825606695) (lf 8559919828922833928200) (lf 3825606695) (lf 3825606695)) (lf 57729259987013) (lf 1144050111280234678) (lf 85768350040092))) (node (node (node (lf 10134610055) (lf 963869282746941492) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 9002839851673342902292) (lf 106114751783085) (lf 106114751783085)) (lf 778315) (lf 3424567)) (node (node (lf 12013707411) (lf 9372081013107238862932) (lf 12013707411) (lf 12013707411)) (lf 9076653868811560468630) (lf 16443580645) (lf 3219847)) (node (node (lf 1302559) (lf 1130511270421233712) (lf 1302559) (lf 1302559)) (lf 4228243487) (lf 17114718383) (lf 17046986878)) (node (node (lf 10920940896786848202788) (lf 6125057697579801018376) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 12249124504285601153036) (lf 2089087) (lf 864777996316704798))) (node (node (node (lf 1122436) (lf 1135007169977778230) (lf 1122436) (lf 1122436)) (node (lf 64324987297813) (lf 9002803831672416895012) (lf 64324987297813) (lf 64324987297813)) (lf 1810525) (lf 3211591)) (node (node (lf 954862087519248530) (lf 1130494775062216712) (lf 954862087519248530) (lf 954862087519248530)) (lf 499755) (lf 6912794663) (lf 10469531676)) (node (node (lf 1351843) (lf 1130522266879852612) (lf 1351843) (lf 1351843)) (lf 106115691389105) (lf 16443662515) (lf 98962489376784)) (node (node (lf 90673421238059478307651596) (lf 8560081958509419560968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14430134419) (lf 3318163) (lf 95669054717996))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864785692898099244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 7231952413996934955016) (lf 130303739125925) (lf 130303739125925)) (lf 102762089264516544363790356) (lf 3391755)) (node (node (lf 11476787339) (lf 12885491776) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 8560081975002093977638) (lf 101716973740181) (lf 101716973740181)) (lf 6241820701) (lf 3457357)) (node (node (lf 3691241495) (lf 1130522262853320712) (lf 3691241495) (lf 3691241495)) (lf 94905178124558540946620442) (lf 16577847527) (lf 1144021518340046878)) (node (node (lf 3557138469) (lf 1130538759554515012) (lf 3557138469) (lf 3557138469)) (lf 12953526449) (lf 13724936101522781798484) (lf 105559559241744))) (node (node (node (lf 872488965) (lf 819750796135940142) (lf 872488965) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 6789041407241773760524) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 48934106488855) (lf 3391773)) (node (node (lf 94568470126730) (lf 1135023662652096584) (lf 94568470126730) (lf 94568470126730)) (node (lf 65424767508519) (lf 9076861034940148318264) (lf 65424767508519) (lf 65424767508519)) (lf 2089183) (lf 3490145)) (node (node (lf 5972877333) (lf 1130538755796418572) (lf 5972877333) (lf 5972877333)) (lf 4362575917) (lf 68726792478797) (lf 13087719478)) (node (node (lf 127005875364007) (lf 1130537662727225452) (lf 127005875364007) (lf 127005875364007)) (lf 116561454579844) (lf 69826975031351) (lf 94568469331996))) (node (node (node (lf 2617319431) (lf 138550143057966) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 6789140487533087719438) (lf 1450033) (lf 1450033)) (lf 5973401673) (lf 3506473)) (node (node (lf 9346855575561) (lf 786508) (lf 9346855575561) (lf 9346855575561)) (lf 135802102669479) (lf 1990891) (lf 3285391)) (node (node (lf 1269907) (lf 1130500274633703462) (lf 1269907) (lf 1269907)) (lf 12684992669) (lf 1648386740300103782) (lf 14228676692)) (node (node (lf 7046750217) (lf 8559928836122088685576) (lf 7046750217) (lf 7046750217)) (lf 57730333745221) (lf 2072827) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 7305658333195195957270) (lf 1466419) (lf 1466419)) (lf 1810643) (lf 3408193)) (node (node (lf 3557007381) (lf 139652339056726) (lf 3557007381) (lf 3557007381)) (lf 4362543159) (lf 15906676901) (lf 107213926793232)) (node (node (lf 10671546511) (lf 1130534360165761072) (lf 10671546511) (lf 10671546511)) (lf 12953575583) (lf 1958125) (lf 85768349646864)) (node (node (lf 11611234443) (lf 9002749773083725561864) (lf 11611234443) (lf 11611234443)) (lf 1630351) (lf 1148555359906676926) (lf 10603823134)))) (node (node (node (node (lf 1335429) (lf 94564443062316) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 8707691939896383438856) (lf 103915460010125) (lf 103915460010125)) (lf 134704470319253) (lf 3375377)) (node (node (lf 24740152582155) (lf 116561118134336) (lf 24740152582155) (lf 24740152582155)) (node (lf 103916265447573) (lf 8707908129171172032550) (lf 103916265447573) (lf 103916265447573)) (lf 16980353237) (lf 3359063)) (node (node (lf 84023517546408279781031942) (lf 1130537656016338952) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1548443) (lf 16577781927) (lf 107213927022636)) (node (node (lf 125906229436549) (lf 1130534361642156102) (lf 125906229436549) (lf 125906229436549)) (lf 614467) (lf 139104664576213) (lf 138546787188752))) (node (node (node (lf 4630683653) (lf 105564793733166) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510375) (lf 7969660049559096819724) (lf 97318524510375) (lf 97318524510375)) (lf 119311441649815) (lf 3522845)) (node (node (lf 25840603766799) (lf 786504) (lf 25840603766799) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 9076861041537218084932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 876645) (lf 3195235)) (node (node (lf 3825377289) (lf 1130494775867523092) (lf 3825377289) (lf 3825377289)) (lf 4094074909) (lf 13429720636300764741676) (lf 12886237248)) (node (node (lf 1035923583015338118) (lf 1130538762373087342) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1630279) (lf 135805995245751) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 105565196386356) (lf 2617434119) (lf 2617434119)) (node (lf 4362477615) (lf 7969786151448175050766) (lf 4362477615) (lf 4362477615)) (lf 6510288969) (lf 3457325)) (node (node (lf 10035244958226898321416) (lf 17046683724) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 135801968418967) (lf 7315726437) (lf 3277173)) (node (node (lf 10478020865789331144716) (lf 1130522264866586662) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4362592311) (lf 1648386740300070958) (lf 1144031966183538774)) (node (node (lf 7046897701) (lf 6493920521460625080328) (lf 7046897701) (lf 7046897701)) (lf 1663051) (lf 2072701) (lf 139648446742556))) (node (node (node (lf 4899086345) (lf 100062001168438) (lf 4899086345) (lf 4899086345)) (node (lf 12282405043) (lf 6789149506826970382372) (lf 12282405043) (lf 12282405043)) (lf 1827027) (lf 3547567)) (node (node (lf 99516339626131) (lf 1144052852273938528) (lf 99516339626131) (lf 99516339626131)) (lf 466997) (lf 1892455) (lf 548880)) (node (node (lf 12886196380) (lf 1130512370469748792) (lf 12886196380) (lf 12886196380)) (lf 17114325175) (lf 1941737) (lf 10603446288)) (node (node (lf 8633859947400709554314) (lf 7305658325498614562824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13624729743) (lf 8523620417) (lf 9371909846634584522782)))) (node (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 9002893888271801679880) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311307415701) (lf 3490065)) (node (node (lf 42334217707533) (lf 9371909865326282195008) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 7969822198936891752496) (lf 134702322458773) (lf 134702322458773)) (lf 6510338135) (lf 3359067)) (node (node (lf 100615985488007) (lf 1130494775330652172) (lf 100615985488007) (lf 100615985488007)) (lf 2056383) (lf 1621353597059760200) (lf 11544059948)) (node (node (lf 1026919682161262724) (lf 1130533263338471512) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1663171) (lf 139104664330421) (lf 1144030862041055248))) (node (node (node (lf 10000375941) (lf 1144009971320029230) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 6494001588452941152268) (lf 96218744414351) (lf 96218744414351)) (lf 9076798002144061571222) (lf 3473695)) (node (node (lf 9961448981879765196806) (lf 17046683720) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104730989123407757334) (lf 9076861061328427384936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 106994141370981130044981282) (lf 3211625)) (node (node (lf 1261056277933637652) (lf 1130531059751780372) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 8389107741) (lf 15906726061) (lf 1597512)) (node (node (lf 3825524773) (lf 6493884492663606050824) (lf 3825524773) (lf 3825524773)) (lf 14430036103) (lf 135805189939383) (lf 10469572636))) (node (node (node (lf 10134560903) (lf 12080218164) (lf 10134560903) (lf 10134560903)) (node (lf 3288702993) (lf 6494001592850987663380) (lf 3288702993) (lf 3288702993)) (lf 1777876) (lf 3391797)) (node (node (lf 1225005488064790536) (lf 1144030862041153620) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 7010591510958326464662) (lf 7852564549) (lf 3252619)) (node (node (lf 10537312397) (lf 1130537658029604902) (lf 10537312397) (lf 10537312397)) (lf 4228309039) (lf 1958119) (lf 16912769148)) (node (node (lf 7046832137) (lf 6789077433839769534472) (lf 7046832137) (lf 7046832137)) (lf 59928551661581) (lf 1139548161054572732) (lf 810734800788160542))) (node (node (node (lf 9195012228) (lf 963870382258569270) (lf 9195012228) (lf 9195012228)) (node (lf 16308953267) (lf 6789194542823244169252) (lf 16308953267) (lf 16308953267)) (lf 2056403) (lf 3260741)) (node (node (lf 117110136348821) (lf 1130484879457419272) (lf 117110136348821) (lf 117110136348821)) (lf 12416630964) (lf 7047274535) (lf 878300893853155356)) (node (node (lf 1573020) (lf 1130537659237564472) (lf 1573020) (lf 1573020)) (lf 1581121) (lf 7986913395) (lf 95663954444304)) (node (node (lf 90671650296583557193433100) (lf 9002758780282980319240) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 5839167571) (lf 3195139) (lf 138549069316126)))) (node (node (node (node (lf 1597579) (lf 138550008840236) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 9002983960264349253640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9003002018649834406036) (lf 3408153)) (node (node (lf 95118293049477) (lf 139650862661696) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 7305793459875714990136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8523603999) (lf 3375457)) (node (node (lf 819742003734659206) (lf 1130512367516958732) (lf 819742003734659206) (lf 819742003734659206)) (lf 2056363) (lf 15906726059) (lf 107214463926324)) (node (node (lf 3154436103) (lf 1130534363923857512) (lf 3154436103) (lf 3154436103)) (lf 97926681115943860034904130) (lf 1103514964915290292) (lf 139646433230864))) (node (node (node (lf 13221666949) (lf 963865984212058158) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 8781623033578455236620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1777753) (lf 3227943)) (node (node (lf 96217938911367) (lf 14227767372) (lf 96217938911367) (lf 96217938911367)) (lf 105015777091751) (lf 1876163) (lf 3309933)) (node (node (lf 253979) (lf 1130511268676403222) (lf 253979) (lf 253979)) (lf 16980123837) (lf 139104127590573) (lf 6443073571)) (node (node (lf 3288653833) (lf 6124958618387998687240) (lf 3288653833) (lf 3288653833)) (lf 40136939708425) (lf 1112522164304265398) (lf 10469605404))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 9076770943156391444500) (lf 11879702701) (lf 11879702701)) (lf 1007711) (lf 3359035)) (node (node (lf 12013723795) (lf 14362083414) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 15638241477) (lf 3416479)) (node (node (lf 10551816850382935736334) (lf 1130512369932877872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 8523341871) (lf 1958063) (lf 17046683715)) (node (node (lf 10920940896786848186376) (lf 6493992579054663139336) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 1663175) (lf 8523800687) (lf 105563719991326))) (node (node (node (lf 1006739467) (lf 1144014369366736950) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 8560118002699601379364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510321749) (lf 3227975)) (node (node (lf 954862087049461892) (lf 1130500272620437512) (lf 954862087049461892) (lf 954862087049461892)) (lf 1007677) (lf 16040927463) (lf 13087506460)) (node (node (lf 1368227) (lf 1130531062973005892) (lf 1368227) (lf 1368227)) (lf 12953575609) (lf 16577880275) (lf 12080021520)) (node (node (lf 90673421238059478307602444) (lf 8707655911099364409352) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1744981) (lf 3326211) (lf 810742497369554988))))) (node (node (node (node (node (lf 1106053) (lf 105564659515436) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 7305739390291907379208) (lf 130303739125901) (lf 130303739125901)) (lf 102762974726248130400632852) (lf 3195149)) (node (node (lf 13624500363) (lf 1135012667535720512) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025331) (lf 9002803832771928522790) (lf 134702591025331) (lf 134702591025331)) (lf 8389369933) (lf 3490125)) (node (node (lf 5838725143) (lf 1130531058946473992) (lf 5838725143) (lf 5838725143)) (lf 1564861) (lf 16040911047) (lf 810742501865848876)) (node (node (lf 88255274414894044026257412) (lf 1130522267014070342) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 869299194305118384) (lf 13724936101522781667380) (lf 12885426192))) (node (node (node (lf 4630585349) (lf 100067235512366) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 7969633027961332547596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 65426780905495) (lf 3440925)) (node (node (lf 774704907278172292) (lf 117654187327560) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508503) (lf 7969885260326791331908) (lf 65424767508503) (lf 65424767508503)) (lf 1826975) (lf 3514795)) (node (node (lf 3825393673) (lf 1130512367651176462) (lf 3825393673) (lf 3825393673)) (lf 4362575901) (lf 68726792233005) (lf 105558217089088)) (node (node (lf 127005338427527) (lf 1108015261108060268) (lf 127005338427527) (lf 127005338427527)) (lf 125357547602052) (lf 13798700558169410289718) (lf 9371720694350722990108))) (node (node (node (lf 4764803079) (lf 139649654702126) (lf 4764803079) (lf 4764803079)) (node (lf 3288719405) (lf 6494001589552452780046) (lf 3288719405) (lf 3288719405)) (lf 53332287332425) (lf 3375405)) (node (node (lf 26939175854093) (lf 138546787385420) (lf 26939175854093) (lf 26939175854093)) (lf 135802102669463) (lf 1990851) (lf 3342703)) (node (node (lf 1269899) (lf 1130504672680280102) (lf 1269899) (lf 1269899)) (lf 16980091053) (lf 13503584176538450182190) (lf 1135023667417153620)) (node (node (lf 3288637449) (lf 8707502788712033533960) (lf 3288637449) (lf 3288637449)) (lf 48933166948361) (lf 2089211) (lf 10469769244))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 9076770944255903072278) (lf 3691421747) (lf 3691421747)) (lf 1810635) (lf 3440961)) (node (node (lf 5704491029) (lf 9372081014206750490710) (lf 5704491029) (lf 5704491029)) (lf 466999) (lf 16443547845) (lf 13086818320)) (node (node (lf 12819095695) (lf 1130537658700693552) (lf 12819095695) (lf 12819095695)) (lf 17114341567) (lf 1958121) (lf 10469212176)) (node (node (lf 15772000427) (lf 6494001586253917896712) (lf 15772000427) (lf 15772000427)) (lf 1826959) (lf 9408965512754617893054) (lf 116558836432926)))) (node (node (node (node (lf 1597573) (lf 11543347244) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 7305793433487435923464) (lf 130304812884133) (lf 130304812884133)) (lf 134705007239381) (lf 3408145)) (node (node (lf 24740152582149) (lf 963875879816708160) (lf 24740152582149) (lf 24740152582149)) (node (lf 101716973625493) (lf 9076861025044543668262) (lf 101716973625493) (lf 101716973625493)) (lf 14832803997) (lf 3408215)) (node (node (lf 100615985488019) (lf 1130538755527983112) (lf 100615985488019) (lf 100615985488019)) (lf 2056381) (lf 15503777959) (lf 94568939356204)) (node (node (lf 810742502000967812) (lf 1130537660177088582) (lf 810742502000967812) (lf 810742502000967812)) (lf 680003) (lf 139104664576181) (lf 6443073552))) (node (node (node (lf 9463472261) (lf 95663954657326) (lf 9463472261) (lf 9463472261)) (node (lf 105015240155303) (lf 8781316788803793485836) (lf 105015240155303) (lf 105015240155303)) (lf 135804250415255) (lf 3359007)) (node (node (lf 9961376916589078724614) (lf 138546787385416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93696104730989123407855654) (lf 8560262136579375169606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 942181) (lf 3309923)) (node (node (lf 5972860937) (lf 1130504671472320532) (lf 5972860937) (lf 5972860937)) (lf 8389107765) (lf 13429788191944845393964) (lf 12885450816)) (node (node (lf 1035927981061849222) (lf 1130538762775740532) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12027736542807803314182) (lf 140204310323415) (lf 819740900531290140))) (node (node (node (lf 4764917767) (lf 98962489540660) (lf 4764917767) (lf 4764917767)) (node (lf 3288719377) (lf 8560081961807954444302) (lf 3288719377) (lf 3288719377)) (lf 14564376788) (lf 3506477)) (node (node (lf 1224988445433233416) (lf 117661971955796) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 105015642742935) (lf 7852597349) (lf 3309941)) (node (node (lf 10478164980977407000588) (lf 1130531060959739942) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4362592303) (lf 17114718443) (lf 1335392)) (node (node (lf 7046733833) (lf 6789068426640514777096) (lf 7046733833) (lf 7046733833)) (lf 1925323) (lf 8389566573) (lf 774706003769131038))) (node (node (node (lf 4899086345) (lf 100062001201206) (lf 4899086345) (lf 4899086345)) (node (lf 12148170899) (lf 7969741127546529169444) (lf 12148170899) (lf 12148170899)) (lf 1827019) (lf 3178821)) (node (node (lf 117108525670547) (lf 139654889193596) (lf 117108525670547) (lf 117108525670547)) (lf 532537) (lf 7449944167) (lf 1597456)) (node (node (lf 1294492) (lf 1130531062167699512) (lf 1294492) (lf 1294492)) (lf 12819226783) (lf 1941681) (lf 94564442800144)) (node (node (lf 1417261) (lf 7969741112153366380552) (lf 1417261) (lf 1417261)) (lf 14966907023) (lf 8389402689) (lf 10603986974)))) (node (node (node (node (lf 1597575) (lf 11543511084) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 7969885227341442498568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 134704738771093) (lf 3522833)) (node (node (lf 42334217805837) (lf 12885688384) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 8560118009296671146032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8523620447) (lf 3391835)) (node (node (lf 118208171532423) (lf 792710508485935116) (lf 118208171532423) (lf 118208171532423)) (lf 1466539) (lf 15638249700) (lf 107214061240366)) (node (node (lf 8412526040113556504708) (lf 1130534362850115672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1728707) (lf 1135041812513980628) (lf 14362001424))) (node (node (node (lf 11074117765) (lf 11677564974) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 6789194529629104635916) (lf 131403384971407) (lf 131403384971407)) (lf 9076770979996205891734) (lf 3522847)) (node (node (lf 96217938911371) (lf 1144052852273938504) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 9076870070726705397868) (lf 101717107957927) (lf 101717107957927)) (lf 1892581) (lf 3309929)) (node (node (lf 1261056277933637640) (lf 1130538756333289492) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 12953559221) (lf 16980484325) (lf 138551552344136)) (node (node (lf 2617548809) (lf 6789032397843495747592) (lf 2617548809) (lf 2617548809)) (lf 1035945575395639430) (lf 1144050111280365782) (lf 954848888547278876))) (node (node (node (lf 11208302727) (lf 954862083492184116) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605713) (lf 7969786154746709934100) (lf 35737416605713) (lf 35737416605713)) (lf 778333) (lf 3424565)) (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 9076653869361651925158) (lf 7852564517) (lf 3449251)) (node (node (lf 14832345229) (lf 1130538757541249062) (lf 14832345229) (lf 14832345229)) (lf 4228309023) (lf 16040911023) (lf 16912449603)) (node (node (lf 7046897673) (lf 7305586267904576503816) (lf 7046897673) (lf 7046897673)) (lf 12249124504285601153092) (lf 1139548160517701820) (lf 98966650126366))) (node (node (node (lf 9195012228) (lf 9371909859828724056118) (lf 9195012228) (lf 9195012228)) (node (lf 8929043885775664726162) (lf 7969786163542802956324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056395) (lf 3293509)) (node (node (lf 810733704834072708) (lf 1130485978969063432) (lf 810733704834072708) (lf 810733704834072708)) (lf 12886417590) (lf 7449927751) (lf 89620667269148)) (node (node (lf 303139) (lf 1130538758749208632) (lf 303139) (lf 303139)) (lf 4362543153) (lf 16577896691) (lf 11677319184)) (node (node (lf 90673421238059478307651620) (lf 6789194527430081380360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14430150867) (lf 3219847) (lf 139648580960286)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8707908112678497615880) (lf 1433647) (lf 1433647)) (lf 9003002017000365523092) (lf 3424537)) (node (node (lf 774704907278172292) (lf 116553870311496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 8560172056890246201400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827031) (lf 3408225)) (node (node (lf 963870385950048390) (lf 972862741059141644) (lf 963870385950048390) (lf 963870385950048390)) (lf 2056347) (lf 16040943787) (lf 12080930868)) (node (node (lf 6912598055) (lf 1130537662458789992) (lf 6912598055) (lf 6912598055)) (lf 97926681079912863791333380) (lf 9298262528114529304756) (lf 16912449552))) (node (node (node (lf 13221798021) (lf 117659421818926) (lf 13221798021) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 9076861010750892507148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5973401685) (lf 3326247)) (node (node (lf 10671480967) (lf 117654187327564) (lf 10671480967) (lf 10671480967)) (lf 105015777091735) (lf 1925351) (lf 3162479)) (node (node (lf 221195) (lf 1130522263792844822) (lf 221195) (lf 221195)) (lf 12685058221) (lf 1135037413930598572) (lf 622659)) (node (node (lf 7046832167) (lf 6493893499862860808200) (lf 7046832167) (lf 7046832167)) (lf 57730333745223) (lf 1144050110474928310) (lf 1134992876326453276))) (node (node (node (lf 11208417415) (lf 12080382004) (lf 11208417415) (lf 11208417415)) (node (lf 12953460911) (lf 9076861015148939018260) (lf 12953460911) (lf 12953460911)) (lf 680011) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 1135024762163822678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558581) (lf 15638241445) (lf 3473789)) (node (node (lf 10551960965571011592206) (lf 1130522265537675312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8523341855) (lf 17114718443) (lf 17047249022)) (node (node (lf 1400875) (lf 6789140484234552836104) (lf 1400875) (lf 1400875)) (lf 1958091) (lf 1148555360443678942) (lf 10603790366))) (node (node (node (lf 80396297311661228071944203) (lf 138550679928886) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93091568025198314593337364) (lf 9076861023945032040484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321741) (lf 3293511)) (node (node (lf 954862087519248516) (lf 1130504670667014152) (lf 954862087519248516) (lf 954862087519248516)) (lf 516147) (lf 16577798375) (lf 107212987498526)) (node (node (lf 1400995) (lf 1130533261996294212) (lf 1400995) (lf 1400995)) (lf 12953575601) (lf 16577880243) (lf 100060390408208)) (node (node (lf 97318390292645) (lf 8781442887394336833544) (lf 97318390292645) (lf 97318390292645)) (lf 64327403610181) (lf 3449251) (lf 98967589650476))))))
set_option maxRecDepth 524288 in
private def p16687 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20a059c361070d000e05a800301652b4e35a8514957f129c0b44083810607b2370cad30a291b760aa83fd01f51b6e26a83a08daf129c1b581688d9313fc28b467989e619e2358c4a902d11abe28383b68d5714240d646a78a5a1522352c50f076d1a6e1988abe8c73016c31c469987162c8a34bc5c515f9054609d815082bb04f40ae4163827a058a2e8c5c10ba1061e0bb818682a704ec0a9414d827605320a7c13b029d0e761c4839c8d2b0b7c3554161827a05820afc13d02bd06860bc81a087630e2c1d8466d878a2c9231bc66d0c6d18b6336862c8c2f19b430b46878d4e1a92331c6a70d0d13de33184f68c17198c30540058d36001233fc69b0cfd1a1636486848c871b2432146138d92184a32bc6d70cad17f636e85fc8bf31b742fc407f8dba01fa341c6dd0d05197e370865e8cb31b8432c46078db6181a25ac6b10969198635784b488c31a64230465f8d2a11822fec69708c10c1633083048bf3197c18240058bf2001227bc5fd0009012e02584f688470f042114b078b8e2c6257dc051160d2bde02f8af6828f01840a34af180ba2bc206fc14501bd07b60bf81ec8bbf171c2ef45e38b8e178a0d6c17d035906ae0be81aa82b305040ac419782f6065a0cac17b032906460bd8190832705ec0c941a982fa06a21d2c391074914862e585208bab17142ea45d38b8a174a1dbc393076d09de0c08276831f05ec0c74169828605a22ecc5c50bb10e9e1c883a687470e441d142d380be0b4a302c05f0c092bce02e8af295d30db457d40a98b8e02a20d8c063036108761c88ae8842f085c185821c816301f40584b25805a2c925a2c15b02e52d0e2718b32958f0da4563463f8cc618fa5a0c36f02e52b8e15b832085a705f41698ae2820711cc21d40af820602ba0d7c17d035e06b415b822c8d8705f436146898dba1a22592c38909a22c92312c62506f110961c5842487430e241d04b2f86860c82595c17d1655109621283b095b305f41628ad896570b0c56c46d596561a22361c50d165d081e10383208817102c23c43ef87de11e235cc6db0d71162626a84030b1114b636a86c283e707cc26983d50a5900f626e803c882b1294565403d882a00f232ec6e10cba0c1259ccb3909ed2cfe0be8ad8967b105c22a4b3b806201ca59cc0b10c1219f259bc47308de10c259ac02f00e92cce1c88039074d2cc614984170b390a1616382f68403087c2a4416d870a08040aa816d05f20bdc1b5828d050a0c82296c5190a592bce1188af28db3127c23c44f789ee0eba211c04708450b462bd832085970b2c16883208d5b1b6c35684b48cef05f40d745fb8bf619da368c6d90da1151628c8544840300d40aa80830402027a597c2c5035d2cb61c48027074100f61c8803c8873185431843a9804e10e201ec03d075118162818af680ff181403f4b2b8dba1a7c2554423871613e421183b08cf319e43374b2996021aca21cc38909aa0ffc1d04437886e11b421c4b2787ee10d2592c40107412c8e27c842707612c8602a8076963f136c28b4b1d80662c6e02c80768c131b5430442a18016001c08e429d85420c2414e4ad980c62b6258cc4a50ab2177a2b1c3710ac52c5e01780730022028a2d0c17b006e063a2cdc5a10976166a36fc6df0c9b1b243264b1583c208a2160c2c105760c82589c0950f7519e636c8679075d2c4604080c28b7f020405145bb8b7613042df45ff86c617fa32dc6d70cb52c3e10a821d03ca0282586c08101411b2e36d86ca961705fc0f28020961300542644b0789f60ebe1c583ae8d9b0e2c02883b08d8b1b143664b0584da0c82581c17d0a121322345c6d70d1515f626485c90afa11e21cfc389073d2c0636c86788af317242bc847895ff078c04280c295fb16542ea45e581b203e2054c4a906e61792052c0a5001202a257dc5c7094216cc2f14591827a0d5c08281608b1b16442c684c88bff078c12d82408bef171c1b385e48baf17fc31945778b8a17542eb857709c2132207fc25f0ae503ee07d800b01fd01ee0bd803309d20a440ca407980f6001c03c45f5800a17dc2fa4af98d42187e36b861e95ef05f457b41478726051a57bc2c3035d2bd61b685e095e705f428181ac845f0b4c1174af1810a08d40614aef84ea0c82576c26d05ad2bae55c87bd012a1e92367c0d9023d179e2e385e687570e441d546bf8db21afa2fdc5fb0d9d2ba6275803f074d2b9634d86768c73059408e8019018516f636d8638845f15dc2de4147885a0eda044c147011108b6117822d06412b7e1f28ae48c5f2b7c3174ae78b8e1792572c3e304812b8e28681ae95c303041204adf8dc21a7256ec0f301de00822b1c5c7094a158c2f241b182fa143c0d846bb8daa1aea56dc5c50bad19c636d867095b3143c0d7468d8dc21a32348c6150d3d192636e86488bff17fc3484ad786722b3256ac6570dae189a2f0c5c70bc12b4e33886db0d692b460f1823c959f05fc0c08320959b078c10c46ab869a1aaa300c0ab0c02184c06846258cca185636e86248c07180c30a46558dba1952565c395072e11e2564c28315892b1e1368ac583c60cfc1904ac38276122c0a846ab84ce0ac22f9c5f30d5612d2329c6c90ca51946370865095831b84317462b8c0618aa55fc13b0122054c55ec0d11577189436e860e95732ae440780930ee12ae604880970f21) (ReplayFast.packedGroup 6 0x16ae2d584c8970b28840b94b7f8a4e2dfa5b7c0ad16dd2c6601b8b189707122c5a74b8180d604da5bfc09503f5198e0fd83db0cc6193a5bec33f04ba062c5bdc1e304292d8604a8b50949315442ab84c889730d6c25c49c587962922057c4ef1389011e02380ae93a3126c5b0413f865a274203fc13f00fd2d7e1988b5e87530f1c1d443ed805a0fb2243c333090d08be217822e8d33013c34c4b75894e2dd215ac4e505692d262488b488d4b018c3524b5f89122d7a312c4890c4a2d7a079c0f302b12de6192825706f12dde2428b4e8d6312243584b7586de03040b449218ab602a248fc921123e11e236bc1190dad01360b1804d01a52dce24d810702c12dc625483730bc528862ac80a8810308f4120808114412dbe082815c8d63024c0a942ff86e61ac215ac0370422065a159c2b505fe0aca2a3c5190a8d292626886e1075127162668514937b26f44e281d5038a291a4e2ca4f037a29224dec9bd137e06fc4e24a439486291c0db89be9613005c5844adf89a20e7a273c03709cd17ee56f820c8b1317ec2c444e789ca08440c9441389ce104a5b6c0470cde2c0405740a7806a029a3c3c7990f4217b43c3420d80c608325b5c64d0cd10f4e1e9865e848700ec121453f960210845b4441388260e8a262c4c50a7d2da602383b096cf146c5814b658312084a5b1c4bf0a7d2b960a0814302dd1af635e8ae5073d2d86083815e8d2f12341a1869696bf025c0a94b5d872e0e4c21946678cb6199a5adc48313a12d660888117004110de24b85c30276120c2fe4295886e10ec1fb845484870a541214b5783d209025aac5370a6613225a9c58f0b2613225a8c25500d60352354c4c1096e167230bc483169d10d630b86a885f701bc06a41fd88e611bc21a41f983fa0bec0fc4103893e040c1f94b4f866202440a94b498692175221fc3f5087e101a54dc49115352ce619282491671090e2748196847f090c189823e967307840fd4b2f8ab60dc45734b258a1a06aa563c3fb01bd2ade19e8ada956b01740d44ab3894217da558c3d101112ab632e864703ed2a9625285f6832313940c845d189d213942ec44878a4e121c2e84a9b86922b6a547c5390a6a132253fc65b0c650e9e27383a694d314240d54a65836e2a1252fc21309ca0652528c3f7086528fe2f488ac9443017401049d78a762b6a2bcc5790b392746072815093530c4c10a4409881211e24d3c2670cb9187630e83d88db715a4099461d8d0a18a2303c4e9032115a630a861c8a9b00ec0c7454b89be0642275c191031e12dc00381ac89730254056824b02c612c6068804d8c2618d2021c043009a014402789d0809b010c4f6804d13ad010e0218045008e29921f7c59d0b2e09b459743ed88061b6a11cc05d0471026601b8192804b02640128ab4807f13ac01f43af870a05ca012c025151e01e40e28a20804b01e451083af156a0fb4552860514d22d3c1d78ab507da2a940128a9b00f228840d781c714fd06be01d81ae87db01e4510802503a22a6a1d7c079144200940ea8a9a875700ec27482950329082601c83a483ff07b41904025804a142403c8a211352269c11981ad035600440038569156a075c0e78aa514fe0af415b8209064207fc28f81ec86f7131425c859c81b3036414780fc807f00fc1d542bf86760562146c3ed07dd06be26f8177851e06520b6c54b09621532057c3bd075d00f613682d8804b2adc01e8024813302642b88a9a813301e451081bd038e2a3c53f850300d3137c28b403d807a2ad403c8a2100d22a6c0de81d1038e2a3c5528a7f0c0a00ec5a78a6880d32c9401ec00700f228840e281d703aa073c5478aa5153629fc01f803b006e2ab452f8a3f079200f4558804700d229a416181a9043e08c4528807d018a2ce2034c0790242288201ec0791442075c55281c5151e2cac0908a68804b2adc0b68a3f004a01e40388a20804b01e451080251352269c034806b01322ad415f8a7f02ee06dc0e381cb151e2a6c552850315e618145288a6900fa04840948a5f156600f41c28aad05f20e2414681af00c62ac4025867b0cfa17d430480ae857f01e451089a9134e137c0ca8193067e181c534837b151e07040de8aa5153607fc15f437b80be2b1a15fc60714d226a44d3828306420dec15f82f68c0f01e4510812702422a941478a5e813301e4510806b004a26a44d381c503ae07540e78a8f154a2a6c53f8b490026018c02f805d156229a4528812100fa012c52f867b051e181c0c780f703de052404c4b49841206bc25b819503260a0c0ff822d06420af40d4420984120a2c0c7420d8a1e06b20b6c0791442083453f81cf036e071c0e58ab5151e2a6c552860514d201e451089a9134e04840b68a5e841b01e45108b51154a083454781c5037a2d225a8c079144207440eb8b4995362ad41058b48841b01e451089a9134e08345a88a9a841b083410581930b4212dc25c8283035e08b400881ab03da0af41904b5183aa2ad426f8605032a29a41478b4f8242297a106c28b04192d362748194969713f428b4b4989be064a36cc3f70db12d1e0198b20841b08340c74ac78a06137c33b81ad032a2b1c0c94b258ae22ad2591c05716692c66105819295fb00cc0c746ab80a6147601980728823014c03a423984721aaa205c411081510960278424845f143411740b58a3a)) (q (ReplayFast.packedGroup 6 0x62e12782550ff1017602e82a9031515862918a9a8317062c0ba455f8abe15824d4c56902710546242815090d32cd40178bca8a6314c453c8a6513f514c629881c5039e29aa193c485064e0546073815080a7014c02b823a85130c5c1448214907317145b880a9095214145d8482585de225a3e9c36b02e51ea606289f6842308440ac472b86c60e1a0f3c9a9070d062e02e88250316079a103c5c5067e147c10a846b052217620c5c36315ca081c0b7825b06c60bc45e489fd0a12062a0f3c825070a079a103c5c5067e12445a48a9b05260a1c10381588e530a4c0ac4555867e0a0c394453193ba06e44f341e7904a0bc402e833f0a761a5c3e98a9b0ba614c40b785810b1e0a440bf81e7042e2c3c017800f000e13243958555035214ec10b808b156e11ec233846308ca2a6c138850109fe01ac22a83f3086202ac067860f0d121ea4127886913fe276450147a990721ea441e80e7087d14c619f85310ba52d961b1825b070d2c0e19f81891785298e46980e70f8d03e659d8031002603e24ecc5dd10f92096130833f104a0d941c3482580ba1fa6154816e8ac315845a947d3867e164c29e85d28bc300440d442718a7615ca02ec05d04e20d8c5a0436d866a1ac21a5c1d103aa06f4544427180ba09c41b3837302e509c65d4889700ba0df402e8361069606c40cc836d035629a45928ab503520a14281805f06c20d9413888250fb202b42f042718fa6178405681030fe61fa403582708fa72f543e945e1849e2e921a5c05d06ca0d842f088250fb221f412780ad093a0d2c035804c8bc30db402e8365062217845ee87d305ce01ac0828a63176a27a22f0c19b10810db61bf805c84e3169408489d880bb09c40b9836d178a01722a8c47102d10db612e805c84e301745e88bcf04e205042a884c30a1a14240d3825b03c62d942f085ff02fa02ec035836d121e242c2ee88ea86db09bc5d0836c8aa30bc433b801702fa096c0f18551172509c60b7816b00ba096c5e88bcf05e2062c2848bc88317050c0f18af7171a19dc5c98169002e062c13884710a36147a138c27116052f4602e825b0aba2b425e7c05d04b62f8a0c5c00700220cfc0c580a104252d9619f8b64959309b416a49fd83c62f3a02ecba917a201744fe889714830bc40d48ab500be2f5c5208840949f01ac08289d29483093c43c8ac90fde041452049fd975227f444b4a4780d62104564824f03361f6c0298a4680ab01ac02a87da93fb0174178887917a201ac420886980f21f6e127819b13cd1cae2a980a88e530814190410f9402173c4fe405d97a22ea45f2886917b61f6c0b9805d04da1ca439581ad0a1a043c16c47db9056093c0d581a9156a140c02f8a4f015a2afc3ed486997522f945f3886902e609b416a87290e562f4a5f3cba917ca20ac5e8819b17bb093c5ee4be597a22f8e19f838697c3256447f81d3120d2f5603582e7020a2752527c9bf149e292a4acc8fd12b2075c4b0405d80ba2f525edc05717b52e964df8ba5149f075c5274bdf92b225140e088fc977b2bfc588821880ab01545de4bdd85ce2a025edc33f16762cd40398189052e0c5c1094bd184c22f42310c6130c412f66286805d0359272602980730012030a36dc3350db62b0a4e3c9c90b9e271a5dac33f00aa2ed40394bd3822a043e0878bd302e92ed60c48bb497af06a455a8bd580be2afa5e9c143067e2f4c58580210642026c23b816501112f4e19f818901e20a5a5e8cba9112d2d965b28072979f030411d4bcd80b62bfa5b2cb3516c915465be85510aae2924138c5c904e1293651c89f9018a29325e5c01101412f2606085fe97530dd45d44bc784ba2f160f1852e96fb14e45be452f86de14ba5e1c09d04250ace31a80ad0ca60892115c22b0606089411380ab0bba0acc0b4422b855a0abc08085dd02d202ac1154bc1820a0ac25d4cba911d12efe22588d2970f123c5c34bbd80a62afa5d4c5eb17512eee24e85909773017c0814bb7800e06a25dac031052d2ece42187f116de21ea5d5cbab10f50a7e18b829e95c31f3c45d87f88a630a4410a452f8aba2b82256c531095a14ba5b5c843103207840b18a210fe111765bc8b6b16710aa629d8a9a82c72b0405682a908ba058a5d8cacb0aed2ebe41c819b10e52eb619386b09757066c421429d83060a722d8c1810b612e662e581e706410aa609e8ac10ca20aa432e48bb893a22ea327c0d10c07180c3274b97817e2e62562c35b02c509be0a2826f158902f605e8b9697532e144754ba785ce066c5d2ca4b156a2a025d1c64d0c5116fe58880070b7d2e8604e8020973f12942ac8ae6973b017c0d64b9b81da03c401042b382020aca5ccc0b900412e5e05b80208b1316241f64b9585320a6c01d81928b6309bc0104271867e2b14567827109910aa611282a902b916ae2d885aa972708f45c682409723210440b88c503c22dfa5c7c25104ae1fe25c6c05d0ced2e2e1388320917702b40b147c18f821ac445d4ac9908202b43f7451f867e2e2a1b8c0ab02022afa142c057035108de11b828486db078c19f8ae51592084a142c5c705ee05d40b9826d06da0d042548b7101520c84142851f02d2021604281ec846f0dc42e382f702ea05cc136834109522dc40548321050a08da5c5c21517130a0c19045e789520dcc2f34b8781ea056211bc23702d1) (ReplayFast.packedGroup 6 0x28dc3d48a4a80ab062c04f823115362d242c781410686171402a80d102e60dbc02e85930d2e02f41f78491046e0a4c0ac808b03be2094142852316ea040440b82af064a07ec32582878c3e2e020c5c0d1112d02f6068809f04620bdc02e805502e60d0c5a4858f153605042e2836f159e124406084a70aba2b2c5aa818b02b215bc05e418b813207a40c54237813e0344118882500ba0a1454d86970531062e18b83110ade062a118c0d102e902660aa809883d3004400380a2834f12741af816081e30d0c2ca848d0bb1034602a856300aa0d8c04f834304be0e1c178869700ba069c0b580a501a203c403589b501f2298c51441a7813e0d0c2e28ae5159e015402e816f09222a6c5a485370a66163c149828702b20c8458b81e90146003c00382a116a629240d382310fe6293c43e423180ba027c1a1849116920a4c0ac8b17052201ac4ff85dd14061b0c27f8530845b050c1b482c30462154411640ed921a173c484409f813e05cc02a89210169027e04f825f00a9027e02e80ed013e0bc4572823701da027c17880b4813f01542b1809f01690ace06082b2850b096412a8804813f01542b1806b013e05ac078805d050a205a159c55d047d0a1647588790fde2eec31a8613056603520d3c255102d027e076837d00aa05bc1fd88e901da0e041be8ae501e2017440b80d100d6027c19081df0666069c3e385cf053a2e0a0d3c4871189027e04f88fc81e3095430640ed81da158c02a40ed850a02d205ec41501e203b405e8b57047e069c010441582fe05f411e43cf879e1b6204fc09f12310fee18b805f81822dd40c5805f04750a1602a83370e5509b62e48b8a8317090411d85090ced03462588816816b1054474409f966a00bc008809e80ab0fec2e28343031601540a08173016a0dcc054cacf015102d60c5817307f601540a0805d06861714068828504da0dac190849106862a6c5a480b50e510a16420860d154a062c1fd805509220d0c06882dd15362d24291829302b2022c22e8896815312440a08a9b1072146c054418b87f60d0c2e280d100ba0df4572818b09222a6c5a48293050e19140ac418b80ba03441fd884100d6205c34b838505e2062c0528285096302445894285936a0a1407c8a351452066c5d780e70f5d0fee1fd8a2111d201541fd816b082b23ac2f5889687f70174068817303160e141be82f1102e2104520887900d6066c52387db166a28d4159c09511890156068805d02de05d417883850316205c1b288410f8e21e45eb809100d6066c02a8a35166a279a14bc3f704572d0c20f418387f611e209ac6330c3e04d204cc18301320a5a0c1c29709d20a6a068c0d1170a08ac0c1805d01a208a454d8697104a0a662b78299055f2efc456429988aa2a52115c8eb045617ac474422b81a2225a114cb8f055e20aa068c1830682050406885c509222d241148367159e171420a855e8453060c1a0816b1082034454d805d102e08ac3f7836114f2194431a861306fe02b4125864d012a01ac066416395822742068ca6b01a2060c0b587ee81a3060c1a0816b01a218341148163027a017414c826504da21040f08a790ca20acc31885c1066617e214cc29909ca2e52114c18302d61fbc42080ad030605ac53c860d01a21b7c11484b1015a22ec0ae865111da0404136806b15922e8416c850d035a015c4e34229908202b40c1834102d629e430681e101a2017436f831106c20a645ca865109be18d432982290a820dfc2b946df84962102068ca6b030603440b5860d012a1f8c068860d012a21040b1818302d629e405684b111762322258c6350c2612c2328c8bb16de21f2258c06b01a5058e420805d0496205a068ca6b01a2091402e8183108216040b58163096207842438650896329e43f884b111d9194653c88c90fc612c645d80ad09610ace3f88bb317560aca0b1ca790f9e206c05684b115c103460c18841068205ac5d2838706c223a402e881706661fbc02e8a79102e078412580ad02c60342326c86f0fc602b45d34645816a0c82320c38706ca05ba157c251049620120c1c18302e90a765d181fa83071b7c0c183430ba605bc1b2822b8ade0e1a0c1c1830f8d07d61ba8174830705d4420833702761b7c02e822b10322994198824b03c2060c13281f516ee20640f0824b06aa19742e18b6b11d907d619886230c8e053414e81f483070cc414c829b03060384157422b90820cdc09d86df0b820cd43068091049607845c186230c5219340fa818305320994188826d0cba0d541ad822b0fb10abe5d4814c845704ec2e08335045602440f08b830c4618a432681f503060a64132865d173e2a92115c05d100201ac17383550336191413286410cb20abc2d18b710456206a320c3350c46190456181d9053b038414e422b86aa194432c84a70455191619a82990536060c07081d9158618ac32246df8f8e1b7c2ca805d102e1f04314861301222d425bbc26d10f51b7e5bb87c6890f0ccc24386df16fd2dde420860d049601744748331170618a43268b90954b0d541ae887c82c72b040b188bb10f91f061988b770f81157e2af8aa48c1b017440b40d18c1a03425d4cba303e92e961b38386974309b45648bd905b129e61ad835d0fe529ae1b38b9e94cb206404887c8839b27a44ed81cd13e127f623a8469083527660f0864d03e9))) (q (q (ReplayFast.packedGroup 6 0x2c7402c4049809212c2031c3ab1481012602483cb03aa144c0eb81c5043a25ec4ad896b129215bc52582cd041a2cfc352897f130a260c10f8233054610842ba89810b4e146435386d280c325fc2b7895a80b3012410e8900809305ec2e485cb07260124264850709da11c42348477063e15f44ac84b1079213441c48b1d11f6243c48583e511e6088c02c81bf11f901660bc856f121214642a486c10d5a15d448681c3059a23fa024c4b1078a0f24020c4e909ca13441c483e500920104030806300b223dc47d89051212243447984f507c6242c28c822300fa292c487407d82f215d415584b50c7e0682024c4b707ca13a427284d107120e64187846908ea0edc1f180df006600ec01b818d120a242448688f3121623d420f815911e2051c21584ef0a32100c1ea807d11ee243c3db88510e7601242ba80e30969037e25b83e509ca0e641c9831d08ee0c3c238831502f601dc482814702d21824044817302de037c0c782610431182625b83e5028e0c54238816909d211a423a816f02aa107c22a44b1830e01c4216cb1d120d061e0bd84df096102c6525831506320b6c1f283e31496250418c8121126a0a3c0c3404594962684166899f0aea13541c4839900c2051c2168b2b0d5e13b41f2894f133a24a40bc804504461b3c15181a10c7618f435686090a32266c2738923018a02c2367c46908ea1b3c20f844e94df07044a74a11942225ba4acc5cb0b920e4c4ac4525921a10641ff88a28003149400086ac94cb10bc531c5c90b8e14342db4a4f80760362525c5c90b8e292a526c3bb07d9292e285842b0b6d291e26883c916590b362e485c505220b32520c12f12690a961c382a48963172c2e48393096128de1ea839e942f0f8c4854a11824e2502503c3c3079225e2502c127120d0a9615285c50b8e21ac43f85eb1101280e4878991077a26124ffc8fb12960ef44a4498793fe24144c383bd12f527fe4ff8901078225e24ffc3b9078e240a4fdc3fd089d27be4b68051128d27b64c4897d077a241a366c4d1099e260a02bc0570a391af614785a089af1a941ee86d8826b04142c882e10269061e59f820d0a9a0da42ff82f905b100ae01584d7030d064e01b820b032612dc5ce418b8522062a27dc4fb0d9907ce1ea80290d7a07ca4f5c9ed077227aa0f3c33903cd27a60a789d18d2212aa4e3c33d0ba51b5623e84950daa10fa4e1c4830ecd08460a0855508d20842138c26104e110561968b5a81031054040462586621892262c825098920a61ab835f10510d361a9834f069a20a23f6c497093212543f6435186a22dca4d3c0ad15891cae24f843288db11b439549598a1e1322467c44d1169032e52688cf1386032c5134921940a0eec5034919953e0ef4550433f815e2ca40234211867e0a3c1084839942220e450d48cf818e03244dc411594d206b41b58115157d22ee00c800b0145176624885d890fb21f44ac434186822e1a3c5c44d0f15222e036813690fb2f840e881d512dd0d2e1cb84c7098616e4218429f86960a7a2d8c5b115560ef455748398776285a2d8c3c307922a9a06fc341173616c406f482b890611fc23e87b685130cfc14444c594ee2a0c0db89f886970d2c26281bf03a627a2262c34b13e206ec50544bb89761312412c82513de06cc4f04825838e06f4537416382c61a72400c4b716c51efe240848308fe1efa207c009000e030a204c40f0811138e444880716be1eca1d1c61516bd0a2e27183a2839b18bc0b041cb85162e220dcc1cb104a20040dc81cf039920960e581d703860732400c9df038a29b20e5c801104a06d40e581cc904b2a240db8a0a900329f453881c113c50a7e14f8a81150a075c4f3429f853e27ec0e189f6853f07140e08a96806b137c26d8b0f042e085401a829e8fe7112422688a28fcf137c36447db890211fc44547c188921f9a3d4c4491119037e0ac802108ca037a395c47307e501be03787da8e53110c22488ce8dbf110c448415d86b604f40ae46db898e12f42ce4221891a16342ea415d9582196432e815d04420ab22c9c2670bf10ade19082b7047515fe0a0849117610dce1ab8592859b13a42cc42cb95e20b2a054c3730282171c1a480a881bb0b3406e42c3869a0b0a2bdc57b0b3909de2508ae681bb03742bf82768217099c1ab810a8d87123456d44af820a12ba079c48f068a02740794695815a0132333c35d117519462518b268c9b181c0c885d28c9716840c78033136d03ae1b780ea8c8b04645ba460d891e1b622bec50b0af9164e319865b0b2517e60f0832b0bf1164e13382e117810b7e170827e85870b7c16142b185c20ac21aac355134d163e56a813e850b0cb40728285027d162e29d81fb0ba5161e00c800b014109f6170827c8abf0fa42b9455186ca0bd41c34501805e028227bcad5029912c628084c8895f0d5c32c8ac1055a05740cc80ab047503ae32c865d03be2dd406081010476066415640e381c603ac27b448b8c262d42243c03708bb137c0ca43fb81ca1b6a192c4df042d0b0e16186948623122c09f42c38cce0de2150c03101ed0a6625b859880bf078c1b7805e850b189c32b827c802700c400980f68217042c24d82b114fe058211bc25f0e5508c6005801300e507ee10c8215031700dc5a640d18036003405040bd90f223ac2d288dc813f162c257858680bb) (ReplayFast.packedGroup 6 0x49c4b7402d808e019c4d0802512de264c01385cb0b9200b401d80610a1a2994584894100ee2812030c96f129e070403c8906805b25bc2c085cb0b920c3c18c817b0536065400780330992241c2868a6e804f009402380670092172418a85c50b8e0c64013897d132625bc4cf89a109d20eac49a8597005a0ff4030899b09a60e843378b0100d2253c0e084fb120e10840904069825a01a2030c56f0325009e012802709a201840e9896a804f009c4cc804f89d201f2013c025004e0eac27484f3004a011c02485c90b8a038c4bb896b125e00b42cb83fd074219bc5808123045e298c49d8421009e0ec2091c4f3075a012418a85c7063227bc4a383b1038a108447f81218b762d1c16a40e383ae070c034807911f501a61d58057121e23d4117812311ed009e4ba81d70386243402b8954804b011c03382cd004a267c4d7823312aa071403c890c804b0b3402380670092009c4d0898509e61b3403c890f0a2a1ad43388a4d165a24dc1fe8a4f00ce2684279894300f2243c0128121126d009603c890f059a1b340248177051e153427281ef004a26142e785150d6a1ae433884ad165a1b74034402780ce01240d080e3004e24d2071c0e312f9068611982cd009213cc36681a11292009c153892c846717242e3850d058a16e20d0c2cd0d9a13cc0248027038a068411986e1149908ce03c8900834301e447a40e387da19bc58080e30a1a2bec4a740e38b92171c2db85b908420b1427d894e804f019c02485c90b8e05dc147854d099612dc27282f50b6e0b1c162842100f2038c4be89071336253c01384fb037a19ec4b0867104160e7c1ea892281c713cc2e385c90b6e10841d6804301be0ec206cc033051e08c407e4047808e13e4033804908d211d406c82cd01c625f44c186cd0a2a15d435a86b30d962c0434c893d168e24045b482a507fa107c2c2817709ca173c4bf40e3859a13e4033804901c62d1c11984d103420ff4527831f121a0ddc3598b0105b10dde024851485b313e416c431f87fa134427c84030a2a1acc58088f505b32da4152c421089d068611984d100ce038c5a382cd09f20e2c024846908ea06840bb841f054a0b5e48688f5054f1b841f642a5965a113c29f866e8343012425b84e515ee00040d0890c800313442ba85150d6a19c43658a4707420e742c28001121108ce03380e3168e0b3427c804908d211d44cf890709aa15d4119866f0cea2c043628b6908420a94227841f02ee13944cd85cf0b090a961fe8403149e24d2119c4d500920fb4596893507fa293a071c5a3075a012423885c50b8e11d421d80e31282109c45488ab0bd2229a071c4710092168c23a83ad087613e426885150d6a1acc3388b010d32038c4fd8a4681c701e447b40d989f2019c024899312f6134406c893f0d32037e33f86b70a2903664bd80671326011c06c8905004e134402481d501be257c1cf856f0ad619c44ca89970d6a02ba06fc47708e211a423a81c503aa25344af8af70ade12dc4ca8b1901c5011e06f82a500ce064c2b580471339064e4b7896110fa06ec02b894e808f019c4b784f90bba064c5a3890710fa0704023894e832725bc2d183ad08e20c542e3831908ea250421d82d9084e0a9c43b404780ce15bc4cd84d3004e0124023867b0cfa19c4296839f0a8e0f5410f81931245037e15284f900ce012426880df0466145435a86b30ce22c0435f869912762d1c47f887d004e07142b7856b15be251c4b8897307aa151c48d821f032508ce27c80670092070c0eb81d30a2a1acc58086bf0d3208cc43e82230ad6151448540df89a213e402482d70386075c28a86b316021a64119887d0ad6037a16bc4d109f201242ee851512e61acc2b58b0110fa1a645a3893a84672d1c11942a580ce25f44b581d70386240402b89488467015c49c40d9806625ec26884f9009211a423a807b0832266428a86b50d6619c45808a4d0d3224cc06c893e844724242b788fc80c31344266806082ef00ec0bb421992e2075c48441a1838a25520c6cb6d075101f62e485c5075601f2071c3d5123d01a64c2802507aa2492033c069031a15c42b680670342140c27f821912c62f7c4b480e3059a259a10cc4ff0a0606f40e8895112ae251c07182cd12a9068626f80490b9617240bd84c900d61b9a0c6c4df169601a402485cb0b9217140bd857112ca15b44d181bd12a6140c58f84c91356173c39b40698ada06340348908831b137c1d6847708e22d2c35583f281bf1774485407d93fa165a034c90109a6137c02485710ace23f448581f311e2121c03486c9121d01a648084690b8a171c23a85dd00d206bc148841f11ea2434076840311b501a647e830f062a171c47f838706ee2272024c30f062a0c64024807900fa137c10e86c914062d2c034850313fe037c485856d1212038c48682cd0ae20b5c15288fe81c717740c640df80f20874071807d0092137c5a586c914060ef44c085dd01be260c2b6818d12fd037e10e80e300fa0b342b880de831b17142e385cf11dd01a6034807c81c701e410e804900fa137c3648a030b9617242e285c702f62d2c4c685dd01c6140c2648b1f0ada1d8c4c785cf1315038e03c821d009201f448189ff0ae206f44ae40df877a256c0e8896a80fb01f403c8049043a27b203ec04900f2087402cca0712060eec48040498092)) (q (ReplayFast.packedGroup 6 0x1be203dc35b0d2901865a48a9b0a760d24248807b02b205ac06c823700c2124c06f8b3d0089037e373870d0e661bfc25c871681b32d241a4849100f6056425e84c71662011439a40b3868e14ec2e940b1868e275a057c18504a629d2034c0691232282a04fc48d013314ec55b407d8a762dea03dc00f003a0aa405140778692056203ac2f1016501a649083c307922a72033c48d083d018e53d8a73037a2792030c5c50282124456540578156057a028c0e713d1013e12d8ad6808b005c0078075008901262268752808b0e441c98045009212f42618516809316c41e083cb078e2aa2022c3910726261c0278049008a15b41ca83970ea61104223874b0e8a123456d8ab7061a1cc423c85ed09421d7a024c4c3097a145c024404587260e4402283b9077e284a027c75307260e4426184bd002e145c02484410e961d642f785e90e621d7c57484a10cee1c942fb89eb0ab6066c38d404b8eb217bc2f4873114d61d7a024c393072220e2023c6f301261c42022ca0f078a2862019c0330e990106049861c80672d741c9834b02321c12016c2bd15c500a650d89e1039227e2013c2bf02e5009645a85e91165000610e80250002009c014842d131100a626f818712062d2c019898c804f000401680250092172c2e484690b8a11d40bd802712f226241c484d309be01040d782cd1262107c4c783ed080619bc02280290991011627684fd09fe140c4c68991129614642ba81790be50106012896d008200944b6802d02f617242e584df099200944bc81d1038225744a58af31632249c48e83d5018a1ba2020c5030382252a013c001030e01044b781c1129e143c0138187026225ba020c02d030e00041f1899d0a3225f426982cd133e01044c983a907fe19cc33a86bb0d8a173c294852b013e0f540f782790b42248a020c1870092292c02289a1128202c459f894f055601ac3bf40279326051c50840018002009c0208b1d142d010601280791205009e0008025004e26340ea856b12b9009e000802d0092009c16683e31356133402081c512a5010659f82a3058a26b427885750a2a1acc36885a708421a92013c00107c6075c4b940018a220004025804710fa00b40008051008e13bc025804100ae19c40eb802d099a0124187831912d6009c027891a80af13bc28c86c1038a075c0338946808300b4266804915a6240401684cd0a46012433886cb004e23c41058b190b4213a40208279121a0ffc076809e808f014402584ef005a1464266804900ae1ad435986710d7e011c166806700c62404486802707da23c403088f480cf08041064063859a19c401684cd009207144a48955004e0fb448a892d00c3082c35e404791fa011c0e2894480af00b4266837680a3012c277802d099a0094024897912ba240c02886e10092009c48e820b031616844c7828f07da24c2028c1d712d9013e10580a501321682025cb1d006700cc2a0847708e210441f9400180962c7400081d51201000602584ef005a1334291804903e6013c0ea88f103162434370838909de01241f688f502ee01041ff8001121e06fc56c88fa809f0914288887c809700940168049099a25e40f9891d037e07544a58b23120500b60128049009625e44c584e50ade25742b68989009e240c019819504f2074c4b6807b051e263c0168930809f15b44c4856f03aa2572025c17b030e012c4cd84e50ade25644b0894f037a10b2025c04b0ade2c74484830f063208640e28951041a2cfc11683ae80970c7418a85fb009625140e28b1d0445012e0df81d5163a23ea023c31d062a17ea016c4d107da162433884b315a500a62e78746804f00a451b4025804a019c013802d120e018c033802d12fa009c4838025087a012423485c508ea10644cf83ff075222943378b01084604a44d0894105a6253c0de89610ade173c4cd402d89e6009c0128049005a24040e281d51292256c2b5856f130225fc05786b31602108c212898505a624f2016c02d09e6019c012843d004e17242e28047009613a41d5829113fa167a025c067004a009c279802d008e1344024804b09ca15bc0bb82d703aa27144b3404b804a10f423a84690832009c024804b009e24340ea8966809f013c48481d512c5012e01284f3004e012c4d2818d1211012e013804a809f17141ff85cf1149012e012843d08ea11a420c80490b8a15ac025890d07fe03b4452404b89e60124025833f1355012e27989c4808f21f447f856f0432011c4e28974808f10f402484e907562c644fe892f008e246a016c067004a10f4013804905ba075c0e9887d1202088c01684e907562c644fe88f511e2011e20083d5113d00b6480843d08d211d42924027804a10f40278025087a019c23484750832009c0168047168e2502023c12b12dd00b606c8935168e04944a040278d9a13cc0128049004e037c212402780ae009421e847508d210640198027164224e40e1893a804f00cc0128049004e2d1c49c805101b224ac33c866c804f2c8449e402580f200b40138025008e019c02580490b8a23fc43e856f12e2173c035878c8097133c27980490b8a171c0eb81c303a601e443e88fb0446243c2e788b7115e14542b585ed0d66242c4438b010096097c5ec88f2805b011c03389a1132600942e483150b8e0c6401684b70b6e16e4217894105aa018402b890680c3) (ReplayFast.packedGroup 6 0x38c0b4400d8df6003410181f30eae00340f981d3092e170c1c4838f071a1cfc23f85ed15361cbc291816b07ae1c0c0b0868083a7110c3ab875d03a61d22101c4490e8507ce2f481f30e0605ac2f7872e83e7056c0b980f594d61d72006c00d0ea21bec07a816b0e061cfc09e84970b860e3c1c6847f0cbe1a7425540f5801a1d442f6872e81e30fdc247859501e203d4115834082fb16d4033414f851a10ea005c18d09220a5c005400d8df605f40068757029e1d720e9ca9b169214cc03385530459069e1f8843a801b00343a4417d8eba1d442f78a6b0e5d058609e865e801b1bec3a8800d02fa0584006817302fb041c0d3400d8ea2003437d817d034f05ac381417d8ea21bec0b981618e5e17bc2f6816101521d720b0ca210ec100361c5838f092a10a43498637027a074c0b0830102fa11ec23f8481034e1d743938741094a00320bec38f071605f20a7cb4915361384299814f160d074e24d81d30bae0d420c0c109030105f60be868f085101061c4838d175a122402041d3871e0e2c083842883a3128c52841bb80d60bb409c41a1866e2c1205ac0b5034206e62f785ed11dd068605a81a11135036610180d8836f01543cd40d580d604dc31080d4834317a444e411f83c60c241398215023e00dc00f4187891e01cc20f417d871a0e3c2fe416790be234c2c188e881a302540f0824b0c9e059a050c0a1109d003600680d082f700340e9414f801a0872007c00d001d051e00681b6825f00340f9412b801a0682092c00d030d038e006814e814700340a34073801a04aa033c00d01c500860068066803f0034010401b85a21752006c01b001a074400f833915ca028c0dd4015824a04bc4e9400d82fa003400a817b04f20e140398571037109e60e8801b80361baa02fc25b00bd08ee16782c9064108e614882b4843709cc563411f84ba2b32005c3490bb1001e0058007023d0176237805c840300041004051890a014208ac2390229072e19c8b6480670d84019402b84f600aa098c30f026106de2e2857e836b0da415b41158a1204520c0c323058505fe000855482cf0ccc5bf40d98002072a068c33d06ce03642fb40a382fe06042e38367064101f61a3807c8037006c1a3817f02f614ec10d8a9b01a1017623983eb0861006e006801b0146171402e8167067a0dfc567846b0ade2ada0b3c17500ba098c5a08278818b126425c4077865a1ac202ec00d002a01cc00f82a500ba1244062405d803e0a9402e8077018b08ec0db405d803e0a940be817b053605d40b9827902ce06dc52180c513ce27740da805c854b096412a870a8537007c0ba801f0fa609e202ec0151676017211dc23b0535017617b805c84a70394515423b8122024c38741f9812205320e8c23b0e9d06362488076803f06341b081d106c60d9400a801f023a07e40be87010e32066c0828a6083f31c641238714837706ec3aa41d1831a0d84391418d831a171c0e881bb83761d3a0e8c18d0b8a1d520ddc5e90eb506de0be817b146a26d40db8a30831b2b940c68ace836706fc4f1406380c60a9454381b7140106360fc83370e3e0e0419d833702fa05ec0d982ed031a27dc0db8a80836705f40bd81b3031a06ec0e889da8367007c00680f702fa06140d981c704a6272a152c1c7036627d2119c5a504650a6e37880950ded01f612e807c84f305042e28349159d094e38380e50de108ee39685ef0ea908ce13382b0845f14cc1178ae708c611bc56d830b0a4108be183831315b6119c29041d383a62bd2116c5af0409088e04a80930f4d072612081c90475028602a87888023004400380a0844312240738051073618a431386850d160f6422f840481b303642f1421d8b5e16a403342198932269a107c091053a185a105c1e3013602ec55842058942177a100c205041e0c820fcc00d002a01ca06cc50515b6146c06c41d5819a2aec0a941cd8932073425541cf83aa073c2738a76801f003c11041f3801e2e5a0e9c00f0b55020600780808393003c5b341a1801e2a3a0c3c00f1491053e0078b58828f003c5a9412b801e2b72076c00f1615038e007858c81b3003c2bb4067801e1322010c00f0041018600081c903aa23e2028c0e7029d012e2e2804995ca0c82023c18503f1011646685ed1111003e00781870ea500ce1788aec802f0d8c12d8ad0801f1d4c025801704c2003c030853b138e03b419c8b0f0522190200bc1f3002e1bf200ec4350955005e024875303e6074c06c8147002e1bbc255869f0c2a2d3c02380e300a2007434b8712802f1d4c00b8493092e126424a812b034200cc0a1806700890126024873483e701840e9c04b0ea506f61af8b72835f01ac12a804c8343005c39c4047808e1b920cac2350059051e2e285c7028e1d4a098c31d0261064e0e381b3039227c20c6ca6d14ea06f44ef4187802e061a03ac33700e9062e2248050830f1cc42f6875e82ef09540c28a3082bf125c07141478ebe17a43ac413180020852033c39507220e5c205840900cd016602c89ec8257125c24c87048253000418e830f04b60852093c48301c5048e0a880e71351048622180df06a1011622a804481db0d1c059853b0d861b6a061c44909561a440a8401d8e3a1c245af86f4802f0e4c00b8395003a12942ac83f31442158c06140e389561a4420a40df8c5e12aa06cc48308fe)))) (q (q (q (ReplayFast.packedGroup 6 0xb2401ac0df1052073200fc49f076a0ecc1ee802b02ae007c0c185c9025604c2015c2d3091e03cc020402380de059415f833904ea0d941c3816b094601e4106802307ca04bc14a81930ada00d4364402380de0594251820d00f202ac15f833904ea0d941c382dd02d6056c5728011156607bc210855105460f9414a81a1008616d4010812b026215cc16084db04361f9c0ef80b301162c343df802300c601ac06786130d4600ac24b82c9095500ae06786130d46184430f860f119e084c255813908b6035c03f810d0c3216f4153802b02f2276a044c5e902bd01be15f8365094605a408b81010dae0ce413a838705ba05ac0088ab30aa206a403c8089092e17a406a8697004a21fc037884481ab20ac3f984ab050e1a82044c6d7094605a408b81a902020b744678089011603541278846811302240c482170ada064a109c8cf170100862d685b5004104be0c48283051e2b1c09741a186c217242d681a1052906c657f8b110425057e3e5886502be23ba008c3e90021045641880df0fbd036609883390a3e0e1a063c5e91195027622488bc8023159c03c809d018e004408980c704ea0afc19c809d0c822b9417a811506fa036208ac2750362064a063c275057e0ce404e864102de0df436b81150aa202240c489bd0a62032406342c9889a009204ec567057e08ac535827502d62b9406d82cf05aa02741f183df0aca01e4098860d059a0e9422a80df059201b441c42d786c20aaa16ac2bf045629ac13a8ae507be159403c81310c1a0b4e166845501950b4614a8431020210f40e642cf890211fc46542cd847217a422488d6857712ac06f869d15821644413427584c20afa08fcadb0ba6123435440498346047c02441bf84b6078c19c81be823f09d40d2811e84f7171413d40218576008213dc48d0db1058623f847d11790446241818a81132afc088816107a2022210dc4d9064906860b2840f067218e45e6805b03422ef45888a5e841b08345ec829482b31b5c5db8160808301040ac41558236044e36b816f003e0554089821a837f013c13d8214818f031c0df405f8c8a017a10cc51d042506ce36b816e832701ac0c941b183622ad453481a9164a2ee206fc49901be0862030c061120d064e29881930366276a0dfc9bb037e26ca164c8350bd220ca161c053166900865cc8020857f0afc29d8a9b02e90afe5c280b4856b099c07282de81df03a422480ef0955030e24180c285631284597403f807e085a121c34708ca0fe42ea824315b509ee01b8b0c830705140c140ed88921e4a044c11701c603b404441d18ca20744285800e806300c40c6409b88da1caa00fc09b003d090e29e859c8473112446c41e583c609741094153805a0694095812882971e84091c5e90f3d036e3fb85e90fe901f6121824d04ae0264246846b0166098429d833d0b8a0d941c380db03c601f4103832109d215ea06dc79702a61e5c0e7825704c2093404c848d067a036c3e2807501f60d941c382dd0562114452b81e50126052c45c806b024507960e7824d04ae0264246826108a20ac43cb8a3900222cd403589f881b7036c1268257013212341588451067a09841b2838708c602cc29d81cf057e1e5c3e288c1012608e4103829104f6079410b8b0f092e14040088007095606a40b486a3104a180211cc2390956125c472427b9186024c468887701ce1124035805105ce26a2121c1cf02dd08e634f861500ee21720e7c1cf049a095c248809904721e5a11ec02d0556049411e423984aa20520e7c24d04ae2d2424880990f2e090c15a8b17156e0cf411b823904be02640e7807504f5073e17a869708a20ac44fc81cf0ada2a62121c24d04ae12445a48099067a1e5c0c68243056a097c11b829310ba20544608185012a28c215ac8dd049a095c248809905860ad43cb40db94d6095a00cc01901b607fa077caf903750106077804100e50b0e0b5825685631ca446e425782ea0ac44478173117e1e5c02a885b049a02a4470835305862f1c4098257012a0bac5bc86690c260bec45342c3849a02a44708353117e1e5c02a885b107a0b0c409809505d62de433282c78c92158459c42c385520932158c175049a1e5c44885ed05860ac424880b105690b0e12680a911c9007e04e801e857f120c23f87b8857b01ac1768136856f02a40b94153849e20fa006c32d02a50016002800c856b20fc40a87eb018a2302158c56311c90aae2e48aee801b00343304005801a0012153c00d0be90a6e57284d90672072c0f185ff002e14d42818b8d0042172401642979576033a110c09308960882126c29711be093414d888f0bd628844704297854e093414d8a21052d0a9e14d824d112617b451088e6854b17a4472422f845e239a14dc24d02e50a5e2f485ef11290a3621c841484f7205442e806b04f309540c289dc849b093453588e4809b02b41ad806b049e0132139c55d002d093646e822f8bd2238a08fc12b023d08ae24880988407022c0c641f383360b8c1268a8081eb0dcc2c8404181da2ac2006c04114d603d4006875109060e3c1c6875d092e10dc0f9869f0c5a04fc3908697040612aa10ec33d001d03d63ab80410ea217a407a40418e5e1cfc00680410dd907ce0068751090604ec1c7838d0b86125c23041d38a9e08ba0d3c5e707ee12a40d382fe801b00343a841618946) (ReplayFast.packedGroup 6 0x784019816b0f9900ce19880330a4e23ba04ec011002e052c062881e8137041404e81cc80bb148c089403396be025c14e401181ea005c008849700861e44407824b03c200cc02e87e502d61ef4198809b0a462adc24680c311790176438813d0cce18c430a80dd169e21543de80f1117a112406f4033901e092c01987e502d61b5c3de80ab0d3500ce1b0880f03c2092c19e835d0b8604f433380ad0c6218d430a8653169e08943de81990282124454d8b490a6614dc08a80330b6a017208ac80f0b8a215401a85f907a209940ff40f58bd20044465403d96c20e8c307401d889a007417d4011808600440b5801106ba125c0218421023608ac54d852301ea00f409787d10f82092c04a806f022904be062810d01bd00f654d85370a662d24248804304560cec0a0876d01da04bc02e81cd020204143c0836105e216d401e412f8f2600d42ce877d07a203a40f6813505ae1e0207aca9b0a66148c11585c5093e03c400580d7043a0f3407a812f0fa21f5c0f0824b012a0cac331412f818a037c091c44d101503d61fb876d0efa0b442d185b501ea1e0208dc5e900fa04bc09140dd86ba170c2c94011823600440908497008605bc09880dd02721e943e1824b089212ac351861305f61ed209cc1111022092c5af86290c260bec45140dd867a17141b281430d2e123413d808115b6175402983cd0642148c03383db07661a0c34f84ab087a074406e8b368263004409085e90bb61f2c40e824b16be18a430982fb004904be3fa80c51039048604a80930f49046e1ae84970bb6170c021814b002e1dc43b385c5067a07845af83310276185431583050d3e099408d876d02860d94190808101da12aa040c48d04f6014c040411b82b605ba089c581138d043622488108207171406b800b079a2cdc1ed8b3d0405002e2e280d707a212340a0805307660ed4033800a81b3088c3b480970ee5035e0a0860c81ab0cb415a40a386b2028a03ec01700f902e622186d481470424119409b8662083a025c33d0095022e24d8120810f0d240a340618b8a050c30683d1093e046436b80bf00c1020604381ec80c717bc465405d8686028c2ea404380ba02042f78845010217b402e88470086018a040c82d00bb010c02e8081016a02042f787f515d20d3c2f788cb10fe11fc08281cd089a22ca040c5ed00c61fdc24c834f0bda011423f8081091a1a5c0588867103e0bac191824906f219ac34388cf0955020623f85ed0472022a02ec05d0fb6010c3ee80b506b62ba44358105039a1134442405d8086020402e804502e212440588807018a1e1a045c0df0f0d0176444808106b611fc04d814109222d2454d84e1011611fc574835b093221ac426810501ea00d40e685a3087a0174102408b95d203c43d4808a81372ba424c809b0f5221ac3d986970b220a34426409b88fe2ba41ad808b839a0414435408180861f72005c0730015018e2ac81d30942081413b822d060e051c0b840438086016651080b4808717142518143057e01640ba834915362d24270853300860dac08c86d7017202fc042806105560fba021c0430f0d018624885c507ee01cc029814f02fa002a02cc0a902e9010e00b8059100e010c125882c8087005c02c880700c20254021806302ea01fe54d8523110a01be226806505f5018e2ed80b48087005c02c880700c2018c021889c80cb11fc30786130d061a8c1ed845b0955018e05a882d144203143ee4061970a011202cc017170a0d3405a85ed008a2204423881f012a09441728b790c4a199416387cc80870adc0ba403b805e2c6a018c197007600dc0c6402f805e00c201ac49f04f615e200bc2bf00b2096c19c81e300860ac400b80750b16052a00bc05905620afc572825b06720d8c1c381e30aba2f1c0b780351726130400b82f48093078c024405f823216cc0d34059857e016404f804314d6052a02cc05f057e010c031804300c20afc130807515ca017c19c836502d601641c389c3029614ec059805b0526085c045886900ca125c3c9818b0ecd01963bc87950ed21e0c073819b139629540e38a5280c3017c15f804300c2018e0b7822b0295018602f82bf00860ce4251816b029614ec0598243023e1154030811903662c7c21983f104e1018615f82610672154202ccab500b1017e53582be80b705fc14885d280b31b5c2f0815880a7172c1e7404380860afc008825b15ca0ce41b181cb006a0ac40f1805302de005c17a8153057e09cc00840178456072c1b1825b03c60ce45be80d904222c0c092812b03ca020400b829b04de143c59980590049014e155826d05e9010e15f805f002100d60f180530069010603088fc806b078c1618218805706ac53485030ae5008e46688ef06da1f3200fc063108d004600f802302de0afc13a807500222acc11580db059e1264164804d006a0414413401f80f2008c0b7827515ca0afc0088ab30672127c00f80ab081e08ac06d82cf09320f94015836103420e1c0208043052a12ac2da80210d4601ac09586130ae6033c045821a8083016c15c81b104022ef2015cab505ea0a7c2b6845d03cd007e03c802302de09d415f801115660ce4115801f01b601041b0838700de040c1628065022600aa037c2bf0672046c0aa802a80c717a44224043887a2944166404180821264167809b087a0aea020c2cf0202)) (q (ReplayFast.packedGroup 6 0x1f9200ac0070006073a003c06f003a004400a8045002223340018011003e1a5c22887bd088622f407380230b7621c408485a514ce297400385e4804722f4073879100ea098455c80a500d628b407c89b8802b007400887bd0886005442a87910c4e039430f81ba803f031c466401d80062304008c01106ea008c00e82b7003d0096175832306f1007e00e801f00210076011802b1536148c24880b1004a00442f683750006239400e8443006612542f6847f09561a7434f868d0c921a0c59c83db108e0f3422f84a716ea1574060810100a20fca019c0950f0d00ae01180110bda11fc00187cd11ca125422184ab024e1a7c43386150d2e0c9c46c4025800600442f6847f11ca022c3fb40238046288400180110bde11fc471808b0fe9008e0dc8010803f288402b4011802228840b98a6b0021005e12389d8802300440018017003e008c0b5801d0dbe2a6c2918787012a019402440238022007c0118003002e2a6c29181cf0886207c3d0809500b9008e008801f0006005c54d8523039e110c00187ed002e11fc01184ab0d3a2b040de80470fa1008e221847f00ce1db200fc0030022007c4728495088611fc01e881e803f000c008847f092e008c221801f13a2138a00fc443092e000c00b847f00561a5c019801f088611fc012402b8886125c0158443092e11fc3d2801f803e1d9a015c47f13a2010a011c8150f8a2d7c06f8796802f030c05a80170886008c24a816b08fe00ac01ec0250f9900ae23f85e90f9600964e88b5e8047030c00b87ed088611fc0a5801f812a12ac24586a2802f0a941174011803e01f401180b1091a02cc2c0853b153600443d9888d01ce02e2008c02302860d941a382610a762a6c3208003016212342288729016616040088075007a016c0f18217005621a42624011892a11fc25580170f8600443d640178d3e1a2430a869d027e005c42c402388fe000c05a8261049a052c0b58495088612ac34f86150046110c24a814b09561a8430f80b50bd2022403a802510fd007e3f4801e80cf041c1af81cc803f000c3f6847f016a036c1308067045e110c03f806701b6007c117406781b602d413087ed08fe0a94221806700ff0d8c0f1855d048202ac0b184aa80cf036c152801f820e110c23f801f06b6073202bc37502e101461d68428802f04ec1fa815100a2039c00b404996c2201a012c1090049005e20282fd07a5004607480b88007005c001801105620112012c06b05ce04da00bc0110562000c46680170022000c24b85e911960cf411b802502d6015c3de88bd15720442012c011000617a4465833d046e1e4424b8017101e097c0b787e516922a6c1af8533004a058402480670aae08fc05581ae804b000c2f488cb002205bc3f2835f067a08dc03f8871004a026a03fc0030bd2232c008816f153614cc3f2835f067a08dc3c88497002e203c12f807510aa03bc0d78565117a02ac024823e804b03c417a40158f7a04fc42a40038022000c00a8175002e0ac405a8787003a233c54d80950a46017200ac011000617b40ba8017056202d43c3801d012a095403f4003802a00445ba81010aba030400b82b106de056c10f825f02d614bc052830b070e0b7404e80d9119e009402b8455147a289c0b686c70c16000c03c80ca804b233c06187cd029600945af85691115027624b80110aba097c00a82b316ea0dbc297830b070e18142b982dd02d6040400b847f013a015c3f9803309561a7c35086150c3e2d7c09b876700da1ed204ec80115ed00ce23f80330ee1015e12f8143091a014c02482b2802b00441588015002e036c0b787d10eda2a6c2918047812a2d8402380650fae1a5c3e040158022158c00a8172803b207c2f68806802b0274008825f15ca007406e816f16922a6c291833d046e005c02b82f5052606340f488bb162e047404a806b16c209544e6801500c9015e0b78a9b0a6614dc291833d046e171412f836305e208f418b8057012a2d8402380650892216202bc499018a015a06ec017103e005c23f835f01ba200c0828123039903760b78a9b0a6614dc2918b49067a08dc2e2825f06c6126400b847f05e208f43ff831701de204403380570b6a18c43418102803b027400b801d0185031606e8634803b025424c847f04aa007401240c3903e17a440e409d82e6004423f8017029605bc54d8b490b021dc419e82370f420d7c04e8781020a0734076869705e902762998537067a08dc1b1825f15ca171424c8075047a1df418b832b030a02743c584aa813b0b7434e869f1582195402b828101d21e4a02bc25f06c6087402485570b6a0b6c11f810100ad012634b821d034a0bd2000c0010091010e09f8b5f0ffd00f629d82068023010c5358011106e004400f80170eee1fec04a803d0f562a6c291804710461a5c41d844900b9011e04a825516c2180c0234011802211fc00b880f00860274037816b049611fc22b87e500f601b4450409d88fe1e42037c47f09061ef202ec06516c100ce08688110f4a024c073811100a2116c22c86290c4e1a1434580328023010c535801080670f6c02e8406802300444668043002200cc04e80c3012a092c06280f502d62a6c291806f0fc103d600880c30f9a00f404e40df8c5203763098b60818700443d0409d802e207a019c011119a010c008809d002e052c40f80db0496) (ReplayFast.packedGroup 6 0x2c04a816b028d005600a8023005900560a4816f02c201f400a812b021201dc311865914d6001c06580a302a5005603e81a70662052400580a502760cf41ba826705c2039400a814d0c4e18ac32b827f0b02271c2ea848d01f628ac48983851452092c0f8830506b205dc37186bf02da15945174023968a06240978023093a05840cd8080804729ac06c402186ae04f432e81df095d007e176808080230bb409c400f80862c7a005c00b02f2025c077400b812a024407a4007804204bc0038011091e02c400f8a9b02d60184179814304f60f4400581a90ade15b4007811701c601cc017818d007201a4023400f8042001c54d807d0ada15bc0978011091e02c40a180530692003c5a4816b00c20bcc00583f70352128c5ba872b08760274209850d00450086003816b00b1004651080070022124403e816b035204bc251814308aa01740458b49153601b4354837b0a6e021c01a81fd166e046401d82f314110046003816b0169001e03e812f000e004436b80ab0036008402f8335008a0284093806d0d62024c14b4045862218a43098045147e031a022c06d02fa024c0674021825e0204176812f01f6006c008864502ea001c2e6807d01ca059c2cd80eb14b60e141278a58802305d40ad802d02fa069c003816100fa0b840ba83650116024c18886290c2601b4067837107f5001e0be8007034d003604f812304420282003c01b000e00340c4807d014a0cb435886270c3e18a430986230912024c09d8a2100420bec00880c5018e030c0b181e100cd0046196817504be245c063801102c5008651080e500fa0cb4122802116ea03040ba805b02020b74099806d0192031c0b1891100230d640084021848a01f40ba8365067a190416e804502020084099404580fa2afc05580cf004301b4061824b0189003603e8007014a006c2448093025e191436b81750156008419e864d001a0914127806f032d0086244818b008a0442003c021031205d41308339025e14ec0598641023e001a010c07d0036062419686b10c4e195c059858101aa058200dc1f5003603e2003c261178e0d940a186d7023202fc2af8007035a0082011c0b90045004609d82e104ce004409f403f851600fa025c103030a0202018c25f01d500b609a801b82d603c200cc4eb0322152c57e8030802b039427b81aa80130cec2488adb0a6600240c680830035002619d849115b614cc2e2837d00320e1400d81ed0012005407e401b870a0df419d84910baa2b6c27081410036167400ac33b09222b6c29985230baa007c2e2816b0282003c17a801506c2018c0d7840f0b7e1044042818d0582012c0168417081a0ae426280510005018e2e2814102620494089819901ae04f41af81850656091c0f085c303ee2ab4323826515820c845b98063039d06be00f816b00d601e40d7819704f2015a0d7c24f13ba26fc056802a8337099c082835705c21644319865b055a0bd40cd805b01d506ae13380e504f906a605782eb034f0204097c05500f9008e09780c503e6058a001c0030045059e00181668143000c05041a1800629e20cfc00310e906660018774832f000c3fc418b8006210a0c4c00311d1060e00188c682ff000c3e4417d800623120bdc0030e7905e6001878e82ef000c2f8417180061eba0b4c00310910596001886e82c7000c4364161800621e20afc00310f50566001887282af000c4694155800623520a9c0031025054600188dc829f000c46f414b80061e8a0a3c0030fc5051600187d88273000c3ea413580061fba098c0030ed504be00188828257000c3fe41278006214a092c0030ef5048e0018856823b000c425411b8006218208ac00310c5044e001876e8223000c40c410d80061f3a084c0031019040e001881681f3000c3d840f580061eea078c0030f8d03be001876481db000c3cd40eb80062102073c0030fe1037e001889881bb000c46440db800623b206cc00311d5035e001879c8197000c40d40c7800622c2062c003105d030e0018808817b0cc40fc40018a722b9400040b9952e2a441dd8a92815f000c44b409d800608a2015c0030055026e001880504aa1e12045c0031159011e00188831012011c4274089800606da040c00310bd0156001805480ff000c05e407d80061e62032c34502820192000c1e306d20aac092800080cb082c2ae800184ba078c1b482ab00ca0694000812b042901d606b81ce80df02440bb4017802e18a2033c5c306a9003655e800c80cb09745684007862e001a031c31b010101763f982ae80b70cf411b4015897e005202bc0031041014624f814e8033051400c401b8b92006a024c4e10b31011e17480ae808b092c34d404389820a6200ec32b091200741818284807b06442a585728067067c11384ef03b500c601880330386075c4f94033951a070450f4031954628340e28a8a80571f3c0c287d48047008c46e402185b6136c0104023888a22b200fc34909221744018401d812e2ea45af401181d6188a003c28903f5000e00f8003000e0adc00880070039007e00f8a210005007e0038170803b018c4444015896e154c0bd400794d6000e00888cd0022001c00e801f002a004400188c1088605843f2869710aa1e4408381bd0c66187c15e401f859e005600a8011119900560038011002a00760b58044802b0054221801100ce))) (q (q (ReplayFast.packedGroup 5 0x64c2b68a9b0206003c12a810f005e002a00acb450676005411b4013822a004c0aa8583142900965358b448027055401380dc8003000400d812f000705ac03e8aeb014a001c03e802508a600dc0018a2d002626e2000c01b02d603c4000807c803705d4097800700fa05ac00d81cf00d60be403c804308a62822017c1850235009601280f0805700dc03d402581ca00d200cc1910c0e2bf40874017804a0de4194811a802b04bc17a4011849e09540cb400b807201e44ee400584c2097c002800b014a0484008815b07060e140978017002a193400f804b1465005e090803500d60bb400c89b7030a08c41508253005d005608d82ed002900460b7800b825e007c097826102d6002c015825f000a00c41c28011002e16fc4e4806b136d005e0568a25162e01ac4e04011806209841228095002d002e1228261029205ac0188385025e002c008801780d629ac065849d00f500460188261029205ac0978385001602b4002825f012a00442d0818f15fa153420789b1144604b45124011800a02540188261029205ac0978385001602b412f801f148a16fc519400b805e002c008806b0c9628cc58b89de800b00c41308245021205ec0f0806b14d603742e1835d002e05ac0a3813d015a199c09786310c6a049c32485f90c26190c32982ed030a0cac0fb826904d6033401981dd03b22c54266808f011a0674002401782122bac07a8331006a03940c28017017900162a1800480871114045403f841200fa000c14902de000401b804306c200d419680e502fa03ac244809300ee189c30f81330202093c55f80ab03a9010e130833902920b74320403780da022a000c14304c20ce41b0803501ca01540a481e305ae007c000806b006d00060f18539000202dc0e4403783c60ce40278129042a06fc4348587006e06d407b89ce8027004c59d403b82c20b84040403980e2022a013c39b0115008e0398026803b107c0c380a680370bbc176811c803328cc30380190b9e28ea00ac18b022205fc0c18247030a0072006c023001a062400a813102ea02a43c340158312003400a8039015e00d40b980a90036058201cc00d02e900560c4800d02ea0aa400a403580aa020200dc00704ae01fc0c0401584b2026a006c023001a057c0738a210112046c07680db02d605fc19680e5002a053431186590146001c0a740158126060a006c12f0046005411580b30132160423d8035001a052c01c8138801b08ac03e801b013211ec05985810072003409340398b1e035201ac0150456026423d809f01661604011807d028a05940b4817102b201dc07286270d1610fc003819e805f04340b587a48017) (ReplayFast.packedGroup 4 0xe9c20d4005820a1704005800502ba03ac1b18020801f0154040803b084201fc09a810b02c1001e005800d02d600d4078831101b2058431186590146001c0a8400b803605ca004c149005a01f4007801300120014131400980fa003c009801100f204bc01b815b02e605bc0058009003e27da005c07d006e003c0098011025e009400580ad0056127406e80db01a2032a005c01100ae062c0cb81850032002a009c00f02b61fa4075807d015a056c01281a100f204bc01b8015022a0bb4127804d01a6126c30986690026005c13080de8027036c097807d006e23f44df816f07c201d42cd803f0025005603e849d0099003e0ad816f0aba01f40978037168a097c1b1801500ca01e400781a50346009c1208b57063a00742b685171536137426d802308aa01740b38a1c80470504247818709ae11b200ec027002a2d140328079025e003c0d181a502b60d8c2ae825f048207ac18e8b5700f2050403e8037007a03fc014848f043a008c26b84bb00922d0c236801c8053115402e8028804f2d1412f833b002a019403c807d025e007c0078141006e056c1f280bb07ce08d401380410596065411d805b13aa0a54083824c804f068c0d2825f06760d8c0a0856d0a2e0e1c54d84dd09b6065423a890d030e059a007c25f0aba01f40978037007a)) (q (ReplayFast.packedGroup 1 0x240b74005801629ac0038135001a0154003808102de0584133800f039e0cbc01b803b020a001430d8133026e0384074843d02ae123c07983f7083a) (ReplayFast.packedGroup 0 0x1f400580550002000c003800a8003002c0028001000f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16687 : (runProg 6 (evenMask 217) (s16687,get4 s16687 0) p16687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h76 h80 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16687 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5449 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1124,Z6826,Z1124,Z1124⟩,Z2151,Z3335⟩,⟨⟨(R u65 Z221 65),(R (R Z5706 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,Z7567,Z1333,Z1333⟩,(R u45 Z2332 45),Z3671⟩,⟨⟨Z512,Z5992,Z512,Z512⟩,(R u29 Z1476 29),(R u113 Z2604 113),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u80 Z1644 80),Z2946,(R (R (R Z4846 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5516 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,Z6876,Z1160,Z1160⟩,Z2189,Z3436⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1359,Z7699,Z1359,Z1359⟩,(R u109 Z2420 109),Z3760⟩,⟨⟨(R u12 Z567 12),Z6076,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u93 Z1499 93),Z2731,(R (R Z4459 u60 60) u124 124)⟩,⟨⟨Z962,Z6668,Z962,Z962⟩,Z1736,(R Z2998 u124 124),(R (R (R Z4902 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5578 u60 60) u112 112) u124 124),Z88,Z88⟩,⟨Z1198,Z7056,Z1198,Z1198⟩,Z2247,Z3508⟩,⟨⟨(R u103 Z346 103),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1393,(R u113 Z2512 113),Z3820⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6272,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1532 93),Z2787,(R Z4615 u102 102)⟩,⟨⟨(R u20 Z997 20),Z6737,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1827,(R u45 (R u29 Z3115 29) 45),(R Z5173 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5645 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u120 Z1242 120),Z7320,(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u45 Z2312 45),Z3595⟩,⟨⟨Z459,(R Z5856 u112 112),Z459,Z459⟩,(R u12 Z1416 12),(R u113 Z2553 113),Z3881⟩,⟨⟨(R Z747 u16 16),Z6472,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u93 Z1580 93),(R u103 Z2830 103),Z4731⟩,⟨⟨(R u29 Z1044 29),Z6799,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u104 (R u103 Z2007 103) 104),(R Z3259 u128 128),(R Z5276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5468 u100 100) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,Z6832,Z1132,Z1132⟩,Z2165,Z3385⟩,⟨⟨Z244,(R (R (R Z5722 u60 60) u102 102) u124 124),Z244,Z244⟩,⟨Z1342,Z7582,Z1342,Z1342⟩,(R u45 Z2338 45),Z3708⟩,⟨⟨(R u12 Z522 12),Z6012,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u93 Z1485 93),(R u113 Z2614 113),Z4320⟩,⟨⟨Z926,Z6580,Z926,Z926⟩,(R u49 (R u1 Z1669 1) 49),(R Z2970 u60 60),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,Z6905,Z1172,Z1172⟩,Z2211,Z3455⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z5777 u100 100),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1374,Z7735,Z1374,Z1374⟩,(R u109 Z2424 109),Z3764⟩,⟨⟨(R u12 Z574 12),Z6148,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u29 Z1504 29),(R Z2755 u56 56),(R Z4534 u112 112)⟩,⟨⟨(R Z983 u84 84),Z6684,(R Z983 u84 84),(R Z983 u84 84)⟩,(R Z1762 u100 100),Z3037,(R Z5110 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5593 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,Z7101,Z1203,Z1203⟩,(R u12 Z2255 12),Z3528⟩,⟨⟨Z359,(R (R Z5810 u102 102) u112 112),Z359,Z359⟩,Z1400,(R u113 Z2521 113),Z3830⟩,⟨⟨Z671,Z6412,Z671,Z671⟩,(R u93 Z1536 93),(R (R Z2810 u39 39) u56 56),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R u20 Z1002 20),Z6745,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1834,(R u109 (R u93 Z3150 93) 109),(R Z5185 u112 112)⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),(R Z5658 u112 112),(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u29 Z1260 29),Z7390,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2316 109),Z3617⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u20 Z1424 20),(R u113 Z2557 113),(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z776,Z6488,Z776,Z776⟩,(R u93 Z1590 93),(R u120 Z2873 120),(R Z4767 u72 72)⟩,⟨⟨(R u93 Z1082 93),Z6807,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u104 (R u103 Z2013 103) 104),(R u64 Z3267 64),(R Z5298 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5491 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z6841,Z1140,Z1140⟩,Z2175,Z3394⟩,⟨⟨Z261,(R (R Z5740 u60 60) u124 124),Z261,Z261⟩,⟨Z1348,Z7633,Z1348,Z1348⟩,(R u109 Z2365 109),Z3719⟩,⟨⟨Z551,Z6031,Z551,Z551⟩,(R u93 Z1489 93),Z2628,(R Z4336 u102 102)⟩,⟨⟨(R Z931 u84 84),Z6596,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u113 (R u65 Z1695 65) 113),Z2989,(R (R (R (R Z4873 u60 60) u72 72) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1180,Z6947,Z1180,Z1180⟩,Z2236,Z3462⟩,⟨⟨(R Z323 u39 39),(R (R Z5782 u100 100) u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1383,Z7789,Z1383,Z1383⟩,(R u49 Z2495 49),Z3774⟩,⟨⟨(R u12 Z585 12),Z6200,(R u12 Z585 12),(R u12 Z585 12)⟩,(R u29 Z1508 29),(R Z2760 u56 56),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z988,Z6713,Z988,Z988⟩,Z1789,Z3043,(R Z5143 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5618 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1209,Z7165,Z1209,Z1209⟩,(R (R (R Z2291 u76 76) u112 112) u124 124),Z3536⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5842,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,Z1404,(R u49 Z2525 49),Z3850⟩,⟨⟨(R Z694 u16 16),Z6432,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u29 Z1556 29),(R u120 Z2817 120),(R (R (R Z4699 u60 60) u112 112) u124 124)⟩,⟨⟨(R u20 Z1006 20),Z6766,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u109 (R u103 Z1912 103) 109),Z3183,(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u93 Z1287 93),Z7495,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2320 109),Z3633⟩,⟨⟨Z502,Z5956,Z502,Z502⟩,Z1440,(R u49 Z2577 49),Z4130⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z6516,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,(R u93 Z1594 93),(R u120 (R u104 Z2885 104) 120),(R (R (R Z4810 u60 60) u72 72) u124 124)⟩,⟨⟨Z1096,Z6812,Z1096,Z1096⟩,(R u103 Z2022 103),(R u64 (R Z3288 u56 56) 64),(R Z5305 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5501 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,Z6850,Z1145,Z1145⟩,Z2183,Z3424⟩,⟨⟨Z268,(R Z5746 u112 112),Z268,Z268⟩,⟨Z1355,Z7667,Z1355,Z1355⟩,(R u45 Z2386 45),Z3741⟩,⟨⟨Z557,Z6056,Z557,Z557⟩,(R u93 Z1495 93),(R u49 Z2682 49),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z936,Z6644,Z936,Z936⟩,Z1712,(R Z2994 u124 124),(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5567 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z6975,Z1193,Z1193⟩,Z2240,Z3489⟩,⟨⟨(R u103 Z341 103),(R Z5796 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1389,(R u113 Z2507 113),Z3811⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z6244,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u93 Z1528 93),(R u120 Z2773 120),(R Z4588 u100 100)⟩,⟨⟨(R u20 Z993 20),Z6724,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1820,(R Z3047 u124 124),(R Z5159 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5635 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1218 20),Z7235,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u45 Z2302 45),Z3572⟩,⟨⟨(R u65 Z434 65),(R (R Z5851 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1409,(R u113 Z2549 113),Z3866⟩,⟨⟨Z722,Z6452,Z722,Z722⟩,(R u29 Z1566 29),(R u120 (R u103 Z2821 103) 120),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u20 Z1010 20),Z6777,(R u20 Z1010 20),(R u20 Z1010 20)⟩,(R Z1946 u40 40),Z3209,(R Z5253 u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R Z5699 u60 60) u112 112) u124 124),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1307,Z7506,Z1307,Z1307⟩,(R u109 Z2328 109),Z3642⟩,⟨⟨(R Z507 u76 76),Z5976,(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R (R Z1465 u76 76) u84 84) u124 124),(R u49 Z2589 49),(R Z4156 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1627 u16 16),(R u113 Z2927 113),(R Z4825 u72 72)⟩,⟨⟨Z1118,Z6822,Z1118,Z1118⟩,(R u109 Z2121 109),Z3325,(R Z5426 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5451 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1127,Z6827,Z1127,Z1127⟩,Z2156,Z3337⟩,⟨⟨(R u65 Z226 65),(R (R Z5712 u100 100) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,Z7571,Z1335,Z1335⟩,(R u45 Z2333 45),Z3672⟩,⟨⟨(R u12 Z513 12),Z5996,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u29 Z1477 29),(R u113 Z2605 113),(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z883,Z6560,Z883,Z883⟩,(R u80 Z1646 80),Z2965,(R Z4848 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z5518 u60 60) u124 124),Z35,Z35⟩,⟨Z1167,Z6884,Z1167,Z1167⟩,Z2197,Z3451⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z5771 u60 60) u100 100) u124 124),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1360,Z7718,Z1360,Z1360⟩,(R u109 Z2421 109),Z3761⟩,⟨⟨(R u12 Z568 12),Z6080,(R u12 Z568 12),(R u12 Z568 12)⟩,(R u29 Z1501 29),Z2734,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z979,Z6676,Z979,Z979⟩,(R (R Z1759 u100 100) u102 102),Z2999,(R Z5068 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5579 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,Z7083,Z1199,Z1199⟩,(R u12 Z2249 12),Z3512⟩,⟨⟨(R Z347 u72 72),(R Z5806 u102 102),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1394,(R u113 Z2513 113),Z3821⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6288,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1533 93),Z2802,(R (R Z4663 u60 60) u124 124)⟩,⟨⟨(R u20 Z998 20),Z6741,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1828,(R u45 (R u29 Z3121 29) 45),(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5646 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z7321,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2313 109),Z3613⟩,⟨⟨Z465,(R (R Z5860 u60 60) u124 124),Z465,Z465⟩,(R u20 Z1418 20),(R u113 Z2554 113),Z3887⟩,⟨⟨(R Z748 u16 16),Z6476,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u93 Z1581 93),(R u103 Z2833 103),Z4732⟩,⟨⟨(R u93 Z1070 93),Z6800,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u104 (R u103 Z2009 103) 104),(R Z3260 u128 128),(R (R Z5280 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,Z6833,Z1133,Z1133⟩,Z2166,Z3390⟩,⟨⟨Z247,(R Z5723 u102 102),Z247,Z247⟩,⟨Z1344,Z7583,Z1344,Z1344⟩,(R u45 Z2339 45),Z3710⟩,⟨⟨Z531,Z6016,Z531,Z531⟩,(R u93 Z1486 93),(R u113 Z2615 113),Z4326⟩,⟨⟨Z927,Z6584,Z927,Z927⟩,(R u49 (R u1 Z1675 1) 49),(R Z2972 u60 60),(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5537 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1173,Z6906,Z1173,Z1173⟩,Z2223,Z3456⟩,⟨⟨Z300,(R Z5778 u100 100),Z300,Z300⟩,⟨Z1380,Z7748,Z1380,Z1380⟩,(R (R Z2457 u16 16) u40 40),Z3765⟩,⟨⟨(R u12 Z575 12),Z6172,(R u12 Z575 12),(R u12 Z575 12)⟩,(R u29 Z1505 29),(R Z2756 u56 56),(R Z4536 u112 112)⟩,⟨⟨(R Z984 u84 84),Z6692,(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z1763 u102 102),Z3038,(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5603 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1204,Z7107,Z1204,Z1204⟩,(R u12 Z2257 12),Z3530⟩,⟨⟨Z365,(R (R (R Z5814 u60 60) u102 102) u124 124),Z365,Z365⟩,Z1401,Z2522,Z3843⟩,⟨⟨Z688,Z6416,Z688,Z688⟩,Z1553,(R (R Z2811 u39 39) u56 56),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R u20 Z1003 20),Z6751,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1838,(R u109 (R u93 Z3151 93) 109),(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5660 u60 60) u124 124),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u29 Z1261 29),Z7489,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2317 109),Z3618⟩,⟨⟨Z476,(R (R (R Z5867 u60 60) u112 112) u124 124),Z476,Z476⟩,(R u12 Z1425 12),(R u113 Z2558 113),(R (R (R Z4038 u60 60) u72 72) u124 124)⟩,⟨⟨(R u80 Z806 80),Z6496,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u93 Z1591 93),(R u120 (R u104 Z2876 104) 120),(R (R Z4779 u72 72) u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6808,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u103 Z2015 103),(R u64 Z3268 64),(R (R Z5300 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5494 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,Z6842,Z1142,Z1142⟩,Z2176,Z3395⟩,⟨⟨Z262,Z5741,Z262,Z262⟩,⟨Z1349,Z7634,Z1349,Z1349⟩,Z2382,Z3724⟩,⟨⟨Z554,Z6035,Z554,Z554⟩,(R u93 Z1490 93),(R u20 Z2638 20),Z4344⟩,⟨⟨(R Z932 u84 84),Z6632,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u113 (R u65 Z1701 65) 113),Z2990,(R (R (R Z4886 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5549 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1181,Z6948,Z1181,Z1181⟩,Z2237,Z3463⟩,⟨⟨(R Z324 u39 39),(R (R (R Z5786 u60 60) u100 100) u124 124),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1384,Z7825,Z1384,Z1384⟩,(R u49 Z2496 49),Z3793⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z6208,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R u29 Z1509 29),(R u120 Z2762 120),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨(R u20 Z990 20),Z6718,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u103 Z1808 103),Z3044,(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5620 u102 102) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1212 20),Z7202,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z3540⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R (R Z5844 u60 60) u112 112) u124 124),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,Z1406,(R u49 Z2528 49),Z3853⟩,⟨⟨(R Z695 u16 16),Z6436,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u29 Z1557 29),(R u120 Z2818 120),(R (R (R Z4700 u60 60) u112 112) u124 124)⟩,⟨⟨(R u20 Z1007 20),Z6767,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1931,(R Z3206 u128 128),(R Z5230 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5688 u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),Z7498,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2322 109),Z3635⟩,⟨⟨Z503,Z5960,Z503,Z503⟩,(R (R Z1462 u76 76) u124 124),(R u49 Z2578 49),Z4132⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z6520,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,(R u93 Z1595 93),(R (R u120 Z2888 120) u128 128),(R Z4812 u72 72)⟩,⟨⟨Z1111,Z6813,Z1111,Z1111⟩,(R u103 Z2029 103),Z3318,(R Z5306 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5502 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z6863,Z1146,Z1146⟩,Z2184,Z3432⟩,⟨⟨Z281,(R (R Z5750 u60 60) u124 124),Z281,Z281⟩,⟨Z1356,Z7680,Z1356,Z1356⟩,(R u45 Z2395 45),Z3756⟩,⟨⟨Z558,Z6060,Z558,Z558⟩,(R u93 Z1496 93),(R u113 Z2708 113),(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R u20 Z941 20),Z6656,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1723,(R Z2995 u124 124),(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5569 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,Z6989,Z1195,Z1195⟩,Z2241,Z3500⟩,⟨⟨(R u103 Z342 103),(R (R Z5797 u102 102) u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1390,(R u113 Z2508 113),Z3813⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6252,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1529 93),(R u120 Z2775 120),(R Z4593 u102 102)⟩,⟨⟨(R u20 Z994 20),Z6725,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1821,(R Z3048 u124 124),(R (R Z5160 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5638 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,Z7245,Z1229,Z1229⟩,(R u45 Z2303 45),Z3575⟩,⟨⟨(R u65 Z440 65),Z5852,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1412,(R u113 Z2550 113),Z3868⟩,⟨⟨Z724,Z6456,Z724,Z724⟩,(R u29 Z1567 29),(R u120 Z2822 120),(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R u20 Z1011 20),Z6793,(R u20 Z1011 20),(R u20 Z1011 20)⟩,(R Z1948 u40 40),Z3211,(R Z5263 u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R Z5700 u112 112),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1327,Z7509,Z1327,Z1327⟩,Z2329,Z3644⟩,⟨⟨(R Z508 u76 76),Z5980,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u29 Z1470 29),(R u49 Z2591 49),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6544,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1637,(R u113 Z2928 113),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z1119,Z6823,Z1119,Z1119⟩,(R u109 Z2122 109),Z3326,(R (R Z5428 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5459 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z6829,Z1128,Z1128⟩,Z2158,Z3363⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,Z7572,Z1336,Z1336⟩,(R u45 Z2336 45),Z3675⟩,⟨⟨(R u12 Z518 12),Z6004,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u29 Z1483 29),(R u113 Z2612 113),Z4252⟩,⟨⟨(R u20 Z894 20),Z6564,(R u20 Z894 20),(R u20 Z894 20)⟩,(R u80 Z1649 80),(R Z2967 u60 60),(R (R Z4854 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5527 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1169,Z6890,Z1169,Z1169⟩,Z2198,Z3452⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5772 u100 100),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1369,Z7725,Z1369,Z1369⟩,(R u109 (R u103 Z2422 103) 109),Z3762⟩,⟨⟨(R u12 Z569 12),Z6096,(R u12 Z569 12),(R u12 Z569 12)⟩,(R u29 Z1502 29),Z2742,(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z980,Z6680,Z980,Z980⟩,(R (R Z1760 u100 100) u102 102),Z3018,(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5584 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z7084,Z1201,Z1201⟩,(R u12 Z2251 12),Z3514⟩,⟨⟨Z354,(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),Z354,Z354⟩,Z1395,(R u113 Z2515 113),Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6404,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1534 93),(R (R Z2808 u39 39) u56 56),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨(R u20 Z999 20),Z6742,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1832,(R u109 (R u93 Z3141 93) 109),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5650 u60 60) u124 124),Z139,Z139⟩,⟨Z1254,Z7323,Z1254,Z1254⟩,(R u109 Z2314 109),Z3615⟩,⟨⟨(R u12 Z471 12),(R (R Z5861 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u12 Z1419 12),(R u113 Z2555 113),(R Z3992 u72 72)⟩,⟨⟨(R u80 Z755 80),Z6480,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u93 Z1582 93),(R u120 (R u104 Z2869 104) 120),(R (R Z4763 u72 72) u112 112)⟩,⟨⟨(R u93 Z1076 93),Z6803,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u104 (R u103 Z2010 103) 104),(R Z3261 u128 128),(R (R (R Z5282 u60 60) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5476 u102 102) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,Z6834,Z1138,Z1138⟩,Z2172,Z3392⟩,⟨⟨Z250,(R (R Z5735 u60 60) u124 124),Z250,Z250⟩,⟨Z1345,Z7618,Z1345,Z1345⟩,(R u109 Z2361 109),Z3716⟩,⟨⟨Z538,Z6020,Z538,Z538⟩,(R u93 Z1487 93),(R u113 Z2616 113),(R Z4332 u100 100)⟩,⟨⟨Z929,Z6588,Z929,Z929⟩,(R u49 (R u1 Z1678 1) 49),Z2978,(R (R Z4866 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5539 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1175,Z6910,Z1175,Z1175⟩,Z2224,Z3458⟩,⟨⟨Z308,(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),Z308,Z308⟩,⟨Z1381,Z7761,Z1381,Z1381⟩,(R u49 Z2491 49),Z3767⟩,⟨⟨(R u12 Z579 12),Z6184,(R u12 Z579 12),(R u12 Z579 12)⟩,(R u29 Z1506 29),(R Z2757 u56 56),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R Z985 u84 84),Z6696,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1765,Z3041,(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5605 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1206 20),Z7111,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u12 Z2260 12),Z3531⟩,⟨⟨(R Z374 u16 16),(R (R (R Z5815 u60 60) u102 102) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1402,(R u49 Z2523 49),Z3847⟩,⟨⟨(R Z692 u16 16),Z6424,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u29 Z1554 29),(R (R Z2812 u39 39) u56 56),Z4692⟩,⟨⟨(R u20 Z1004 20),Z6752,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1871,Z3158,(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5667 u100 100) u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1281 93),Z7490,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2318 109),Z3620⟩,⟨⟨Z491,(R Z5868 u112 112),Z491,Z491⟩,(R u20 (R u12 Z1427 12) 20),Z2575,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6500,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,(R u93 Z1592 93),(R u120 (R u104 Z2878 104) 120),(R (R (R Z4781 u60 60) u72 72) u124 124)⟩,⟨⟨Z1091,Z6809,Z1091,Z1091⟩,(R u103 Z2016 103),(R u64 Z3274 64),Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5496 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,Z6845,Z1143,Z1143⟩,Z2177,Z3397⟩,⟨⟨Z263,Z5742,Z263,Z263⟩,⟨Z1353,Z7636,Z1353,Z1353⟩,(R u45 Z2383 45),Z3733⟩,⟨⟨Z555,Z6052,Z555,Z555⟩,(R u93 Z1492 93),(R (R Z2649 u56 56) u60 60),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R Z933 u84 84),Z6636,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u113 (R u65 Z1704 65) 113),Z2991,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5550 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,Z6959,Z1186,Z1186⟩,Z2238,Z3464⟩,⟨⟨(R Z325 u39 39),(R (R (R Z5787 u60 60) u100 100) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1385,Z7835,Z1385,Z1385⟩,(R u49 Z2505 49),Z3794⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6212,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R u29 Z1510 29),(R u120 Z2764 120),(R (R (R Z4580 u60 60) u100 100) u124 124)⟩,⟨⟨(R u20 Z991 20),Z6719,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u103 Z1809 103),Z3045,(R (R (R Z5154 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1213 20),Z7215,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z3564⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5846 u112 112),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,Z1407,(R u49 Z2530 49),Z3854⟩,⟨⟨(R u80 Z708 80),Z6440,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u29 Z1564 29),(R u120 (R u103 Z2819 103) 120),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u20 Z1008 20),Z6768,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1943,(R Z3207 u128 128),(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5693 u112 112),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1293 93),Z7501,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2323 109),Z3637⟩,⟨⟨Z504,Z5964,Z504,Z504⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),(R u49 Z2579 49),Z4140⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z6524,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,Z1606,(R u49 Z2895 49),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1116,Z6815,Z1116,Z1116⟩,(R u45 Z2084 45),Z3319,(R (R Z5310 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5506 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1147,Z6866,Z1147,Z1147⟩,Z2185,Z3433⟩,⟨⟨Z290,(R (R Z5751 u60 60) u124 124),Z290,Z290⟩,⟨Z1357,Z7688,Z1357,Z1357⟩,(R u45 Z2398 45),Z3758⟩,⟨⟨(R Z559 u76 76),Z6068,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u93 Z1497 93),(R u113 Z2714 113),(R Z4436 u102 102)⟩,⟨⟨(R u20 Z942 20),Z6660,(R u20 Z942 20),(R u20 Z942 20)⟩,Z1733,(R Z2996 u124 124),(R (R Z4897 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5572 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,Z7018,Z1196,Z1196⟩,Z2242,Z3501⟩,⟨⟨Z343,(R (R (R Z5799 u60 60) u102 102) u124 124),Z343,Z343⟩,Z1391,(R u113 Z2509 113),Z3816⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6256,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1530 93),Z2778,(R (R Z4601 u102 102) u112 112)⟩,⟨⟨(R u20 Z995 20),Z6735,(R u20 Z995 20),(R u20 Z995 20)⟩,Z1822,(R Z3049 u124 124),(R (R (R Z5162 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5640 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 Z1231 120),Z7276,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u45 Z2304 45),Z3589⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1413,(R u113 Z2551 113),Z3875⟩,⟨⟨(R Z745 u16 16),Z6460,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u29 Z1568 29),(R u120 (R u103 Z2823 103) 120),(R (R Z4727 u60 60) u124 124)⟩,⟨⟨(R u20 Z1015 20),Z6794,(R u20 Z1015 20),(R u20 Z1015 20)⟩,(R u104 (R u103 Z2004 103) 104),(R u64 Z3216 64),(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5701 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,Z7516,Z1328,Z1328⟩,(R u45 Z2330 45),Z3645⟩,⟨⟨(R Z509 u76 76),Z5984,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u29 Z1472 29),(R u113 Z2602 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6548,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u80 Z1638 80),(R u113 Z2933 113),(R (R (R Z4835 u60 60) u72 72) u124 124)⟩,⟨⟨Z1121,Z6824,Z1121,Z1121⟩,Z2136,Z3327,(R Z5438 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5461 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,Z6830,Z1131,Z1131⟩,Z2159,Z3373⟩,⟨⟨(R u65 Z239 65),(R Z5715 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1337,Z7575,Z1337,Z1337⟩,(R u45 Z2337 45),Z3677⟩,⟨⟨(R u12 Z519 12),Z6008,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u93 Z1484 93),(R u113 Z2613 113),Z4318⟩,⟨⟨Z908,Z6576,Z908,Z908⟩,(R Z1654 u128 128),(R Z2969 u60 60),(R (R (R Z4856 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5529 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1170,Z6894,Z1170,Z1170⟩,Z2209,Z3454⟩,⟨⟨(R Z298 u102 102),(R (R Z5774 u100 100) u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1370,Z7734,Z1370,Z1370⟩,(R u109 (R u103 Z2423 103) 109),Z3763⟩,⟨⟨(R u12 Z573 12),Z6136,(R u12 Z573 12),(R u12 Z573 12)⟩,(R u29 Z1503 29),Z2754,(R Z4519 u102 102)⟩,⟨⟨Z981,Z6682,Z981,Z981⟩,(R (R Z1761 u100 100) u102 102),(R Z3023 u60 60),Z5101⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5585 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1202 20),Z7095,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2253,Z3527⟩,⟨⟨Z356,(R (R Z5809 u102 102) u112 112),Z356,Z356⟩,Z1396,(R u113 Z2518 113),Z3825⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6408,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1535 93),(R Z2809 u56 56),Z4668⟩,⟨⟨(R u20 Z1001 20),Z6743,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1833,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5184 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5651 u60 60) u124 124),Z141,Z141⟩,⟨(R u29 Z1255 29),Z7381,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2315 109),Z3616⟩,⟨⟨(R u12 Z472 12),Z5862,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u20 (R u12 Z1421 12) 20),(R u113 Z2556 113),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u80 Z758 80),Z6484,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u93 Z1583 93),(R u120 (R u104 Z2872 104) 120),(R (R (R Z4765 u60 60) u72 72) u124 124)⟩,⟨⟨(R u93 Z1077 93),Z6806,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u104 (R u103 Z2012 103) 104),Z3263,(R (R Z5295 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,Z6839,Z1139,Z1139⟩,Z2174,Z3393⟩,⟨⟨Z259,(R Z5738 u112 112),Z259,Z259⟩,⟨Z1347,Z7625,Z1347,Z1347⟩,(R u109 Z2362 109),Z3718⟩,⟨⟨Z550,Z6024,Z550,Z550⟩,(R u93 Z1488 93),(R u113 Z2617 113),(R Z4334 u102 102)⟩,⟨⟨(R Z930 u84 84),Z6592,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u49 (R u1 Z1679 1) 49),Z2979,(R (R (R Z4871 u72 72) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5546 u100 100) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1179,Z6913,Z1179,Z1179⟩,Z2225,Z3460⟩,⟨⟨(R Z322 u39 39),(R (R Z5781 u100 100) u112 112),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1382,Z7776,Z1382,Z1382⟩,(R u49 Z2492 49),Z3773⟩,⟨⟨(R u12 Z580 12),Z6192,(R u12 Z580 12),(R u12 Z580 12)⟩,(R u29 Z1507 29),(R Z2758 u56 56),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R Z986 u84 84),Z6704,(R Z986 u84 84),(R Z986 u84 84)⟩,(R Z1788 u39 39),Z3042,(R Z5133 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5612 u100 100) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1207 20),Z7112,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3533⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5840 u60 60) u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1403,(R u49 Z2524 49),Z3848⟩,⟨⟨(R Z693 u16 16),Z6428,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u29 Z1555 29),(R u120 Z2815 120),(R (R (R Z4698 u60 60) u112 112) u124 124)⟩,⟨⟨(R u20 Z1005 20),Z6753,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u109 (R u103 Z1911 103) 109),(R u64 Z3169 64),(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5675 u102 102) u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1286 93),Z7494,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2319 109),Z3632⟩,⟨⟨Z492,(R (R Z5872 u60 60) u124 124),Z492,Z492⟩,(R u20 (R u12 Z1430 12) 20),(R u49 Z2576 49),(R (R (R Z4040 u60 60) u72 72) u124 124)⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z6512,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,(R u93 Z1593 93),(R u120 (R u104 Z2882 104) 120),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1095,Z6811,Z1095,Z1095⟩,(R u103 Z2021 103),(R u64 Z3280 64),(R (R (R Z5304 u60 60) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1144,Z6849,Z1144,Z1144⟩,Z2178,Z3399⟩,⟨⟨Z267,(R (R (R Z5744 u60 60) u112 112) u124 124),Z267,Z267⟩,⟨Z1354,Z7637,Z1354,Z1354⟩,(R u45 Z2385 45),Z3735⟩,⟨⟨Z556,Z6055,Z556,Z556⟩,(R u93 Z1493 93),(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z4384 u100 100)⟩,⟨⟨Z934,Z6640,Z934,Z934⟩,(R u113 (R u65 Z1705 65) 113),(R Z2993 u124 124),(R (R (R Z4891 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,Z6971,Z1190,Z1190⟩,Z2239,Z3467⟩,⟨⟨Z340,(R Z5788 u100 100),Z340,Z340⟩,⟨Z1388,Z7844,Z1388,Z1388⟩,(R u113 Z2506 113),Z3799⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z6228,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R u93 Z1527 93),(R u120 Z2771 120),(R Z4584 u100 100)⟩,⟨⟨(R u20 Z992 20),Z6720,(R u20 Z992 20),(R u20 Z992 20)⟩,(R Z1815 u100 100),(R Z3046 u124 124),(R Z5158 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5633 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1215,Z7231,Z1215,Z1215⟩,(R u45 Z2297 45),Z3566⟩,⟨⟨(R u1 Z408 1),(R (R Z5850 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1408,(R u49 Z2531 49),Z3861⟩,⟨⟨(R u80 Z712 80),Z6444,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u29 Z1565 29),(R u120 Z2820 120),(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R u20 Z1009 20),Z6770,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R Z1945 u40 40),(R Z3208 u128 128),(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5697,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1304,Z7505,Z1304,Z1304⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨(R Z506 u76 76),Z5968,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R u49 Z2587 49),(R Z4154 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6528,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u64 Z1624 64),(R u113 Z2921 113),(R (R (R Z4823 u60 60) u72 72) u124 124)⟩,⟨⟨Z1117,Z6818,Z1117,Z1117⟩,(R u109 Z2110 109),Z3320,(R (R Z5311 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5507 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z6869,Z1148,Z1148⟩,Z2187,Z3434⟩,⟨⟨(R Z294 u72 72),(R (R Z5754 u100 100) u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1358,Z7691,Z1358,Z1358⟩,(R u109 (R u103 Z2419 103) 109),Z3759⟩,⟨⟨(R Z562 u76 76),Z6074,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1498 93),(R u113 Z2720 113),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R u20 Z943 20),Z6664,(R u20 Z943 20),(R u20 Z943 20)⟩,Z1735,Z2997,(R (R (R Z4901 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5574 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,Z7029,Z1197,Z1197⟩,(R u12 Z2246 12),Z3506⟩,⟨⟨(R u103 Z344 103),(R (R Z5802 u102 102) u112 112),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1392,(R u113 Z2511 113),Z3818⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6268,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u93 Z1531 93),(R Z2785 u102 102),(R (R (R Z4611 u60 60) u102 102) u124 124)⟩,⟨⟨(R u20 Z996 20),Z6736,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1826,(R Z3050 u124 124),(R Z5163 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u120 Z1236 120),Z7285,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u45 Z2306 45),Z3591⟩,⟨⟨Z455,(R Z5855 u112 112),Z455,Z455⟩,Z1414,(R u113 Z2552 113),Z3877⟩,⟨⟨(R Z746 u16 16),Z6468,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u29 Z1569 29),(R u103 Z2827 103),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨Z1042,Z6795,Z1042,Z1042⟩,(R u104 (R u103 Z2006 103) 104),(R Z3258 u128 128),(R (R (R Z5274 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨Z218,(R (R Z5705 u60 60) u124 124),Z218,Z218⟩,⟨Z1330,Z7559,Z1330,Z1330⟩,(R u45 Z2331 45),Z3649⟩,⟨⟨(R Z511 u76 76),Z5988,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u29 Z1473 29),(R u113 Z2603 113),(R Z4216 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6552,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u80 Z1640 80),(R u113 Z2934 113),(R (R Z4839 u72 72) u100 100)⟩,⟨⟨Z1122,Z6825,Z1122,Z1122⟩,Z2150,Z3333,(R (R Z5440 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16687 ok16687)
