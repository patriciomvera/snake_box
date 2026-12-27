import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 891820488761327684) (lf 90117)) (node (lf 26941189349415) (lf 136350381572168) (lf 7969876236634862157862) (lf 26941189349415)) (node (lf 14430134419) (lf 7084369473998944649260) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 117653516222540) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 3383707) (lf 1130538762775740532) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 1135043456478969976) (lf 1153049061109858372) (lf 9002839869819446395028)) (node (lf 1007699) (lf 819750794525327406) (lf 1007699) (lf 1007699)) (node (lf 9372063017957162926262) (lf 91269867290632) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269907) (lf 783720904101576748) (lf 1062939679260966924) (lf 1269907)) (node (lf 2056371) (lf 9298023791147809767454) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 864790090944610356) (lf 1990891) (lf 1990891)) (node (lf 141304358887615) (lf 138004547862542) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127004935774343) (lf 98966986031156) (lf 1153055654958497812) (lf 127004935774343)) (node (lf 1663171) (lf 7084369471799921393704) (lf 1663171) (lf 1663171)) (node (lf 136355080093924) (lf 1116992771199860790) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309861) (lf 1130537657895387172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3473761) (lf 140754334285892) (lf 1335443)) (node (lf 130853629149350) (lf 138551552344140) (lf 108863999754288) (lf 130853629149350)) (node (lf 65426780905495) (lf 9298023798844391161900) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 138546787516492) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 172051) (lf 819744752982736926) (lf 90163174998024) (lf 172051)) (node (lf 101717107859607) (lf 9150341752166807830558) (lf 1153051261475323992) (lf 101717107859607)) (node (lf 1810525) (lf 9298023799943902789678) (lf 1810525) (lf 1810525)) (node (lf 141303956299993) (lf 130852286480392) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1581215) (lf 94568939520044) (lf 140748628738062) (lf 1581215)) (node (lf 12953559221) (lf 86868935475230) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1144013269854945332) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 101165002874900) (lf 3162371) (lf 3162371))) (node (node (lf 26940786647049) (lf 963877534855512118) (lf 1062950677196406806) (lf 26940786647049)) (node (lf 125357547602052) (lf 963862685005971496) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 105560633081920) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 1130533259983028262) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 1130531064315183192) (lf 13221798021)) (node (lf 11216124835161333661736) (lf 139648916504660) (lf 140751984590896) (lf 11216124835161333661736)) (node (lf 9076798001593970114710) (lf 963864884029325356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511255) (lf 139646433362004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 2080563219) (lf 89620801781790) (lf 17180262408) (lf 2080563219)) (node (lf 101717107974313) (lf 6715398556030482104350) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604055) (lf 95665028497454) (lf 8523604055) (lf 8523604055)) (node (lf 9445854497302812360888) (lf 137999849668620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88255274414891845003001860) (lf 878307492130979886) (lf 828744804740546580) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 9298275992726942973982) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 1135006070466281524) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 85222217875478) (lf 3227913) (lf 3227913))) (node (node (lf 3154485291) (lf 105564055699520) (lf 7969741127546529169444) (lf 3154485291)) (node (lf 57730333745221) (lf 963862686750916648) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307833233580) (lf 1116998268757999680) (lf 130307833233580) (lf 130307833233580)) (node (lf 3391803) (lf 138003205521456) (lf 3391803) (lf 3391803)))) (node (node (node (lf 108862792450183) (lf 3309943) (lf 1108013062084804712) (lf 108862792450183)) (node (lf 11363464594523139899412) (lf 136347495694403) (lf 1071975470918910040) (lf 11363464594523139899412)) (node (lf 8120901717) (lf 1135001672419770412) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672215) (lf 1135043453861691488) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145159) (lf 92369916067880) (lf 1098987168514752520) (lf 118209782145159)) (node (lf 1007677) (lf 9150395795362336374814) (lf 1007677) (lf 1007677)) (node (lf 827459) (lf 9298276001523035996206) (lf 827459) (lf 827459)) (node (lf 141304224719085) (lf 135250333057036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 1135002774548742190) (lf 1071938082557001748) (lf 1368103)) (node (lf 1441187619047702576) (lf 783718699239850024) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15503777959) (lf 100061195894838) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 137999715532836) (lf 3522841) (lf 3522841))) (node (node (lf 59926672416781) (lf 1135014321366990912) (lf 8707908128071660404772) (lf 59926672416781)) (node (lf 12249124504285601153092) (lf 7895990184446622285868) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718383) (lf 7516880968) (lf 17114718383) (lf 17114718383)) (node (lf 3293509) (lf 138001998348358) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 1044942876092203076) (lf 286731)) (node (lf 61026184060943) (lf 139651063988296) (lf 1153029267886997542) (lf 61026184060943)) (node (lf 48933972254741) (lf 819749696624312364) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867123) (lf 138546787287116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1215997189164187654) (lf 3506559) (lf 3221323784) (lf 1215997189164187654)) (node (lf 30239992635415) (lf 1144050657881211000) (lf 8707836089169320017990) (lf 30239992635415)) (node (lf 1810635) (lf 819750796135940142) (lf 1810635) (lf 1810635)) (node (lf 66528440393817) (lf 12349300744) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 156136825323532) (lf 878300894926897196) (lf 129754720993292) (lf 156136825323532)) (node (lf 9224227824150015983770) (lf 1116979577060130846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 9371810779537410097204) (lf 1990819) (lf 1990819)) (node (lf 9445881521099197104318) (lf 138005084798990) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6715398561535624495238) (lf 1116991674574110772) (lf 747680004737122326) (lf 6715398561535624495238)) (node (lf 42336097181701) (lf 9297978760649094119464) (lf 42336097181701) (lf 42336097181701)) (node (lf 136355080093864) (lf 1135007169977909302) (lf 136355080093864) (lf 136355080093864)) (node (lf 3309863) (lf 91269867372582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3162467) (lf 1130531063107223622) (lf 872488965)) (node (lf 26941189365801) (lf 117653516222531) (lf 130854232637488) (lf 26941189365801)) (node (lf 103367511405016791359471638) (lf 963864884029227052) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905641205941) (lf 1144052852273938508) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 434197) (lf 86866250719262) (lf 140748494503944) (lf 434197)) (node (lf 135801968418983) (lf 6641602572536254922782) (lf 9076861061328427384936) (lf 135801968418983)) (node (lf 794717) (lf 963865983540854830) (lf 794717) (lf 794717)) (node (lf 136905775325369) (lf 135250333057032) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 319523) (lf 107213927350316) (lf 17181376526) (lf 319523)) (node (lf 16980091061) (lf 963857188119035934) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 1135006070466052148) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 891797948303196180) (lf 3227907) (lf 3227907))) (node (node (lf 10920940888539839889416) (lf 107214598307894) (lf 8781532967083465801750) (lf 10920940888539839889416)) (node (lf 12027736542807803314182) (lf 1134999473396187176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792478765) (lf 963875879145603136) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195187) (lf 1130537658029604902) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1130534362850115672) (lf 1543577607)) (node (lf 7717969971) (lf 117660831187030) (lf 140753326932016) (lf 7717969971)) (node (lf 66526426882133) (lf 1135001672419541036) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440148023) (lf 1117010363385905238) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838725143) (lf 1134996726899245086) (lf 127555697704968) (lf 5838725143)) (node (lf 136901614297257) (lf 7895990176750040891422) (lf 136901614297257) (lf 136901614297257)) (node (lf 17114587351) (lf 963865984212058158) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 16845832204) (lf 1040507) (lf 1040507))) (node (node (lf 125905692598437) (lf 107214061240366) (lf 8559964871516177481748) (lf 125905692598437)) (node (lf 12953575583) (lf 6641602578033813061672) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 7896071254737473241142) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 891797948437413910) (lf 3178765) (lf 3178765))) (node (node (lf 11745468587) (lf 963877535526600768) (lf 1044925280483147812) (lf 11745468587)) (node (lf 12101532535098123534404) (lf 1116985074618466344) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129856929839) (lf 1135012667536048192) (lf 62129856929839) (lf 62129856929839)) (node (lf 3522875) (lf 138004547862576) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899282953) (lf 3449251) (lf 1071986464089030764) (lf 4899282953)) (node (lf 101716973740197) (lf 138551552344160) (lf 140753059119208) (lf 101716973740197)) (node (lf 1777878) (lf 9372080991117006307372) (lf 1777878) (lf 1777878)) (node (lf 136905775308983) (lf 1144052852273938544) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870385950048390) (lf 963877533915988008) (lf 1062968266563715080) (lf 963870385950048390)) (node (lf 11585104751533025017898) (lf 819741998700740638) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 942147) (lf 819754093060210740) (lf 942147) (lf 942147)) (node (lf 9445872513900345000124) (lf 90170355646478) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724199943) (lf 1144021519413788718) (lf 972878684514615316) (lf 30239724199943)) (node (lf 141300197744825) (lf 783718701655769128) (lf 141300197744825) (lf 141300197744825)) (node (lf 66528037642313) (lf 1116992771199696950) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 1130511269615927332) (lf 3473693) (lf 3473693))) (node (node (lf 90673421238059478307651596) (lf 1144021520621748288) (lf 101166210220070) (lf 90673421238059478307651596)) (node (lf 12249124504285601103884) (lf 9297942734051098345516) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856913457) (lf 117654187327560) (lf 62129856913457) (lf 62129856913457)) (node (lf 3227975) (lf 138004280049768) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1071964473856475204) (lf 1138821)) (node (lf 61026049777679) (lf 13086916684) (lf 1153040263003439142) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 9371765739143089799212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 1117010363385823308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570224147) (lf 13087146019) (lf 118753161494536) (lf 5570224147)) (node (lf 65424633159703) (lf 6346436652957855711262) (lf 8707908146763358076998) (lf 65424633159703)) (node (lf 2056415) (lf 9371765740242601426990) (lf 2056415) (lf 2056415)) (node (lf 1693419988264583256) (lf 108862053597192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302559) (lf 878307491996762156) (lf 140751984590860) (lf 1302559)) (node (lf 532541) (lf 963857187447865374) (lf 532541) (lf 532541)) (node (lf 7852597349) (lf 1116991671688036404) (lf 7852597349) (lf 7852597349)) (node (lf 141304358969537) (lf 698140415546802196) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8486322024707295297670) (lf 1144013272338382900) (lf 101165136478230) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 864783493069537320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742795) (lf 105558217130048) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 882796796832153638) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1130534361642156102) (lf 1409392645)) (node (lf 62125695688745) (lf 13087014996) (lf 891820483057057840) (lf 62125695688745)) (node (lf 135804250415255) (lf 1135001672419442732) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135043461982863540) (lf 1135024762163740756) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5704687637) (lf 107212987531294) (lf 891803990382395400) (lf 5704687637)) (node (lf 135801968320663) (lf 774706002963824670) (lf 9076897092324469669996) (lf 135801968320663)) (node (lf 8389369933) (lf 963865983540887598) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238745) (lf 10401988620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1368227) (lf 1144008874291871788) (lf 140751984590862) (lf 1368227)) (node (lf 4362592311) (lf 9371909846634584522782) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 9150548929844295155764) (lf 16443547845) (lf 16443547845)) (node (lf 3416479) (lf 1130531059751780372) (lf 3416479) (lf 3416479))) (node (node (lf 128105521160357) (lf 1135007172595253302) (lf 1153049058022850582) (lf 128105521160357)) (node (lf 14430036103) (lf 92365419806760) (lf 14430036103) (lf 14430036103)) (node (lf 68726792429645) (lf 1135012667535818816) (lf 68726792429645) (lf 68726792429645)) (node (lf 3424565) (lf 12349300784) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 140751984877656) (lf 2617368583)) (node (lf 16308936883) (lf 1135024764781297750) (lf 140753998102576) (lf 16308936883)) (node (lf 6510288983) (lf 9150548925446248644652) (lf 6510288983) (lf 6510288983)) (node (lf 69826975031351) (lf 1135024762163953750) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836371475) (lf 774711505823563816) (lf 972885277557686280) (lf 47830836371475)) (node (lf 136902151184553) (lf 9297942726354516951070) (lf 136902151184553) (lf 136902151184553)) (node (lf 17114587295) (lf 9371909855430677545006) (lf 17114587295) (lf 17114587295)) (node (lf 2056435) (lf 118757658394636) (lf 2056435) (lf 2056435))) (node (node (lf 125906229502117) (lf 963865988708352046) (lf 8560027921910960783380) (lf 125906229502117)) (node (lf 17114325175) (lf 7895981175048344272936) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 9298023804341949300790) (lf 16577798375) (lf 16577798375)) (node (lf 3244303) (lf 1062934734277804054) (lf 3244303) (lf 3244303))) (node (node (lf 15772016811) (lf 107215269396544) (lf 1062950678135930916) (lf 15772016811)) (node (lf 7181279307) (lf 1134999473396514856) (lf 7181279307) (lf 7181279307)) (node (lf 69826438291503) (lf 9372081002112122585152) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440961) (lf 138005084799024) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885804043) (lf 3375485) (lf 1130538762238869612) (lf 2885804043)) (node (lf 101716973625493) (lf 139651063988320) (lf 140753461772398) (lf 101716973625493)) (node (lf 2031833) (lf 810743596075876398) (lf 2031833) (lf 2031833)) (node (lf 140204310323415) (lf 16844423176) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972877333) (lf 107213658783784) (lf 1108015258624950280) (lf 5972877333)) (node (lf 1548443) (lf 9150404802561591132190) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 819754095744565300) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529118) (lf 16845832206) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811084653856798556166) (lf 98961147199523) (lf 1098979474081218580) (lf 88859811084653856798556166)) (node (lf 17248559289) (lf 7084360464600666636328) (lf 17248559289) (lf 17248559289)) (node (lf 108807751488355205487820872) (lf 100063075008566) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 1130522264732368932) (lf 3408159) (lf 3408159))) (node (node (lf 130304812884133) (lf 5637734467) (lf 1062940778772693030) (lf 130304812884133)) (node (lf 130856783528134) (lf 810742495758942252) (lf 130856783528134) (lf 130856783528134)) (node (lf 1657386792662171696) (lf 136347495694408) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3457353) (lf 138004682702958) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1107993270875504708) (lf 1204359)) (node (lf 131403384971431) (lf 13087014988) (lf 9076861025044543668262) (lf 131403384971431)) (node (lf 1761367) (lf 7896071249239915102252) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 136347495694412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 101165002031112) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 756691604454309918) (lf 8707908156658962727000) (lf 11437512780695877238806)) (node (lf 1728667) (lf 7896071250339426730030) (lf 1728667) (lf 1728667)) (node (lf 141303956300021) (lf 127553751547912) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1288081174635470862) (lf 107213927055404) (lf 101165136265230) (lf 1288081174635470862)) (node (lf 8389107765) (lf 1134993975838081054) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 98962489573428) (lf 7315693637) (lf 7315693637)) (node (lf 1157564759124410560) (lf 1130494775867523092) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 57727112241189) (lf 100060658843683) (lf 1107967979624464406) (lf 57727112241189)) (node (lf 15302435010) (lf 9150449844055423057960) (lf 15302435010) (lf 15302435010)) (node (lf 15906726091) (lf 1144019866924679232) (lf 15906726091) (lf 15906726091)) (node (lf 3457325) (lf 1130522264866586662) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 1130538759688732742) (lf 4630683653)) (node (lf 62126769446957) (lf 136347495596099) (lf 140750776483888) (lf 62126769446957)) (node (lf 8191327264458147414166) (lf 94565516804140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 138546787385428) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 963877533244899358) (lf 107756703318024) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 9150359766565317345310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1135002771931103278) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 85222217662476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29140078370853) (lf 819750793317302307) (lf 140753461166094) (lf 29140078370853)) (node (lf 4228309039) (lf 1144001175227203614) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 1116991671688233012) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 140754333892628) (lf 3547567) (lf 3547567))) (node (node (lf 1044936279962468516) (lf 105564055601216) (lf 1153056754604359702) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 92365419872296) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 9150548936441364922432) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424567) (lf 138001863180336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 1071984265065775208) (lf 4765048839)) (node (lf 1482805) (lf 10939662432) (lf 972886383511928902) (lf 1482805)) (node (lf 66526963769429) (lf 1116987273641721900) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204444672243) (lf 9372081014206750490710) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145171) (lf 810740302842593320) (lf 972886377069330440) (lf 118209782145171)) (node (lf 1116998273120764072) (lf 810734799445983262) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 193520556818524) (lf 1144009971320225838) (lf 193520556818524) (lf 193520556818524)) (node (lf 14020088513050675347516) (lf 138004547862540) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113757855906) (lf 107214061436974) (lf 9002758786880050085908) (lf 8412526040113757855906)) (node (lf 1581121) (lf 9371720700947792756776) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 100063074910262) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 140754333909014) (lf 3375385) (lf 3375385))) (node (node (lf 24741897609229) (lf 1116998271643877440) (lf 7969885242734605287460) (lf 24741897609229)) (node (lf 59928551710789) (lf 7084333445201925619756) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 138546787221576) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 17181925424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 3020005381) (lf 3473789) (lf 1108016360619688046) (lf 3020005381)) (node (lf 134702322458773) (lf 138546787516483) (lf 1153030369411907652) (lf 134702322458773)) (node (lf 1007709) (lf 9150395804158429397038) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968363734) (lf 137998641561608) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 153937533648916) (lf 1134999476013858856) (lf 81367081844748) (lf 153937533648916)) (node (lf 1564827) (lf 864777995511398430) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 864790089333997620) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 118757658394638) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 96218610196615) (lf 98961684193332) (lf 9002983966861419020308) (lf 96218610196615)) (node (lf 614467) (lf 810740298346299432) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 9150548930943806783542) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522847) (lf 1130533259848810532) (lf 3522847) (lf 3522847))) (node (node (lf 129754989961386) (lf 10939531336) (lf 972878685722574886) (lf 129754989961386)) (node (lf 7718232147) (lf 810742497369554988) (lf 7718232147) (lf 7718232147)) (node (lf 7986913395) (lf 139646433361992) (lf 7986913395) (lf 7986913395)) (node (lf 3490125) (lf 138005219573878) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 1130512371275055172) (lf 286725)) (node (lf 26941189349391) (lf 136352529055816) (lf 8707745999584586399782) (lf 26941189349391)) (node (lf 64327135158341) (lf 819749695282135084) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 6443139148) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603750407) (lf 3408255) (lf 140754334679156) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 1135043458626453624) (lf 9076861041537218084932) (lf 9002857884217955877012)) (node (lf 12765696389844770111562) (lf 819750794793762862) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372058511608756486326) (lf 137999849668616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 878297596391964716) (lf 91262686642188) (lf 1269899)) (node (lf 1400987) (lf 86867056328734) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 864790092018352180) (lf 1925315) (lf 1925315)) (node (lf 9445881521099734106334) (lf 130852286480398) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059360903) (lf 98962489499700) (lf 738672805482364950) (lf 100617059360903)) (node (lf 1728707) (lf 7896026211044618059816) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 1135007169977778230) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 1107975678689460260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3490145) (lf 972886381565771846) (lf 1597587)) (node (lf 130854635823274) (lf 139648916504652) (lf 118759604551728) (lf 130854635823274)) (node (lf 103367511432038939215151174) (lf 9371810775139363586092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 139646433361996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3556941843) (lf 878301993499017246) (lf 101166075904008) (lf 3556941843)) (node (lf 135802102669479) (lf 9297915704756752678942) (lf 1153052360986968152) (lf 135802102669479)) (node (lf 6510321749) (lf 9371810776238875213870) (lf 6510321749) (lf 6510321749)) (node (lf 141303956299961) (lf 138004682096648) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1573022) (lf 94564442988588) (lf 12348424206) (lf 1573022)) (node (lf 12953559213) (lf 1116979577060229150) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 963869282075836468) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 138001058529300) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128485) (lf 100062001020963) (lf 1071957876451164182) (lf 57727649128485)) (node (lf 1630279) (lf 92365419773992) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 1116998268757835840) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178801) (lf 1071947981182058534) (lf 3178801) (lf 3178801)))) (node (node (node (lf 107763146588293) (lf 3309933) (lf 1062968269717995608) (lf 107763146588293)) (node (lf 1466419) (lf 139646433132611) (lf 1062977062656868400) (lf 1466419)) (node (lf 1777753) (lf 94564443127852) (lf 1777753) (lf 1777753)) (node (lf 69827109511223) (lf 1135043453861691476) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3691175955) (lf 107212987826206) (lf 107764488110088) (lf 3691175955)) (node (lf 136901614297269) (lf 783713201413275678) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376054815) (lf 1116988373153251374) (lf 6376054815) (lf 6376054815)) (node (lf 9445854497302812229816) (lf 10402267148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88255274414894044026257412) (lf 95662343831587) (lf 7231799298206673846292) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 9372062969021915398174) (lf 8523341855) (lf 8523341855)) (node (lf 7986864231) (lf 1144013269855240244) (lf 7986864231) (lf 7986864231)) (node (lf 3260681) (lf 101165472858134) (lf 3260681) (lf 3260681))) (node (node (lf 3154468875) (lf 105558753960000) (lf 1153012775078117412) (lf 3154468875)) (node (lf 48933166948361) (lf 9298122875837170237480) (lf 48933166948361) (lf 48933166948361)) (node (lf 138554371817644) (lf 1135012667535917120) (lf 138554371817644) (lf 138554371817644)) (node (lf 3440955) (lf 127553751547952) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2751537159) (lf 3375481) (lf 1130538761970434152) (lf 2751537159)) (node (lf 11363716799950764785700) (lf 136352529055840) (lf 1108004267937939544) (lf 11363716799950764785700)) (node (lf 6510288969) (lf 1144008871808729132) (lf 6510288969) (lf 6510288969)) (node (lf 140204444672183) (lf 1144050653250650208) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 819742003734659206) (lf 92369916100648) (lf 1107994367903711240) (lf 819742003734659206)) (node (lf 516147) (lf 9297969747952281223198) (lf 516147) (lf 516147)) (node (lf 843843) (lf 9372062977818008420398) (lf 843843) (lf 843843)) (node (lf 141304224719037) (lf 17181138956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 30239724216359) (lf 1135002771931029550) (lf 1098959680723877908) (lf 30239724216359)) (node (lf 175926223028272) (lf 783718699776720936) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266164902) (lf 963870381587398710) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 101166076878884) (lf 3375389) (lf 3375389))) (node (node (lf 59926403915789) (lf 1144019866924613667) (lf 1153049058962374692) (lf 59926403915789)) (node (lf 12249124496039062568972) (lf 783720899605282860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144045712696983726) (lf 136347495596104) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342661) (lf 118759605100632) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 1130531062973005892) (lf 548875)) (node (lf 25841409253391) (lf 5637767203) (lf 7969885243834116915238) (lf 25841409253391)) (node (lf 64327403610133) (lf 819749697698054188) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306159701) (lf 139646433132620) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 3539327) (lf 90162369511432) (lf 1204243)) (node (lf 65424633258023) (lf 1144052854756982908) (lf 8781623065464292442182) (lf 65424633258023)) (node (lf 2056413) (lf 819750797209681966) (lf 2056413) (lf 2056413)) (node (lf 66528440295513) (lf 16845832200) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 156136825651220) (lf 819749693805658147) (lf 17181376524) (lf 156136825651220)) (node (lf 1548349) (lf 1134993975838048286) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 98961684234292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9408965512754617893054) (lf 135250333057038) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322024707362447522) (lf 1135006073083625524) (lf 828753600967917590) (lf 8486322024707362447522)) (node (lf 55531042086981) (lf 9371765736944066543656) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080077480) (lf 1144014369366868022) (lf 136355080077480) (lf 136355080077480)) (node (lf 3326247) (lf 137999849750566) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1062958374113345606) (lf 1409359877)) (node (lf 35737416622125) (lf 117660831105108) (lf 134152767569968) (lf 35737416622125)) (node (lf 103367511432038939215052822) (lf 94564443029548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 117654187327572) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 696341) (lf 107212987498526) (lf 91262686642184) (lf 696341)) (node (lf 135801968418967) (lf 6715389548831227346974) (lf 1153051262549065832) (lf 135801968418967)) (node (lf 6241820749) (lf 95663954657326) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283625) (lf 138005219033096) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 352291) (lf 1116987276527599660) (lf 140750642249742) (lf 352291)) (node (lf 16980091053) (lf 963857189192777758) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 1144013269855010868) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 1130512368053829652) (lf 3293443) (lf 3293443))) (node (node (lf 101716168335525) (lf 100066497790006) (lf 8707836062781040951318) (lf 101716168335525)) (node (lf 98531217821732469624815622) (lf 1144006672785145896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930637) (lf 105559559405632) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326259) (lf 1130538757541249062) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 1130537661385048152) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 117660831318102) (lf 1108016358136594480) (lf 92487031301390908245950482)) (node (lf 5973401685) (lf 1144008871808499756) (lf 5973401685) (lf 5973401685)) (node (lf 69826975260759) (lf 1135024762163822678) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691175943) (lf 1135014319085289502) (lf 129754720993288) (lf 3691175943)) (node (lf 106115288703145) (lf 783713203023888414) (lf 106115288703145) (lf 106115288703145)) (node (lf 14967038111) (lf 963865985285799982) (lf 14967038111) (lf 14967038111)) (node (lf 1007723) (lf 107762541953036) (lf 1007723) (lf 1007723))) (node (node (lf 99517145063557) (lf 95668450983982) (lf 1153003977911222292) (lf 99517145063557)) (node (lf 17114341567) (lf 6715389554328785485864) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 864791190456238134) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 1130522263792844822) (lf 3244301) (lf 3244301))) (node (node (lf 11611234443) (lf 105559559241763) (lf 140748494602276) (lf 11611234443)) (node (lf 12101532535098123534344) (lf 1134999473396383784) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129856897071) (lf 1144019866925006912) (lf 62129856897071) (lf 62129856897071)) (node (lf 3350935) (lf 130852286480432) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 1130534364192292972) (lf 9740205152082650513412)) (node (lf 99517816152213) (lf 139646433230883) (lf 1099008063799459948) (lf 99517816152213)) (node (lf 16644776150) (lf 6715425586424339398702) (lf 16644776150) (lf 16644776150)) (node (lf 140204310421719) (lf 9372081032898448162936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851398) (lf 92365419511843) (lf 140751984590856) (lf 963870386419851398)) (node (lf 1564861) (lf 7896026205547059920926) (lf 1564861) (lf 1564861)) (node (lf 548899) (lf 819754093328646196) (lf 548899) (lf 548899)) (node (lf 9445872513899808129212) (lf 91269867290638) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 56628540203047) (lf 819754099167117364) (lf 1044936278552674324) (lf 56628540203047)) (node (lf 17248559295) (lf 9297942731852075089960) (lf 17248559295) (lf 17248559295)) (node (lf 66528037642281) (lf 1135007169977614390) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 891802896575283236) (lf 3490077) (lf 3490077))) (node (node (lf 90673421238057828838834188) (lf 5100863523) (lf 882796790993518630) (lf 90673421238057828838834188)) (node (lf 1663175) (lf 9371729710346070769708) (lf 1663175) (lf 1663175)) (node (lf 62129722695729) (lf 1117010363385823304) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293511) (lf 129754721378412) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1130534361507938372) (lf 1204357)) (node (lf 91276186993368266130636814) (lf 117660831105100) (lf 8707908129171172032550) (lf 91276186993368266130636814)) (node (lf 102762974708232082422267924) (lf 864785691287486508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528305913909) (lf 1135024762163740748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10109185075051545919507) (lf 136350381572163) (lf 129749619949576) (lf 10109185075051545919507)) (node (lf 11437260579116744491030) (lf 6420223629252828135454) (lf 1153049061244076102) (lf 11437260579116744491030)) (node (lf 1826971) (lf 864786790799114286) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 138001997414408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1288063580368977934) (lf 107213927022636) (lf 1062977062656868364) (lf 1288063580368977934)) (node (lf 8389140541) (lf 86867861667870) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 1135006070465953844) (lf 7047258181) (lf 7047258181)) (node (lf 141304224751809) (lf 1130485979774369812) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1384489) (lf 1144021519816441908) (lf 972859988790083606) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 7896071247040891846696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 105558754000960) (lf 7449960491) (lf 7449960491)) (node (lf 3260715) (lf 1130511269750145062) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 1098987171132375110) (lf 2483134469)) (node (lf 62126769446959) (lf 7516880963) (lf 1044942872669356080) (lf 62126769446959)) (node (lf 118211661586583) (lf 94563637755948) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498612) (lf 1144031961552699476) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 89620801552414) (lf 972868784883023880) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 7895981169550786134046) (lf 1153055660864077932) (lf 7010591510958326464662)) (node (lf 761933) (lf 95663954690094) (lf 761933) (lf 761933)) (node (lf 136905641238713) (lf 85222083428364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1400995) (lf 1144021519279570988) (lf 1062977062656868366) (lf 1400995)) (node (lf 4362592303) (lf 86868935573534) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 9298122882434240004148) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 1062934734143586324) (lf 3449251) (lf 3449251))) (node (node (lf 101166412513444) (lf 1135007169977540662) (lf 9076861016248450646038) (lf 101166412513444)) (node (lf 1035945575395639430) (lf 92366493548584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429613) (lf 1144019866924777536) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522869) (lf 12349038640) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764852231) (lf 3178869) (lf 140754334449752) (lf 4764852231)) (node (lf 12282388627) (lf 1135024762163740739) (lf 972885284000301124) (lf 12282388627)) (node (lf 5973401673) (lf 9298122878036193493036) (lf 5973401673) (lf 5973401673)) (node (lf 65427854778423) (lf 1144031961552912470) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 47832447049751) (lf 774711499381112872) (lf 1044942872669356040) (lf 47832447049751)) (node (lf 1116998273120780468) (lf 9371729702649489375262) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1585320401457348696) (lf 95665028595758) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056427) (lf 127553751547916) (lf 2056427) (lf 2056427))) (node (node (lf 125905692565637) (lf 963877534318641198) (lf 1153011674492731412) (lf 125905692565637)) (node (lf 12819226783) (lf 774711501327269928) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 9371810780636921724982) (lf 15638257863) (lf 15638257863)) (node (lf 3260687) (lf 1071941933532561430) (lf 3260687) (lf 3260687))) (node (node (lf 8633859947400709554314) (lf 105564055928896) (lf 1107986674409717796) (lf 8633859947400709554314)) (node (lf 12175328511995280900106) (lf 9298275998224501112872) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13503521126143666995246) (lf 5637767240) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3473729) (lf 135250333057072) (lf 3473729) (lf 3473729)))) (node (node (node (lf 111062084173963) (lf 3391869) (lf 140754334613612) (lf 111062084173963)) (node (lf 134702591025317) (lf 136347495825443) (lf 140753864425588) (lf 134702591025317)) (node (lf 778333) (lf 7896017207143898185774) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 10401988616) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972877321) (lf 92369916395560) (lf 140753326931976) (lf 5972877321)) (node (lf 2056381) (lf 9297978755151535980574) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 9150404814656219037748) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529086) (lf 107762541953038) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811120682653817520134) (lf 98966985867316) (lf 1107986673335975956) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 810740296735686696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751488355205487820840) (lf 1144014369366638646) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440927) (lf 1044925283906158628) (lf 3440927) (lf 3440927))) (node (node (lf 103365704237220) (lf 13086916680) (lf 1098969576328527910) (lf 103365704237220)) (node (lf 1728595) (lf 810742496027377708) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 138546787385416) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3162443) (lf 134152767889524) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1130538759554515012) (lf 1335431)) (node (lf 131404458746023) (lf 7516815395) (lf 1153051258119880742) (lf 131404458746023)) (node (lf 65426915254343) (lf 864785692898099244) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434528969722038816768052) (lf 138546787385420) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 82466593488904) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 7895963155152276619294) (lf 1153049062452035672) (lf 11437512784544503480342)) (node (lf 2056395) (lf 864786792409727022) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 138004279394312) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777367054) (lf 94568939421740) (lf 140747554865166) (lf 10551960982613777367054)) (node (lf 499757) (lf 1144001175227039774) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 98963563315252) (lf 7315693605) (lf 7315693605)) (node (lf 141304291885248) (lf 85222083657748) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 26940786663433) (lf 100066497495094) (lf 140747555078166) (lf 26940786663433)) (node (lf 13222035588) (lf 9298023796645367906344) (lf 13222035588) (lf 13222035588)) (node (lf 15906726059) (lf 105558754033728) (lf 15906726059) (lf 15906726059)) (node (lf 3506477) (lf 1044926383417786406) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 140750777180230) (lf 4630814725)) (node (lf 62126769446953) (lf 138549404860500) (lf 1044953867785797680) (lf 62126769446953)) (node (lf 9076798002144061571222) (lf 1116987273641558060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511283) (lf 139646433230932) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 98966046916740) (lf 89620801650718) (lf 108856349163528) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 9297933719155262193694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1144009971320061998) (lf 6510338135) (lf 6510338135)) (node (lf 141303956054201) (lf 90170355646476) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 24741763391493) (lf 819750800632234030) (lf 140753998102542) (lf 24741763391493)) (node (lf 4228309023) (lf 1116979577060458526) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 1135006070466150452) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 738675561106538518) (lf 3383707) (lf 3383707))) (node (node (lf 127555698237606) (lf 105557948653632) (lf 747687701318516772) (lf 127555698237606)) (node (lf 57730333745223) (lf 1116985074618368040) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 9298122889031309770816) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473719) (lf 108862053597232) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 1130534363923857512) (lf 11208417415)) (node (lf 64324987412517) (lf 7516979267) (lf 1044943977549987910) (lf 64324987412517)) (node (lf 6510288981) (lf 1135001672419639340) (lf 6510288981) (lf 6510288981)) (node (lf 136905775538391) (lf 136347495825504) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488007) (lf 819747494782369827) (lf 1044943972181000200) (lf 100615985488007)) (node (lf 516157) (lf 7896017198347805163550) (lf 516157) (lf 516157)) (node (lf 193520556818520) (lf 1116988373153480750) (lf 193520556818520) (lf 193520556818520)) (node (lf 14020088513050675216444) (lf 130852286480396) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412490009117514285188) (lf 95668451278894) (lf 101165002260500) (lf 8412490009117514285188)) (node (lf 1441187619047702576) (lf 6715398561528040243240) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911015) (lf 1116992771199664182) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 747687708499165220) (lf 3408153) (lf 3408153))) (node (node (lf 59926403964941) (lf 1116998268757762112) (lf 8560262117887677497380) (lf 59926403964941)) (node (lf 42336231399437) (lf 783720897994670124) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 139646433067080) (lf 17114718439) (lf 17114718439)) (node (lf 3178821) (lf 107764488822852) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5167489029) (lf 3506557) (lf 1130538762373087342) (lf 5167489029)) (node (lf 6936804533563976614036) (lf 138551552344176) (lf 8560262135479863541828) (lf 6936804533563976614036)) (node (lf 778323) (lf 9297969756748374245422) (lf 778323) (lf 778323)) (node (lf 9372063017957968363702) (lf 85222217662472) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 153937533648904) (lf 1144006675268616232) (lf 101165002031116) (lf 153937533648904)) (node (lf 2056383) (lf 7896071241543333707806) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 864790089602433076) (lf 1990887) (lf 1990887)) (node (lf 141304358953199) (lf 127553751547918) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005338443943) (lf 963869287243235380) (lf 1153040261795479572) (lf 127005338443943)) (node (lf 680003) (lf 810740299420041256) (lf 680003) (lf 680003)) (node (lf 108807751488355205353373736) (lf 9298122883533751631926) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 1071946881670430756) (lf 3178789) (lf 3178789))) (node (node (lf 1062952877763674276) (lf 13087014984) (lf 1044936279760633894) (lf 1062952877763674276)) (node (lf 5839151123) (lf 810742498443296812) (lf 5839151123) (lf 5839151123)) (node (lf 7852679219) (lf 1135043453861691464) (lf 7852679219) (lf 7852679219)) (node (lf 3539277) (lf 17181376667) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 972885282054144068) (lf 548869)) (node (lf 26941189316623) (lf 138551552344136) (lf 8781532975879558823974) (lf 26941189316623)) (node (lf 51133264076869) (lf 819749695819005996) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 7516880972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448981879698046982) (lf 3441023) (lf 140753998405750) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 1144050655733727352) (lf 1153051260133146692) (lf 9002857885867424645268)) (node (lf 1827037) (lf 819750795330633774) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 10402267144) (lf 2039929) (lf 2039929))) (node (node (lf 6241296397) (lf 810742494416699427) (lf 12348424204) (lf 6241296397)) (node (lf 2056363) (lf 86867861635102) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 9150449850652492824628) (lf 1925283) (lf 1925283)) (node (lf 9445881521099734106302) (lf 138004682096654) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005875364007) (lf 107214464090164) (lf 828752501456273430) (lf 127005875364007)) (node (lf 1613893) (lf 819747497601056808) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 1144014369366736950) (lf 128108541542568) (lf 128108541542568)) (node (lf 3211559) (lf 140748495478820) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1130522267014070342) (lf 7158066364012550996100)) (node (lf 130854635823270) (lf 139651063988300) (lf 127555697705008) (lf 130854635823270)) (node (lf 103366625961301253300994070) (lf 94563100852268) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028069) (lf 1135043453861691468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704425491) (lf 864780749256523806) (lf 891802890870751240) (lf 5704425491)) (node (lf 135802102669463) (lf 9371702681051725103134) (lf 1153055659521900632) (lf 135802102669463)) (node (lf 6510321741) (lf 95662612480046) (lf 6510321741) (lf 6510321741)) (node (lf 136905775456473) (lf 134150821412872) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1335331) (lf 107213927219244) (lf 118753161773070) (lf 1335331)) (node (lf 16980123837) (lf 1134993975838146590) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 98962489638964) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 882790749048438804) (lf 3195139) (lf 3195139))) (node (node (lf 57727112224777) (lf 100066497658934) (lf 1107986673470193686) (lf 57727112224777)) (node (lf 12027736550504451858498) (lf 92366493515816) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129722712141) (lf 1135012667535753280) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211569) (lf 1130534359494672422) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1130533263338471512) (lf 1105927)) (node (lf 3691421747) (lf 139651063988308) (lf 140753058463792) (lf 3691421747)) (node (lf 53332287348821) (lf 94565516869676) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440279127) (lf 1144052852273938516) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 2080563207) (lf 1116982328389730334) (lf 108863999754248) (lf 2080563207)) (node (lf 106115288719529) (lf 783713201681711134) (lf 106115288719529) (lf 106115288719529)) (node (lf 8523603999) (lf 1135002771931168814) (lf 8523603999) (lf 8523603999)) (node (lf 9187586568371679461560) (lf 16844718092) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 99517413531813) (lf 95668450951214) (lf 7305586274501646270484) (lf 99517413531813)) (node (lf 12953575607) (lf 9372080983420424912926) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 9372080995515052818484) (lf 7449927751) (lf 7449927751)) (node (lf 3293449) (lf 138001058545686) (lf 3293449) (lf 3293449))) (node (node (lf 7181033515) (lf 107215269298240) (lf 101166076002340) (lf 7181033515)) (node (lf 57729259970569) (lf 9371909852132142661672) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554371768492) (lf 1144019866924875840) (lf 138554371768492) (lf 138554371768492)) (node (lf 3473723) (lf 138004279394352) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899020807) (lf 3408249) (lf 140753058881640) (lf 4899020807)) (node (lf 11363716799950764785684) (lf 138549404860512) (lf 140751985377368) (lf 11363716799950764785684)) (node (lf 8120967257) (lf 9298276000423524368428) (lf 8120967257) (lf 8120967257)) (node (lf 136905775440087) (lf 1144052852273938528) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 963857191810515078) (lf 92369916166184) (lf 140750776483848) (lf 963857191810515078)) (node (lf 1007679) (lf 9371756724247253647390) (lf 1007679) (lf 1007679)) (node (lf 843811) (lf 9372080992216517935150) (lf 843811) (lf 843811)) (node (lf 139104664527069) (lf 17181925388) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 25841275035655) (lf 1144009971319816227) (lf 140747420860436) (lf 25841275035655)) (node (lf 175926223011888) (lf 7895990182247599030312) (lf 175926223011888) (lf 175926223011888)) (node (lf 1908841) (lf 100062001201206) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 138001058660388) (lf 3391773) (lf 3391773))) (node (node (lf 90673421238059478307651620) (lf 1144019869408149568) (lf 9076861023945032040484) (lf 90673421238059478307651620)) (node (lf 12249124504285601153036) (lf 783720900679024684) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946281) (lf 138546787287112) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 138003206307928) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 1062957274601717828) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 10939433036) (lf 8560262118987189125158) (lf 61026049810471)) (node (lf 64327135043605) (lf 9150404810258172526636) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 117654187327564) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1543675923) (lf 107214463729699) (lf 91262015356936) (lf 1543675923)) (node (lf 65424633258007) (lf 1144052852273938499) (lf 9076770970644182138950) (lf 65424633258007)) (node (lf 1810587) (lf 9150404811357684154414) (lf 1810587) (lf 1810587)) (node (lf 66528306077785) (lf 107762541953032) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 156136825651212) (lf 819749701120606252) (lf 1062957271447273484) (lf 156136825651212)) (node (lf 4362575925) (lf 1144001175227007006) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 963869282075738164) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 17181138958) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8486285992611741450374) (lf 1135006070465912884) (lf 9076545764274534137878) (lf 8486285992611741450374)) (node (lf 46734412128261) (lf 864783492264230952) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925227) (lf 9372062982216054931510) (lf 1925227) (lf 1925227)) (node (lf 3375401) (lf 101166211096614) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 1130533262130511942) (lf 2483101701)) (node (lf 62125695688749) (lf 10939531348) (lf 135252279214128) (lf 62125695688749)) (node (lf 135804250415303) (lf 94565516771372) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863588) (lf 117655261069396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5704687637) (lf 86866519154718) (lf 101166210138120) (lf 5704687637)) (node (lf 105015642742935) (lf 774706002158518302) (lf 9076870070726705397868) (lf 105015642742935)) (node (lf 8389369941) (lf 95665028399150) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283609) (lf 17181138952) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 417827) (lf 1135001675037114412) (lf 972886377069330446) (lf 417827)) (node (lf 1135012671898681516) (lf 9150548917749667250206) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676933) (lf 963869282746941492) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 1130522263658627092) (lf 3318163) (lf 3318163))) (node (node (lf 128104447402149) (lf 1116992774085738550) (lf 1153040261929697302) (lf 128104447402149)) (node (lf 12027736550504384708614) (lf 92364614500392) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 105560633147456) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375413) (lf 140748629696550) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 1130538760896692312) (lf 4764803079)) (node (lf 12282405043) (lf 1117010363385823299) (lf 140753461166128) (lf 12282405043)) (node (lf 53332287348809) (lf 963864884700430380) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260727) (lf 1144031961552781398) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838921751) (lf 1144003926154002462) (lf 17181376520) (lf 5838921751)) (node (lf 136902151184565) (lf 783713204097630238) (lf 136902151184565) (lf 136902151184565)) (node (lf 2089183) (lf 9150548926545760272430) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 108862053597196) (lf 2072827) (lf 2072827))) (node (node (lf 125906229469349) (lf 107214061273134) (lf 738671705970737172) (lf 125906229469349)) (node (lf 12819292335) (lf 774711499716657192) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 864791191529979958) (lf 6912794663) (lf 6912794663)) (node (lf 3162383) (lf 1044920335768289302) (lf 3162383) (lf 3162383))) (node (node (lf 15772000427) (lf 105564055797824) (lf 972878685588357156) (lf 15772000427)) (node (lf 12101532535098123517960) (lf 1144006672785342504) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 69826572574767) (lf 9298276011418640646208) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375425) (lf 138004682096688) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1099008061853302892) (lf 1006739467)) (node (lf 103916265447589) (lf 139648916504672) (lf 1108015263054217324) (lf 103916265447589)) (node (lf 16644776150) (lf 7084360467899201519662) (lf 16644776150) (lf 16644776150)) (node (lf 140204310421687) (lf 10402881544) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026205551422750854) (lf 92369916264488) (lf 1062977062656868360) (lf 7896026205551422750854)) (node (lf 1548467) (lf 819742000042917918) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 7896026217641687826484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 10402267150) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88858040197222780681601030) (lf 864790095440904244) (lf 1062950677062189076) (lf 88858040197222780681601030)) (node (lf 12953559225) (lf 9371729708147047514152) (lf 12953559225) (lf 12953559225)) (node (lf 62129453998121) (lf 1144014369366573110) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 1130512369127571492) (lf 3522845) (lf 3522845))) (node (node (lf 90673421238059478307602444) (lf 13086851144) (lf 972868784883105830) (lf 90673421238059478307602444)) (node (lf 1958087) (lf 6715425585324827770924) (lf 1958087) (lf 1958087)) (node (lf 1657386792662171752) (lf 1135024762163740744) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342663) (lf 138004548485228) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1098986071620747332) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 10939531340) (lf 1153049059096592422) (lf 91277957943850287122169894)) (node (lf 102762974726246480931749908) (lf 864785691555921964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329300533) (lf 1144031961552699468) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 756694358199435294) (lf 130849265795080) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 6641584558137745408030) (lf 9076861042636729712710) (lf 11437512784544503578662)) (node (lf 1728715) (lf 864786791067549742) (lf 1728715) (lf 1728715)) (node (lf 1693419988264484952) (lf 118757658394632) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1288081172555022350) (lf 94563100622883) (lf 1108015258624950284) (lf 1288081172555022350)) (node (lf 4094074925) (lf 86868935409694) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 98961684267060) (lf 7047258149) (lf 7047258149)) (node (lf 141304291885304) (lf 738675560972320788) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 26940786663461) (lf 864791194952532022) (lf 1044917583901753366) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 864783493874843688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176133265261412394) (lf 105559559307328) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375405) (lf 891803996086911014) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 1130537660177088582) (lf 4630618117)) (node (lf 35737416605737) (lf 13087146068) (lf 140750642249776) (lf 35737416605737)) (node (lf 135804116066455) (lf 963864884029259820) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 7516979284) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10000416900) (lf 86867056287774) (lf 140748628738056) (lf 10000416900)) (node (lf 9076653869361651925158) (lf 774706003769131038) (lf 1153056760375722092) (lf 9076653869361651925158)) (node (lf 1024093) (lf 95665028431918) (lf 1024093) (lf 1024093)) (node (lf 136905641107641) (lf 81372115009548) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1466531) (lf 810743593928343587) (lf 1108015258624950286) (lf 1466531)) (node (lf 4362592287) (lf 1116979577060327454) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 9371909858729212428340) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 1071941933398343700) (lf 3482023) (lf 3482023))) (node (node (lf 1044936279962468516) (lf 1144014371850010678) (lf 1153051257046138902) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 1134999473396219944) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 963875879816708160) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359031) (lf 16845832240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3195253) (lf 1062977065811017832) (lf 2617434119)) (node (lf 16308953267) (lf 1144031961552699459) (lf 1044942878038360132) (lf 16308953267)) (node (lf 8120901719) (lf 9371909854331165917228) (lf 8120901719) (lf 8120901719)) (node (lf 113038991888536552793096246) (lf 9298276023513268551766) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 100615985488019) (lf 783718697226534947) (lf 1107993268392067080) (lf 100615985488019)) (node (lf 1116994424628740264) (lf 6715425577628246376478) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1585320401457348696) (lf 1116988373153349678) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 138004279394316) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 95668451147822) (lf 747678905225494548) (lf 125906229436549)) (node (lf 17114325167) (lf 774711502401011752) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 963870381587365942) (lf 15638257831) (lf 15638257831)) (node (lf 3293455) (lf 1098963531296833558) (lf 3293455) (lf 3293455))) (node (node (lf 1417261) (lf 105560633008192) (lf 140749837729828) (lf 1417261)) (node (lf 1925323) (lf 6641611587432091074604) (lf 1925323) (lf 1925323)) (node (lf 17114718443) (lf 6443073608) (lf 17114718443) (lf 17114718443)) (node (lf 3506497) (lf 138005219033136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 3020005387) (lf 3416479) (lf 1099009161364930670) (lf 3020005387)) (node (lf 134702591025301) (lf 136352529055856) (lf 7969885260326791331908) (lf 134702591025301)) (node (lf 761939) (lf 810743596881182766) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 16844439560) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972860937) (lf 107213658914856) (lf 140753461166088) (lf 5972860937)) (node (lf 1564851) (lf 9371765731446508404766) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 9297978767246163886132) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 138001863180302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120685952352403462) (lf 107214463926324) (lf 140749837598740) (lf 88859811120685952352403462)) (node (lf 565315) (lf 810740297004122152) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 963870382258569270) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473695) (lf 1130531060825522212) (lf 3473695) (lf 3473695))) (node (node (lf 1062952877763674276) (lf 117660831105096) (lf 1107976775717486630) (lf 1062952877763674276)) (node (lf 5839167571) (lf 810742496564248620) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921200) (lf 139646433230920) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3391821) (lf 138005085356148) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 140750642962500) (lf 1597575)) (node (lf 104465350082726) (lf 136347495530531) (lf 1153052357631524902) (lf 104465350082726)) (node (lf 48934106488855) (lf 864785693971841068) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676543674628493180980) (lf 139646433230924) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7748434236364146507923) (lf 878297595452440606) (lf 101165136265224) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 756691605259616286) (lf 9003074076237361938520) (lf 93696104730988573316399126)) (node (lf 1663131) (lf 864786793483468846) (lf 1663131) (lf 1663131)) (node (lf 136905775554745) (lf 129752774836232) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12819095703) (lf 963864889196724268) (lf 140748494503950) (lf 12819095703)) (node (lf 8389107757) (lf 963857187447930910) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1116991671688069172) (lf 7852564549) (lf 7852564549)) (node (lf 141304291852480) (lf 137998641790996) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 57727649128487) (lf 100066497560630) (lf 972878684648833046) (lf 57727649128487)) (node (lf 125357547602052) (lf 92364077596712) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 963875879145537600) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 1130531060959739942) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 140754334302278) (lf 11074183301)) (node (lf 11215908654132681343016) (lf 138546787287107) (lf 1062968266563715120) (lf 11215908654132681343016)) (node (lf 9076770979996205891734) (lf 1135001672419475500) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440377431) (lf 136347495825492) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12080816260) (lf 86867861594142) (lf 118753161773064) (lf 12080816260)) (node (lf 9076653868811560468630) (lf 9371720695450234617886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 963865983540953134) (lf 8523620447) (lf 8523620447)) (node (lf 136904835801273) (lf 137999715434508) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 55528357437477) (lf 878301994572759086) (lf 6124994653782087483412) (lf 55528357437477)) (node (lf 8523341879) (lf 1134993975838375966) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 1144013269855109172) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 747682760361295894) (lf 3178761) (lf 3178761))) (node (node (lf 127555698237604) (lf 107215269199936) (lf 828753601907441700) (lf 127555698237604)) (node (lf 48933166964745) (lf 1134999473396285480) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554371817700) (lf 9371909865326282195008) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506487) (lf 138001997414448) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 1099005862830047336) (lf 13355901063)) (node (lf 64324987412501) (lf 13087146080) (lf 140750777417798) (lf 64324987412501)) (node (lf 66526426865737) (lf 1144008871808598060) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775538359) (lf 138546787516512) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532423) (lf 819747502097350696) (lf 1062958370958917640) (lf 118208171532423)) (node (lf 499763) (lf 810734800788160542) (lf 499763) (lf 499763)) (node (lf 193520556802136) (lf 1135002771931398190) (lf 193520556802136) (lf 193520556802136)) (node (lf 14020088513050138345532) (lf 134150821412876) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526037914533249156) (lf 107214061568046) (lf 972858889278455828) (lf 8412526037914533249156)) (node (lf 1441187619047702576) (lf 7084333443002902364200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781959) (lf 1135007169977581622) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 1130494776941264932) (lf 3424537) (lf 3424537))) (node (node (lf 26941055082509) (lf 1135012670153392192) (lf 8707836070477622345764) (lf 26941055082509)) (node (lf 59928551710733) (lf 783720898263105580) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452463) (lf 117653516222536) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195205) (lf 138001864130628) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5167751181) (lf 3539325) (lf 140753461534830) (lf 5167751181)) (node (lf 9002857885867424759972) (lf 139648916504688) (lf 1153040265016705092) (lf 9002857885867424759972)) (node (lf 778315) (lf 9371756733043346669614) (lf 778315) (lf 778315)) (node (lf 9372063017957968232630) (lf 137998775795720) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 153937533632520) (lf 1144021519011135528) (lf 90163174998028) (lf 153937533632520)) (node (lf 1466539) (lf 864777996316704798) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 864790090139303988) (lf 1892547) (lf 1892547)) (node (lf 141304358953183) (lf 138004279394318) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 100616656707719) (lf 963869282075697204) (lf 9003056024455457079316) (lf 100616656707719)) (node (lf 1614019) (lf 9297969753449839362088) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 9371909859828724056118) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 1130534359360454692) (lf 3195173) (lf 3195173))) (node (node (lf 129754989961380) (lf 10939662408) (lf 140749837746214) (lf 129754989961380)) (node (lf 102158438002440724053245970) (lf 9297969755648862617644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1144050653250650184) (lf 16577896691) (lf 16577896691)) (node (lf 3227987) (lf 17181376635) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 286727) (lf 3539285) (lf 1130522266879852612) (lf 286727)) (node (lf 61026184060967) (lf 139648916504648) (lf 9076680881059448520742) (lf 61026184060967)) (node (lf 64327403610181) (lf 7896026213243641315372) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 136347495596108) (lf 2007157) (lf 2007157))) (node (node (lf 1215988393071165446) (lf 3473791) (lf 140754334695542) (lf 1215988393071165446)) (node (lf 1499191) (lf 1144050653250650179) (lf 8560262136579375169606) (lf 1499191)) (node (lf 1810643) (lf 7896026214343152943150) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 16844718088) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 156134677839884) (lf 810742501865848876) (lf 118753161773068) (lf 156134677839884)) (node (lf 2056347) (lf 86868935376926) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 9298023803242437673012) (lf 1990851) (lf 1990851)) (node (lf 9445881521099733975230) (lf 134150821412878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005338427527) (lf 98966986162228) (lf 9076536757075279380502) (lf 127005338427527)) (node (lf 46734412161093) (lf 819747498674798632) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425576) (lf 1116992771199991862) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227943) (lf 140754334023716) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1044943975603830854) (lf 1089541)) (node (lf 1071961176664260774) (lf 117658683621460) (lf 129754720993328) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 94563637723180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028021) (lf 1144050653250650188) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 172037) (lf 878307491057238046) (lf 972867685371379720) (lf 172037)) (node (lf 100617327796375) (lf 6420241643651337650206) (lf 8781713156148537688168) (lf 100617327796375)) (node (lf 8389402717) (lf 95663149350958) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456441) (lf 138005084798984) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 94568939651116) (lf 17180262414) (lf 303139)) (node (lf 12685058221) (lf 1144001175227105310) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 98963563380788) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 1130511268542185492) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128457) (lf 100062001127478) (lf 140749837615126) (lf 57727649128457)) (node (lf 12027664485213765386246) (lf 1116985074618269736) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68726792478797) (lf 1144019866924712000) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244337) (lf 1098969578946330662) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1071975468972752984) (lf 1006706695)) (node (lf 3691405331) (lf 117654187327555) (lf 1108015258624950320) (lf 3691405331)) (node (lf 48934106603593) (lf 1116987273641623596) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440279095) (lf 117655261151318) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 3691241495) (lf 1116999920575774750) (lf 118759604551688) (lf 3691241495)) (node (lf 136902151184567) (lf 783713202218582046) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 1144009971320127534) (lf 1827031) (lf 1827031)) (node (lf 1024123) (lf 12349300748) (lf 1024123) (lf 1024123))) (node (node (lf 95119098552453) (lf 95662344003630) (lf 7969669061156398088212) (lf 95119098552453)) (node (lf 12953575599) (lf 6420241649148895789096) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 864791189114060854) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 882790749182656534) (lf 3326217) (lf 3326217))) (node (node (lf 90068884478223274941366282) (lf 963875879145463872) (lf 972867685371478052) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 92366493712424) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1116998268758130752) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 129752774836272) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899020805) (lf 3424633) (lf 140754334580840) (lf 4899020805)) (node (lf 11363716799950764670996) (lf 138546787385411) (lf 1062977067757174888) (lf 11363716799950764670996)) (node (lf 8120901705) (lf 9372062976718496792620) (lf 8120901705) (lf 8120901705)) (node (lf 136905775440055) (lf 1135043453861691504) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870386419851410) (lf 963862690173468712) (lf 1044953867785797640) (lf 963870386419851410)) (node (lf 417835) (lf 819741998432305182) (lf 417835) (lf 417835)) (node (lf 876611) (lf 7084369478396991160372) (lf 876611) (lf 876611)) (node (lf 9445872513900345131196) (lf 85222217662478) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 56628003282983) (lf 1144009973803499566) (lf 882806691967041556) (lf 56628003282983)) (node (lf 12953575609) (lf 783718700582027304) (lf 12953575609) (lf 12953575609)) (node (lf 66527500754985) (lf 100063074943030) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440925) (lf 882795697320525860) (lf 3440925) (lf 3440925))) (node (node (lf 90673421184014633310388236) (lf 1144019866924638272) (lf 1153051257985663012) (lf 90673421184014633310388236)) (node (lf 100344827939107644646129676) (lf 9150368781461153497132) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946225) (lf 139646433132616) (lf 62129856946225) (lf 62129856946225)) (node (lf 3211591) (lf 127555698122856) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1130533261996294212) (lf 1106053)) (node (lf 61026049810447) (lf 5637767235) (lf 8781623047872106397734) (lf 61026049810447)) (node (lf 102762089264516544363790356) (lf 9297978762848117375020) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 117655261069388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422740499) (lf 100066497421366) (lf 108856348885000) (lf 3422740499)) (node (lf 65425170161703) (lf 1144052856904466556) (lf 1153040265150922822) (lf 65425170161703)) (node (lf 1827027) (lf 9297978763947629002798) (lf 1827027) (lf 1827027)) (node (lf 1693419988264583272) (lf 138001863180296) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279072875734794252) (lf 864785697394393132) (lf 1062968266563715084) (lf 1279072875734794252)) (node (lf 4362575917) (lf 86867056361502) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 98962489540660) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002305) (lf 17181925390) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8486322021408760414342) (lf 1144013269854748707) (lf 1153012774138593302) (lf 8486322021408760414342)) (node (lf 97926681115943860034904130) (lf 864783492532666408) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449976939) (lf 9372080996614564446262) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 138001058676774) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 1071965573368102982) (lf 4630585349)) (node (lf 35737416622121) (lf 6443139139) (lf 17181376560) (lf 35737416622121)) (node (lf 119311441649815) (lf 1116987273641525292) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513076) (lf 1117010363385823316) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3556941829) (lf 89620801486878) (lf 882796790993436680) (lf 3556941829)) (node (lf 135802505322663) (lf 774706002426953758) (lf 1153052362329145452) (lf 135802505322663)) (node (lf 761941) (lf 95663149383726) (lf 761941) (lf 761941)) (node (lf 141303956283577) (lf 17181925384) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1351843) (lf 1135014320024813612) (lf 1071975465952673806) (lf 1351843)) (node (lf 1564735) (lf 9298122870339612098590) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 963869283820683316) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 1044920335634071572) (lf 3326211) (lf 3326211))) (node (node (lf 128105521160359) (lf 1116999922186387510) (lf 8707908120375079010326) (lf 128105521160359)) (node (lf 15503909063) (lf 963862685006004264) (lf 15503909063) (lf 15503909063)) (node (lf 62129722466349) (lf 1116998268757901376) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391797) (lf 140754334040102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3457393) (lf 140751985139800) (lf 1543626759)) (node (lf 12148170899) (lf 1117010368419266646) (lf 140753863868464) (lf 12148170899)) (node (lf 66526963769431) (lf 963864885774172204) (lf 66526963769431) (lf 66526963769431)) (node (lf 65428660084791) (lf 1117010363386036310) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 30238650327059) (lf 1144021518340046878) (lf 891820483057057800) (lf 30238650327059)) (node (lf 136901614280873) (lf 9150368773764572102686) (lf 136901614280873) (lf 136901614280873)) (node (lf 1826975) (lf 9298122879135705120814) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 138001997414412) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499013) (lf 95668451049518) (lf 828752501322055700) (lf 99517413499013)) (node (lf 12819292319) (lf 774711499985092648) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 9150449851752004452406) (lf 16040927463) (lf 16040927463)) (node (lf 3211535) (lf 1130531059885998102) (lf 3211535) (lf 3211535))) (node (node (lf 11745452171) (lf 105559559266368) (lf 1044936279626416164) (lf 11745452171)) (node (lf 1663051) (lf 1116985074618597416) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 9372062987713613070400) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408193) (lf 134150821412912) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 1108015261108060268) (lf 2885787659)) (node (lf 134702859493557) (lf 139646433230915) (lf 140753327554668) (lf 134702859493557)) (node (lf 16644776150) (lf 810743595539005486) (lf 16644776150) (lf 16644776150)) (node (lf 135805995245751) (lf 10401972232) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675913) (lf 92365419733032) (lf 140753058463752) (lf 1543675913)) (node (lf 1548459) (lf 819742001116659742) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 819754094670823476) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 12349300750) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952419553314) (lf 107214463893556) (lf 1071957876316946452) (lf 88859811120685952419553314)) (node (lf 17248559293) (lf 6715425583125804515368) (lf 17248559293) (lf 17248559293)) (node (lf 66527500509225) (lf 100062001266742) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 972867689868099620) (lf 3359007) (lf 3359007))) (node (node (lf 130303739125925) (lf 5637734435) (lf 1044926379994775590) (lf 130303739125925)) (node (lf 1958111) (lf 7084360466799689891884) (lf 1958111) (lf 1958111)) (node (lf 13577312605488510992432) (lf 7516979272) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424585) (lf 130854233006190) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1130537660042870852) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 6443073603) (lf 8781713119864653971494) (lf 91277957943850287122169870)) (node (lf 102762974726248130400518164) (lf 864785692092792876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329169461) (lf 7516979276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 747678904554258440) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 6715371534432717832222) (lf 1153051260267364422) (lf 11437512784544503578646)) (node (lf 2056403) (lf 864786791604420654) (lf 2056403) (lf 2056403)) (node (lf 1693419988130267224) (lf 138003205521416) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1288081174635470870) (lf 94568939356204) (lf 101165002031118) (lf 1288081174635470870)) (node (lf 499765) (lf 1116979577060163614) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 963869282075770932) (lf 7852630117) (lf 7852630117)) (node (lf 1157564759124410560) (lf 747682760227078164) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 22542605918217) (lf 878307492667850806) (lf 1062931982679670806) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 864783494948585512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 1135012667535720512) (lf 16040960235) (lf 16040960235)) (node (lf 3391789) (lf 1130512369261789222) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 1107994370387132486) (lf 2483200005)) (node (lf 62125695672361) (lf 136350381572180) (lf 1044943972181000240) (lf 62125695672361)) (node (lf 9076798002144061571270) (lf 94564443062316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982748852) (lf 136347495694420) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12080816274) (lf 107212987596830) (lf 12348424200) (lf 12080816274)) (node (lf 9076653869361651925142) (lf 774706004842872862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2064605) (lf 1116988373153185838) (lf 2064605) (lf 2064605)) (node (lf 141303956185305) (lf 137998641561612) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1351717) (lf 810743601377476654) (lf 140753326931982) (lf 1351717)) (node (lf 8523358271) (lf 1134993975838244894) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 98963563479092) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 1130538756333289492) (lf 3514795) (lf 3514795))) (node (node (lf 127554691580068) (lf 1144021519950659638) (lf 9003083047152732979222) (lf 127554691580068)) (node (lf 57729259987013) (lf 1144006672785178664) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 963875880890449984) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408183) (lf 107762541953072) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3228021) (lf 1130533264412213352) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 1144031966183538774) (lf 140750643200068) (lf 8929043885775664726162)) (node (lf 53332287332425) (lf 94565516967980) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213249465437307715638) (lf 9372062999808240975958) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 118208171532435) (lf 783718705078321192) (lf 140750642249736) (lf 118208171532435)) (node (lf 1116998273120780456) (lf 7084360459103108497438) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1585320401457348696) (lf 1135002771931267118) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347548) (lf 129752774836236) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6641602578041397330052) (lf 95663954616366) (lf 828753600833699860) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9297933724652820332584) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 100062001168438) (lf 16577847527) (lf 16577847527)) (node (lf 3391763) (lf 140747555692566) (lf 3391763) (lf 3391763))) (node (node (lf 26941055131685) (lf 107215269527616) (lf 1153029267752779812) (lf 26941055131685)) (node (lf 1663115) (lf 6715398563727063498796) (lf 1663115) (lf 1663115)) (node (lf 140203773485231) (lf 7516815432) (lf 140203773485231) (lf 140203773485231)) (node (lf 3522881) (lf 17181138992) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5167489035) (lf 3441021) (lf 1130537662861443182) (lf 5167489035)) (node (lf 103915996881045) (lf 138549404860528) (lf 8560181070686570725444) (lf 103915996881045)) (node (lf 761931) (lf 810743597954924590) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 85222083428360) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 153933104447496) (lf 1116985077504344104) (lf 738671705165299724) (lf 153933104447496)) (node (lf 1564843) (lf 864777994974527518) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 9371765743541136310324) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 108862053597198) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100617059377319) (lf 98966985932852) (lf 8560262109091584475156) (lf 100617059377319)) (node (lf 581699) (lf 810740297540993064) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 963870383332311094) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 1062939682415673380) (lf 3490079) (lf 3490079))) (node (node (lf 129753983303844) (lf 6443040803) (lf 140748628820006) (lf 129753983303844)) (node (lf 5704933395) (lf 7896017206044386557996) (lf 5704933395) (lf 5704933395)) (node (lf 1990771) (lf 138546787516488) (lf 1990771) (lf 1990771)) (node (lf 3457357) (lf 135252279517302) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 140750642700356) (lf 1597579)) (node (lf 1071961176664260774) (lf 136350381572172) (lf 107764488110128) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 9150449846254446313516) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028083) (lf 136347495825484) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 810737553727979550) (lf 140747554865160) (lf 1220629)) (node (lf 101717107957927) (lf 756691606333358110) (lf 9076861052532334362712) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 9150449847353957941294) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 138004547862536) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 999903581552459926) (lf 94564442800163) (lf 972868784883023886) (lf 999903581552459926)) (node (lf 1024061) (lf 86867861733406) (lf 1024061) (lf 1024061)) (node (lf 7852564517) (lf 1135006070465986612) (lf 7852564517) (lf 7852564517)) (node (lf 141304157634752) (lf 101165472841748) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 57727112241161) (lf 100061195821110) (lf 1044936278686892054) (lf 57727112241161)) (node (lf 125357547602052) (lf 92364614467624) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234301610) (lf 105559559340096) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408175) (lf 1062940781927301158) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 1044953871208480856) (lf 13221666949)) (node (lf 11216124826914795126824) (lf 138551552344148) (lf 1071975465952673840) (lf 11216124826914795126824)) (node (lf 9076798002144061472918) (lf 1144008871808434220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440377399) (lf 138546787516500) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1237015) (lf 107212987695134) (lf 127550328537096) (lf 1237015)) (node (lf 106115288719541) (lf 6641611579735509680158) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 95663954755630) (lf 6510338079) (lf 6510338079)) (node (lf 9445854497302812360920) (lf 91269867290636) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88255274378863047984037892) (lf 864786796906020910) (lf 675621311187435540) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1144001175227334686) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 1116991671688364084) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 1130494776001740822) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 105558217064483) (lf 7231871364596804927524) (lf 1400875)) (node (lf 57729259986953) (lf 963862685677174824) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 105560633245760) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359035) (lf 118757658394672) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3277175) (lf 1130537662458789992) (lf 13356032135)) (node (lf 64324987297813) (lf 136350381572192) (lf 1044953873154637912) (lf 64324987297813)) (node (lf 5973385289) (lf 1116987273641852972) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672231) (lf 139646433362016) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118209782210711) (lf 864783498371137576) (lf 1071965570347876360) (lf 118209782210711)) (node (lf 499755) (lf 810734801861902366) (lf 499755) (lf 499755)) (node (lf 843877) (lf 1144009971320356910) (lf 843877) (lf 843877)) (node (lf 114852565098911132447113276) (lf 138005084798988) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113556504708) (lf 1116988376039227438) (lf 1044916484390125588) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 783718698971414568) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 1144014369366540342) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 90170355744804) (lf 3473689) (lf 3473689))) (node (node (lf 59926672416805) (lf 1135012667535679552) (lf 1153040262869221412) (lf 59926672416805)) (node (lf 59928551661581) (lf 783720898799976492) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 6443139144) (lf 16040911023) (lf 16040911023)) (node (lf 3227973) (lf 108864000450630) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9887797121270128132100) (lf 3359103) (lf 140754334629998) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 139651063988336) (lf 8707908145663846449220) (lf 9002857885867424759956)) (node (lf 1007711) (lf 7084369475098456277038) (lf 1007711) (lf 1007711)) (node (lf 9150697582724241866934) (lf 90170355646472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1302683) (lf 783720896249823267) (lf 972867685371379724) (lf 1302683)) (node (lf 1466523) (lf 864777997390446622) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 7896071253637961613364) (lf 1892515) (lf 1892515)) (node (lf 141304358887647) (lf 129752774836238) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005875314855) (lf 98962489376803) (lf 9076861015148939018260) (lf 127005875314855)) (node (lf 1630403) (lf 9371756729744811786280) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 100063075106870) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 1098968479434702884) (lf 3227941) (lf 3227941))) (node (node (lf 1433647) (lf 13087146056) (lf 7305793449980110340134) (lf 1433647)) (node (lf 16309215443) (lf 9371756731943835041836) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1144052852273938504) (lf 16577880275) (lf 16577880275)) (node (lf 3342675) (lf 17181925560) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p37869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c0f9541587521f7604487510fd11e8e3ee886f00b250523c1c7a30f0516de2c785b6a83b09d405b541b8aa64d02a0cc4fd09fe00929fcd3f90fd5505e2a283a8a7cb4f943c54861809a0ea2415c6590a150abe02693fe85530aa415783088fc321bc41584ec8caf15241bb874508421fac32b881910c1063e098818e8e5b1cb43f054158fce4eaa1cfc527073d504e2cb85c0a8230a8c0c7540f86ea00bc1ca439f86fa0e7aa06c5fd0dc218b2a05c7650ee150260e88308a80f00bc9f4439f807e0e7aa02c1290a9a05ca9b0c55526c1500e1028170a8031fac9fc8170a7ff0ddc2a4841b07554b56007801d25a94ff6007801901694fee98b87e6a7f320643c453f78a02178a1c9c02f07254fd69f78576a7e715dc9f8c3a927df4e1c41a53ed840e05c29f5c5bf0a0218b29f4c3750a3a101c1ca53e78e8e4f963e587ed07510e9e1bb83a6887f19ec2eb850a887b10f4247843ea7c717f4298850aa7c310241ca53df86fa4b5202ac29100a91d162a4842107550aee40c874485730ae417a82baa7bb14943588586a7b714943598586a7b318b412885c280ab04a402a53d78f0e1d4642e8750a6b7004c00780e2a63f003c07240558a8201540b942858cc2198c0734281850a0bb4140531580be4c5231bc355263d18c6293858081d7122c24283510e0d039e075801901cd1716331935a8b8718dc279863089e3171427885c2a7ab21e43ccc8510f314f4e29f8576a7a314d40af53cf8b2e178a9e6c5310c5d4f2e1a682b2a793142401253c7812a03929e2c4ef09e2178a41ec7cb107904fe093803303c604fa9e1c09501714f06165827ca77f4bf4184860104ad1a062fe86328cfb19f427d8680a7270ba49c98870a77b04c40c8c55f03214eee1a393228f93222c17487d90f914ee614b93b7910a1ee643487b8a76b155c37d867a87430df429a83a0a76719ec33c82b108714ec615284388e031c041a385e290ab21bc42a53af8266072c012539b809a4e6a9d6c01b0a154eae2a683a986ee0ea29d4c37700b20eaa42cc84710b14e9e1268308a74b0bc418181f2a74704c42ad850aa7434b4439e477d80d61df4437873e8f4f21743d3539f8aea05c49ced2d110691e8e43687a2a7370ddc1d487e580d61f94436873ca733072410e480590d220122ffc50b0da217fc24f53978a9e160a9cac2e90f9a4e4e44087be90e70ccc1ae473190e61cc440e84d6a7230c441af538f90ee219e34887338e66219a36bc4a70dad4e361ba8392a7170ddc1d253898ef64e1e43687e4a70b049c09f46d98d8e1b6236bc6c70dad4e0e3a5877ea703144c1e08576a6ff025405a537d89a20d5c384447788ee135a9bdc6cf099219d438352e785ca0b6c97353798676031c08b535586664d529bbc6c90c821bc29bac31d0b6a1b729b9c4d908ef0d841f4c823104a1f521f1c3e308ee0fa2965c4b10b564b2a9b8c34b0e114dbe213880b0ee54db626b840b02151bae1ea86d3099a175438482f70b3d02f636686e90dd617f4295850a816f02dc00980bc8e4f00fc1cd4725801a1c9c392536b89b21bdc9b4d2c110351d76434875ca6cf0d5438553658a4e0e629b1c529035a16129b0c131054206bc0c7535f8bd214ec2bc535d8a2a04fa9a0c37f26814d6e1a88704a6b309541845357849a0ad29aac31306c14d4e01f80b8a6a30254074470b8d9e1c2a9a7c37d07414d361be812f008200929a5c4fd09de0e829a4c52d0731216e2e98835108b21b4422472d8e5a216a9a3cf051e06127a1cec53500820e729a2c8190fc14d0e437877ca68310bc1d9533f812e0c22039c10300e54ca625a84a918b51dbe994876ea67b171c111473b8ede1cec99dc81b09b14ce61f68222a66f466c1b89190a66b1b3c0c8855b0abe1c2a999c55f031d4cc60988190a65f026c071532d812a038a995c5e104454ca6440881aa64f051c0f953258a0218ba991c1c904454c8698884d8a63f1b3c26685e10e114c76098856103214c6e3ef874b90ba1d2a3d9c70f0e22389239cc7390f654c6636686eaa62f21bc3ee53158ac2063a404c88110114c4e3b2881c8f2f21d43cb5311a5922072406c8251019202e399880aa61f1f8440c8780a61b0c8c97d530b8f6221a43b347058d9e1c12984c7dd10de20da983c61106321b6a982c5970b7d4c0e3d8886910ed162e2a885808b131624277858aa6030d9443d487f8b424bea427c5570cf5212e43f888110951cd639a884ea5d30c6c97452ffa58221c297bc31725ed4bf6099813506114bee0e481f8a5f315ac2f952d78d8e4b5a97bc6c7096a184436d52f5a5ba0d7a979c7cf0ecb21d43b2478fa5ba0d72391c7230f1e071a978c145064e07ca3d7c8750f5d4bbe1c08383093d4bb61fa8426a5d709a497152e9896a4b9e2d686dca5cb0934971c1c9064e0c22970c4b502154b7e04f80f8a5bb4b243e752db8e76202421352d9848a0a5a96bc4b50db54b56298839ea5a71dec968c86d0f054b3e39b8362a59b0d743ebc7390fad20a6391882909d91e8642887a08f3b22043ce52cb8be21b7442692c990ea21ca963c7cd258b22043b752c391121dde4128776a583220443f52bf85da0ad295ec32703e94aee1b0873790fe22043e643658e6e1daa1b1c36505b60d8a95cc4a90622042a26ec4bf066a045a26dc4dd08e6136a95bc33106c5) (ReplayFast.packedGroup 6 0x4a7aa4bd0f129664aa4a4b91e50342491aa4bc19321e241c4837852902ba52d48d994972432066c923549780b6525aa5ad0f101de49b4138917ea96743c40d39246a96315840c654af81de45faa56c7210e9201faa55c41908dd50fe028943ea95300cc0ee9384a94f10641d654a58a660572a51c4ef02b5528619392faa93f14a40ad549da68620dc2ba549b88120e52a4cc54f0b01525e2aa8529031e06340ae92e502b5525617b81f8801b1d2c00654938a6a056aa48c4c7086d516601d94590281523e2a0819f02e152362a68059040e4b2a1c8c0390721522e1a782b6a913096405b544180ae5102a43c111024552163b6810ca9070d141b9548189ae1f0440e47dd80a6505c10487dca8ff093413d547d8abe063241cc655102220e2a3dc1d10a1515e69848578a7e714fc28993f2a8f3133c08f5477a61215c2a39c46528e551d60608724a6371464036803503c201fc98d938ca8e7114472754718a820674973546f8a9e51b62918582872310241c8546b86a20c22a34c52d0b79519e3b292b8a88f17f434c9446a8cb4e1c9d5482f8b2e20baa31c2ed0565518628e839490a3144c4285455899e0d3c08f5443840a05c2440c54d040a22029fcd3f9011150fe03692e7840a4b9aa19c8350ae550a62a886a70b0d50361d493ef0af1500e2a8869b285150068e791bd033a47129fcc751001915ee9fd83aa8af315ec26f8578a7c720d42b853e189a2047a7b6cf6b1eda127a9ebd39f0a2600e441b931707294ece02882050a8205c29cfc5130ae94dde9fc9404a57f4afc1b953758d6e11ba9b6c053260d4b2e96593aaa6bb14b49a753358d4a1ac4302850aa60f4eac2a6820525954ba69648816a5cf02249eb8170a5971fb43c581709103508c0ba48758d6e18c2437c561076521b6184859d0bc521a6254936c887f155c21f485f8abe4eca42ec6c7259521462a0939e908f1514a00465780ae195a420c131266920fe1dd94429067011ca1f45b78bce16da418c04b280520be1be93e28e8b0ddc3a2482d824e4d72412c6c726e9208e25392e6903313049bb46df8d8e1b7a0a1c127028505060938140871f0dd41c7439186ea0e421cbc375072d05d6094817482db04a40b643ab86ee0eaa0b8c12902e105be094816e8de71b2437946f98d921be237ac6c90de91bc636486f0902f1b1c97448158d8e4c1a36dc6c70db50eb61bb83ac8dbb1b1c36e46f78d921bda409c3c127c11f6634c940c8ef31f643bc476d8fb21db23b0c7d90ec11f0e41287c28ff3209441147cb904a1fe23abc7cb0ead1cbe3e5872e8e8f1f2c3a3472b90321caa3f5c8190fd51d5640c87548fef21443fb47f190a21fc23f7c8690fdd1ec643487b08fff21d43ff47c190ea1f023c8c8750f21024e43a80928feb21d43fa4595910216523e2c8810f891ed644087b49023211c42f472990ba1ca2125c86f04950f4e43683d28e4321b43904595907e16523ffc8410b2913b641984ec8ffb20c427647f3905e13b23e3c82d09d9120e40b84828f8b204424147c3902a120a3e0c81309050ff63ff83fc8f571ff41fe43d38fe60f4a174c7c705d11ea63e182e88f271f1417447918f820ba2125c7a904951d5e3d5824a838f1e4c0e347298f22071a049c75701250036394800c8e431c84006472b8e560032397c72f00194fae370852b27d5505e0299416a80b0164a0242af877a0aba9e8c12f27a104fe28d813ea75701649d5472786fa1c9a9b8c6cf26e14d261be9348a6cb0df49b2534180ba4d029b1c55526c50276080809c8c0b1b4430241d38266074a381c6cf0e051c1e36787068e131b3c384418d826206320c5c1310315057e097815e82bb04bc0ae4159825e05620adc12f02b50626098818887370df41cd459f8da6167a374c6cd0dd11b9e36686e687670dfc1d94257826a095a0abc12f02ad047e07f811e8ddb1b3437652d7863e4b5a1ccc37d07314cce02d9332a8631334a1953f58aba50c29b0c05b26c14dee1a8937aa6fb1b3c9be531d80be4c721cec37d07394e7617e82f705690e9629f837727ea0e920fec3c128a905ce2a08129273a05ca0fbc1f705de07f2a2fc5e50ae151760368088a7c300e49f0539f833a4e7aa2dc5970b794b961a692e48137026c074476b8ed60ba441287c6a8b3096405c54578bd215c23c5c7cb0f15511e2ab9446a73f04a410385e9273d4f9629f93e4a8ab00e49c0930927c14e769ce8576a66704c41589332a7e34fc42ba5453892a1102a28c1310546157c0c5541182625042401c87510054f861ba851327c1513e979835aa8830ddca20544d825208440b8439586ea0e52a25c12902e551261948308a80304a4a0b82112801511e37d86788323016c09882b103215036295940ca88b14fc1d44001800201aaa21c5110d1a4f4a98ac1312629510620e83aaa7db04a49f6439386ea144c1c9531585424c52a1fc541280550f6289853b0bd215d2a1dc53f27e150462af9410a873165ca1bc6e10b7920f63a3883d0ae950d641e8746a86717849b3541b80ba506aa18c37f00ba10d41d9536b897a4daaa17c51d081a186a3a6c86d0e9916de0f0851907be16daa16c783047d21262e9878b0f9621223dfc8810f7e0ba2a15c57f0a15500e094819b280550a62fe8678a84f148ca09542582624c52a11d3d70111508633482b8a83f)) (q (ReplayFast.packedGroup 6 0x55e625886dcaaef1b2432182450f921bd2996c2a100b64cb29c7d38f25ad55d637c92c302351e563df879503c955ce2669370aae3016c0c4556fa3964924ab6c52f02b155ae3318706aad31e443db82928427058c1094263846e04e40f282e704c5559e2e686f2aacb070443888790f3a1e6439a821503ca06642f755638946116426954f9897a53e2ab0c3a307e1557e0e0822d03d120962588824aabb0b9c0eb8262aab70fd42248426aab3189c37455578b8e1bdaaaac8050821554e1eb8072aaa3060c9e5554f8e561ff2a94c4c12a51553619b86f4aa9721f4a80550b896a542aaa4c3190c2e1b6a406c80d084d55160e485e12a89551e0e4954586aa088aaa1c14504f555062e686f6aa7f05140d9553d849a09fa349c6390aca1a4a3c7c78f0db51ce61328739100d53ee26294faaa770d74a9cd2dd0db91f2e3e583e0a76f4edc37a55378ad61a52981c31926061b6aa9ac2972a671ee43b955318ab6062aa97d2c10ded54b60cb91eeaa571db440355298c821bd2a8ec56b2a39549e0f9852f02b9549618f84b50b421b72a91c1452a3e548637081f4aa3f051413e551d84624892a8dc6130d215466303827eaa2f058c14a55158f421eeaa89c20505254f562d6881727aa07923c9c24502c61e4c3d08214aa234b0c08c550f826e07caa86c0a90215542e12283190c2220540549303a6060992a84c2832a0f0bf40fa550585ee07d2a81c4ad0c1e1b6a1f2c47d07c9540630792d6a9bb01f4a6e54ff8ca21bd2a7ec0cd052d53ee19e94f98c861bd2a7bc25b0f7d53761c3810f29ba0f8a087c315095601f4058810ea9eb15540c554f38d1e1ccc43b54f1a95e03daa77c3e529bb1fdc3b4480d901a2222a68c6390de91f2e3e5887aa99f14cc0ac54bf90ee52de3998696a96b183c94e54af8eca1d6aa4bc1f3039a16f2a44c03f26b9518601e8156a89302fc31c82b6a55b01f455b52a982ee087294fc2c5058e1622941c52902b149b629094a8a48f149488a52198a9a05c28f2c6330c5a0934a24517f8efa52a289ac02d0efa538a88ac54f0d56160a878c40d28c1025e8788097243245fc88a8197292e00f48f25115a55a43c489a8047253e4a0c017806b0e7a4b4404b9219222a510c9235115a4da4ab48789135008e4a7c941802f00d61cfc9a1917f012e486426f85412552516488a91e4a84752240a052ada53e4a0c95690f10772508aa4dc06d02da4ac604280cf0e494a7e393917fa2fe49b294ac02b0786526a8d9c529272d45fe8bf92b12552491c04b921921e2067c0159135008e4ab49d98789057601ac07780f5077e46cc94f92950ab24d02958d0f10056025c90c9135008e4ab42a792b123ca065ca5b80f5252a4a7c2a686bd248e510c3c482bb00d60ee43189282a56306c429492ad0a9e43c407a94b9253d025e8788097255249b49b091b3295e025c954926d248e43c4a2c91e503424ac41cf9282a8b300f4a6752b1812e4aa493681af29a243c489a804725621e0415d806b0786162435e929ea5634ab404b92a924da4ad4958851f222b491ca549114a56b14940d786b3272d41c60c692e5031d025ea6e92ad0ab6025c10d926c812f43c404b94be8437016c150818e812f53bca6e90f1248e069c89a92ad0ab6011c838906f012e016c04a818d031e086c10c82a7061252d48f2802d0a2a4ad4035873f268651640a0928304b24d4aa5ac03d04ee4f0a04bd4ef21e244d402392472366025c05b92b10a2243c40d3825929e61cfc9a194f1028252d2a78d4f121e153ce878806b29e300b4a5ad4b523c953be87883bf29de4a5204bc09704ea49b204bd135248e537413c91e5256a025c05c52b5a1e2069c01f91152506538c1e28781057653aa13cc03d0a6609e40ae4097a9ba4ab42ad907120de006404b818d031e086c10c82b7061209d41b682d90d5e4ad2a6ed2ad284643c41df853f226a011c9f3819321e201ac01694dca9df0fb495654e38a2a52a2a6ed4dd23c953563c887cf06bd52ce29f83bf005a1454a6f542387da4a52956d4d525524ab4a59942329c6479488a924729db145429d85e9293a52a2a75c029008e01aaa72c09529b1538ea72873d25a24ab4a5990f129c6486402593ed248d538ea7194e5057620eca1192ad29aa4aa429d94b3273e15d4941850d0a220104958926d04e606ac0ae54e983564c52a72d0f129ca011c89a54e7885e21baa72d42321e2445401494b300d5538ea6a92a9255a17a492354e190760aec03554df907a01aaa11d42329be46caa11d11529aa4aa487883bf252a0f1c94f92ad2682158490c913500960844036942329b5537ea6a92a921e20f1494180ef0e4e45faa6ec1ab24d9536e108948ea9b309c405953df807e4f7aa6bc02f27354fb62a393eca9ab491c95690f1226a011c10494d50e9a02240369114a9ab49b4a6890f1248e011ca5992ad0e7a01ac88a806d29aa45fca5b80ef252a46cc2a2936125ce4862a6ad0f1073e4a0c1e1929f29a71af423854d1a1e2009c016802b23ca45fca67c1b10a525336138815ca997151c41854c98a4a1aac2c054c38a8e00a4a6154c780524e6aa62c24d056d530e108806b29834e840b854b3a92e52cc95490f1248e066c0d0921924da47949b0803d297f52bc8d954bd8d7a1622a5dc55329731af42c354b7a1e203bc07a91b32836) (q (ReplayFast.packedGroup 6 0xbc418181f91206212446995c70bce04fc3bf87a704820d64983c0ff024527b6178830303f2240c42488d30bce571c0138ebb1cde146c0d093850ef64b444f693071d7e012c9f653078bce3aec28d802703424e149a18837260e3b4c0d78ec6a60f14ec2ba83c5077e0f1c7658ecd1da200fca738eb301de3ae24f6c2f1060607e45aa4917841208fa469d5c71ef63a8448b81271db6009c07f81a1027e234c5a38a910f0227b479a803f20223fbe1ef8b4e93db3b6c781806d0106028439549179db6064c09f877f0e96245c01f8ea11e6a040407f80ef1fde3d4c071895d858a048a48bcedb004e03fc80883df17ba2abc24e8493091a126403f8081268d212648182f1060607e40808103269a00f442490111db63a8479a83df03c2245c0a5894d81522fca48bcb4f0336069c7d19059122715540c64849820604049a6890305e20c0c0fc858f0bce244c48b8e6f10923afc0c685390aaa3b4c0d393d69093066c42449178bce078448b892987be30e248bc1e11d1a245c7c8818d0ac215548009009077e069c5a64917840e066c5a349138bce00f40818101269a009c0c9814b1226078448b8e8d12523e443c1c2070a8e012c11f878302e124a60818101269a06ac7ed491783c20f7c28c85b717ba2fcc4218207268a4e341cb80b11e2e39dc0d683c51e5d244e0c985e70b1e39bc4248ebf035a3b4c29d93d69093081c2a3804b109205c2481c2f1060607e408082f90206244c494812f026e4d34ae989ed004a240c48b81e12b923b6c75f821f0bce081c4ae491786fe0c0c17c8ed720d240348158917043e3e7c103807d1299245e2a28035032606b474e90550772013403585e9286a4e7a481c2f1060607e449489ed12260be448b9069260e088c481530784123bfa48bc2f1060607e40818101125204bc01289ed026e244c17c95c9043e245cae8492992260bc418181f905f24c1c11195c70202040c48195d1122e41a47bb82071f3e04c401284fd031a064ca4e4917922e0f7c08081031252009427b8927269e575a494c37d1252575e2f39010aba3240c08081031dae3b6c2f382071d7e04c44948024ab8f5744ae38ed6aba307740f08f76ab9b573410482051f45573624e8493091a12647758207268d4c1e178830303f23f1c9838ec292270bc418181f912263f1c76189ed260f3d7c0f181010206245c1ef8fb706fa574401249ed9d863f1c0808103025e4d340128fb706fe0f7c7dd89ed07723a12489c2f1060607e408082f90206244cae6821d2bae5764097934d004a0dfcaed8ebf1d623b2c7668051260e0ee473755db83c2577448155d985f20bc418181f912260874ae681010206576c0f095d9120600941be95dd922e0f7c7c882051de5576e75f8eb11d7608140ef8902abb30be4178830303f2244c10e95cd2bb2078427b891707be4d3c49385eb201157660f089030a0a13fc27b89270bc608cc4878917269e16041ef87112039575e48981010206575c0f08903046224a44938024aba7040408195d2abaf064c75f8195033a3aeca4f8ed2abab4e8403555d382b604bc27a802492330cd41af49178202040c48b89190049573eae7819503423a02ae7cf5b033639faae6c2f1060607e448981010206573401295cf201a574627b934eab9f3e7c0978f77032a3b5c936877b25a2573c1f6902aab9f153402c95ceab9b0bc418181f912263e7c76b837d06fe403481580350a9a0164ae68f7703ba14840ca93850ef64b44ae7d4431dfd57367cf837f205615341be900d006a13d40ad81931d3a4ad61dc939a922704040818131004a0df41bf84f5256a3b5c806902b006a244c7bb815b032606b474e9055078a572e29f939a922713d42ad81dd12264154a4e81930b0952761be900d0a4200d41bf902b1d3a0ee4ae6491386fe40ac1be900d076e244a95ac37d06fe57240ef851b1232572c7658ecd00764ad476985eb0a7e0edc0d1949d10594ad624681df1232572c17889290b5624bc37692b51d8d572e0ef837d0ab60bc424683df2b96402449485ab203a24bca6486ecab9b01348bf55cb83be17ac49455c989ea0dfc1be95c903c224641ef8f672002056c0d68e8d20120efc48955c99d76056c0d58ec692070404081890312020092ae3c1df1d754f5e0818101269a3b2c01e8e6f1d660f149eb840d1dba14cc76381ab2b8904560648114ab8b09cc0ac55c380fa0432ae0c4a725ea1b72adfc33105260d7cadec7b90fa156ee0998131043956e6254950cab6f035c06e8024ab6b11c421e55b382fe06daad8c1cf044556be311862b0a1556b625e94f926d2135aad5c63f0c161a42ad4c4bb097a36f2a7cc33d29f10b7e08c81ed8ede135a0f3c1ed05be079aad3d2c12b16171c1f85453898e514c1f855a586920d5c38e55a387ea112c208559d861e08acace55a18bc20882112c66109921c1a110c22505ee0882acfc661286156760e081e8ab3705dc15c559982ee565e9ce821e82bf14a40af46d986aa1c22131c611063a16b436c887710f21ec43cc8262ab2b18443098de4ab27157c0c55591894e2052ac7c32526315556aaa8876ab1b1734ac5c343098a1bdaac4c56b046e4912ac3c56b0d2d561639a85f4ab0713249b85581a44e1b84915557f862a04e4133557d8a5e056aabdc4b50b5a559436e5519813e54629fbc4fb27ed) (ReplayFast.packedGroup 6 0x5014077828726b63d02318c6310d631adc7eb4591a8360f4e0778f40847f00fc0accf1b02b23a12031c1431d863f1c48182f1060607e428c83df047e078c7af803d1d0a3c6c031815981ea3efa031c03d1e363a14013806307a64e343ed92d10b2205642998fcf081a02a468a4591807a3c6c742810101fe064c0778f411f624d6c07281ab050e10bc7c494051f750f4e1e28fc325060e5e0d88fb080c73a1401e82f105fe052c0aa8063078a0ee47e18fbb0aa652ec1e9827e80c7052c01e8f1b1d0a0dd4013938d0fb627ac5ce806300ea21d211fc1431d863f1c1ef890305e20c0c0fc823f007a0e5c7d843d387864f747df4397872e3c6c139894c872f3c6c9eb8fce847f12341c281431d863f1c1ef890305e20c0c0fc80431f6202dc13a8c330dda3f3c61e860f080e30ec7df86bb1fad050e0a1823f1d390e460d395ca847f050c178830303f2240c11f900d004e3b5c1cb8f77007a0e4482a83c5034e3ccc77f94eb01ea1cf415d904325a220ec9d98f9f287a41a41e983ed273640aa1e9c53d0a7e41bc815842d10dd0e46799900d072e3ddc1e9839107720f0c81590430aa64d040778f5087a714a40c9819b02b23e7c7f585550f4a063a1c8d00d072e3ddc2948f3307a61cfc39e9317270e43c4836839120564eac7cf81ad2b8a3faa1c8c5290aa60e44358858703623faa1c8cf33201a410c1c8840900fa309a1e9c0f501de01ac8218f51009a506c8154397834249b43c082bb072e40ac02683b900d50e5e0d0926d0f020aec3bd874d072e53ac77f439780ca0fb48348eff048301b41048088847f009c020803f2b8e3ddc74e8f33034203d482180ef1ea208fc82a882d0ef64b4408080ff26b603947f58287085e0a8481594051f3d08fe0778f5101fe4d6c7f5929f0245050e1cb8903048208fc73780271d2a0fb474883d307be234c746851b007e39dc0a19343106e4d9474c85eb034614fc1dd857487a708fc120890305e20c0c0fc8e6f072e0fb47488e9503c2009c1e988d31d1a00fc73b814307ef1dfc3a58e7300da01fa1e9c3b518490e5e11f82f1060607e448182411cda110c73781e1004e03fc49483750a320f7c48a8aaf186e39cc25f84a909aa01b440d807f0e921d2c1f687df1d220e5c94a872107ee1f142c883d29253240c120823f1cde009c4698e8d024e00fc73b814307da3a441bb92951ce601b4494529580a639ca7f7c19303463a24a5e8e988287146c09b81e1027e050c0c995cf0346097c744855b1d324f6c7524929925239da205c5250d62160211fc241047e102c41ec3ed1d99102e11f82411206009c758883d1da6153c7f7840b07720ef47658ed10c621adc771440b804e20f4769804d00d61cfc39e931726864b442059295035a3afc2a6944288173aec28d840aa52b009c0808103269a00f47658eb30a324a548788ed127ba3b727f7ced305e20c0c0fc81930336068475f8ebb1d8e063c29481590f4b0b0c2c1440bab8e4e1475d423f8482240c01382f1060607e4205823f0f4a3bec41ec04d0bd6143c0d383bf0a7e537a3d2c04d06ee009c03687a5107a4024020803f1ee63cbc09381a1027e24a643a877a907b0ee498d47a58bd6143c0d383bf0a7e20f4a75423f804e0fb40f090270bd6069c7f787850f4a08fc0ff8929007e3ca477b93b31f2a03bc2ad93311e9244561508fde925324a48004fef8a1e12740808493091a12640819317268604fc7b6934d20020f7c1e2938c9edf4e84a75487581421c82205cf6f0342146ca54878105760904481802707da102c8bf94eb009a3bda205cfef0342146ca54877b25a2153c20583b9077a21d48028631209e1ae47f14875809a06842a78875297a1af40d786311f221534a218ef290eb3fec43a8fda8817123417886ed0342146ca548781268a0784013830303f240cc2059115273f1adc81d51158c6240041ef83971876183c61e440ba06604dc17882ff20460f0c800803f05063ca412f840b17e93fbe0d0851b29521dfc3a5854f03c2009c2928fef00fe01b42c086b31ddd3fbe9b283df0a9e532480e4f6f8482078448182f1060607e408081031ede3fbc88a934d007a052c0d8939f17e652760548f1ea73f0f7c7ed511583c20bc418181f9091a06cc88a86ed1efe4e7c1ef93651ecd4e7e61e8f850d7230ec3078c32a22b149435994989fdf3dbc0f0824105e20c0c0fc8fef2b9e4e7c29291151f094e7e178848d0dda4e7a7f7c1e112060bc418181f902021234081934d007a14a47f795c50dda4e7c0cd8f911e2e3e9c1ef93d7881a30ca9cfcb4f16ae16ac5aa4fef83c23e347ed819b1fdd3dbe7b781ad27ad3dbe9b18f6ea6370f7c98d4f6f9ec64d8479d94bd01e63dba78ac2ff0932504478a484390864d149c64f15ab8a1812120c30305f2088c12049eda6861e92469ce8d008239fa424c2a126b51e0e15080e28483240c178830303f22124ae388d30bce090473f89ed1e2a1e0c7ad4f15909209044f68e7f05e20c0c0fc890311a6179cae3802716aa4e7c9988f1527af06bc7b142df897e0b7a78ac0271cfe06f47b982a11e7601249eb806b078a03bc7b3803f1e294f5e2f387410f4e245c774539f8a7215842aa8f6b1ee6013428783bf29bd27b673f81932b9e069c0c685551ee5090642482410326573c0d081a3031a155474c424193da)))) (q (q (ReplayFast.packedGroup 6 0x14b40d38681057620ec9af94131ef51a06014810101fe01ac079804b1ec63cec3c18f5a870b069ca71913529da1e0402682bb0b82204c2cb902e828703b40d380630202040c346868b02864d3434083851dba3dfc89a80471e0d1a060d38ee11f0644d40238f0a870b040c080934d06fa069c3ec8ee31f0a44d4a76804b0d01050e80a901d0fb24062082c0ed00c60414346868b070a069c0a143859d4a3ab43ec8ea88287018c07681050d161a343428443005e1ac41c287db262e4e1c41b943d028624a4409891508aa234a48ac915206524a6025806a828703b403181050d620e1498b8837287a1a2c346853f028524562498499205e40dc81d8f950df617f442f414380c624a41f681428d6300bc345868d0a261cfc15d931710760e54a1e8449122a14fc2a0814306fe1ac248ac2bb107650f4494873d270e234c48a8142925341e483e87d920e924562ac859706fe0aec41d943d0e7a4b4439f93170d6220cc025817103fe178c78686fb1e15234e02683aa820b24540d388d30e7e0aec98b883b020a4e02469c915034e144c1c29317106e50f49e988131d9a53ac77b481387da3b6ca758f02870b069c017838510264fa44698ec729d63bba469c06b11a6012c7d3941d1e2d234e035804d01e604040818131125206ac4a68f290086234a4a6c0ff129924a607f806b01e60134494894da65a02dc13a8f5492533ca498a8f10922b144c7378e89006a24540c981a3033a39fc740892910264fa473b82791d4924a6a088ea90a7a1f6c98b9387106e15c42f48ea10ab6086c73d94411091245648a853d0a823aa47409411035639fca718781268a041248ac0350a2604042bb81fd106e39dc98b934327d249b47528e7f04ea00f405d48d386fe0092082c5410a7e14f429d81050d623a84424c3ed1d211ac6a0381430d620fb483a46b18a561a0483c943921091a0629585fd0fb241f47d683d38b2e4e8a0a1d03720761f64819410586fe280c74890372076501c34c903281db3ec407681431f86018c08080ff020a0394071828705420a947c48fd310921ac41e986810d16234a424c4990886124c21b837f1fa61a2c0808103109200940978f5f0a2a0664469c17300963a12424c3c10fc74d747db4105820a03b2358c3c71d090f4e0cf8e84820b04147a043978a7a1a2c2bb410581e63a12076c1431f8604140768e85034a067c7af8fb11f1200f478d80ff10920f4a076c1431f860e5c0768e85078a0e647db4421820203fc21780e481db050c7e181050d020e5c0138fbf00c63a14076806b08423ec2340c5130a2a3edc0208f5e88431cfc9a19317004e10847e986a90d023edc358803d1e3643c47e785fd04e618ca358c0271ebe508c0214681804e010401f8f5f1e36050412c825f0d023f3a210c2bb107614f42bb86850d0e3f3c7eb86e106060bc49f585c3029e07ca076c10101fe013402580491f763e247a0842f01da0a847d84397820a009c7df81431f86018c28684ef0a5a14bc7db839700863f0c74283c51ebe10843c0942288430aec035804d00923eec9a08f40872f3d7c0d28e84820b040408188d3004a13d40824115832606947d894cd1ebd04167df81431f86018c9ae8fb702060404469802506fe3eec742839702b23b0c24984990d623f3c0828193034a067c7d88f5f1f120574a08821b031e3f4c7a0844105861a1c2108a4e820b0dfc7dd83b70a7e0dfc7dd8e85009a00d407f89031e36103487888b714621f6c3f18105097e13549c3874710360eaca7592c50229240e08080b491a7018c9ae8fb702863f0c46983c51d09234e7e1812f1ebe04c47c48199036e2382358c6b10d6a3ec2358c9150c590e5e08081030a0e4f220a1c1030202050c46980250a060564031852306060bc4358839703e617021cbc903072e160a481cfb11f7e0dfc7dd837d1f6e124c24c86b30d4e3f3c7e98437080e106c51548d382860564031812f05e20c0c0f985050a4612342df858111a61ba43598fb091a71ae47d841598202040ca0c414380c6148c18182f10286064c74281591f7e164427c85c103e600f446947a587861cfc39e9317270e501c1578fcf0d363f4a0acc143032652f47d8414382863edc3d28fbf1d0a0f0c0318ec306060bc40ac803d03e6240c39f9317280e3f3c27889158dc23f5a481d4eb1dd905663d2815891a703d478d47a582863edc01387a50a72154c7dd92b51d0921d6024806a8f4b018c358c6b1047f148c2c0414380c6148c020803f1ebe3a1478d8143047e1e9435885808fbf165c99a85808f4b3c6c74280ff0a7215542a98f891f76012c0778f410e9210649ad8287280a1e243f583ac8e93040407f80e48b23148c2c241438326065c7d88f8926c215547a094b901e23efa031c9030286018c7db80411ebe3a1411f8591032606940cb8fc31f623e2429386bd0c6315542c3459185e20c0c0fc890302863f1c76180631f6e08fc020803f1e36009c2c88fc31ebe04fc3c082bb1d0a18c43a48fbb009a0efc0354749a6820f4a318cfc31ebe04fc9a188370ef64b440f1851b1d0a124c17c85390c620efc7dd83ed0ac215747e58f89036e3f4c38585e50096512c5ac86430ae518c67af81e31d0a040407f8b4d01de56cc0718f408b2301047af8fc71d8604fc3bd92d1007e3c6c74280ff0b2218c47dd85551f12) (q (ReplayFast.packedGroup 6 0x5bc1248335062253523f2ce7f0a7215542a98e812b9e3a44103805924da4b4c0b8415985e212340ac926d0e93064c744858307ef1ae435986e882b3077401a83f6820b04143a481588f0300b40148eba8e93509c0314421834249b20acc063020a050c05280ed1da63a64804815908423dcc936878105761d24a758efa8e930ee43a444218a5e504a0acc5970326066c0d08f9b1ee63f9c098855b0a5e574c78a80170a15041603180a501da0c0c17881d503e614bc082842110923b4c0ac903f0fca064c0cd8f9b1fce156c10d80f31e991f960ea852f020a05640818101269a40241ba80290fca0fb4813804d111a01ac0ff873d0e9a517477d47e5a07e41843a0874987da409a3a0c04d0fca0aba0acc029020604049a6900907da409c02687410a7205642ad803d1f363cbc0cd80ef00d63d3439e8749270e1064469474187da409c02680290e8241842a4883d0326066c7cd818d1df607fc0369414907b1524026810101fe01ac39e93870e8a234c41e8f4c8e830fb4813837510c223a43a0835920ca1bec38e48e98326066c7cd94111fcd1d06026802900d622343a081ff0f4e08f2446c029009a01ac39e874d270e1cfc77d939b074e4eac036808709ca3e6c392819101a23d32430c6a91fcd21262a780630b2e0bc418181f309260be4424888d11d21c1c43048e98a9e0bc418181f300c6165c4748861a6c62182474c06305e20c0c0f9852f0b2e1c342de488d8a9e14bc2c0486186060be410e85e29093153c03182f1060607cc297858100c6165c178830303e614bc246869f0d361ba42de442181da029403182f1060607cc297810302024d340978e8d1d32153c1f684211d2a2184012803d028e053c73b85830812212474a8e91092612647548437083602a4691486187da005c2108e951d22153c29784930932204c2c1815d10923aa421b841b149623a411d89c9059a3a22424c6a71d11204e0d88e888843153c210823e820b040c080934d07da04147488e8d1d320ed42a785811d2a108635b8eac820b04141dc83c3204e408c2a7939f0b0104168009009077a153c2c090050d6e4072052c063060604041788103014a0414210934d03e6050a210c3ed070a0f141df8812870b3a441db8e8c820b02940768063020a0e141e383c5077e10847688ecb1d9a522448a442188424d2480847dd84be2d22210c1a7269217a47b38ef303ba538c4f6891687234d248004385820a03b47378ea11cfe17a40ee81a329c61dfc3d389171ce5041605280ed0606040417c8103269a04147378ea11d1a17a41db8e911ce6088c104838503260674a588e80870b040c080812f06fe00945b4814717ca01f465a4105820604049a6812f01da069c1e283bf202240042f4837f004a00f4792901106060be41118ef304122da40a580a918ed02960768105070a069c49483910052029421095cb0fb91086052838501da04144948391020604049a6812f06fe009401e81a706060be499c84210e7a0aec968883b1092223478188331f4615849a08860911b17a4a1e8cad04123bca430cf3501de3d4a424d047287a4012210c02929d601ac77c804908423b9a3eec029020604049a681a701fe40bc800943d10760aec035804b00923e547a4911501c502961c280ed020a24a41c88029020604049a680630a5e04bc0d385970fba204c1ba851307da3bdc036804729d61cfc39e931725a21d341ca883301123e540ff85c10ab606340a38145004a02ec79480a50162223439247dd870a03b408289290fba0e460818101269a03b47688ecb10920e4476d4849820604049a68ecb005e144c07681a70bd214eca1e8849106a3b349c38860872300bc1c8492981da0e144a685e912523aec76d802d07230fb41c88ecc93d7050c765492981da25342f48385034e00a449480ed034e1274249848d09320fb47bd9135008e4d1a4a6c385020a2534178830303e630b403e8dd6929b03b40d38ed11d76145401688491d9a14fc02693f0909303b40d383ed1db614ec2ba9435109124a6ae581a7093a124c24684991eda44d40238ef6909301ac0248848922b3acc077884988423ae23eec02907211f6675d8ecd009a52ca1c2c3851d4203b42f48ea106060be47398223041232b23c1c06d0fb90e1673780ed070a064c0ce8e811d12156c0c69411043607fc7398ea91cf601b429e804f07da5054748438580c63ab41c28e8d1cde0fb4748853f0fb21e0c754483d883203923c1c5970f061a1c752852b286d1f662cb85570df6178c73981ff00da014ca0a4783a52a4fca340c1a329c50e1673780ed00c60c0c08082f102064d340f98e7f034653b475081438b2e14b42e0410581da018c181810105e2040c08281431cde3a34296934d03e639fc0d194e329da4d0c75088370b2e0e143468ea51d5a1b842df4385820604049a68e7f034614549e98848828703b40d38143070a3b2c340935f202240743c1873d270e1f64409c3ed20011f6629f82af107e234c80c90150832511a3c1d4eb1de51a0601481a7106e20ec9a182bb29c601ac7b380f3009a012c7ed8f47200253a47c8438581da069c031830302020bc4081934d03e60e1475d8515005a1a0441b93430282096407980f51d723acc358c03f27851a060818101269a3aec28a935f27a620f476d43858a5a0e140818101269a) (ReplayFast.packedGroup 6 0x17c02e82f9060608747408205014a3a2473d8e6f001e0bc40c387e90a4603b40f994bb28b23a540788e7681db527c0764187814a3a1401380911d22017c740820505f20c0c10e8e6f001e0bc40fc8e9d293e0784076d5cf168d0296742802701223a4402f8e81040a0be4181821d1cde0bc405281f91d3a07845f285e707da3a82052c0ed014a148c0488e910aa63a14013805f1d02081402e8e7b05f20c0c10e82f10b023a240d886a7059207cc754829117ad03b60528e851cde07744098e7e814b064c01380911d223a1402f8e811cde01b40228e990a824b9a048c091083a0ddc737806d122a009c02d8e7b1cde3a14022800f1cfe22040198127011a1c843bd8681014a3a62048ce85004e107402d8e7b030e3a541bb8e6f00da39b4022830305e203fc07681f31cfe049c0ee80331fde1f745a98a911d1a12fc25484d524da206c3bd8721169e02441c2c3db0f8903b620e8e850b22082475081ff2a6203b474c82870ab6009c02d8e7b030e3a541d18e6f003a1f74746838526363a742cb852f0bc64e8c37785f70cda195c75440ed804e016c007801d06060bc4a4f80ed03f11f767378e85004e003c18182f105fe4d749fe92d503f23a7473b8ea503c2524c73f82831fde1f722c8c0271cde164420e47e983aa24a22c8c05b1cf60ddc0368045001e02243a785910fd21c940468881920639da3f4c033006a39fc1ce8e8c8b230e8c2728127282a39fc1ce9363070a3a6220ec3a31cde01b47428027008a03fc7408061040a15344408089050e1d4407387e9294d061e01388e91d02016c73d841d0886124c24c83a3087239bc742830305e2061c0ff82091d4216440fc8e9d03c230a42318c4c8b23009c02d8e6f1d0a0c0c1788591129a3a640d681f31cfe077448b494d80b639ec20e804507760e9c3f393430d0239fc48ac1ab1d1116462ad85970bc6016c73d841d008a007417f84992a6216441d387e7268603c473b80ed1d321a0473f852f04f24e8c336860481db165c2ad82f905fe148c076946f2746197415b4591877616420c3c02711d23a0402d8e7b083a110c2498499074610e4737806d008a24540bc8183030e253404487510fd20eb429f85918b223a624a6c41d1cde3a1418182f101fe07e474e81e1180e031c559492983ba55f473f491782863a341da8e7b083a110c2498499074610e46144915804e016c73d841d0886124c24c83a30872245474c83bb19512456221849309320e8c013805b087239ec20e8e6f06060bc49b18cb103e601f45f048e986ee39bc0368e85004e01140948161040a23a4ae7819d1d323a24a2c8e77006202849fc48e9804e3a142a68e6f00da0114973488d8cc210da430c10100561e04a6c8eb2909315341d6483d80a24b9a3f2ced303ba3dca120c2411d951d2624e8493091a126476681dd1ed90fde38686e8848307747b3410585e212342c0858507ee06ca076c131035e010a052c1af1d11010e29182ff0932165ca37850b0d661a9c3024027814a03b408280271da6416474c874900861f947cd819b00964fb43c3875104811f961bf90590202040c0988025007e00f48048f73034249b43bd874d04833bec023824080871d2405280271d3203b4769810520b20c0c08082f105f2040c07f82231df608243f28043269a07cc7b981dd168e06dc0de895d2639010e07680a5004e3a643a48303020a0be411187e51da63bec82c837f0202040c424883d1f3604c4012804303563f9a41ec06d008e20f2424c0ed014a009c74c87490606041417c82230fca3b4c77d806d20b2011ca588f9b107b151c97347e58326066ca588f9a8e9302940138749204d1e9e080803d29b11d2605280271d32041482c8ed301da1d2480483b90f063bea3a4d34900c5009e082849d0926009c2a983f0804f0c0c08282f1004e07cc03185230e9208f23bfcebf1f463e543c18eea8e9304bc080810306fe00940a385848e4700a40178eca847b127424983f082df4c942df402780c6148c178848d0b8213c427c80270dd205bc35c858082df018c278848d05e2009c37481030202148c2e085030a0a009427c8723020a03b42d0830305f21d240b7823d0296087c2c087132b9a1dfc3f287a717ca31dc65a94dd19811f965ec8c9518da537464b47a784722f745ef83871fb51dfe5ed8cad0472324a3a4c2f105fe009c13e80630e46040c08085230b82140c28287490049102e0ac8ec71fbe3f6c7b1804d0a4245fa0acc1a11ec5009e03184f10dc2040c08085230b82140c2828025004e13e439185850b02102c0c9869b0c4e05640b78749816e010a0acc0630e46056408280ed0efe41e47d18f030a961d223bfcfad0a8e3c343a4c04710621d243c4806d05763b4476583c300d51d2602392e68e47148c1cc415981da04140318e6f02b213c22c6d38300fd05667468ea10a460c0c17c815902de3a0410f82071d1206c4ae294591d4a39dc2068bdf198208dc5b1423d85e20bfc94195d3007a09fa0b7c2f105fe15540d685832506574c0c78627007a0b0c13f41599d42148c178848d1cfe1f940ac85c10b1a05bc3a48e7f0fca07747448493093206bca08821b297a3aa473d843b1d2a107c5a8416f9cfe14840ee812706ea3a84736830305f203fc740821f2b9e081c2a3926d154e1dec3bf807725a220a43d3823d0e46))) (q (ReplayFast.packedGroup 6 0x1534418414380c63f0c77d8ed3004e003c0c3878320b2165c0228043005201ac39e938701a214bc08a801b003a0bc424680bf0e8a0184830855b028607fc0c080bd28b506062cb86fb0bc5050e031800f030e0114021802900d61cf43a6945c81a3045401380450086018c18182f901fe4e943c0824100d61cfc39e9343270e06041bb814303fe08740c1822300b605e41c88fc31ee63b4c77d8f4d024e45fc0ee806d0e4a137c54880d107550e461bb8027008a010c3c0806b0e7a1d349c393a50a7e0eac1c88ee91d763cec036808501a2034c46d87208723009c022804300d61cf49c3853f07560ddc3a6873f024e0e447768ec31e8201b439280d101090e46021853f00c644d4a6b89ea8303409c7dd8749105a3daa0a1c14300861e0403181150482572c01381b70302016c02280430f02018c08a824100d61cf49c3873f2686006c7e18f731da63bec7a6926d22fe1e0c3a290090a3e4164830882f20b90906013800f030e409c1e28390830f0efc1dc935d2011050e08a823d022a1e0402181430cae3eecae58fc28287045403193a50286171c0218187168e1d2412083b916bd061e9d283a1030e2d5403e8bb2874303fc1168a91067e2d4c25480ff152212fc249849909b2206c96292c126f2045cac58b4b017e03245ac8b510cea110208ac02700be04540db82f906060874022800f0086018c1f6935d07423e6c7ad8f891d7e1cb47c843a1804e01141d08fcb20b23dec76d90110e5b0f1489a43a18f024e94013804502e21e2415d806b0e5a08445a383a104820f143f243a19f860f147db41718a8e4fb40b882111dd90456013805f00ba01140078043022a06ec1f6839d07423f2c7db8f891dda3f0c76183c529850e8602183a10efe3c0c77d8eeb10a23bca3bfc5910e7a0aec968883b0efe20cca6590588eff3e6c7d1943d1f210e861ce83a1078a3d1c3d380ef1e491cb677d83c51de50e867a687a70741164603594eb10c1045608a8fc31d86009c776805f1f120114021859129860fb47e54591878a0e747db4159a6421b7208ac0630a5e009c007815d00be010c08a83ed2b99045617c80270606017c10e805d05fe03fc54983b116be2d845b38b65096612fc22684d510364b149bc812316b60afc159404380c6010c0488591004e017c048849d09260fc402181930b22156c0ac821b022a069c0d08f4d1ee614bc013800f02ba09c41d0c0ef1e5d04560218f411f8606947af852f004e003c08a80ef1e3505667f381a71f61010e0c980910e5a05642a880430a46160c35283a08e5b05640c98523285105660ac804383260244013805b0e5a010c013805d04790e9e3bf8f8882b305641d381930b110e9e04885550e5a1ae43ec415982b2064c013800f0a46057404883a71152010c2c182c30fb20c0c17c822303150e9e0c9852302b2009c007815d003a0244097830305f20bfc24c82b7074e1cb40c582230b2e142c31086048e5b3e340cd8fb0874f064ca36415983260e9c2aa81591d1222a47564159874e064c3968f5f02b215547c288a98a461392396c5550a46064c0d08fb11fae139635c8582874f573c7c48f5f032e3a121d0cf4301e63f8a0bec6750579033e396942e80c73bfc0be8f9f019e24548068063001e0c0c17882f905fe0e847a8805d1d3a40ac1df9055073e4b54799906d074e3ddc0fd828304be3f1c10e82052b8e2f521d3c39f06060bc41d381f929250e9e18182f105fe06c40fc827f27a10e8674e8063001e03bc4818f3282fb033c48a900d00c6017c02d902b1d3a3d441df88e920a9033e48a900d00c60114007830305e203fc1d08e9d019e017c02d8eff20563d441bb8fc703f23b5c01494eb00da1cfc39e938709ca05f41d388a915ce030c39244e5969a524cae343a786ee01141d3872509ca4e6a1d3c0d1074d033e77f8f9f1d3a0e8403180cf1ea20174815854d1f8e3b5c7b78830819f3e7c74e83a100c601147e38ed7040a00a4a75806d019e1cf21d0ce9d0742257482a43a1922a4034031800f034a0e847bb495d80c6003c0c9830305e23f1c0fc81a1293e3dda48ac0631f8e272402d8e9d1ea225740d381a120aa3ddc48a8fea92bb018c4e48e9d005e3f1c02f902b12ba0114035873f268627b426f853f20aa4d8c7bb95c7270927b603189c900be40ac4ae94d71d3927267e3895d00c601147cf8e9d005e066c4f6902b0a9a27224f6cfc71f3e3a740cd802f12ba018c022805d1dfe3d44102806b0e7a033c0368ed693933bfcaea883092bb3a741e283b9005e0f0c82a902b208625747bb852100c6007400789171f3e3ddc0cb805d1ea23bfc0228fc7040a3b5c03694a9019e1dea4aec5291fd606c4a5d494d8a620e62494d2d32709245e08081030262017c012477d8a4200ec3be938491d30e7c4744915a8b223a60778f329103016c1508188819f04a43a692d102e205b404284e3019e1c82409c4c502311fa601e95d28fbf143c0cf85748fbb12d418f86dc8fb33f5c0cd8fac8d034b1c1af46579f860efc7dd45f780be52c22c8c5911f12069c7cd45918336067c7e1441d898a53ec9619378830f1f647694043803600742a780428123024473940ed840e50b49f640a58a46006c00e82ff0932153c3ef40919cde3a14013804500da0244748805f1d020294a388e98814b3a1401380911d22) (q (ReplayFast.packedGroup 6 0x1c3433180eb0dd13bae0e88eea8b3f18e438543d587aa17542cf4f7ba5de02f27bbc13704f93dce31c94309edf05dc15a488b9d42222a7b6d2c3022d3dae4819449022d3ba609a8ee89ecf4cf4ac54f5f817e0ada7add2c9096a1b742d094a09eab0bd413d4f538da607341844f51864e0544314827c85170a2c10a4f4d87be380a7a4c6631df53d1e0a8862905013cf626687089e7712d436e4ea585ce083414a482f9d4a20ba79ac101049e4b8a799c4b5063e042c98092d69e5f5674794c7990ed13c9602d818c9e37112c71b4f178c5a09fa78ac6070d213c3619a86810f4d3c2e2cb81f49e0f210402d811e9e07033407c4eff82c647a277dc4cd0e0d3b8617e82ef06063b8277cc2fd05de09f277bcd7501922bb2779c2510c09033e06780389ddf09f413f803d02b5249649089250a15296652c8a5d0a153bb62d68c369dd70f542cf4ee9849e0092773c60705053aa63398ea89dc70d5436786730cda3b8697e947b06113b7619a833115d93b4e1998ed29db74bcc1b14ed7828a06da769c33119113b4612883089d9b13cc277867e9d970c2497e81cd0a153ae61938eb89d8f016c4204ec383920c9c01492eb03e53afe17382149d77053c0fb4eb983ea3ace13483089d6313441ab870a9d5b17742854ea98cda142a752c66328613a863eb835e9d3b236c6924e99869e0c2274ac0d30986045a748c5ab2af105360a681bc9d1b142c744818505693a2632e86670a153a16121827e9d030934a454e7f828a06f273dc1a122fd39de18f93d49ce71b249b542ff876e0bfa0bcc3c702f1045635681148fbf15043ef4e6f86265702736c3152ab932b61db93f299530d04aa041718a7605c2082c5110209029628f80a499270c5ca864c81864e547a614c04b29b51b2e02894428b2b1b2c2ca47ab86f61eaa1fec37b07f91ffe36587fe8eaf04b43ab424b825a092a394c12b0e51071e09581c697b70c6c4e44903898a240a430c33d10c11cf6194873c8caf0c7c32b4591899a16420c0c55703012ece29995c496c312b4aa44b558786501a01cc03921e12d460ce93b28e8b015c3a24b478b1e174a428c4cf10a12b9e020949290df017c43749ed86864b1496084c51206045c31c80bf087527ae25284d8939312ccae1495d8966513cae1494789660d7c97995c2922f12a448ac31708ca135c98995b892070d0c37a48e9863e12d43b292c90216546496b48db895a02ac18f810a91ab05dc9e54861898253fa428c353023d211e25e84d69067567c417c71f0c6d20ae25d84a909ad1f9606f94548fc74dbc08b428ba5821bcc14587be8fb30bdc17581f48f4f130c06481168f4b08cc43947838d924dac3c0c5c727751dfe26b874da6d21bd23a4c34d25511d0626883570e0d1cf631386e68e770bf4176814503e91cb6193950704f91c8e18995028caf12d408645918bb6197c38144df821a1db443e86dc893b175428544218e7604621d3c65f10550e861ab93e0872314ac1e942ff8a7e00bc28982ff27a6118422a857b07290bfe0178837106a4c5c9c383950537112c469429985360b8c14c423d8096523a0bcc513280e1a34a3b41718a1e517a0a1c42d0cf904563708714820b14f43438576814b097c0a040918a420292014c0290121040e15b931c81a3016408a40a580760e42042c059108d018e01d8521270900a603180d102f208f4068802906fe050c48b806326ba148c2a985810b0a021405281b1274a041427840a59fc60f0c7ed408585e20be435b86bd06e64c1a014c0a50286018c068852300860c0c08082f90206137c014837f0aa6245c10e858107da57344a28025008a017417c8303043a57344a1894705fe01ac39f873d25a21d3404281711d7e3bac79e8fad074e1ae41598c80810b1274249848d09323b6c7d1934729363d4a014c4930052123424e849900c603440a1935d20023b3405284df0086009c022806b0e7e4d0c2108f6d0e7a1d34968837506060be477b817900da40bc111817104123e5404281ad00b62354a3a8f4882f305e4013402981a20e84014802b0f023acca2c8ec689bf4d74391440b803a4eb21d3c06d25610e8603180d1004e05e4026804300d61cf496880a50286148c9ae83a10aaa4d8c1d18585035e102a1d0c3a3074e573490c417980360074291830305f2165c2a7850b0b0a16041d085e302f208721d0c49305f20bfc24c86590e0e53243024391a71a4c3c9c240a580c6050c1c88fbb074203449ae8fb70a46010c0528fbf005e013403587410f4a162c7e940a5893a124c01380a507e10e861dc87e28723050c031839107423efc1e187e28743009c776837f0286245c7c4804b01a2010c03180a51f9605c410887870ea251747614391804e3bb41bf8143122e3e2402580d10086018c1c88fbf014a3f2ca618ec28723009c02e80f31e81050e0078026822b153496540d1822a009c022801d0086018c068852f0286409c7dd8ef71d9a01b41c894eb0e7a4b443a693b31f2a02240ff8209205e165c2ad93a30b2e4fdc2de859700360074178848d0742060405e43a189260be417f84990c0a1b843834391878a0e748004143804e0114007804302860efc29f94c70a7e0efc0218eb127ce164476341878a264e320a1c027008a003c02180631f863b4c77d8029030e01ac39e92d102863d3402d8f9b0483) (ReplayFast.packedGroup 6 0x3a92aeed4dd19ad576ea718d82aa230c5c732951126164b82aecc33706bd575e19883371b09575606480f8aba7130c72645ef8b4217ba882c371220957462fe867aab9f1684ac7556b8f6a1efc14981bf2ad5573616883729f230d447c855cb868a0b141b955c98aa6142aae3c2ed056d57163868fd29e53557c79489c8ab8702dc8ad55c1848a1dac4e447a98f621ea2ad9d30f19120cf466c559d8b5e34629f9c2fd27e5565e1a68177058a56743bb88891206562c31c85c72b2d56761628343098a045c05f9567aace1d22abec3510cc655e63888706a57f0d143888663257d3d261a88f48aa3f0cec3da951eaad7058410e556785fa235277dc3510cc61c4477d53a1a7421d9aaaec45501f1552e0eb87beaa930ad40b08214aa833164a71d4e329b154ce0bb939d0e9154b63da87bf037e214405f951f843a058414955198e2218da9dcc33d0ca24ee4430472f814602bc397416f8a5605ba14ac565052a05840db55119b0a398c12286112a1b02a41325505854e0872a81c52902b953fe56e92f7166953f669e92f71cc553c69608f6b05fa3d9aa76c1c910fe220c7b354eb896a536c72d52718b9a49c2802c0a9200953a694f8d24a9cf14a40fb54e38eda21f497b46c38c0e1b0aa6ec4b519aa536ea4592f6a9b312d464954d7862e12bc058810aa9ab1f3c7cf487f863e12d4964887ea99716b48e2956d244d531e3b18c92a9871d9c3b687b110fa098436e81370b4207d274ac33b1d2921fe43f86dca7d70d4c9f554bb8eca042aa5cc76729671ec413054b181a6130c14b9533022d52be3d88772a953149431754a7841e1efaa4dc34706e5524e9858264a91f12d4a45c87b06ca324aa44c1a303424322a3dd47b1cc61924726547b8c86194472454779f5a397a995c35326553ab62eb8eac8b3316641f85475a6fe504aa38c329002e56bca2fc27f007a09f2a2ec70f0c6d51562628343022d204e1a188129f633ec46ef84611be1510e2b594432a055126a148eeea887118430794bea87316d470b54378a5214941405435819a031c594542f8b8e0882280c50109f219faa16c75d0ee550a629585be9117222c37b53f38df64fcaa13c1830441508e264870aa83b54cc1495419ab160d0c2629510a82b069485b541384f64e340ad5411883a26a2a04cc0918ba107462c4e8d849a18a43108e8ca80f1b4ca0453f384320ad29eec5d90bbe142a83ad2c120ea1b2419d92c525824f743df81bf04454fc606d80d500494fae42893e7a7ae4f8e02d821ca7c309f401e937ea7bb0cf42628903051a045a768c6d11da14f5e111821d0ab6063a1fbc3290c4e0fda9eac4610d2d4f462308e2aa797058c8aa53c999aa115466453b38c9253f29d6c30f06c14e963b993a18eba03e27ddc34f1f75285650a8a190049024e1238092a73f2b2c66c8fad19113dae2628343258a4b047b5539b86a255aa9c6c27b0a6609fa9c1c63908813a661268e989ddf09f42978eee81ef1dcc3ae80f6a6df0cec6444099813202d29b5d52911121ddc3d353679e5207a2145c3410f3a0a2a9b1c0df20b14d7e19b836082d305ac0b4954e9d4b0ce496087b51d4a1efa9a6c7111fa54d1e94f8c42a68b132c08f53358cc60ada996c6c90d8e3992992d2dd25ad4c6e257931a842f173410b531b8156118420b53158ad217d2808c0ab20214c3e19c83411b094c1e9608f84a5db1c3c8429572a5d70cfc1a08b38a5cf02fc07c52e39cb603f42308e34a5ab134497750278a9e409a969d2f306bd4b2e32483f509861f8a842c5d521094b1ea5780fca53f12bc94f51c98bf2033a850d0a1239254b485f52c388021102850d0a1033e06948dd52b5aa6247da958c4af06224a7e055810a9ef71b343a0937d09a2155c7bd5295831247a2936d50506e542ae36683271d7207d424682730dd93e1619c8f84a07f43048fb8197239509a61938269207d428685081992155486605f8850a2ff005c01180b4a26b156c2f151158ad64892878c4cd0e121c1c2ea8ea8a10b176cad7507d864e18ac2dd86e6a0f3069c0cd91faa0eb171cac5506f863e4b82836ccd919122b2c20e8cd4a0d30ffc32d86211de541969be8eb120c31a8c38f4f6d868613147b6958aa0bb42d4860819d21dd3d6e18f8f5aa0b30934159505588e20e1c93e4ee7863e3b9a823d16501de466a821d2c51f59137e18f84b509bd40fe0f78308a077066c5b35037a5822182244c48509120fc2819c49b07e140be98092e0a0574e5c2c190278aa21c2a811c2fd03e540760b18d7ea03302d413d50158b064e5c2a88704a0230c7c970876d2a95167e2e3859e893b13342c8849d0e114036261834310c2034c7b65009868254a2802c31f29e24b82135c26b061140063da87629fdf21ec1b288da9fd7058c8564fe7849a198c15a4fe38aae4fdc33d4fdf91121ddc7d6472d82a21cb27edd5312b261c127ebc09f05053f4e33187409f9f13046544fcb9afe355c2b48d809f8f1f942344fc386a64b8a7dfc44b25d93eee33480df056d3ede06382969f63119c22f8e369f5b13149bc4fa790524f8a7d1c05b28a53e0e1268f5125ca1b447c14f9f86620d7a773d2e125ae027c7734f0789a20d5c7834f9b849e025413d4f9586261b6a7c8c6750e153e1632195669d4b3a943794f83849a4b941a686d31d193dfe2ee936681d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3b287af2bc60c94a874795a6f6572c72383250f4e502caf146df845a070418b8339048a1b1c25a85ad0f7e1e543b188710dbe097c9704fdf8c26524a379c611271d097612e82c505a20484379962e9f9732a497f8e909d4b2bb459a950b166d1bce12e82c505a204843798b391b0a0914b1980c7062e54441929271258a1ed49bc8113052611fc3df81bf041633641a3951e8de7097416282d1024254d409082d1058a3f2c7ef83250de60914b1646f3864a091419e81210d920b441628b35062e49c432192c525823a943df939f0de606fc1a3933c9fbf478c2628fdf195253ec8368319096a0d1c83a94c6a3c72cd4a718b369f97048416882c515da0c5cb1992a92d260d1c6c086c90ec61d9c96095ff0e66562c0df85c70f7e08840d581af1aae3f2c23391e304b61a5a954c4c5191232a444187652d2549c63b187ad2a1d0976954812104ba49c469e8add19de3eb406387730eba349468780ab2bf549c61928373068e0cbc0909271167233646c280a9048a031ca3b8e1d0966324c3b192c50f6a544c0895477a2b6581c8c85271864a0dcc1a382f7024251dc93884c52d1e32a444187652d165a4e6b296918966324ab47d39f19661dc4b46c317015212cca5d568b848a0c94b16cfad0ee21d943d7950eabf7117c07c550f862e02a464982650942181c374532d816e4592938caed15960914917822d156a2c4c259950f2c1d0976090947704ba34f456e8d3b19de3eb43b887651d390976090825d05d60c2c177832324e2088c2e3932d1cca2ce46c280a9048a031c970951f0ec55076a0e8faca65b5a04ac584c52bfe22243b195faa4e34cb4ad992711cca33646c28c5d015209140e0876b25c109769968373065e0d1c12e8e65167233646c283190152091406392e10ec6530e96287b50f7e044c105829284bb49c412e8d83166e335c262962c84bb0bdcaef84c52d1632a49cf92c501520974a61568b910622243b295fb8eee4de4afd55dfabbe2bb2938d6812d1649c46c1964519ad5a2e2628be3181258b67ef8ca8a4e316b4938962d191151de5998d371afe51dc3b8876529ae38d2b22c5cd098a091419e86c9045a58c40e088830ee25912b44d2e12602205a954d5cb068a0bb418582ef064a0c8c09092a9260b59fc9828d3d15ba34ec5fc8c75098a12d42d68ca92d0f4bfc36e5305acfe48bcb419681260a31747b59685a652531a982c22d19b23dac982568399ae08b462d5681956a59f459b567f9cbe2ccc69b95e31ed61d8ab3ec4b52916205ab22c79f0df2591410a53bf848a58c20e9c0110026074c9df567b9a7204e462c429f83920c2414f821cac572de4b158b52a96331d45658c892cd63322a1ac2452962313277bd4351ded58de19d9636ac2714cc317560dac26583469d56138c22584ab3cc5330c694076669901d178d59de2359240aceb0d5c7e9822501d15296a52815d0a5e1b9ab39cadd15da592c58f5671a2ae45ac0cc914eacdf04d4010801b01ca0af2312c5bb0c4a1b9ab36c34b064a405429285230dcd59ae12294b1867652c2b34c1631d7e545a95ad24d02c64ad2b33c52b0c69599654e826316694c164388816a4e349c4982926eacc7031ca8f5661833e47daa37d46f272e1494373565f80b64cbab2eca9d018e2e12b2dc34d29e159665e3813918ad58ae5e38bc9179618442d6962aacaf538c62d565584863daab29d4cf2ada1b9a07bc33d098a031c07b8116aca319a407255e9868a57a2b27c325068a57aab26c1c10f25592e1229492ac9308448fb5647861a0992a7dcd831cc253ec59b552d86a654b2b22c291022d590e06f885080c303741d88060ac830c4c36e563f84020a4ab1ec3871b5517fe2ae85feac7702b4ad156399f5a190cb1bc7732c6b1ee47db563386760d0c6c2563183820c543c84fb7848a3eda36fc3190dbd54d669b8b331afe396ca3b82450686190c0639534a6d70d0c9b5562f95ba580c69e562d848a57f465f562ba4de05bc93955e58f2e1e4412d81e4a60b4c142cb95e4a8733bb470d8c5b0b5e3972776d4390b563bb2a1cd43918ad58a676d8c92ab7b3e7cade8298ac4f0cac30f86e8ac4b0cac184562385920ad2b10c20b0f7d587e29785bca9270c5ca4994d6ac3b0d44266960b0baa1c2a7bdc3570d9e03fc97e8f7b2631557672d8e4701525572b0dc6630e155866122831703922cdc05480c72a3e1eb4a8782609ef716e47bd56178f6e1d9464956158b4207dab09c60f1a493c0e22a8f028f5302a418b960f04c211e43d45611a616324ab07c317015252e6a5c8c92ac1b184c71c560b899a142c75485db0e1557361a587112b9958267cf952d0f99180e301840104ad53b61a3832329d9581e9ad93c2ac0b095415a488b866e222aadfc2452b7d56ee1a995baac0734e420e8ceeac0315a41c383c8abff4b047b355fd8c2e12b40569302abc70c5caf18e5cabf70c5caf18d82abf3171c37855dbabb63602afbc1c90e91577e12295deabeb091475255f386323a42af8d4d726022d82af7d2d3192557b60978131036957ae38995e9858e0dcaaa4c2e704865522af3c7132b99524e0589492abcb13bc2f153b9819a4ee2a7ece65291e53f2af1c0a925c15786a6b94d91c7109764388763062e4b8412e92d6abbf02a4a61c317096a530c970551181525442752c6c90c86) (ReplayFast.packedGroup 6 0x3243d3942d2ab906a60b09398801b00341308bf9024234dc69e825d16f206a46778add2c6613147d6877711120a4c63a955727750a4e7d687750f42173411881631d7e028a130c00d0636048469e81a919de2b747d687710eca272468c41e583820852006c1a90242097414f800d179a2ce46c2963303ca0c8c3c98245018e0984149479382c2058c66c8479868e4e62130c0a9062e1edc3da876524e24b8473241e5979a317409c8d85048a048459c9633062e07941a380a9018e0984b0787ad08f255aa3c6c05b087100363c983230f1a0a7c0d4812104ba0034433879b068e07249eb800f294a07ca433c79304ba04840d4829f0f1a00341918d650966219c1a381c9283a07ca433c1a902422bb4954829e801b0c8c006879b068e0724b0c94ed2bbd1e6e43382310f35219e07b8aca8f37173495a400d83aa268c4d38aed1b060034a768c888f271e3414f81a9024209743c983252ca602dc05487a90f3630223d4c139046e45323c9c79311de1e6e07b8ab48f27360c60485ad027208dcab741e583ca08c411b8be28f1b06a4090825d0f1a0c8c5c28245153a0c5c0548fad0ee24b143b2927125c22f2a3c6c25d03520a7c5c2824502422a74b1983170d921e34b2e8867068e55ac1929270853f06a4090825d053d0796ad981e5179a317466c8d850bbf04e40e082450f5107963c685df03ca3a7456541e5862e1b242e68ea503ca03dc60441e5862e04e40e0879326de16840f2879b06ca5a4a752cab52c9a2bb22efcea50bbe3a7607b8c888bbf177c62d891f124600322efc5cd062e1b242ef81c10f26360a3c6ca9d16a62d9cb228b84853f397c5e38b3301ee35fa0d4c12104ba0d140d48d371a7a2de456e878d0d9a0c94b27933d06e634e42b5915318ea061414f8bf9046e5674ac4946d24911e3669b8d3b098a09745bc878d064653b4af48c751a7217341188ca90ad64934441924523663cea3c6cd3b1a6e2fe440b887b06ca3a722efc5cd063655ea0d4c1a90f1a0d1419283732c9e1b342ef812104ba4ca499e829f22c2398c66c80a9046238ec05b846108e245728b0c34503521b3419283730f1a097409085df2c9e4ca499e829f22c215ac8a9932ca67b1234ae78042a65b0d141928121159632cc1a184c526d612cc6648c93283a1d8c96292c1022e1bdc37a80bf0b8e18e40f9945305fa17dc15e51618d92097409083450bbe06a4b2783250f1a4ca418b8b351c320d0c05484b3192650743b181f3037e07243df81f719aa16ec05b85cd046245348b0825b27ee18cc8b15329979a2a745d88343098a12cc6498763258232a437b8b670b8e4c8a3c6c25d03520c94b29964f0bbe048418b878d205e15ac9828c43268e118430994b70ecd4c1609c82372395454e2e68231249a51bc922502fac9e3164b3d80a9046e4cf23c6d653179a2a745a98bc906861314054932d0f1a02dc8a9478d81521b2418b81d703ba041c3b1876725821efc39986f704b617a49ea8bb88353177c12e81a906461e3499448ef827208dca3b478d84ba177c0d4832306160bb41a28121058e4c143c68bcd18ba399409c823729951e36433922f2d0208dca7896848bdf51848ad41a98bbe0d1412e95e9286a0484477902f29fa17bc09b94db2bba53b40e493991cc257fc0b0856b0f1a06a40348df2a9b7131465488830eca57822f7c4c50bde5774a57c1c903e517be2e682311952220c4438f3b0e6a39842b585ef03ed40be18b8b3729fe02a481748ef83aa2f3454e88ef11d62f2c00694ed16cd50d6af485df04ba4ca6433943528ee08dc9945477a87255ba994cc5b2652536c62c54358272595cb3d4867862e2d4c5e580a92d11177e09080a910ce385c2598c930ece1d742ef541d864a1b3409b94a526de583c00781ef04864b8e01383088bbf593c12e8bc725c601a46f74185830a177c110536f864a02a418b86e72b1e181c250961104cd4cf605b914c90cf219c72e82ed2bd253aa752ca9d156a2b2c59b8139038239da433c3452cfe397416394ea81ef091405480af0146065c07b40af848a0c5c0548fad295e0982051c343018e5072006c5cd062e562c44188890eca4b243bb865725c23a44409806d015e028c03f808300191e5605b914e84bb048412e84cd06961c1c31c86370f2a34dc56e8c75067e219c67780c71d4a34e469280ab25d3118407c87590eb61ed43b2829705ba4a7a79dc31f2592585479d4ea585a20a14ae69191064608b45fc4867a6f6572c696832506461e9c69d8bf90f7b4ba43b8479582420974266834b0e0e18e49b885db0baa18dc3ca933d286a1ef41928ea510ce0cfc9b748678c72219c7dbc2451f6e1ed49384867862e18e44d489a51b0202f405484a1021635bc3b384610c26219a752cb35163e184cb3947bd8c723a94a6e8d8319ae0ce47db94770f7a11cc3bb9378a9bb5374752833f0c7212d4aed9477ac2e3eda8f1c3730646478ca3b86df29b951de6c196830152031ca3b46dfabb61b7caa054358c720d2c1688225050a573477b8323232252c41168c09286a2ad299ec637099a0d2c38386390f2a4e6cae5832506465a04aee84cd27364dec19f933d1cc2524e725939f81521154064938fa74a1e9a99ec33f099a4e6c9bd906d896a324c3b1876d258a21f43d392f71c911e565998cd3067e1e546bf82451f6e)) (q (ReplayFast.packedGroup 6 0x148c34f857f0d4e1a945de551f88c64992a8bc109262613525ded51317962ea493284571779544e19286e6aa23119426d550f818e0cec0f6540ba0de502c08b550b9926502c3d353b9848a4ee2a84c239275953fe18988471d433a8441354fd862608e42d69539275953ee2f88735104153c61af84810fa953ae1aa8704a9bb0c341af54db8e1e4dea3e4c6c903821f2465454cb8976113c26b54c396c2185caaa54b7862e042a919c3410efd48c691983c5077e48c2a58c4a3094e2ef2a52c2c52a653f9e1618fe6a9270d4c99142ff809a0bfa312c32b0c49029601b80a49dd70c5cadc43038bb23baa178c3030052168417881f88f070d0c3c1547784625592a37c33d2aed51b6193952282b3129c0ac546ba3da067c91d545188c6116c6c953d586224f52396c5250e594cb625e932d09ad4ad695a84d6a25f0cdc19983311921447e232845118a11f8e3db911f225e081c89247b78fc61edc8f6543586360432a16c2eb056d507622689f5088a27ca226c44d08ae28aa600cbdb18014f56969810ca79312f425f84bb16614ede9808824a73f0cd43d3538f80b64f1a9b7c8e905fa07e29afc4c707e1161e80e85868d1f131c21c448f891e1a3a3b7c76f09b14d1e2b0850aa4b70d0c7394bad894a128c5d65237a1860edc8625233a4660ee491b5255a4aa0ee492d5161a2c2488a8a9cf1707354366103911ea17f49c486890d921cd42ee8a990e7033a42ca85cd0bf21720edc85d533d8636042a3a6c74d09b14cb6a97881aa6530bd4175827ca5c312f419b9372a577136c95ac3e906c54aa609792a8a50f0cdc7395107a20e3ed28d9c13123653a6607f8e98928f0c6c4a351079d16069c7f44ea5a20e3a9293dc4bd09b149c6938927b07724a1a954c13303e949d693890d121b30edc86c5271877e0f1493a525f894a128c6cd523f894a128c657520f894e128c51f51e386264d7a8d9c37f0ac221bc834850aa307204432a51778b4200a28b0d0c7034e497a8aec5250a5209f26e9c45b1ba5454e0cd81a724190a769db829ca2a3116c2288da8a29b116c722513f815603e278bc0411e2d257618d823512b9239622d88e48eff12f43bf5107a0f2441c0ce90aca20f41e48644191832210da85ec33f03d94076097901ca0db4d3c00a850a9d970c9c765502f9b462f6c60f501d826206ca7dbc76517b53d9e19395088cdb0d4433696049d670f7c612476f8ede045a0f6c4bf03da045a136c26d1d653ca6367824d28d53c5e193803f2a113afe17e82ef05053a968f490b7033e489274ec021002a02d2591c46508b6118c6f149c9894e3e524d1c4a7094a3692477d2dd06c51f8e1048205241d1ede108923e8f3f13ec277862c8f1f0c4c3c7479b88ca116c59147238e460c4c97a4797a20e078c8e3479388ca116c6d74775867e0b7a379c8b11132209446546df894e12942518e088d1f12541f8429f84fe17f414f45dfa32642f4077915c89031fe426d442388a2119422d8e2e87f7119434a43a9a44642dc07a915a853f4e3478b42638976108a130c45108ca36e212ed2c103920d347b3424b867e530a0e9cbdb25e64eb20b3d2bb195105961a9960882af01f42d78f28801b09740068637099a0d2c383812102ae34dc0b3816517f1059e5bc8d3718ea08c456e834b06460dcca28816705aa4dec1528d2d0192466a0b3c34b058e08941428cef1dee058c8c4416582422b7431b8c75067e2de426693710b8e0c6c0b28cef02c607943cf87972b3a557c03e8d1882cb0d2c383863926e2171c143937b273634b42618d3903820c6c19f8b79019211543d387e30eea1dcc3bb848107f60fe43d0875d10160ba412581e501f610ac3f3816502ce01a41d44157801a18dc12e834b053e098426681210e0e18e40ab832306e60b5414282251dee1a3ca5882312335055e0ab825d001a18dc2668121053e09841a582d503a60c948f141d386961c1c31c81d305aa3f6c3cd86df0bbe098a36fd6532cda02dc05496708bbf0cfc36f8d830bbe316a0e9c2d5153a2e145b3962b06720c947db415784ba003431b84cd26e21754090834b053e3f6c13087070d9e089431c80e71dee1a3ca58823102ae0db48c841578c7252c40738ef70c721a3c11883731e82462435381d3232a055c0cc91828d1f2a745c2966b177d0a7e00684cd27364dec130825d0c6e04841a587070c721e4c1918373054a0a7c379868f2cda02dc054846b0f6e15ac8af917704624f223dbccd51c9208c4064913e8d1f1edc2b5868f19ae392c05488658192115419f938e8d1f1844347886525924bda433c33f0f4d1ede66a833f0f6d1bce14f8acb16522cd4118856b015211543798b372cda02dc8af479384c209740068637099a04849cd879311de0c949bd8867156a599459b48ef84ba003431b84cd024209849cd879326f61e6c43396532cda02dc054846b205e15ac8a89177027231342248c4290cf219c19f826397c6335c1318cd490cf1edc83694928f6f41b4730479b956a599459a8139166e15ac05496532cda02dc8a84793a6f60a7e54e8b67177e0cfc5e4939f15390986006863719a60974266937102422ccc19f8bc706961c1c31c85c704c235fc80e82452a2e1edc3dd87b50eca1e840f28c57064649c4af141e584520792130c00d0c6e334c266812116660cfc9bd939b1c8e) (q (ReplayFast.packedGroup 6 0x41247d58105106e20ec98b82bb0171412636886cf0d523f020a1c37f078a1b4c24d83070922122c09781431f5617fc29785331f423ea42f58b550d1a15e20a1c3c50a2600bc36886cd0a7a1a2c1cb81fd106e3c6498b827127d259e47d440b9805e00e478c803d04e202e404a88751e7d01060d880411d0e050c41a92d116a239d241ec3b700711c5e36886cd1079050e02095b301a2010474381b10a82064c28981431d4e1c5ca7f85731d2617a4af0471783261ffc74b86d10d9e1a143438eab1d5e1c5c1db8e931f83157421686788e2f064c36886cd0d9e50f47518717058a213a3ffc68d2701050e02081b10a8203440c986d10d9a09ccb0981872bbd01060d8804102860efc02593e48287010496888350f0a4c5c0d880d10326050c1ce96450ffe3ee47e08b551fa11ffea9787ff281e00bc1e28395287a118482483ed2049503e80b868d200d1ffe2a092b30ae60f1c1e285e92bc5182e28983c5281d050e1ce80d1030e0104968883503621504a97819302860f142bb868508e1050ea9781930d9a1b3c7dc9003202e0fb480985e90ae61a1434390212036050c16287188083012c0d8819300820f141df839d1f72400c9f6860a8f0f400c305c3ed2025061e36886cd04e61ad4b09404181a259140c980d1036201049a5818710760aec305819301a206c4020934b16a23bd2305c02f1739061ea97819300964fb45a8854128960a1c3c385750aee1a1478481050ffe00bc1ba823d046608040c9804b27da1504a258129173a1cfc15d9317030e182ca0747ff8da21b3c80d884f2025182e36686cf0c26183c30587fd07a21ffc4418f851ba20b2c6a2534b8a82012ca2582870d9e3ee428996451fa259342bb81050d0a1a347ea8fc102864d2c7de564d805e5382b22c6d10d9a4db61399678a6971b34367851127a61a1438a8fd8907b09ccb0947878bd61f7a020d55700824d2a0d8c78701a206c474d8f9d1f8a064c000c04b26da40a41f6905b1dfa151c9f68789107a0aec000536da6da3bf23c3c0d103623a6c7ce804b1f8a064c1ce953907da416c10393ed0f0e1d4477e962f811201b476a562d8d46419a076c5e701d958ae38d86c0ac3303d479856178da21b3c33c867b08320a1c9bb56158c82421a9bbd3771085572636986d106fe5722a1dc3bf009a50eab04c55303751e7e36686850d0e1e7c7fa40d181a23f74aab95fb1fd215f4b03d5791ffd581636686cf291b1a1438a40d183763a2cb028fe107723e3c0c98fb501a2153ca4640d19f6a3e3c0c980d1291b52347f840d183261b4c36785e303fe0342b02c6d30da204bc1bf95fb1fd214a4ae455fb8aca06eaaf1d025200e41242ac9556abc30fb475155df8d0a4e0474b55dd885a1a0aaedc3bf078a400aae7c39d2a7156e61db95b3873a3a3aacec50f0bca15caabdd02107723aba4d7c9b7134219044d755798d9a55de3678714aadf55bc74b90250772401aab7d56f1d1e0ef4801556f876a0f0c749556b8d163fe2ab2cc5f19b608ac6e3555f873a400aaaec68b1fc9555e36986d1025e0df429a850aaaab1b4c18282fb0d9e3f74a1e8ff10ab24ce42f15541a0d650f48075539a052402c1dc8e9aaa5f144c2889016aa3f077c9c250ff83be43faa82c5ab02b153fe28983b727a54ea62a7855b036d4ace2a08576a4bb153c2c2525785fa5412880c0ab27424a7a776c337094e53fa73dc5cd1ce5365e18e85ad02b1364e191887e9b2302ac837931324d933e61a59578977b031c9d2937885b350942fb9461069a4eec16c82b6971b2e34872927907864a3a5c6cb8d21d60ee493e4b8d876a0ef486b483190621a9c34f86a524ca43341de925d27ea2e32418c6a70d3e4334352869f0d4e49945c686a70d3e20c49fa925c90631a7c353804d177a20c48fe4bbd8d4e1a6c34f9273266606b491791d50a3e00b473d910a90631a9c34f88310fda4eaa418c54d0f1644a4418922e973b012c0cd806a971b03cc8d348438a9a4ea22dbc3df006a210c2db40918d3e1a9435392650122149c353869f2a5d02467768bbd0afe148c294869f01222e746cb8b8d0e7a189467c8c131b2204e403e85af22012e760488eed0afe149c291869b0d4a1a7c92b8ba90c4a2e7c5a68d931739495e776823b0d4e1a7c9174d938b5e4a82048c69f0d4e14a429185271dda364c92b926f23aa16ac2d680909b273bb434f86a50d361a9c2938bbd1b2608ec9174d93a4ca4acc6c95369a89e4ae2936c44510553bb6776869f0d361a9c29386a524ca4acc6f050c58eca41ba776c69f0d4a1a9c293926524ae1a9c34f83c32199344eb2c8d36977b148c29486a70d361a9434f8bbd1dda344a861d0c3076a43126fbc4bf09b24da44814d13aa2649b4a8f8df7186208dca998d132a6b04e48e2551faa3e544c231845f1c71547e03490c69ddb1a7c352869b0d4e149c77692652567495c20392729ddb3bb471a8eed0d4e1a9434f951f1bc14a8695092b2aa670c849948372aa47432c91381a123a11d3625e874c9ddb548c29185290d4e1a7ca9985ad0b563bb49368c2588c63092776d26d1dd954ce29186a70d3e49baa91c6a70d4a1a7c9324bbd8afe148c35386a50d3e548c5de526d864649b2a97d0cd0786495aa91d523174a547c5e35523aa4616ac9375523973a547c5d852a1a542101c9424bbd8d36) (ReplayFast.packedGroup 6 0xe8c004802f0da212443678497200e41340d8904b044e0e3c796842f09de19e49d8867a871f0e8c36884970d9e124442f8f990f4600e2113c6a320a506c634e871680a72ea45cf861716e5000e28985f90d0e15c441b931710aa182c1ca838f0c32000c74f400780a6001c803815d1fb9001e02980d1000d057635d957881a31b3436783710e35001e0ae80070082002401780d10d9e1b348838ba529fe2eac5d48ba3106e129c25e93171ce60b6c0ac95050bd6089a0aec0530082057482040538a920104004906720a64084289817520e606c47ec85eb0ae220d49c3944500a63c3a0d8c39305b105d636986cd2c3d001e0d88175000e17a47ec4007800e13bc0d8817520a60e4c2a48041001200bc1d9952f0ae220dc7ff9317085e14768419021107a3ce2217c03d29990e4e0c38ffe82eb06c431c85c700820e8c003856309de15240048491092e0e4c80384370a2610bc0ba90450bca14742b88837106a4c5c9c387451e96016c15093511e5a00e482586af0e2d147634286870356412a217cfe5072706c4020800709de55e435d817507260024017842e8727179428e42279d0e0e4c7dc41b180824104833815d844e55e2003c0410da61b4409781b1000e142c0ae854120ce1ab4abc4541830e15ca0aec02f025e1b44369850b002e057402085410aba002412c827113fe01041d980090bd23c747dc91c91fa115ce01780410abb441c47a85e91f69150636986cd0a8216f482b4541801215044ff4007808214bc003851d0bca15062f38fc48a3b010482b85e91f91001e0208533076614bc28685490012001c82b8571106a4e1ca0b8f00800f010429983b3000d10be8838ba487671a14abc82d9a0ce1a1c84140078a6614340d8804100121b34367800720ce1c54113c6bb1fd1001e2c7854906ee15c441a9387282e001c41485f91e11001e2a48571106a4e1c00394448363152431c804107460ddc004802f0922125c8209007086e144c0d8852f0a66411482585e50b1e17e43438571106e20d43f09387025229cc3a28f990d8a086c7a541b18a26002436986d10d9a1b3c097850b036216f482241b18bca163c4488a7f149619043258fa683571b44366862c82ab081c5af404189220e8c017852924ba40ca004c00900820e74ab78155022a55ea0bac6d30d9a16f20aac39d00120104ab7903d022b1b3436786b70e29010602080092b9d022eaed8e93076e3a3a020c009008256e4749404180120f141df955e80130104004814301160e74805407f84f25862005c85310ae20a43a5800b00fd022e00483c70116055408a81a7073a3ee20aac39d0d0a1b44367900702aa3f0480d41558d0a1a1c7ee8717202d04561ce802f200e045480b81751f265094437828707da10642169013203614ec0aa85f9107105d62a083ed2026055441a92d118523bd20aac5730bd23ee208ac1871fb9022e00486cf0a1e0e74803952f201e04548104041ab66002609786d10da60dfc020850b0ab214e4248848b09360c1c2ff934700120f14289802f060a0bec3678e831d563a8c1d782271cea084474385e9033a2d445b28b6d25a21904a19404180120f041e285330a5e144c1ba82fb0602022c022805d00be39f47418e971d3e3a9c73a854107da3a8c2c7821102aa3aac82482b30081055609485f9052213b43c58174811713bc299852f0a260dd41d983ed011600f40aa8e971d3e3a9c73a8ea31cf239c49a0842d0a76163c20683df00da39f47558d151416013c2fc872f09d9022e27783b307da14cc2978513025e3a5c74f8ea71d464d0421685e50a7639f475585f91cea013c2c7837f1cea0dd4182849b1ce201cc01a83df00da009450d808b2a9d00260a180091d35050e09785292b9100261e18375005e41047f4818720be147408180091e9e412483194251f3a0a4418282fb07da416c1138efd042201a45ad4009a0920bec1808287057a21bc1f6841920b604bc9a3852f20ae163c82490630a863bf401785f703fe3d3c024818720be17e400487c70ea258ba004d06320b6150c77e802f0bee07fc7a780490602002404487531022195407786851e6209c416c4103885e11a2020c6d10d9e1574aee402f860a0bec1808041035a06ac01793e50ac221bcaab814303623a6c1e18103208106c64378561060a0bec18083c50782040c74b414390de158418282fb06023a3c80583c7200e040e99c9341085a040a017c143008206ac7f0804103563ed40978041268e14cc297856127163eac0d581ad032600bc7f88041035a06c27f8cf4500925934a1e857987da3fc2017d3411fd200bc2f585e907da41aa017c02f1fea3f94346857927d14e2e9c5804103563f729c5c143008206ac097938aa7cb050c02081ab1fc14e2e29a8fe1268f1b4c368837f268d3eae02081ab1d15050e02081ab02863a2a3cfc41b2715000e2d380030fc1050e02081ad028606c60d58fe8828701040a195570abe1b4c368853506fa4e8c1df853f009a06ac0c98fb51fe23fe42f4879f2819050e1df804d008206ac0c98fdd2c9a53fc068c6852c0d02e636886cf0abe19e2020c19301a206c40208f8b1d060e747c980b91f2e0bfc7cc81431f561aa436686cf0e2a3eba0a1c2ff1f32061c7d483c5020a20dc41a9317270e00e43a28f191e7e00f4a7240b9878a050c7cc81871f52)))) (q (q (ReplayFast.packedGroup 6 0x11348704559906210da226c541080e1562223c44d1492111c5184563a9922e322aec37f070652422acc4631461150627a84fd06fa43441bf90cf0776434c2c0883121aa106c231837f0706524452443b3899a0eca29dc3c121b514ce25f833b0edd14767f787dc8a334a7c51841b18a9a50fa00fc01f036228c2157c2af20dd144e12683272a85143e9db8bda872b0dfc1be90c3246e431c35b90c8860f0c8cae641b1803e06c45088307146906c600f81b108c6136c40e83951421115e095812d0f21007e0d8801f08ae136c14dc81d0eca236a0d5c23326a9007e0d595f10362140c27e84f50a0e261452c80170046007c00e8a150daa140c27e84f50a0e0df42d585bd05364434217807d124913e639a85ec8537141c27a84fd0a0629641bf837d0b0a23c4076856d04764a0486989d106e249520d5c1b1070e0a6c0d5881d09b62862245c77108fb0c8412682bf11d110be0a281f687670dfc1c1888c872b1d94964865707be1f721c9c37f070622e444688ce860f0c7c25a95051d2216ac23e87ca85ab1d9c402840e844f11942288a4e836327ec0d884b506fe0e0c11384db09b212e425d84bd13ea282421b866108ca280a157d3010fb90a6e3b292c920de103496b423d8c0e027c79941b1888606c44fd4227903a1d9483780ab13e506c618f84db103a1d9494f89f28357101c2048f3282e3165c2cd822282bb13bc27c85c0828702ac5bb41298a2a15d2076d231217101fe18e85ad094e1b7201ac0351792396c2b68df0806b00d45e38569174500d62b5856f1bdd00be01d839480030e740004009aaba55ac8264007863e4bd43ee40038096066c0764001800605740008e9b02863a4a000c15d006a000c004802f0002400c81483750a3214a411394592c8a3cac81a80390fb6001c272903c800f14e42a785510aaa40c481c8f970b1e17e409488288003050c0ae8009005e0c1417d807f000e3f140008f9c80ff050c7e2819b00fe3e720aec00302e21e1c0018009035606c41139645047a057481e423da06a40942038de0844f000c7f041b1806a000c2f58fbc835705c40d583ed01a241fa0d5c1710af105d63468ff482e305c47da8175006a17940d5883525a20024743807f1f16067c9a541ab806a0024743807f0fbe3e2a0bac0031f7905c60b8853b006a17942878009005e0c1417d81751d1e069c2ba883525a206ac0038f928357081c11e4175806a143c00485b702ea39c4004850f0b6e16840d3943d106e4c5c004802f060a0bcc0fc8bb31dbe00e475b827128c105d601a80090a1e16dc0b88565005e441ca1e8835108a05d40ff82070bee3b020bac53b006a17945a34171806a143c0018009200616dc7674035800600d40ba902c806b002436986d1025e0dfc0a181712016415c2978ed5268e142c7e280351f3a14e42ac905b040e3a6c0cd804b29822e720b8c3ed02e1061e9f493090ffd05c6017830505f605c400381791f16067c7434179833a069c741417182e20024017830505f604bc80790131f7214bc9a38f93043e05520b8c37f00121b4c24d83070922122c097817102f25504a1e852f0bfe555483d9645020a41da0bcc51300123f3429d85772c0a3f620b8c17102ea3f220b8c83525a204bc0b8906b0a5e4d1c7d28b511e0905c6004802f0bd22e9203fc02f00830c1417d8007a67217da001c009005e001c00180410a7e01fc13c81710d0a05e49c081fd106a4e1ca208f13030e3cdc99993ab1e31061e29f879e82f301fc003802f04f23c9c07a8e8e80ff010429f8003000e110c004952f02f2503c2bb8835270e01fc14d8e8e82f30104001800705fe05e42038ea682f3000c03fc009005e2e7a020c003000e0104004802f201601fc82f8407173d01fe020900b0006001c004802f04f23cc42048b9e8007001c020802f00063a6c03f81790082000c8058e9b000e002482f840716aa378c3ed9387055e418cb168fe882f30104001900b000e0024366868502e2417caca84070d12342c7f4906304e20b52001c00708860e8c36884910d9e125c00186850d1a1a2c0b88ea72102067c42f8fa882e314cc0d5400380063a3c0d38fb88007010436886cd220e4db402080070a7e441c2898009005e1b44001852f085e05c47538e871cf2101c0ce803913e63a0c98b83d3106e515c7514171834e03d478e4003800e010429f910706ee00240018ea7034e3f42001c1710d9a101c6f189ef1bca05e47578e870d4617ac0018eaa82f3144c0d3817916aa3f642d187db0d4620a42fc8fd482e33a7c0d38fc8800f061c7f281b1030e001c00486cd0d9e089c1c98ff90d4237c46fe8dfb0a7e129c25e84d31036207496092c90dea1bc416d83410dba17942c7885b02e10e4e36786cd291a089e0c38ffe836301047f481878362061c113815d2105089e0d88007044e0574843438f8da21b3c2af82a30cf5089e0d886a90082002436886cf02ba089c16a853f072619e433d841908620a8c1c78f931e323cfc01c80570af50e4e0d8815d0abe3ebc0d8800900821aa40ae822705aa0e3e0d8818702ba016400494450fce4c5c28e42d5a0163cc401c87db270e0b542af93ab1f390b5636886cf0cf219ec20c82a310863e72113c6a900820024017842f04e213bc16a82a3044e3a6c7ce961703363f12113ceaf1f5e067cb0b41b1800e) (q (ReplayFast.packedGroup 6 0x12f426943b7a1ae0edc87247adad0e562a1dbc3b721dd134e49e84d28d0f007c53d464ba8ca1dec03143b384624be204bc3b30a32039423880968aeb53ec26d4559935e190c3248a5687df00040fa43d986525562045c08b2a710ece28184fd07de178c04b85c70a32110c28184f507660d1c09084db07b216f4986857487b30dfc011801d07060c9423884690e2657ac1b986a90c950ece28c84a90886146426d88270fae20743b283b314fe27a41ec950912660724a848933062229141b0855904764bc447e43d993d20cd419888cf1f8e26da1d9c4430a32136c40d837f070239cc19e95a7066e229c7e38996812f171c1ca8519012e0ecc50489bd09524a1a1d9c5e1012e14641ca89ff137a25241198311066627cc055936886fb0c6c0f0810c82af0c6c0ab4097812e0e544f940978a3212a428184f50a0e0df434380e513ea16f425b862d124a1eb422c83b3118e12fc40e88210e6a007c53d8a21012e27ec828927d254a0f6420187c093f71b3c00e86ff004e4bba4fac6870e1e14640118017016a116c4f7c0ab22f5231e26d84d908b212fc46346878b8e048428c84a90d0d278600f8a8e8de712f425f88ce8aeb206c40e92c125921bccac58575151d2746000830505e607d24d4c3250e1e0dca465c46509ad22ae16d929e8d0f14641ca8a0924b622aa04bc5c725424a742f686fb0d0e025a1d9c50309ea16f428c88c3118e22c446588b70b561164a5a40e581ca048407283b306ae1344011801d0ade1c34b3a811e876703941d98395004600742b989a187421c34b3a43b3876611a245fc3131d210ece072835707660894221870d09b6182e40e87650c164ae245cc4a909a91a96164959a81cb0394091459b8642215a2aec3172201039600e84fd00461c441a5822501ca3bec31b9331099a33e4342837f06fa166c45c88a3113a11442ae88b722fe02ac8a19147228a44f4352805902c632b48a4459b8e2218dc77d859b067622fa2cdc4bf0e220d2c11289a1258a206c254859a93434de43d389a093271c347a449858d6e1a943a0497586b2048a4b7d29f01564b1a4acc451019207b249ecfb710391eb607f87ac924b007c5414915a6264a7a484ca03122a25ba47ac357044923c64ba8bdb121122fe19f893c912302b45de44d589aa22369898eea90ef0d4416386632b8e57a242dc33f2a15215e166837290ab03348804839848a583a414c0a901f120467aa83728f5b1b3c96a4751a9ae54ac20840fd88be01a407e472f88e20e52325c0e30881158e31c94c48a3329742b189d10622192c3e787650a31192e28184fd09ea141c3d28f9f06be0d8c4ac89a9065e08ec11c88f1124a05dc9cc45198ac6274418885188ac7192c28184fd09ea008c00e80170a0e1cbc3a889590ac629643d682d1058e02cc478818d135208c49e547ad8a0e13d427e850314b2158c3a889590e5e261418b864b14c620444148839058a26a412282650f5a1ec496088771f0a4bdc5388a69107b1c3c006483994c6141c27a84fd0a06296432588f10b0608c42b5915e9053184c51845638e5e003428384f509fa140c52c856314d21d444ac872f0c96008c00b870f14e2178c2e680b322dd158e36a85628ea31d4453888290ea218dc53847518ea21cbc00648118046005c05947518e5e192c28184fd09ea008c00b8507102223c41b8875114c629642c1856b016645aa408c6ef0e5e13f41bf850707060dc43a888112b2e22fca5286790996037c23884389023298c377864b09fa008c00b8507135219ec32180b322e51cbe190872f11e20b2c41c8a71107a20445318121117e565ca08483d8e5e23c416583210c96008c00e8017107a572c4d48121117e038c06380b52281214e0e0822d1ced20f641c8a710a0613f41bf838102421d4445f8a6326d629242f1935e90731cbc47882cb06420d2c1b988298e1e158a397c72f059a0c840118017016a1d442b1878705ea0dca408c3470ea20dca397c023002e02d439782bf024200744d48a63146211843258023117e038c0638471228d1cbe0c9864b0046007439789a9024222fc07180c722811cbe3258f1f06fa459c791832109ea005c283824d068a1cbc8f2827b282607bc87d916d07be28623ffd2dd12311f7e15f94828fb70c4c78647a38c9246923cfc3210e5d1e1e313876f865209fa3a9c24d06a24cd23a8c7130ac51d2e979810a8e5f093415f827e8e2f0c4c7cf46f1849a0afc346c3450565195698984da8c9702ac518460b803e02ac51f45ff803e28fa2dbc3370efd166ea0e84d6872712e425e84bf09760e4a2bdc3511fcd15e605595168aeb289441289328ae7007c502457183460654906456f803e27822b1c01f14d1146e28d951e80c7077c031448183ba443a223c48110f50e561ca84468ab3264c05894b6872b13d41be837f072a150427e85588abb031c06688b8888f111c1ca837f06fa49641dc9252888f0df41bf83950a8213f427a85811062157422345598b021ae45c64541a4e20ef41e383c324ed11361da83bb21a50e5627e837f06fa0e5422692750ac6439a226c37f06fa0e5427e8541076a0f042b190da872b113420c844709fa13d41bf837d24ea439c2c08b8d0d720e52226c541089a28ac1c38a12889b11341be837f24ea439c27a84fd0b020dfc1c184c70ab111361bf8541076a) (ReplayFast.packedGroup 6 0x1a2c6f68deb0d7e18a430385311a1a3774810840508124c0c12288b11aaa0b245d04103877600047c38515033201640819087072e4fbc9ff410380b200047c38199077614fc28a85572c2e1a149598173106a0a1c9c388b6814b3abc7ff80a50d520e3c7d78055006e40f429f80011f0e00b41df961709de155c83f81032956234a081c0011f0e1b4c36687e70fd64d0c41d882d025207542f285bf20e5029601b903d1d5e0efc0008f87005a421c02a853f0a2a15941bb81270d9a1b3c0528faf28764f4c34282d9020a0a1c081940526ee41cc3c2878b0c8218f49a184ed1bfe16a44164105806e40f41df80011f0e00b429f85150d9e04140c3864902de234c9c49384830f4ddc3208d5e82df07542b282d90d0a0efc0008f87005a14fc28a8377024e1b34324863f11a61f9c9a187e1028216a412c816f20e5041636686cf1bfe190c6ae41038da21b34295862c814b00dc81e8fd9002e0efc29f80011f0e14542b286d1014a4f4c09482d90bd217ac83f839120e502961df80011f0e013401694e080ab00047c3804983463f6201bc8b100aa414c024803720ce506c1cf8f591e7203bc75740379ffe0154829804900023e1c28a81031e7200dc9a18837118e421c1f6907f0a7a159436986cd129a0b64ace946920e500de0008f87006e1b443668141014a096484186b52799040e393804980aa414c46390871ffe40840c38eaf0092419c08281031eb1041608280011f0e00ec43a41058a7a00047c3852100761b3439f82bb268620ec0a081050aee096484186850b8501260008f870aa6506c35e8f59047e3f64024907303be1df20c3d021030e419c1e28eae830f015482994d31ffd0156463908709220bec18084970886015481081871eb210ec20f886f1f5e0af414881fd1aa9061e02a9021030e07f61e18eae830f005c02e88c7210e01540c390670aa61b4c36881fd119e142a0fed0210a4a420c34484071bc615fc5cf418780023e1c810803b1ffe1b44366853d0d160f040c381fd21063ce413a9667114d015602a855320ce242446380550ac2154c358908720ce1a2c7d7844309220bec18084971eb210ec15e841f052235e407888c30d7d015622188c7210e00047c38491092e23c4833851512220e5c41a92d1122a3d6421d805510de3eba48ac8c711e22444358ceaf00023e1c84390670a2a0e5c41b9343005a050412c80f50d623ce2488c8f120ce24261e38eae91e3005c36986d10a4e41b2467c0211ffe23844fc8fd908ca280416482d101c627f44dc95bb04662512463ceaf27ea3d647ff904901e6414a461d3df1e7122de2ab86d10d9e213c341841907560eec418906691633f640008f8703423aba453d02120e600047c3830505e63b940fd81e31d6504260558108913b0bc4972472f8696508a379c2fd05de09ea0f3c13903cd050e05481428adf45442b7460b802e14bc1e945ff80264c7a2b7cdab089636d228cc3111f3d133e320954c872b12a4423822787d2039204bd4671039007e189835e802f089c00b8519003e27144f489d70946116c25e84d71036207496087651952250404b891106ff02ac99e4097802e025c0e4837f114e0e061a9822286ff12f426b881b002e543c12e8996803f005c091801f072a11a4265809706fe0e041f8401f8a3215bc50480ff099e007a2b7c5ff002e15ba2ffc519241e17fc4f0845b097a182c26b46878cd21a9200fc6cd25de1284188801f13e6245442340e58622576200bc8b70a32048411386f309b2206c96080e5002e025c34388cf19524eec44e4687916e146409082270de6136440d92c1258a039404b837f07021cbc343833f1952045c064935f14ad1cbe00b809727751a1e962837f070225a41a195a70f4e131c4a94227812e0dfc1c0872e81cb22dc28c8121118612fc00b8323012e1364458881f14fe1ccc0728a750d0e0074387848509921ba438286070c72089c34848b789521462458c12111860d0c28c84bf012e0dfc26c881b258a4b0408b8903017e18e4a2987a71495228e268801c9133206c26d429d848a0a72397c4cd07e10e0e1a283828ae70afc9ab4559897a32a2299c46511f9141e1a08e7a8a070d2c4d444f5a24e592492644d3a3ea08449254023818e14ca00ec70f26e1005e28c801d01ca1cbc4f9851901ca1cbc0118017016a007c23885730e1e27ba1c9c31b253d007e2218395125d007609085190952007400f8765103a0e4a00fc50309ea170428c801f1dd623c427e85ff08b6134a27ec7130e79007628c84a90e5e22dc40d881d258a4b043b288b1097a231c00e88990686240c08b8639017e24241c1c2bf2989007600e833d0686228a00ec01d0046038c27e85070cf612f41bf83830ab21bd2463c519097a13f41bf8023003a141c1c1832f068a1bd433d80e30ab3156426384408727136426d8443072522de26c88c7097e22da501c3430f4d27fe1b89224936f50044db81a3032a47ea3e4c3410f9124ce19295e68e0b0d2c38248b1944a2f6c499489991622f6c44c49af80023dc47b484071f011cc639886dc87df0c141f745598ab226bc5448651149d27ee25683f5015a530a4fac00103e526f68de91c50336428a4dbd1e9033248924a4c33727a924be22d89f28fbf0c843ef4925867a39ca47ec6551dd515e622d857889a7483c5108a8f125e))) (q (ReplayFast.packedGroup 6 0x57ba1f7d3a5022d0f4e18892d3253d0eae25780b10ea10e9e2ed85d5006d0e960168197009624a4a2541f183de07c4184439f8aa2180401b43978dd21214246870725fa04fa1c8c19b27d90e3e19596270c4a4c642dc80368077155c98c859700750bfe25184d685f70c0436682f3000209ec31a42d98bfa1a6433f42bb8cfe3ca433c4017802e3b2a14ec0171dd10a3e00b93f0847f005cb054223802e587210fc0171d1907f600b93dc83eb005c75641b9802e42120d2c0170939068e00b92ec830f005c8784175802e3b820b9c0171f0505be00b8ea882ab005c771413f802e0e9a08ac01707a5034600b8e88817b005cadb4095802e56ba045c017087d021600b93ae807f005c9d1403b802e02f201bc0170a15009600b8024805f0c84408400b8016186a004c16f007600dc01f8009088600bc35086ad060a0bec10e80010aca06d418082b501a202147c786cd0d9e3fe47788fb5051e08145b68b6b16ce2da425385e926590216000830105e609f436686cf16de2e245c58b87170a3ed418c85eb0093129c25e8730807f00ec0248009007e1b4c24d84910d9e44d41f84049801201242384053895a530a024c053001200ec01f80490b8e0024017800106020bcc01d86ad04fa110c01b85650d9a1b3c883808b16fa2dfc5bc84bd094e135c0428e73103a2dec5a492c91045022e2b2910700020c0417986ad04fa1a8424886cd0d9e125c0818fb5022a022c9a98469012a110208acba917562e8c5d28319097a17ac0ac4053807600dc2b280010379012618282fb044500fe180886f085a0bec2b09341056e4c7418282fb2671002601d8009007e00da020d47d056e062201fc565220d0026020803b00a604c400493470a62055401b811500020c04179827d0aca01243628d11020600fc24b886f09224f0c21d4049807600240b993f51e8a03cc74540098076012400b80370a2a00ec029800902aa1b443698131008204fc298850b0abe05cc7fc8fe108360e9209fc017006e145401d8053001205cc0208155026205842b280010da61b4417984910d9e0c0424b827d027e14b428585390abe15dc21b86c5106a37ac5d38dfd1a224e1c260817f1fc251046ad841b067a0a7209fc03b1fda00ec01b851500a600240aa8fe127a620dc9a1813f1d9105ce01d8fe4808300ec7f28037007601040248fdd1fc205cc0d18fb482e70bfc74540098da2124436784970d0a217c004404180a600dc01d8565000206f40204155806e00ec0aa4053806e00ec02981559fca0f1c7454053806e159401d80010372034417986cd0602055413e805282ab00dc2b2803b000206e40688607174a1b3c5d586cd17520bcc5d184a702aa01fc36b8b4d0b420fba0aac4bd264104a697f8902822b05d47f2410590f60d9477540d1800203447b2405380a63fd2068c1991f1d015602a80b917e616ac5fd40b98b6a16b468d40559a3e2ff42d78d40809300047b24037817200bc08a86cd0da200bc01d8129020a1b4c0b780d1006e149c7da80490d9a3fd40aa80528093012474540378da21b4c068803709fe161201bc0170da21b4c06895c90a1615549b28036809300040d08f64806f497436686d102520414369956f0b7a0c1417d821f00020bcc0fa8fb500aa012401b40d1802e4074068416f8d9a55dc01741559fca3f741e18e8a8253005c00086d30da20bcc180827d22ba1aac094850b0aaa06cc2c4412989fe161a082c6ab2951040e0008f651fea097c79140578002015c7b08ec503c63f22068c57d285502e601d8fe8814b068c0ca8f9c8123225444d8229112d015e000809100ae3de2048c1df03ba3b62042c001060a0bcc0f9405783c23af2024c05500ae077c02481551f41015e0008f5d135e081c6534055969a309c4d78049832a0684741403b81a200ba01bc0011efa077c835402f916200bc01b903d00763ffc01b903d0092419c02a81af1f5e3f642a68ee5287e3c3a02ac04920ce52f47ff403ba0a60ef4757402f8092419c01b903d1ffe1b3c0178419010a00ec7d781af01722eacb0a8ba68077005c7ff8037207a0124833802f010a1b4c36886cf007641fc2a78fd900aa142c02b8a06810b1a9c35e90870836414a02bc4190da21b3c33c9615140101560008f870a4e148c810864b20e500ee01b8085207900be0249067006e40f47ff80a5005e41fc2a2803b0fda1e2c02a8faf00b24fb47ec40558922125c9b0844108721aa41c7403b90860eac7d7805726c23d62017c017014a01248338037207a3ffc0008f870da61b4424886cd092e153c02a88e117524f6c28590830a1a149c810802f0fce210c7d79361088202441c7402f80764c5c9a1802f0c2e050202ac00100aa3e1a052c04920ce00dc81e8fff00023e1c5d08055835e3ebc7578fd9108600b43f687471739012601b903d00023e1c28a80a520a60eec024908708361a2c02a83a4809300047c38049020641fc01b903d014a414c7ff8105071e3ebc01b903d020641fc0529053077602160428f0e820b0eec29f80011f0e14543428577106a4e1ca0b8f0e820700dc81e80a520a60eec29f8fff00023e1c36884910d9e125c0818faf0ab6041442f82a30d3a1a0c75790830832069446993ef107d041600b86d10da600dc81e80a520a6040c7d793a3077615947ff84910d9a125c84384370836) (q (ReplayFast.packedGroup 6 0x1cdc8fb829123351cde0988207018e463a398c5c709ea082410391208e0318cc0878179068a22243bb869d1f5a25aa34ec8830d1b1d94775463382f20d2444f86171165134e1b5817883af07049c9410f82f20d1c1a2834b06920cbc4908a6d117626944aa8217130102ee303811b0e2600540bc82eb0dd2128401080bb068e0d141a58349065e08440eb8991136a259c5118a41062a09140e0810f00fa02c43b18eb50f7d075e01080150176134c44f896b12e601f40eb943489a71b2418a84d3115e22cc450889b021e09140e0876a89a70c5436484d3129e267450681c12b81134e18a86c9025e134c49d899b0382043c03e80b10ec653dc87b44d3862a1b240978245042e252ca6b80b100fa1d8c87b954b21f1085e12286c92c621dc47d6421182f20d141a583491262241c44b890d1236535c0ebd0430ec5046e0bc834506960d24197811b1262241c4958897121a248432194f92c6a221208dc6070d6a05e4175811b06d61b9a08dc6b50a1205e41a5834509fe19ec1a3832f0b42046c4c48a85135a257c18a86c9048a07043df876317b6287a08dc607068e0d141a58349065e0bac346811b0dd212840eb84bd042225ac4bb864308b21dfa108c3150c26253c319899c83af26443098a4082370d241a58345068e1a34197850509fe04c41b4870103ae26444da8a7d119a259c18a8245045a12fc0e0922d23d248a47d982e904220a443bb811a83af1b2425e81d7135625ac49d822d19520c540e095e51105075e25e812f0c8653e444387a103ae04c449b8987038208b4269821683af190c18a946f245a075c8e9468d94da22ec4d2895513020c542628633838251ba0cbc4f70a121b3431786b5210505e60048196814b04c409780a51f8a3d840cc8f8a814b04c40978179014a3dd20cbc133003604d40cb832525c50ace27b85090c65065e346873106da4074190819711a21a744834197a03a0acc0cb8131025e078c4de4197826204bc0cb81df1379065e098812f220642240cb90fc8e6304cc00d813525c51ad635a8a811316184c51d46b58d6a25dc30789888d1b00a434692fc8e4f45648b1819d22f91af68e0819d23b51a36190868d06de1af434ec36d064204c4097869d0daf26f4362d0b7032e47a234ec131025e26f40108015016604c409c819503421a7484b46bd825e04c4483903f046e261a35ac6110c2e28da356c4b529161f72346c131025e1a34159c8f9096a0c8446c836d024222544768c93097e1d8c3b692c510fa4de497b88dd056623da346c36d03651a06099813506464aa48bb8308856704c400d8021026a0d1434082b28c333ceca6a42fb86620ccc49d42b3826204d4346428988962152106c2452bf9082e0988135069e037c33482bc84030cdc0ec41fb87da10f20ecc20b16c1071e05489768207117c4b7406f856604cc09786ad00de040c4b68331038e4bf43668f65131612d400393d50b42078c0fd8906838f071c03786ad020625b4010801501660d5c4c886c906a624dc1988311026204744bb80ab2562455c8a091170ec60a24b1041c78d5a01bc01080150166006c071889f018e1af48a041038d5a01bc010801501660acc099801b026a040c184834901c6227c063836b234d040e35e8f2280df02a401080150d5a02cc8ba82450042005435680b305661a140988133026a04bc0818309065e0bec05483171e42453c8ab86b504021afc20d80e508e612bc3e687cf25821efc3b287af0dea1bdc08396470c9a08342c981d900de147c30c8859038d080635a81310152455c7908317048a0dac100876329ae2702100c36b065e4b143df8fad114a0d4c100893e8d6b0cbc35a86bf06d6279235fc3172bdd1ad62548a6c85f70d2c358420b90fa1f5ca6e410389ee142417d81028403082c10091228d630d5c09142b3802a006c01080ff0d5a02cc15980e30d621ad444f80c71e221af605589768d6b008400d80ff0566038c098812f1f1a3d8c7a18f1f0522097c7fb8ff30d323fea358c0210566005435680b3293a25aa159c2f901fe04c400d8021026a0aca356c015004204d409790188d4f262c2d689868d3b02a4483468b8d3e160a341c67528610ace1598681aca20ad233fc1470365192e2118fb083fb05dc9ab405785e20c840e481f3068e015ca50852f1da24bf40fe93ba8c7b113486746358c6a27fca0a91c48c6b52248e781a72145015e1a3832106e618d4180800104fa0c1436886cd0c5a1ab40f98301000209ec04f827d0da61b34a1480570c0e1b347f28f3318b6116c62446358602000413e86cd0d9e18a438a461b88924b2a305c681022d180625f84a908c613522f2c3330456074a29cc3370666362c29c8c8a8b6b08ac43945878bc24eea2c2c45109ad15de01d87068ac3184c208453f8802035c21d453d8ce219ac01b45399afe04841d08d4d017e12a41888539021a1d9440e85451aee14fc6c38465220235c229cc3551afe03fc2b08eeb19e214e429e8c0a8ac335fc0908765103a15146bb853f2a22361a2a2c451105514fe31b870d106514f603e8d668a7307241938ed109d9148619b95290e6e039228ac4a9108d142e189953a893b072424e44ed83924c8c24ec21d25f6182c0f9449b88c2440224bc3871ae11246188874b01c910fe04f90c4883f1324381441b866e10261868405896a) (ReplayFast.packedGroup 6 0x272422c887b10fa3bb43fc87d71322532cab18f9f12f612fc4b5817d113d078e10581e30bf629920f1c6b5062212a428a81e31fbe0b8caf741e389520c4451d92f704de078c43d88b3066e0cc43fc8a41133a532c0be8a2684170c4430d84a9041628ec4c594d70eca20749368a510b5257ba105c62d12ee046c95c8d910eca25ec3e7881d0e2e071c4b584bf0416227a316d5f10952046c95c86bf0eca0cd4198881d116626742a2820b144d186e53289810bf757c4516432d86220cc47cf832d03c516ce1a793628b530cd419b833111922a2c0be89b08a2b2a044c495f1146d10fe46b88f3066653f21a4c23911de205a0fec2c103f90cb630387cf087e0a0217dc359290d0ace3e692c1017509be25383130ffe2052108c6ab0d5e57b20ecc1d905c657f203ac4bf26f1006e00d901d00de01d410889d905660b044d68a37042f0cc41e9421180364074098812f0d6606da0f1d32506bd01d600d84f70a121a1403a862c832f1194ad6417988aa1924348416981fe05e2092c0c70c3501d603a8216817750bcac540918ec62f6a03ac6850036181c80e806f026204d40978075139a11940b482c1069e25b477580a90ece1d7439980f9017e0af434981b680eb03fc342801b203a01bc03a817906ae134413786e30e0e0b4c152811e80eb01bc80e801b00ea56ec07f86cd002a04cc010813501220b041a780b306121b8c05d892112aa260411580a922c902ee10881248123269423280ba80eb03fc342828705a609bc0bc85190f9e1f543b287f9256228b452084650a29006e10b801b069256ec490895504560d8c3e78765256228b200dc09100360ca409a812f1d3a0a0a00dc01b203a01bc1698349042201d410b95bb024b065c25487e5299604920cbc81d104e1d943eb835f06663bac49b417d869e04c409a80df02f904964bd891d12a208acb144091842e03fc00d901d00de0244169832d069e05e497e8719032d024610b95bb0692006c80e82c105f60c44037809107a6246a048c35f09524f543e787650122001c1e98a3a812312a4097837d03c61c7c8e54075842e0d2400d901d0262049409a812f1256224c18795bb14be257c254822b03820ccc1ad87cd0f9e1d9496492b9021a3bac04f80a7014201d44c482c1050626b41948a810d8e39bc7ca87bf0b6616a40f185fb012118568b2924f04be472a2e7c4bf08ca129c26b44d3818e126a1bfc4af0d7d0d2600d901d00de048c4ec8131026a04bc4e6846502d20b041a7896d1dd602a43b3875d0e6603e405f81b7057a159417fc63907f505a625489d908ca03fc4ca82d32b5a27940bc832913ba40444e0409182d246ea00dd01d00de0b3c1648091121e25b44ca89cd062a091417f88a51dd60d94add893f03820ce417486c90d8e279400d89dc85ff26544e684bf26f24b1440d84bf038e2702048c091042f01bc0914211861a0c3c4834091a03a0b3c1648091121a241c490833109521afa048c217203a006c16782c9061e0244add8981134a29b4aeb895529ba091436481c12729006e00d802113410246187806f2b7644bc048835f0f9a1f3c3b28eeb12d626444c38211126d085e010901d002a0b3c05980ff00de141427b812f065a05e42df871b2b76024492791652396492412f86a684231b240e085cd0515071e22d82fe82f31b3c1ab92fc823702ac0e3410f886211ba05dc9b5072a2692048c091120224fc11c895a812302444878233124d0246115822d13a501be0bc83450176024417582cd00de043a048c10f017605e41a3834506960d2427f801b0042142433d8091126223344b3811b01c604c410882cb09a623ea08dc22911f60b2c80e40918a1205e41a5834509fe19ec08780bb068e0d2419781310036008408d82cb01c6085c04884c506fe235c47b8643018e463410282072ae90dfe098812f06fe190c0639187032a46321bfc92b0452257a10bc131042e0dfc32188c512be134e0b180c723110dfe09891f52332058c063889a842f225447b8643018e4662108d22d23220a448f4411b817604bc0bc82eb026a046a087c0bb02f20d141758135025e243408788dd0596046e74e827a821f0d141a3893b045204c4097836b207d02ee0bc8349021e0d1c44d88970176227c1a288a104222254010801b01c6046c11688c082370d241a288a1069604c41b391e909fe57b48c8922b052248b434d95d0821f043c08d4211826204bc1148163027246ea08dc17906960d1c4b38931023608b453e411b86960d144da80c70042006c1a480e30235043e05d8179068e043c4808345068e24ec49b86c90692006c01080e3018e08443b8945484230d141a3893b048a0c5419787af0f2239b408dc3672321043e087876502f20d1408d876504222604a6b8a2c84231d943648179065e084410b93bf12ed085e251837e823725aca6b899c821f13140bc813111060cbc37b836b0e6102ee0bc8347068a0d2c1a4832f0176043c4968a8b131623244d8821712c1043e0878179068e0d141a5832f0d8e18cc25f811b132224c44da89670632070412287910ee24de208dc63309a605e408d8345068e24ec1a4801b0042038c0638367234d046e0878633097e134c253811b0d0a05e41a28349065e049400d80210e021bd4ac58ca90bf2150c2e789870c2a038c39b888f0fe625648c147378262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5202357c37b06f21b8c1729480802b133400a44e585861392353c0bf07411a6e0b18298882702b430984128d03409c2c0467b89661afa32ac4c50f8916661ba83790b3118ce19b86be8c5f08e476d8bda8c370c44a278c928c2f112416a4599862612c42cc461585aa28e21d5c61307550b561ba837b095e02ac16a92b08c170b749d945f3849a3eea2ccc5ab0f963a422cbc37b06f2120c3bc81168a7b130c9cf84550ee6202c29e458d866a182a2bbc5a1261915c62d587dc81a70dec1bb80d3084a203c3bc8e948a7b0dec1bb80c90849105e19093a68827104c23a8416874b0ca431380ea85230a441d245098ae21af2282c465257513fe11d8362878b0f1494083b925250f161e283bf24f113e671d8e652be234f227bd2c525821a9a272c24d0edd10fe649900125b10e9e1bc837b0f81056618f815880a7116c5b0805310f611ec3fc81c6871f17cc425958a86d3583469c8e370c2e3982185c34d058a5662147c8db047f116c32a42358faa1fe425e84a709b108ae27c887884471c44382421f8b56217a108c5970b3105b6102805102d9082e2a8869f0b01005600a857683eb005438c41b9802a1cda0d2c015106d068e00a83a6830f005429e403b802a00ea0bec015071d05ce00a828e82df005411f4169802a088a0adc015043d04fe00a81f4826b00540dc4131802a0692097c0150345047600a818681a300540b940bd802a05ba052c015027d025600a80d08117005405e406f802a025201bc0150115009600a803680430054012401b83e2056a00ac0a5003600540c984e5002a04c409790a106160294037801500420472052c69b002901be00d8015032613fc0378323026a4aa445480a4826b006c1b486808267068485a411b833642a200dc88f0036005408d830b023b08dc4e9411b8036008600a82350615006e00a8131025e40fa00ac88f023610fc115801b0a0a13fc0998509026a048c07f95bb02fa0054195840502d20d3c08e85e30cf6186a00ac17d023610fc115801b002a00842c683270166459409791cb09ee14243178633041505f6091811b0e3e03fc115801b026604d4ad28404823710fc0be811b245d05f6115813300364bc4447812f03e60cac1058015004202cc0988615036d046e115813300364bc4447812f03e60cac1058015004202cc21f8211023605f48b189dd0c2e270230ac43f025e1ae435986148c67097c927443f8456006c0ea830a85671984758422b911e237c11582b311f223b4a5895bb11ae0ccc449843f11a10ace44788df045656ec18888d711da0ccc25486bf11b20ca40b488fb097a2394371422b912e1b3411588df00de1a04319832f0696235c47188f311f623b42528e7a8457225409883110d5e23ec43b830b04560acc46b4877912a1abc47d84c506220cd409883610f9a4b0405d86f711ae173447946af912e0c4444a83350262226c1b087cd258a21dc38686af11da47dc46e84dd05223a54928866111cd21de43b889b913623ca43bc89511da2eb425f88f706220cd443b489b84720c2a357c3510d5d225e47c8895111e237c19a88ed2962224c46894fd11e5224e189812f03aa0c2c1b08f3b0f9d223e099812f283e01ba43bc46508ed1abe9bd86631fa61aba17cc2f909261c2243ac07d1e5e2f6a439c5ab000d217e258850a90ab0c9c7944843817e4e0a362c4a70a151a6e098812f137a1a6c3624703aa62564c381429d829e0a72156c2ad054e0c2241fc12f004a073c04294a3031920ee027806d27f1104625780b108211d16009800f01d100e63a293fb007113b65bf8bcd178a078e0f18eea85e70d3436882f309d920de1478850906b0cac366834d03920bc49ac84ec905b1324330870d06aa1c1a411c3110f9a1f3c962876509ba03c40854815a2d203bc863481186a24fca10fc2c3043d07c600081f0824b0cec09247ff861a3c32084c4af0211133e25e84ce8fe703fc7e147ed8e2221da226c3bd08990e4617a92568097012c1c8439f826a0e7a29fc4cb0a7d1fae191949a8ae70d142b9475385861d4a0bac2f702e90596198816485270ce414947e7867259a23c5c2e32a910a2e364828a843f0d3410f4785a692454a3b5c30d2b7d1d4619d9638847f0d4411f474b802a51c2134c00104d105ce16181728e5b148c396426d800209b23a3c32b1ef50c1616392be830f0d440c34175860a05d239bc4c90a7a1c1a38cc4c90aef0c941a5870f0aee0072380c34b0e220892371cea109ad1abe098966e86171abc099812f283e0c2a35ac7312272081490e430b8d5e04cc097830b25524af4195820b02fa1ad44ee430b8dc61abc099812f0e020c2c17581f2861716840148133026a0c2c202c6cd2c490c2e2c6830b064e082c38c83330466101453b471992c2255408287dc8e0316843578133025e07cc195832713ba1ab44b646e38d5e04c423c95bb02451ad6af889c08d5f01bc487801b11a208ec49342b385662462353c8130412562a2c6c133025e07ca019c0330b1a4e12272c4ff09ee139234dc131025e1a4e4de8195034242b2340c68100dd145611985148c670d1c340462d86224da230dc13123ee466c92884f5052224ea2fdc81d13d516a618884b30215145626292cf195109be2e68f6c841705f44b641e38eca20742a2417d8622082c35a81e31302262c4c489770952) (ReplayFast.packedGroup 6 0xcdc1988d7c8e431c843bd483b817a1d02002c00510751c8600287208f8f00143e347fd800a1ff23f0c0050fc11cae002872a8e4b0014392484b839605ca41bc4670ad21a52208c461082120ae8088e00901702a40558d2290030cec06387fb8156502a3f7c331190d196e32d84da8f970ce496c47c39cfe3b5c1608f0681d33cd497280e88ef34c44a884773859639fa15dced105751cde18c95048e333bac697470591b638b2359c24d11d10f9e15f83e68d5f324c67641f1a5f607cc24e825503e1196e22d8e328cb302fc31c838318e5195622d8e2c8c2f118430794bf2a0118561c1938f0ae5166640b92dd2a11165e3b887730f221ee4b1f45618b4209f409b81ea8a7b58dc9bc41318e1a18943838659026113ae056856089d308f413e4167866e08cc0b344e784660ccc9b944e380fa2522270c2cd00ad120e18f815925c2179c943444f84660d8a214c59102f910960278081083f1d949648031800a0c7c25a906f021a3a44046803129590f9e190824d11d2098a1bdc6270e2654ca1bcc4b50ec621c41be87dc846b08d48f14375927a27aa131c7711106240ca2a81358c7202fc1c140d3862608cc42e4005826a001440580d2826b04d400283790c2a276a09ac263026a0dd406984a9145212ec357437786621afa131c0d306ea04d413184db104e1f5c28c899e826b04d41bac37913aa0dd44dd42638fca10a2002c3790b2e00144f38135148500162148379000a098c33088f51d621c341bb837b138628cc2cc8a0e86f704d4002842904c623d43308eb10e1a0ddc18f837901a6113c94f80ab07cd0dde2708a7884c70014214835706f2034c254837b06ee120c3e5881b103a20243b288031926107c4bc89c31452146425d8263133e109431c82c3017e5312270c37913be0c442f087a512c500163ea87f90f9e1d942148379090623d4386853d063e001494f89c2800b034c25484290faa1fe424188f50e1a14f43e787650cae4b2496b868509d613a400284e309c2139c09a8a331926166440b800a8a7b0de44ef81351479120e1bc80d30f9620ac5148135138d11161a886750edd10a61bc812286eb034c1ba83770ad21c141e44379888a0de406984db103a200c20f81211169107e21480d286f3034c25484bf083e0de430b873709ae1b1c172881b103a07b49628765017e0bec4ef80c919264de4529898d13660e9e33a838286f3107c06984bf0b2e12a41bd8379151a1b1c18f84830f860e9c3b6887b103a4b5c4348a42883f034c254841f0caa0b84188853d0e6d195620f81110caa25d429ec59701a61c6441b870f0a79195606984a9097e135c40e8765083e04442cb81230e1e195220fc41f01a612fc08885970952185c39b84d720a20b8440e8765024611c43808655a53e290a298c32b07324d2429886e68c2f044422281228a7b165c069853d150d11162cb80d30fde202a20fc0d30f96034c2548737097e0b9422289590b2e034c2548a55083e2934386873d26921aca222c0d309521a14222873705ca07b4088859708d64144091870f019229522cbc0d309520dec1bc86c9097a212ca4041b98baa06e229ec459148510a60558778883f28a44be80d329ae02c41f3c767100a1de216ac6650cb6009209ac0d308b60b52069ca2f026a273c0698a6f066e0f4a09aca2f015612bc0698a6f0d920dd41bd81350ec62004207846114c2048445e84c50686236c2cb8a67018e593c4d3413581a629bc32a889481a728bc09a8a47089621e453380d3139e1c3c1a5832507ce298442b83e714c2034c42f89ce87cf21e453380d3139e1c3c51784af026a291c1ba837b0852260c055840f100220241f387df134d034e09a8a47083e22f4069853d14c110a61bd83aa81a721e4533870d10ee04d4523841f117a130c517844b01a5107e20f8a6110f2299c38687410cb20d5c0988637142e189452d895702ae248a20fca2f026a185c52343e78c920dec1bb8455019a10a209ac13510f2299c38789cf07ce223c199841e8e730ffc779441f87a628ba09ac3e709921c1c20f82f505d60d2c1aa89cf12ae04d443c8a670dd2121c3028a170dce21e453385a110ea248c2dd81a2826b28bc1f3937b134e107c43c8a670c0e592c09a898287cf19d44d3866114c219ac338887914ce0dd41bc8a2f095e224c9da85d5030e1ce44c1832920fa01bc49186e70636168450b807d07ce52143fd4739895e0c5c122861301621ce444b489b848a3f7a449c4c910f2299c00e89cf145e19d410b89a690f3285c43c89572a8a143c491487990f2273c25a833314b616ac119850a90f312d4363837b06f2224c5308701148e048445e84c30f821dc43808a470e223d2443c489786ea0dec05884149127224c5174895824222f2449c31f06ea183c94f952b2635223ea1889568edf13343b748799d2a269a32ac37b06f21b2432a48779e92269a42fc7110019047e265808b023d212e231845b13e100ee37d803a906f276c22c89c2901f0ec4347480b88b6119451c47ef88b6114452187011451113e22d89c2888b1114526845914511116227844514711f2e228845b14511f16303879e8ef30dd41bd84a3081d1dbe38f87068e6f0dec1bc84bf29011c66389870d13cd1c1626d87ef103d1af640f84da8d5f0dec1bc84d70d5e206c17087c48d670dd41bd8379203e)) (q (ReplayFast.packedGroup 6 0x171c2ea85db06661afc2f883d31c7d17c6188833304660d8431687d3013e02ac39a8d290be20c9c314814f05061684a83472587420d5c3b784310e3e018422d84651c85032e00880cb19420a3c64b40879b4a37446d88c21097a021a065c0cb0022268c46488cc8197004439283a1017e032a392cda5051e366a065c0cb28a2136c40e87250eca233a392c81d259215c2065cdb108b6136c40f875d1299018649f91308023004403082270fca44bc0654227897a12a411346bd897a089e11384d881970c441e9835f0faa1fe426d84631bcd004600880cb00c115e6198894681970e8405f87e51166032c64682171985032e188846512c24404461401180c222cc3f28011019510ee199835e81970ccc18880cb0156258470385e5188d00463f283a106ae22cc03980cb013e259c16980110286256c3ea87f91646136a065c33306224ae431689610eca08cca6a8d86810f12942bc40618d7a021c64a8ca3094a12f426c881d0eca25e464a84a5194612f426c881f0eba20743b2881b25821f946498c7f18da53e464f8c9708b602ac07c80bf00c1021e04386bd0952252c16a8bdb02ae1d946e5881d24f5021e35e80870952032c46488fc8197252468440878d7a021c92f88c90196018216acda70a0e3682030d47905ee41a43f2832b0996554c0fc81f325e210ec2dc885f029e237c16a83af00c222ba065c4db104e1d8405f896b0a0e44fc6d640878d7a1f940438da31b4e351c2548196810f1f9408884a50e3a1e4c26d881d103e1d943ae897d128a25ecad680cb0186278c6d9810900ee01ec392874f010e11c4898497d9a9a141c6a9497bab5a25ae89f8db28d7b22cc4b58c95193e544440e87650d7a25e65ed8bd88d7b22cc64f85330d7a31b24b9cbdb19262fba4b5c96b11661e4c26d881d12e61d944bbcc150726366a4b9c96b1166207440f87650eba40bc23283a112db02fc07c8bdb0156305a4b5c3571166132c1d087e500e63b1c35e82d300221e4c26d881d0eca3bac6818ce716e225a61188efe8d7b0e8405f88b312ce25a43c9875d0d79259e1ab8073029e259a4b4c09f0f2603e24b3c32b03e607dc17e85bb05061b844684963864e248a4b0c46529e1257e199939092b708bc1b148bb8622324c45d4957a562312a4aad2b1192631c24a9c46512a30c4437141d3aaca074c62f494f8a324ac4642494da27e36c22bcc07d0af1252e60e85071845232622d88c90a0e36ca4a4c5071a0525166e385071b9d2506194862b0dcd24fe3a083a1086248441029240927b16bc49e43cd8ad20e1c1e645b5861e16d249ec22d0be124ee2828c3a926f1fe426d893188b6382a497cc630b5631a2314d0690c520092496d4370b0524ae35186bb08792486263931d12421a3a491d2c91245102e191824d082e3d4c04280e108165312494c31f2a09249e91791fd03364332139c26904e61b9a491d52526dd248698e81908cff13240dd87010cfd1e36334878c923b131c191870f0cea4e74108491b898e3e4433681a28523152c14846b5834e066c90a44f58d6a13d248ac52b0505244654a8a9711362a62487c9d106463ae41b9490d88ca116c7034909839a3c2a0dcc34b0371095e15195b48027004c0a38256920f09b40f949018cea15ca1ebcbd311b62eea06bca9300ea2d6a039d47901ae047c1eb807291f7148ca73409d85fa027404248f984a2217a47bc4c91f2122d658d950f1ad91e3633a87148cff409c3c64011802219fc9ad41fb898e3e4433a81fa8cff19fc08f4897828a225a420d31d108119fe783867e908358243c6c1bb116a06ca284c4c910824c743c641998a12471c8f68199247523ce29588e6911f223c8d348f183920c8ca93930c91df116c6f048ed868e0724191930d087605c42de410182024cfa473d49703ed23960a288e39df24bc2470d31d277a10f246fd31d2a620624ac98fa28c07180c56347318e6239ca46ed24121d6066c9084211887607e410885bc91b32a945498507153d10ee0fc852f03e50c26263843b00120c2246bc4a7094a32e2301cad100a62afa21dc603086e10ec1d8932e91a70914a8648d1a6fa1d0433581a2919b12a426d881d0eca23344678507192e236c65048cf9b5a236c6e448cd9b66236c6e848c988b636b214dc29b038d231e31393e10f0d231642f873c91870cc464248c18156382a22cd50108b2111a45ec4c90e1a4e6a45dd29f1a5522de6a294d71c8922d6294858091671c3447a48b19b32342423188fc915f4b0c0104421897e1082454c09f25ce0e82427c0e101b2008212bc25709f6063a337d21901f117ce16185f2881719dc337840a8f0b11c4ada8439109e123a34cc94d0f0909ae34c86a304fd022e000826a80e70374045808500e50f16231845b1bcd014e0568052876f0f141db48a7891e1a3a3f3c6430fcd2296a9895930e5d04ce09991c2914318e4afc8220913f3bac69848978de654841404895828a4bc40fb86e11df1224e2359264911f03bc8ba487988464f4472448779db64ac243ac3d31881117622e86130d2d21a6259861a814b1894052465f838e38020bec465072904fe386862502fa589c09f865f29d510a6386842889d71184275485f8b7616e4012485d884659da3fec613015a591a145c5cd03820a2c43847ef86661fba395c72b0ff91f1e39487c690af) (q (ReplayFast.packedGroup 6 0x14c46af8d73070e23f491a8cf70462189c16688e51715100609084db103a1d9425289832a1e593c1cc43c98792048425285070e260c94af483cd0a6224dc19287132bd2129428384db103e1d7440d8401164223f405580fd15be2a7c31382cd11c9100625284f72a1e125c91a43cd89b620743b284a512fa543c1d843c9824212944c384c702420f8425284db10364b0440e8765129620843f887f5258a1c4c19295e912be0f3429883c887c3122456143c98b8e0e1c91a85e70bd20f841e483cf2ac10f3626d881d0eca206c962897d28aa204c0608498822b2c8c08a43b197b6302a08ac4a5022a00440908433130e11c425284bd09ae20743b2881b258a04842638325079a210ca2a881313da0ebc1d880c108020ffc0a9849997b6253447f807b00091226653894303a5054e42f81f903ee0734042815300490f3625284bd09ae20843f8881d10062b3c4be8ac3158e56b41c3838d079a2b0498d8abf00d2181c15f824d19022a4a219c4a5022a0d0499685c7246618e42838471097a135c40e88030eca206c96280110242131c24484f7092a204c4f683b108661edc4708383016e49041b883a8891312945838b3b164225ec1c395ad071a2bbc56f8699057e494a21cc8fd15c90e665ed8c10832323f467b41818ad24c5410485ec822b11c40088121098e14242528181248244c44a48209040a4a8c90893c527ee0fb408a8191090e563a0c0c4db103a200c3b284710022048428484a5030237e466f8e41167e23f45ed83870156543c19f81ed1a86318c2078d8b017e093437882bf112a0fcc1a2880f0081060600881210a12259c26d88210fe211c40088121098e142419286cd094a10e424493c527ee0fb41cc9499093e0cfc0f680bf01a61e140c085570dda178c2ce868f068a12648f2449f961a2d0c593854107991226238843909b620843f8881b258a0484366837124c212241f5848f0746262425f833f131604621f5c4c703220fac1d88027093d12263db90d9224910e626383250d9a121c246848907da10dc21c8fe30cee0d14155886c8913136c41087f1024212941b88489074649844c4833f05be262e104922293132c345a19601164d06460c8868e930f136c40d92c1258a2b3449d88fd28aa240c09a8c7693072f6c55e4495a5824b1426395a728aa12544814843897a136440d92c5098e569c6fb9455092b1254421498193022b3cad6853315821f7c55f49818a0e48cc59d86430a662bbc3ef8ade92fb129425e84d9103a1d944bd850706ea2a9a4bdcbdb156d25e65698beb097e0dd24b3cad312ca074c663495f958e3eb4642494d82122f7a4a5d32d2b160b6c1a0929f158d252649f87df11fa31f24a2c23111b124fe648950f15a524ee566950f19151426008870109921c3c1a5937129b607d424384710a122c8c0d849379ab2543c58341b1a4220fb4898928f2482444446e81b091eb1c3c42f8f152a25234e22d84651986311c0ab8e3c871b117c1c64013801e004a208c6130821006e297801a904712a4411463586e218d20dcc1b92ae509de18b88d2811709dc04540a58e1a02921bdc2cd06f504c62668130882711842094417868a105a46bc44b13f50a9e153965e83fb0d340fe4619862218621cbc70d072d233e19983311905233658b817d163523261e98e0a91870ccc19a8acc8a730cc429c48af88b6543a439c4650dc51f4e25489508f2702a4a05477997b6308a3a7c5ab2c811c9696b85f90b63195c3ee807b00ee169c2d8872a871b0e1c20942f785ee4bc21c5c38d07161caa16ac94508ca0b5438e88b11b66366434c90548d8b116c587462988b62b1a2f8d2b1158d14de1898ea087d316ac362432d8ff21e6c26d42b3864e3cec159892283a712fc25284d9103a1d9440d92c502124a7c03d82db0842045c06080048023004409140d387da56d2065c6fb20fa061a030cc9315ad004606587e500c2004446b80d303a60a3c642828f0e2e1f543fc84d9097a331a159c14505ad074e35e8ce481a71f9406981d305660cc4641850f17ad0ace1598bdd0b3232d2159c50f10e62f920e9c0d306ae1f9403981d311ea0acc1968331051e3212196c1d311ae0cb41478cae865b21cc19641d38626074c1988c83191a322c3bc8e9083a70c4c4b08cdb0c5232da069c7e5191e0cc41e98cc480c3032c03080d303a61f941f4443b98ce143c71343e9894e1c9425e850709b20fa421d41d38a6e034e03087e50196004425483110e9e074c15985c701a610ec3ea87f909b6118c616850f1bad10ee2da87171815034e19981ab29fa034c3ea87f9184a136a0e9c33312c210ec3e792c90be2074c70f474f86220ccc1af87cf0faa1d943fc84db08c637645ed8c308be308cc03f8e911275018606580610be212a43f28725097a136441387d712bd1c963928d8b0e2e1f543fc84db08b63902392c333046606ac36287d50b5624da314c5ab1cdd17c60308537802212a406587e50a6e1af473445378466141c6c792b70faa1fe48a684da80c3004425480cb06661f941ab8f0700e617c4189896100c223d415985c70a6e06ac06987d50ff2136c2318dd28a6f0ccc196c5db0baa1afc1478d711a4e41a4314814f065a39bc0d186b90b423c5c29b406187420d5c3b784310e3e4df403085c708b638f40698e068be30d5c03987250566) (ReplayFast.packedGroup 6 0x2fc48b8d2105fe0e0a1e4ce270f664dec6b44031897e135c40e90bd0eea020c04092c900fe1d9401f84010792266401843c9a592564403f8765017e0d0401f8011079219d41c189710061100603f803f143a00c21e6c4bf1c461c0470f846509ae543c85e881d1ace02fc96494db0cea0f34710434189520d040088121007e100458a85cd0d8a4cb2200c03f0022141c1a084bd1c0a116c0e3877f2a1e42f440e86391ace02fc3b2838307c33bac68d43cd8706564468d43c9a592564423e8d20878b35ac1c189171a3d0a366498c6e84af119422d8c4684231fdc1f2419199c220945f3411587d60c7c7488111967614cc56f408f9dd631da027c4a507c204442b8893a807f0044027803f011e00fc0088115009e136c090881d25922b442b88acc807f013c20084a5097e136440e92c90022045401f804f0e02064466f857119c906462528011022a013c0c883e1094a12fc26c881d259204442b889868323129425f84d910364b044818639258a515405f8011022a013c1c184a5097e136440e92c90222261c2b880d2811f04843144053868a0b1caf482ed1ed5013e008803f0e02013c25283c50a0e0f22027c011007e045426d881d009e014c964870102420db2029c03f0022014c166804f09b604542528507103a0c840908b3d124625f2029c04f002200fc08a87010242014a027c211002200fc3808115009e0b3419084db103a1294047825707ad023e19084a50a0e044426d881d094a543c1e689231b11013e252804f2a1e0642027c4a5067e108485e804f09b6207496487650a0e48cc996841f0ba204b4146808f0e4a3622108c011022a00fc09084db103a1d9438080090422014c33482c7068a531406c824d06420484380848f1ea20bc4473814f0815014e26d881d259212940298459968a2b94af98b3e80a7141c59e8adf00a62c82108c03f00220d1433482c7094a42f405f82b7048650841c1833f0842136c25f8115103a1d94380841f116e0adc12982fd05da136c40e92c9104a0844631873717fd084626382110bee017caa981f3028e008220fc4db10361b24283932d041e1efc18f88fd1a810f86a878c8e87af543c6c74257894a1d94491950f073106062fb849481a723f463d4041a592339467188252b222fac4918c7c807f2c8c0698011007e13249b8818100821c0c23881b081a701040c08011007e048408a84a508b2095c85e80bf11be13d47f180d284af136c40e92c90eca206c96092c5094a116449f950f1026240cac59455191a24e4647804f0a8618ec06085b080830044252803f26f62c8c26d881d25921d940c08121022a1f7c22c80d7067e42f421080bf0106020402082570e622f6c47e8d451a86263c20f42578bee095a020c0bf068a0dcca3180bf0fbe0d141b982ed0082006400780b30613223c86641819646004418484c9007e4dc42e3834b0932136c40e92c9022a04841eb83730596035c09084c926e2171c26d881d07da06e40c083eb07c2052479d4181894a06040a488fb03ee14b41db950f11fa33a21ebc4db103a4b24190832307ae035a184c4710611116626d881d259212944c0836d968a15c459f43098022048401f849909b620749648115209e49941b382cb06da035c22c8fe3036244d42ce830881c7016c071449989b620743b2881b002204541a2937b2b960b14176832309e204842478f6b24de3edc497448f92fa260a22cd24125460824898403f964600fa21bc55b1e4910ce5518571153d0f5e1f08181894a0cfc16f84db10421cd440e87652a1e0ec449e81fb07ae060460643ff828a10bc47988e487d723f457143e189b6208439a881d0eca25ec49e88fd15510f5e617853317e10e6e2d585af157507ee2d585af181d035e47e8c7b0ae231da01fc01108e2048401f858909b620743b281150e2a129406b81fb07360f8437d85db07da034c79280bf217a0dc448e916112220f5a1f0c8f7114a1f8a1cdc01108e204542528699054e22943f186fb07da034c05f90bd217e2c245818459161507ee008811508e2048401f80d709b6207438a839b094a07ec05f90bd091d0e6e008811508e2048401f80d70b12136c4108735103a1d9438a84a5114a1f8c2e386fb07da034c05f935b217a0e6c4bd90bf127a2ab206bc58908e2136c40d92c50e2a12941f0843301ae0a9e1a5867511ee240415f94c50bb63c9206bc0d7127615b403490e6807f0a9c0088115096e136c40e84a5093211c440187150992002401f83eb0df60fb40698437017e0fcc1ff90bd0346052479d8ae3168213ac59243eb86e20faa24cc01108e2045425b871500120f8401f84338c0610cc30081d318e10a9e238811509b6207438a84a5054e123c19f90bd084202fc0fd84990df6034a24cc7b7263a229a247d2c90eca25ec2b8815715750fae1a5867f091e0faa153c115096e136c40e87650e2a002400882a711fa2f6c5ea42a788e200fe1a582cb064219fc1f583ff091e1bec2ea803f01a60534153915c891f23dc420848e892f187c012448991fa2afa219c8fd1269045628484a5022a0f241e285070803118c22d8ca68793118c47741158022045428483250e26048425283c912ce100459f95e92a1e362a200c12109b6207c3ae84a5080210cca878b0d164e23f40558ae501fa189c16688e5154910ce19287132bd2)))) (q (q (ReplayFast.packedGroup 6 0x1da2223c011003a0e6425284bd09b220743b28bdb088d118e313945e888f129409084bd09b220743b2881f0eba304c231812106a625b49a2439986a64d1406e81210fca072499193d70b8e4bc43f284a5088e22c2009c32b080a07cc0098072847f11f42bc8399047e35ca23ecc11042e312a22cd2b11809111e25e892509b22234673442186622582196c07f065a21ea1ffc2cb29350ff61b8965a87b30d349d3401d803a048a156c31110462462153c35509921b64383866b0bba0724195885f03f1094e55085331529054e129815282b32f6c55540bb97b6255c611403f897e00fa03bcc9317b62ff200ec01d0e0201dc0088347094a02ec0ac8b450e26166c593845b054d056605d80d9897a0d1c25280d90e26593c2cd89eb103a0ab43b28158855b129440e876519260ff456a40d984ae27ac270881d0d1a2b8a05dc701017612fc1a384a501b21c4cb27859b018a27aa06cc4a506ea27ac634881d09c21d946498d4481770d1c156964f1266036496292c128aa562c48180bb017e171c31c942528a50ab625f834701b24b14aff937905fa072420082ac81b312fc1ff402190362074962876526f20e6200ec077002200841a384a501b200741ec842108ca111ca88881d103e1d94399898317b60564264870f0a061c1c16586392a6e2a42223d45d167d1086a2e8b4287b32d0455d841f17b5007606c834703920f64366842108ca544440f8733003a10ec21c442196861c3c065879b11fa2b821ecc0d907b1107e3b2881d2a210f66aa28b4481b3129425e80d907b2102c1cd84652b5a0dd4555440b8d9a12f41a384a50392102c23295ad122e10ec56a440b894a2bc41fec78112490f662528af3032e2d0206cc4bd068e12940e98257064a0e6c23284d71036207440f92c10eca1ccc5ed897b02b20afc06c8177114207f206cc24d08ca2a442b583fb0d2e18e430394c504fe517c06c80b487370dd455c425786ea2aea0e9c1f5106a2b8c48b8b40804312fc03b8011068e12940e9839b00420f6412b8465122e543c26b881d103e1d943998bdb07320ec45f684c90e1e140c1658707169618e4a9b4257894a0ff45ed82572a1e30321ecc4bf094a107c232950f055b0dd46074021897e129415686cd29b6102c23284d7103a207c3b2873317b60f64631824d057e008420b802701c25542010c2bf049a536c19281cf03a2108446a81fd01c2036433b874b0041108615f824d08ca0d1c5ac856b07f61a5c31c860726ae0e0c77c945f0306036441f440b86ea319a156c4bf094a102c20f846509ae20743b28bdb18d22ff436788f7074e2404190805b0432009c156441f86ea31921cdc4bf00220d1c25281c90736107c366842108ca135c40f8733003a031421dc05721561684761401d868e1324387801d0e0e177431c866b11e9108625283fd1926008c6c68cf30e1e032a1fec4bf07f9107e008839b094a55141eb84651cd5102e25f8eeb07fb1d942fd439b83ea20d425f86831cd6245c6a241d3897e0d1c25281ff0736206c40e92c5258257fc3b2937928aa240c0e48c9317b602fc31c83fd0706242c0e98c0487fb24140e98bf4873712fc4f5415999262f6c554407780ee004438086d50a1e0ff42058abd156e12f41cd815888170ff438086d509c2102c25e8459020a2b92205c3fd063e0a6ca828b2087fb0c7c2878701068e12fca8283fd18c60ffcaff907505fa302c200c2c71ed50ffe252933a87fb0c7c25f950505361c04a768e4087b3324c5ed8bfe879b031c19d8792818b206c40e92c50eca4de46498cf680ef004403b80c52a8a0f26232850f078a2adc2238570878b538c18f850f08ca129425f85cf2a1e541440e8bfb08fa302a062d5450a1e0d0425f8ab880ef00440ff8419018a119426d881d0eca4b246c986570ae201dc95640c5818a10ec25e83418a1e0c7ca828c5e818b1b544764077a9c6143c2e78077103620745ff8905258a4b043b292c928aa562c48180c50182150c3924077a9c6404418f850f08ca1b1c25284bf0b9e543c40d881d0eca4b2432b810b25ae1f7403b83dd013e028430386090b4e52043d583fd0f3e1ca43ab8c1106861efa0fac2bf00ad079619c816303c9032e264834b0e0e19c433581f5091a4dc4065885f039a243a17fc3d9090a121c16690690c4e0c94462859b0cca0bd436088c70aa61102153cb2715ca02ac64988b90ece11ec402840f070e2c320dccbdb00fa4d9a0d8c0a9017e502a01fc45b112100c66498bf2802b071c98983928023005491f803f0022048400a8ac5097e32d40188cbb0e0232dc232950f09ae320c40e94db259232e403f959117ba31bc19182a7057e0ffa018c03f0022048400a8ac506863294231874d09b607b4a878639103a02fc641876507063bac637401589520d040088121098e00fc00a8b1b162a1c0458b846500622c6438794db003a06e457485c7161e226c56c907d12822abc2d0822d0ae900c600a803f002204841a08b1b02421c0458b9011161d00561a08011007e005438089310022005438084bf0682048401f90bd116a02fc1a282c70cd2531445c8d20802b00fc4868011007e0d041e684bf2a1e42f401883410022131c01f82ff1ada35ac3878015003a121c238892103610bfe008803f06820f2405f82ff0cea536c1e242ff9bb615a426b881f0e66) (q (ReplayFast.packedGroup 6 0x3522029c4bd094a04840298451055a135c40d881d25821d94964886103a62bbc5ed85070ae22aac5608af301b2102a0e9c4a5097a114426b881d25921d9440d92c1055a324c5ed825d0ae20cb406c81d3073654a416d929f15610cb625284bd08a2135c40e92c9055a206c9608765192609742b8850715a2593c567952911562b1a12ec76512f62b7c19181f5057e2b344919009167a593c59d4053824212f425280530932116c232865513d6141c1ba881b103a4b149648cbd0ae213ac3c19379180d014e09084bd094a13644f58375103a014c559876503ea0de2029c81b103a0ff4b2d825d0eca014c19644d9897a129426c89eb0a0e206c40e8ac9258a1d946fb94551926196226cc4a51656332c32a84d88a13562c12194a689b312f426b90bd2466207405f86390eca0e0c38c40e9a7c603a225bcd4519ca07d46344023894a008c25b4499894a126436a84d916562bac28395ad159213ae06c8b2c89b3129426b881b2582543cac58d770b8e141c1ba8c872776301a24cc4a509ae207496484b72a1e126225bcd7b125235da24fce510a1e313a24ccb2b080315c459743cb8ae22bca1bccc9315b50cb62528c9317b6447c6288bf72b5a0afc60342ad8686256211fcb4319c6395c113c33f12b1037657d8b2f01ba2b6a0a4c765113e36e472a80dd857e258a060c7cd06f24eb201bc331066a2ba2019c069079500764d1950f1a8d0046008832d0fca00dc019801d0182089c06e882d029103763f280dd047e0ab4198959f1ad90ab6254959f1c5253f461f423fab3e388a06ec353268a037405f87e5039208749eb816125e2567c2004227844e00da0a3c311095212fc19a82ad0dc500de0198011003a03040a3882d1b4e08fc57b83530fca4d1406e8037002908fe41684a9002a20d40118d46828f030400e8011047e369425e8146847f20cc6d34197992633ea00acda7182a366c25e8014829335b419888c8828f0a6c6cd40379a8e0cf425e81c926464f5c2e392f10dee1a7467d403380220074060832d0fca00cc01b8311028e1f543fc890d09b5051e7cf8149180500de1a99345017e368c60a8465063644046cd403380220cb40a3832d00220074060871f032e00cc419803682930d7c11f8362806f369c7118e29069230fa019c353268a037405f87e503aa0724991821d27ae05840c992f105a6442c894806d08021d0433580370a1a052401991d48803369c6b6876b1a41065e254832d00220d4c3f2801d018212f40cb8311080203940be87cf1c3e30ec71292c900fd100699185c71115065e6d181971a8d0f3e254950e876f233457b432d8246030609080c0838f07f45a740c1803a0304380832d16361c0425f83b7038e382a1dbc4bf10362074962876526f23bac6b68d212c9e0b1c190824d11d238a2196c01d002203041968b15076e2ba425484bd068e1364492881b103a171c962876525924c8c24c8447102e166c3898b18876f12f4b278b1905362c3a196c011003a030419683b7068612a425e834709b2210c3c18e73103620742e392c5259208849bc8499284a205c4998d6a876f12a425e82c72cb64cea196c0c1097a004400e832d1036071c702432d868e4b14aff937905fa10046b340c18022030400e83b7162a2c6c31b870f0b0e2c641968aae876f00740608011096e119400e84a9097e135c40e92c92a1e00441db83cf116a18dc38785871ad6205c60143cf893e0f3a1dbc465095212fc26b881d2a1e0edc6b344b79c4e2c5c31b8587097e12da263c5cf262201fa25bce271c3e1ecc6cb8c3a893f07d43ef8765093e1c3c61f83931c15127e3ef82bf06421c5447b83a7102203840138f28879f4b242998d2129b6347c40b8d9317e50ede71184c729b60c8415f824d11d23882060c011003a030458b95110952207425b849f0eca0b7e5578393161d03060ff8343076e13ac232841d09b6266440e84a90eca1e0c0f682df079e50d4060850889d735a42548022876f07fc275846509b6206c40e92c52cb60edc3b2945510260afc060853312e22fcc25494350a1301e400244eb868612a44868df703da23f431c80bf07063472263c5331a3512de58b819715d1127e25e83b703ea1d8c40d88cb07e112665579379180511f67758cea888f324c56c43f1992634721e7cc3b032e300a1dbc4bd03ea09740decad9122e2c5a0a3c3530fca0724039832b264e4faa00ec1470022567c0de8147003a00441d080bf0fca5514a188639265656840df8161079e0c3cade83b7061e361c2d7823903710f3e1e7846509b6206c40e87b50eca0a6422c43cf981a0c44ade43b78a0a258411fc2390a7106f60a3801d00220e8405f84cb02421f94252823f037a0754a1885e10c7210d41f895a1079e05841db846509b6206c40e87b50eca0a6460043b783aa371c81785af00fa53ba11fc0112b3e051a108cd030ae2341a0dec01d002204840a395452862307460f8639182654442b4881f0e660fea06fc0df0d0d052e0a581bc828f004400e8211028e1f9411f8399894a1af20a3c353268a03743f284a503924c8c10e93d70b8e4bc40099287028d004e3f280ff0025051e3f281c906a64d1406e93d72646048438d85d900e6051c0fb85bd0a464ce429683b71bfe18646af4211802200741cc8121094a111c6e58c230ef216bc1ba807d0422) (ReplayFast.packedGroup 6 0x3d4c0a4804117260b96640806f0ce605fc9ab414986a20b040208b9281bb0a3c6d440d98176036415f802105c2140c09080dd094a114425d84d7103a200c3b2881b064e248c0e78b2481bb129422884bb09ae207c399881d12b2089c16d8765057e0934193892302163374670809f0f3e09ec30381452b0e2daa06cc0bb057e008400882e10fbe140c09080d913d612fc17240d984b21294008881d25920cbc0a4846501b242f406e40d9802220740a4846500420d4405f94c50c722074964832f103e1ccc19389230292394434880d90c0e23945e1432f999615c466740bb8176094eaa280208177008400880bb065e094a1eec46b22f508467758210865f02ec22884a50976135c40d881d0242200c3b2832f19fa073e1fa929f021202ac0e7432f894a12ec22884d484a712940908cff013a1db443e80d72b8a04566dd95f31b6d035e13088fc8177129405d810d05c2035a086c4bb08a2135c40f875d103a1d940308227018a02a463640d781ae0432088cc9315bd043625284bb08a2135c40e8765021a0c8c9648489022a044438785032b96094c118856b248252f4922410d99262b8206bc4a50976114426b881f0eba089c062832f094a12ec22884d7103e089c399881d25920d4408680d6865f02a463c40bb817627ac25c84bf15f655f4172d51116590b8619182e08177129440e881f0eca1ccc04e80bb1dd62b6a05dc32301760b8638895e8817712fc1a8889f08ca02ec086c70f099a047438384f309de18e447a40bb894a1c644948c931a6502766498cfe8083207c39988210e6a15ac1d9859f07f5008617080210022010404e84a50976114426b881d0eca0d6405d409d98aa2f6c3b2881d0cb501062528041013a12ec22884d7103a1d94188929f12a20cc46b9409d90ae10e2020c4a5081610ec25d845109ae206c40e92c50eca4e7c24780410d9a0934188929f013a1fcc663409d913a2b4a020c4a50976114426b881b258a4e7c247881d049a0c9c0208463008a0934672845b16d9010625284bb08a2135c40e881b258a4e7c247824d064e12640228ce500820b0c4744045864e07244fa87f280830c9c25284bb08a2135c40e881b258a4e7c24788270fae12641888765021a0bc41af82e5065e4ae4050809f103e1ccc9648ce512ca010467189c90dba3cec30483dd029e09b4a4081cb07e605cc04e80450b6219142b383fa89332d1443f8ad2891f0ccc4a84463849a2d14552845b858223a221dc24d028e2cc421d8cd105e61fca21dc33308730f4c7194087849a0d3c07f840503960c9c7a980868817102c21c840b094a12ec22884d7103a1d9421d88270fae57dc27684ff1dd6350a21dceeb18f910e62528d3519a2324c3b6883510fa3964af98e5288171294199840b0976114426b881d0eca22ea205c6bf1a690f5e5f2874f17d10e6e17e82ef04fd0e6628c8c06870b2f842878cce86db19546bb950f16550cb628c8c8685c30e6401042d58b8e524a12ec84b1d01079e31384e4839f103c1708384834b194440640d589fa189c77740c588a25752042d0371035014e11b81e6804312940088053004256a46de8dcb024615142288375103a207c45c8c2325921d7468485711ba202146a980cd12d50216366832701fe0d3c972824d1d323d4c0e58085010f0b0c3138f5128be02540b994c4810b0b5465140218022129409093c9010e114426b881d25921d9440d92c5010a03540d28571039e031411f8021130508fe36681d3868e072421d40c5903a1d9464980c515c9073e1eb8b44834b362c74a8b3e81ab048407384a52792021c22884d7103a4b243b2893f01aa089c21c898306da2bd406681a506f61c4c0a2894523350696228893f044e2bd4066867d047e19248dc83712349021625293c9010e114426b881d0eca324c5ed92c9010a07fc0d28571096e20d44c1895905b64a7c62541a59a8607d46314085894a4f24043845109ae20743b2808512f2089c2474085894a4f24043845109ae20743b2808515a6256416d929f198d021619184a501aa4f2422884d7103a4b24113843906da0afc3ef964f168602142ff80d911b24dfc44b40d9846215ac911937524490216b27824d057e0d1437882b70abe19e427986231902021446c40d5967e089c66f4087a79212945988e5313d60dd440d881d18aa4b143b292c926f2324c2b88d7d1a6a39641a281f5057e0934b278cd1047e0cfc23281ed017e1bc415b855f0cf213cc3118c81178a02162c1951c80a7129400884bd00a6048c07f80d908a2135c40d881d25821d949648861010a30046a68c930a0e15c46738c7f1aa20d4c0e494790d9a03a2042c34f094a12f422884d7103a4b243b2881b10124b0407f8bdb1926021406a857104ba021c4b986cd06520934a3c8e99017e073c0d281d3205e19047df8c1684bb4c8c41a85c71a0e20640688dcc81ab340c60e8327106a21fc6e44085894a12f422884d7103a1d946498bdb069e4b2440d880901fe0214283857118da32845ec8327049a1014a3c81cb017e05cc06a81d38586118a06acc9f0c823efc64b4085894a12f426b881d0eca2f6c1a7881b258203fc64e8d03183a4024193824d1b8e51e416180d501b623a46e484050c4e517c04240d9897a12946db89eb0a0e0dd440e8c9918324b241a98571264636ec2e38835124a))) (q (ReplayFast.packedGroup 6 0x55140868c8a828721fc566401f864e1c5c189950506b21c7c31b801f159a322c1f9824d0815045625284bb08a2135c40e88270fae206c401876506265414aa2808f066653740e78d268223004401080232a8a04441478cbc8223129400f87cf0eca4b243a78704803f0ccc00f40d38622139c069410d81fe215416183f31df104161938e9881d3209c3eb881d0eca0c446498f9f19e9037619994dc8177135c19985368137051c5644075819a1f2a020c2bf28fd008e0118011008201d425284bb08a2135c40e876517b6129425d845109ae207440187651036073c60b4075894a306404d8bda8083048401080410046004403a80bb0e1e129422884bb09ae20743b2834b01b203a406e91ad019a1f7c0ac40e988a20324387834b01b246b406ec59b08d5036619080e70bfe093415f95cb28e902ee010801109e20d2c05d80d78e22166a05dc4a508a212ec26b881d0eca206c96280d901923a5405d80e7076207ec23791aa817702ec25284510976135c40e876500c22f6c06b40bb894a089c22884bb09ae2074964876503220f1405d40d984ae0f241a040d7894a256416d84510976135c40f8733103a1d9406b950518ca2d5c085856b013e1f1434b40d798c20f1462f40bb97b62fa203ac0410046008403a870f0696166c01080750e1e0c841a58011084611ac82784cd025e3cf438386e70bb6175415d85c105fa3b3429782bf04f901d6010801100ea1334abe80bb165e0f2459640bb897e0dd462983c518a102765ed8ab280c305dcad0404180461294008804102420184252809d1832026e3b4876500fa1fdc40e8db713d601de2d783e48083010409140618976114426b881d0eca25ca020c0230042004402084a508a212ec26b881d10061d9440d8bdb039e324c5fa4041894a010438784cd0c6e02dc40580612afa0db408884bf1566055c564406191a60f72020c4a5020a127c25f89eb103a1d94964857100ed008e05d806100460084008812300820e841ab80ff0d9e026c0e480e881370d5c0628f070136051416781b2818b0c9c367870d0c4e1cf431285b9072d026e78384a5018a12ec22884d7103a207c964875d0d4e035c07d809b1d4a2614911819b23f1035e5cd8571172d026e04d87410d52237204dc6bb0d7242eca3540418042048c1ab80ff0d9e0044020804f839203a41d0404180220984010812309a20d5c19384a51e0e026c06c84bb09ae207c3ae8041028a1a9c07c809f0f86409c027890900de035c7b3404f86ae13448138eb126fa0b642808ecd073e0a0a020c4a50976135c40f87330eba206c3da82d7008203340278b5d17320ce478181792766027c3038e84809f03e404f804e8083353463f8d4f00822e0206cc2611b72544440f875d074202fc07c80ab1b51035e47c82828137048c0108f0700220984252871f0e824df42808ecd0aae00942de85fd074202fc06284bb09ae207440f875d0136051496f8f6681370b5c493809a818b03746dd409b85662e6a027cea5204e24b2011c1210042551400880e700461144010834b009e1c3c281907d0b360b2c42e846b202a3f6c8d6921125360334064819d152d013e00880e7094a008c22884bb09ae207c3ae881d259200841a58327009e026c06680c523360dcc16580fb1fb610cc0cd918e818b008c25284510976135c40e92c9009e026c066801101ce207c3ae837101ae039c062843281af46749ba8e7e818b03ec8c8919d034e4dd48cf409b87962bba011c0110046048411f807480470484010834b094a004401180750e1e140c2cd82cb10f211ac7ed950f24222b240b18a9a80eb0364597828f1639008e1a58c8715d635dc25f802313d6133409885031af20b2c0208b8280c302ec0108011018a129403a810d097611440e4835509ae20743b292c901ae543c03080ff07420874108805b01361012086c4a500ea12ec228810d09ae206c40e88090eca4b2406b80cd0422045438687410c723efc7758cfc822b129425d845109ae20743b280d7103e1ccc08684d11e0e0d5c1698eeb1a063414636864900820fecafd8b7081af3bac6734075894a33fc6a4809d01ae1d8c3b692c510fa01d457d835702620452062c2530189044625289eb1036207496287650d5e4de41bc40c58176129400880210292114425d84d7103e1d7440e8765065e1c3c09080e7018a04442448401019a4cdc8d6846f01f208c418381428803324c56a432f802200840a4804f02420cba1f5ceeb1a810cbe25284510976135c40e92c90eca04442b883ea809f129422884bb09ae20749648227009d031622882272a1e03140548c6a8293052409080e70e1e0d2c098887908d602dc8d6917b01de43aa0a4c0d9024204165958adb020a100206cc4bf004502ee01086cf0176093406c81f50fe6048a06cc0d9017600840088149094a114425d84d7103a200c3b2881b049a0c9c0108351065e0e9421c80ff09a23d4c17281cf1b5a325c6d7804117210b96126835105820b9221cc4a508a212ec26b881d10061d9440d81cf15f2089c64b432f894a114425d84d7103a4b2440d824d064e0cbc1f988030eca073c6d8840ba5921d94773432f894a0cbc2b88c9d044e2bfa1f9c6cf064e3a640e5814f02e60e82197cca1044e2c020a4c24d064e0d4464c8db701ba36ec1d282611b72136c09180ff09a2) (q (ReplayFast.packedGroup 6 0x384c6ce81471622034c68b8e0f032238443318eb1021a30d4a7e83330bc232c2086c2c3049a03fc0868855039a3d44310816e832320ac709417d88ca4ad2069cd9d0d7e0ccc4178cb0810b04842548011003e0214069824d057e0c84010881d0eca007c4748b1912b20b6c94f8e0881a712a4008801f010a008440e92c90eca111c4ac822705b60a341f08c931a3e01fc36e8577006102167098085012f04845884085897e0642024c9171df6384200ac01f002a004470a80491b4e12a42a28311103a1d94460810a8093004400f80151c2a012422884a9024222d2005c64f0ca6002a024c015003e00440248085163638542288e230952151440e87651006324c69082bf049a382c46083932b4630fc303808703ea32042358cbb176e08c491140859c2a12a42a28959103a0b6c3b2929f1c150126008801f002a385471484a7004220743b292c925ae41bc6498607013e1e7c69040158092005400f8011010a025c6a384510729025e22884bd067a19440d284750efd02166ce833700470f4c7004015810a034c22880490046007c04b834f02fa0ca412682c3010e005425488c70ac616da0bec01f0952008440e88270eca1f5c0728196812f05f40f3809f09520ab4010809715ed05f625482ad15ee18cc56c40d38092007c069817d0952008440d881d25821d942ac81ed099e206400a82d5192907b66d192b11c0d05f66d085211c3d034e0248122810b012401184bd003e00447078d9d09520cdc188814702fa1afc0b38b111c22345c65888510652093416188c68093048400f80110092034c00f8451097a021423a84a303da069457441eda01a3582042c2ad0042021457440d3897a2c446b19379258a206c32f40498046007c02480d309520ab4010881b103a4b043b28559088e2b140fa82de81a7084458a4049803e12f400884a91622034cb278e1080471b7c008801f03da08d4010881b2582218440e92c90eca114411f80490046351c0fd8d66809336949588e0880474b243b280ff0046156403f81fb032e325460a824d25ca0c9c000840a80473684188817d083601244e48e1f1a3630e43038022847f04840f642359c1e384c25e812109063672108ca0308a24b1444c41fb866e08d4b2085e7265907b6254801f03da0ab40108b151632206c40e92c10eca4b244308559088e205c5748ac5155e07d41938115076d07b625e801f0022064470941a590c203340d241cf987a16d465c419d83c20d8a0c8c29b1c01012619b84bd08ee211c024881d0eca0df20acc1211b39045616186b2822322bc70040d386861194ad689170efe07b46b181351a2d031618692cc813b4dfc141409b8b8a15ec21b8752811f0d2c2cd408b81524e8203bc4bf0799008e19380ff069e0b0c126953d28be09f47a98f510116025412e40218976161200fc08f003e008c01084a500220c4403b870d0c6e3d2404d84bb0a8a207441387650fae2f6c7cf8c0b09ce2f5a04dc7ef128e21d203bc0230622007c010801100ee12ec2a2881d104e1d943eb8bdb25623e7c04d897517be2144a1895a10562116204dd2b117b60c44252833310e6311a03bc311094a026c1d0809d018a2f6c03e87690ece1d943fb875d0e661f3c40e8f9f01a6044403b8374822350c431c80bf1c9e51cc6bb869500c20ac415280fb06c6159483c8bc081a7544466640c598a22f84a188961066256841588c06813b06442f28c4e8137051c04e841f1659023e00f802306220d640108011013612ec2288545103a209c3b292c90fae2f6c9588f9f018a023c4178c0b2a0a303a062c4a5066611dc1198c4481370c441ac84a5093e026c1c2882f018a1f3c7cf83990a1e35ea062c76525922f6c3a78c5281370ccc2f2823307d2314a047c4a507ad007e0118021094a004400f809b0976114426b881b103a4b143b2939f011e1c3406281310c6e0d5c2f8408f894a026c25d808f12ea0454aa284a508a212ec26b88270fae13fc40e88030eca206c0e780d30292253a069d54512a9023e04d84a508a212ec26b881b258a4e7c40e88030eca034c07f83572a8a0564088808e82b3114425d84d7104e1f5c188833329ba256c4398f9f179e34fc05d8d8681a7129459d831110e65514461409b86b2026c3588130813755140ac809b01fe0d5c0c88ccd0a66544428280d318e5064619982330a0a18b40558e2e8137026c1198505028e2cb20acd54519960ccc1e98e2c818b129422884bb09ae206c41387d7103a200c3b2833329ba0454962939f02b20d5c06292b11a4d05660e78b2081770cac05d414986ae03fc195824d1ea60b945b141438662182c7cf4111839e013c66040d3904e08ec3eb80d2809f0d5c07f86cf009d034e195832d16ca02ee1268f5305c9007e0118021094a004400f80bb0976114426b881b103a1d9440180d302220524aa28451097612940a14149894a12ec22884d7104e1f5c4ad844f064e135c40e876517a24ae41678145013e3d1c4734111894a12ec22884d7103a200c3b2881b06b21c7c31b81110287073c6624111894a0ccc08881158622139a088c9531ccd034e25284d7103a1d941ac83eb01d220bc06940bb9ca255146678333046618b40558e30803f008401184a50626044425d84512a0a135c40d881d104e4b1496487d7273e272438b8607022a0c9c00f80bb0286) (ReplayFast.packedGroup 6 0x8dc3668053014e07a203dc311066e1b2407287cf08ae131418884b3066e03949ea858d09221f3403d808d258a001408c4097830e064404b8c5683230c440b384c502ae2ad20c3c09717c5029638680a482231c34088417d839a0f520bcc3512c3505663b285a8827f0d449ab94c5086e1c2a052c355027e121436c87070bae02920a4c15109d24e3208bc47f022d051e60d80e917b616bc3b487f71b2a58f41f14143830e1ce2098c23b04662d9a096c1cb2aa504ae604815719110446312832b0b2204c421482f502221bac24b86e68223121c2dc885f0dca0294302410d82ae335207dc3d10b9216940e2859481d301f460d40d787ea11241d540d3825604b43df40a79a0206fc19483d8812f025c64d862f19a5025e0ab85e51b7d01de2e68076811f0c7c2608fca811717343d6408581ce462203fc0e7233501de44387a1110a1ee43f3406b828a4bc4472823d0de5013ea968762807f07340374031817a1c2a015c4b30921008e85f85410c7900860bf953e803f239c17e8914803b13040b340158d3654540f240118116324a005c01d002200fc0058015003e008c25d802b019a00c438683f70e82128431c80211036209c40487d71f7e14646cd40318056008c008800b0daa00fc12c801f0061012623a92da8063033422884bb0a8a206c40f88270f6a20243ae87330fae14646d1864902f2556c781842b07f6109c14c80fb014e01340cf8511077e0fe4035861d10b21d0a015c023002200c400f8d470622151440e8765253e3582011c011004500760918011824200fc00580150e1e12a4018801f0022039c00e802b08a201dc8d6808f08d500ae0888b10803b12a46b18d6115d200840558959103a0b6ca5d400b810a12a4024802b0062007c010881b104e4b143eb801d012e002c28c8da48017033401088270fae2074964876510361ed4342803f04b2005400f80110e2e26fc6c8865720de1f7496b80a70b42145c6d0807f0b5a168c027842f192a2e3c005869a812f007c0188049010a12a4010881b258a209c3eb801d103a4b243b28451097635ac6a39641007e00c400a801f00221f4c0748362803b114400e807703da137438b8ae8810b0124011c031003e00446b18d9d0662008a024c02b007e005401bc34b01ad00ae018801f0022021404b8037019a12a401088270fae207c399875d103a4b2440d88090f6a114425d80f901f600ac0248179028619246d289bf08560fec14c87dd0c12183406940498092368a01bc01f006212a40428011002a00fc04b803700422074964876508a212ec6b58d471ad259043e9817d01d3233c1be804f180500de010881b258a114425d81ed034a0074189803710e5025e7098d631c22367418f8420810b04842548011003e00c40428021103e1ccc3ae881d25921d9440d88090f6a114425d8077012e543c4568b19162e0c7c83786db0fba192405386090c1a0a6421583fb01f6034e2a68059077e067c03594df0e7e168c3f040978952008440e92c91ad62ba46b487dd044e1684641930d1806131c6b340859ac63844232950f012d00fe018801f002200fc09080d308a212ec0f1808481a7358c2548d1706ee3672042cceb19f6012619887d2807f0124018801101ce005400f80850e1a00fc03b80b701a6452a01fcd631622345c01f8e00810b021425d8451037a03a40548bbd122e35a2074c3cf19d502165888d171c2212fc48b404989520124018801f010a008440e88270eca1f5c090819701d21c5c23e40858022007c01880491c26358c68b8eeb0eca1f3c38b815880ef03340648ae8803b007457b40498062007c00884a900921144010881d0eca111ca87847c8093384c6b18b1100ee345a018c015003e00440428049006257142548147097611442a2881d104e1d943eb810d06224ac4703817d10e60ccc70284ff047230cc12686cf0fe60522086c81d0eca04344bb810d1b4257146d1881f0e661d74126832901fe0d441f980bb171e15ac34b860711520a0a0a3c10d01fe3674707814710ee38020a3c351047608e45d780bb1869043636783291d321c3c45182bf0e82167433980bd00de25042978ef88063021400a80492b8a007c008810d2b8a12a40a384bb0042207441387650fae065c1f88c93062205f4439833318de346c27f823916ea57dc01841478952367468b8e110d7e3bac054846506661d9c658875d0cdd043600a801f00221c3c486846b016e45ec069c0a901563452024c0850092048c00a83a5003e004438782bf121a224a024c01f002212a402480d30042206c40e92c50eca324c0c840d39b3a051c58840498952021400a801f00221c3c0248021103a1d9422382270c6e0a32024cb11097e012468b40858952004400f8015010a034c01088270fae12ec36781fb042206747108da509fe0c445da810d1c4a05f43d282391972227461e410d8cc604340fe81ce833b207c399881d25921d943ee823500fe0674342817d0e3e0df43a08c390c7217ac1fd419d903a4b243ee87650cae209c3eb819d187230ec0d584ff0cc6071c5ee407f9b4201fc60a4235849a0fcc193840a842312a4008801f002a02140698021103a1d9464988270fae4b2467d8d1f2c82346c02a81ab09fe0a34afb8b7483f7021409141ed96324e7c6d241a59b464e7c58b419199f64e7c22340d38952))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea046c45f0ab90126024875880a7184c05894d7261655fa019c097011a014c60d8ab518ba0c9401980910e260b3462180d518123eb43b887770eca2224084949b012e306c06a8c09018e13f4389815d186e310c0558627059a317426283430d920c945f193cf0b9a0a4c5a989330df20dec17a8639073a231c05391a9080646da06ac2cd068a093406a4091806631742628343012e306c62c9409068a093415f8f6b10c60244acb8b530ad6310c23080ab07de04d434a4091868a316412682bf1ed6218c5f185cd1eda02fc1c18639106e30aa019cc5d012e306c5fc8091068e00ccb278933181203dc5a9403381223174a048c3718b2025c60d959716a615ac9b58c4d17f212cc64987630ed24b1496087f128aa562c48180bf0b8e18e4a298c2b0746119c019409197f2025c60d812f18ba2f8c62c958d110a1ccc615856908ba310a029c12301ca0d1c029810d00a6039404680911672048c59a831b162616bc5ed84b300fa1d8c3b492c10f321fdc0ab8aed0c860cf41f286f482af00a419286cd07b2093415f8185037e07440f24053824603941a38091064a2b74029871312662c7c54e9653016e02b43d4405381222b7459a805315da04ae44d8b1e80a7024456e812300a6039207ec3712609014e18a8b130b5e2f6c03e87690f32014c0b58a9c81cb0244565815716250246091809101ca0d1c07e810d8e26166a07ec12301ca024407e810d02563eb43b88765083a2f6c70c412b868e0c946b28d810b5e0c6c5ed807d26d61d8c3b481b91aea57fc24a8799046e06fc17e81d1075e07ac5c2806f026e4f02072c08d01fa03940958fad039e1dc20cbcfad0eee222420e958d19a9043604680fd1b0a398c063831b093638ea048c0fd02460234086812f038a0d1cb018315032e1d4483a80911c31065e18a86c92c6635946c085af17b601f40dc87630ed21d9c96292c12bfe1e64399958b037e07ac2f487bf032e096c233869683c7226c71d41bda6f214f45de87710d1206f20e2c12f1c3a34f46c280c72c66398c5ed84b30ece10fc00887b10d1209da086c1c501fa043409141c7991231d43a88cd4821b0034389810d083a04ae0958d6481fb048c07e82bf03c6079cb2d8763038d079e09180fd03c6023470e8345057e0c6c12683250d9a16bc5ed807d00521da420b94070f3206fc0c281e583d601bc7bb41e3824603f40f181c481ab0c9449980d483c7098c0e7c765038f0e4c5ed8e02838b023407240fd8246023407e81c5038e00340e78d2483730c6c2d78bdb03721d8c0df95fe838f00340e381c4839f0e4c1fe8762838f565c05b80a906e2596c3b181c7046e456a0e3cbdb1761071669e8e1d063616bc5ed807d0ed21e640298bcd02d70b143a48177037e07ac09b81b281fb048c07e812f8e26003207ec123011a0394006834506e204bc05b80fc825f34640ab8c7481fb02a407e8cb3045a456a07ec0a922b608b466a8cbf17b63f7cb2a876281cb33640ab8e1c81b303f42b695850ebd023604b80e5011a306c55a870f0696310c05580d918120cec063812f189a1324112870718b218e4974412f818e0cec261844b07dd03663878ab5074a0afca6d8c5908d6313406c845501924672046c0fb0e1e023458981570c6e2b2a046c0fb011a04bc1a5870f044a18dc0b5810d821a38620b5c31b02d6055c09584d3197d05ae6b284d31c0504be07d808d01ca0d2c387859b025d051e22a8878825f0d2c3878329099a55cc09787070baa1b9c76685c081f7025c6cf8097028d024e23084ab018e0cec1f780f902d611ec3ac875b0c7e191c96280fb1006044c20780810106024c1c5416b88c212ac063833b07de03e423d87590eb61d8496287b501f6200c4358113052e0a6420795ab0102020c123816b07150236072808d057e140a046c0971b3e16bc04b80e906362f6c0ab876919361e64030808d172906f63d7827681cb025c072883d1835069606484550021039604b81a501ca20f457e8d9f1a9612cc0ab833b018e10fc7b98c9a81cb025c07281a5907a3402072c83d1b3e16bc0748bdb02ae1da464d879900c2014c5ca409781ca025c70b419f8eca06761c98e3481cb025c0728c36830f0f4c70140e5812e08e443b8e0281bf1314ae94097833a315c1878bdb0eca1f3c04b8f9f1afd025e0ce818718ae025c0728e5f066e2f6c3b192c1069e037c69b83290c4e09340f382c30be6517c723937f09825344a6240df97b61d943e787670eba25742da8bc719a60b2406f8def1c8e559c22980bf105103965ed87650f9e1da43cc87630f6a01f4187870d2b8a067c3a08d7f0a72391c31c80cd052e4b644ae8d37178e189c16780e4812f315c5ed87650f9e1d8c962835916660cd43d38e47033e397c04b8fad28aa35fc05f86690d4a25745e3419f905a16d4669419d830e18bc0cf831112ea57144598c09189a03346218191889644020c3c19d032235fc1988186832306743178c09066206420cec19d034a18bc72f84b309c506960ce819f98ba0cdc0c8419d85f6067462b8e5b16660c3c3f283a11c8e02fc22a91011c69067617d862f156a0c4462c835128f21f9405f8c4d08aa440462141979aae3eb46fa419187a6310a0c3c94718ad00ee01d870681cb090c17383290ac21b9a053c4b310061f041ed840f082a110c361408d8086) (ReplayFast.packedGroup 6 0x20c03b403b8066020c83e832b0a060d2c065803b1fb64054139846b0126035c0cc8a9d17922ee40928bbe812711ac6c08b85028e0662041c32b05960bdc1b9407b8066048c010801300f61c4c38780778126020c5658b39166a2a7403b8b328127360407b8d848107020c0cb80d48107398c72f8cd914d6387471d80ab012501ee165889480e30f4c6b74067a0fa051419593190dce1cec3ec8485091a188c7a987090e0e155c012403fa5e216a417e8fd6804300cc009883502460afcb27832b0fbe00840538503007e2ccc5658b352a3a2a7201fc01300661f7c41a82bf2c9e008419580a700ce098c4018765007e181c370807104f20e7403d80970106042465f80a51771025e70b8cb304622ec2041c083012e02ac65f80a5846238d204bd16d07be459a041cbc9177202ac98d83df22d901ee1ce87df057e56048ad921f220a02ac7a6407183ee00ca033ce631cbe3364a8e8bcc807f0afc126879f28be4dfc05a86f107060064a3e4021849a0084a36803f1901014e029813119a608bc5e3406587a6124471d4053993636fc1188b9480771234249803b05f1004e0098121025e004c019805300ce01946778d3915ba107469e870f054e34b40928d2480cb00cc009806700a60d1c0e4806500e2091403d812b166901ee0d480a280e3359457684b32bfe531a032c06700ca02c4731406780ce014e009812f00a5017e19d950a80a7014c009806500be33bc69b8d3d0242065c56e405f80a6004c02f812100f601c46c08e5b032e2cd203dc1c7159501c603d80711afd01ee18b95f50ea21d8cb488b1280e335940758aec80bf014c032801319b238746c2930f0966048412283171672324c0638763258a045c1254053802604840328013068a00cc0298c751a6e34e469e8add26d617346968f6d2b1602fc44288870e661cd468784670ad20ecc5bc82c500be18e434a405f865656d415b82b9075e017c12a815280a700cc009806503aa02a403d8e1d1626014c03884af1c0501ee03284b319261d8c3b392c1100a01ec5998acb16722cd497585cd0dee11ec2088b1e80f700cc00980650966075403d80710026020c006407199261d8c96092c5068a1b24a2a958b0686204c48180bf0c7201c41218f6b057a0b140c040718a86324c3b387b106ca02a418b960f04ca0ba4093851f0bf201c42c9820f0f8d020e009806506e2336472f8e6301062f34118856b0b124892041c03319b207540c984b319261d9c40287b101520c5c05b8e3b222e1184309838d0826020c4b7877d04cd023600780b280f712cc649876325824b1406f807b140633246548e4680f7336442d8e4c80cb20f400940539c3232cc58988651c19004e029807b1a0200cc0e480671a9601946e2812327720d4c6da8013043901ee029803300f6029403395d7011a0f4c692408d8066014c03d80a500ce02340e4812306a608740b092190ed50236aeb808c80f700cc02981c900ce0b4c03d95d70e3a02340918353012e087469c8d3d002614846964097848a0c347fe8164811b33bc33d8d6480f701940294067906a00ca032d5450065014e04b807b1a96367c0298c9b018a371468082450d9212cc0548317067200ccb07810b0ec61d9c3df87b1038609dc28f89cb03aa36546d5831702060234033806900ca030c3909384818b0444019405380f6025c6a58dc100a6340204bc07b012e31d47698d3704660c441ad87cf0eca53a204bc09700f600cc088810d061a3b4c062815702ce11cc35f40d781ae21e204bc07b1da603140ab82d3016e08cc054915a80f7025ca43807b1b7e326c6808d9f15fa02a425994b70ec64b043f28fcf1b6901ee03d8097066e031407d815782ae32ca07dc23306c61f349608ca91f9e11ccb148add0fca34b203dc09700f636fc64d8d011b3e03aeac6968d110501ee1a180c50a2a01ec65940c59c2e19ec69b4097812e03ec0628dc52b8a2bf2062c03306560434ae288bd01d62c7c5998b1315ba2b2c5948607095608cc199963b018a201a086ce1d1a7a33640868e5e81f7025c07d89931b8903ee19a89931c3a34f466c80fb1cbd055e33d8c74812f025c6cf8d011b8212cc6498767100a36ac1c68d94826b05cca3c4097812e396c70c8d3919aa043619980fb846621a204bc0fb012e1f945658135163d025e0ab810d012d055e6928c75026b0ccc1e9410d89661afc17183331fbe32fa07dc335030e0cd407d867b1a4903ee19a83d281ef35fc5768c89170a1734118856b071d01de7c2823100ed039619b852107a638aa06bc4551e35020604180810e5502c60f18d84812f380c06b8e0c80a7226c6d54049815203e40248010806700cc0588e5f18ae025c6df80531afe04845998fad033e1dc206ac41d1cb5014e02980330162397c04b8dbf18ae0484599819f04c5014e01980971b7e014c0978e5a80a700cc06a8bc71a6e315c0298e3481ab025c0198dbf18ae34dc0588e5f01aa03940908b332b2e334c27b87630339035604b80331b7e34dc0588e5f01aa03966bf875102422cca06ac097006636fc69b82c50152570a058c03318ae025c6df831b0162396c3808e351c8e04842258b3301924402058c03318ae025c6df831b1c6a0484599849b018e03246bf94db1c8d029e15f824d22ba160c31885510ae5024666c8d8502c62f32019c0330242)) (q (ReplayFast.packedGroup 6 0xbfe005943885f7002caeb42f980164baa17bc00b1db90ba60058ed285cf002c48f42e580162f8a16fc00b15950b760058cd685b7002c72e42d98016398216bc00b1c350b560058e2a857b002c64442bb801633ba159c00b1ac90ab60058d56854f002c6a5429d8016360214dc00b1b050a660058d84852f002c6ef42958016380a149c00b163d0a3e0058d6e851b002c6d54283801632fa13ac00b1c6d09ce0058e3884e3002c71d426780163132132c00b1bd1098e0058e0c84c3002c6da425d8016392212bc00b1c8d09560058e4a84a7002c726425180162c12127c00b1625092e0058aec847f002c56e423d80162bf211ac00b166908be0058b328453002c6cf422780163652109c00b1b7d0846005897e841f002c5fc4203801634620fdc00b1a4907b60058d2c83d7002c68041e9801634e20f3c00b1a7507960058d3c83c7002c60441d38016316a0e8c00b1569073e0058c1a838f002c62b41c58016310a0e1c00b18b106e600588ea836f002c5df41a980162de20d1c00b16cd067e0058b52833b002c54e419980162e120cbc00b1729062e0058bca8313002c5e6418780162ec20c2c00b178d06060058ba282ff002c5e4417b801632ca0bac00b19a505ce0058c9a82d7002c66a41678016385a0b2c00b1c6905760058d7e82b3002c72d415780162cda0a9c00b1be505360058dc4828f002c59c41438016397a098c00b1c3904be0058e648257002c66c41258016317208ec00b1bdd045e0058df4822b002c4fb411180163752086c00b1be1042e0058d0e8213002c6554103801630aa07dc00b1a6d03de0fb945b0a4606da076c00b1b8503ae3388f7e81cb148ca2d40df8da21b4c01240d9a31646440cd909c81af058c8f840d585d65252069c00b16522ce47e78aca8043002c2e18020819f171c83240cb89825532062c3510edd030e0e48327008a0a740f94005a58a001205ec555057102ee176942c816b13449be81790e3d029e19080a681270b24049406586720192058c30d0f4902965918fb0813b002c63a409981321e5c0f090fe81334774240923c812f596c438409386aa198c7b740058d920d0c0698004811702f4a6240878afe0532002d455000a204a041c24d07b2000413e4023a17e008c2a0844d0a7501ee0bd857d037501dea03815a80e3417435a9661248901be110821d0a9e05d2033c32107fd01960e08229042500fe2d6831d011500ee19381148073031c2cb8113040a080cab44033896a186a015d37d1d621a7c38f402186d249ca009c0330656004c01080ff005607241c083531da21272015c021024200ac0198021002600fc043803b00720444038805300ee4c3c0328163218247dcab89046805700ec0198013004200fc043803927fa062404f811100e2014c03b802b02c647da015cb95176200ac5e64039807e1c3401d803300260084043805300ee01c4987806502c6019c01c839d269e16ec0fb40398066004c01d803f0042021c31380530e1a01dc987806500e2058c033825900de01ec041931d0316564c2aa818900b603b401c86bb1256177c6f4844b1bbd00e6915921f2322456c91080392459020e34291e923e647ac8aa86bb0d721a8c20691ed23de47d471d83c10c9a033a03dc0b504e2006494a406f80660cac009803b007e0084043862700a61c3403b930f00ca01c40b1806700de408c141406fa6fe02d400c824f031209f48f991eb23121aec35180cd23da14fc2038e2a80cf003c0a7818923d21ae4850406580ce2e5201fc03f00760084029806505ae020c038806f00f647f4265931d2b26062402d8441001e433404c888e8107004c019907d0042234423580d724450196009803f006641f401080ff065609341a78f53107601943f2846b01ae020c93280ab04ea45ea041cdab1c76039471b4065804200fc019801320fa093407f832b069e3d4c41d86cd1d3200ec02986e70dd207bc250922f0506027c032903f054251e2032cb95179a0cdc032407b8cfa51ec23580d724c500fe01d802100a61c7401f82d71e0e47a4037c07700e2058c5ca8877177100fe010871d2b4a03fc0098033065609341f98f5300de00fc141406f8066004c38e802107e6027c0fb85a10076014c03d836300de1f3c0ac8cb280f736fc6d58b9501b23652037c33306c60f4c3e781591c05019e1e98bb8807f188c315816e807700cc00981450076189c16788e28077004c01d8033028a008401f806700e201dc987807b00de14641e987cd1c764c1c71a406f9b8a36fc6d586431f0a118444188850eca1ee4399929f0d2a0b7414a4067828a03fc19586cd049a0d3c74c82c11ea63204037817f0b664e74a0181b4807f41f40a2832b00ce0d5c3a3937d28f2047446886e503461d14128809c807700cc0108013007601c403b833900f61c7421786e1007d01ee6e083d31c6d01de64d8cbf1da60f4a01fc03300260514195833900ee36ac70185190f9e1d9401f4077806616ec2dc8013028a008405583d308c201dc07c91010eb20b743da93b3052e36d431c81431d624ea442f40778d4e0082038cd4b1da601c201dc0ff069e02ec38e4021802600cc366812303a600cc0918021002601ec041803b06f60bfc166859b029e039c77b82f50f0e02d400c81892322462c88c909d040a40ea01dc0130042048c03d803b0066) (q (ReplayFast.packedGroup 6 0x9f402e821d0b3a1c54350869f012a14d41aa41058df6004c334871481ef048407480130fbe509c3c693c681d30c843ef824d01ee09ac15f801301d103de19082bf049a09fc180801302421f7c0fa834d0ae60e0c0fe81832826009c2ff9407082e056c10c872f0e290396799818a8087093415f88d500860392074c24d053d010e15f824d11aa0e0c0098121064203a40ce822f0b5a010c157809f04d64e340aa871481d309341c1832101d21c44135809f07ce09b40a140e9857e093446a801303ea0d340538715074e03a412e8257036e08dc88a40e980260c8406480e902b205fc11b85ad1e82465ca03944881d31154235919c81cb0e0c00981210316055c16d823701ca04bc38883a705b2029c12a856b01924652072c6390dde0d0c4818715111219a43bb87a704a9035ea6b827281ab001c0ab40cf8a8e5132061c2cb04f5023e8e6918501e6428a022c0ab03f5001e00e83810186048402287e5000e102404740c3824201143f2801d0a71023e15d8331072d001e0098121000e1f94022883305d200740614007803a048402287e505f6023c0968381000e168406a8ebb023d030e1e98164811f1f94090804505f600740098393070101d62d6828b0db901ce09991f6809f07ac14695f101d90116109801d808a048411c801d0476073a022c239069208e400e804505ca048405893550f9e00ae3b288db0389007600e82390242011406b822903d616ac356401d8242004c1c680450472013c11c8045011e0ccc00e8239096a142c2d08ebb01aa01ca00ec02b008a08e409080750626023c0278333043e04c400e8262811f08cc027c32d009d01d60b98229029a023c130401f864e07dc00f81f2805708e4015804500ea08e4022802b01ae12d4193804501863c1c01582e904720c4c0908013085e07e400581bf2a760d7419685ab0f9a0acc0c3879d1dfe058c0678214818700ac1ab86cf008a08e406180d71d7604140e5813481af12d4027832d0b5608cc0f140c38056011411c80758b42013a015c0450472048400982290b56030c01580b528b614ac157809f01520df40f5402b89a20d5c00982a71e0e035c0f7852f28b64df4758838b00561c7c31c866104c21f7443887b500ea4bc4752819680eb05cc03a81ea81af3c1c26883570026035c072838b005606d2072c0d71e0e004c07b40d79e0e004c0cb800b01ae039485040d789a20d5c1c5802b136d030e0fb8239024208a42d5804502e60abc05481eb085e0fcc0cb800b054e3c1c06b404f896a0c4c36e82af009e21f404f87d70356146427f82bd03460b04289404f896a0c4c36e82af10fa02a43eb81ab0139011602780e90472011409883950b561ab40f24045808a0cdc11c804f08360f4c1ca81fa809f011418880e9024a0cdc1e981c4808b03a4090814d008a0a9c19e8311039e0d4c0e4821d04720c7c25a86c710a204b402d804f018607aa027c245009e324a022c1210622073c11c964304c221441c8804503d6235c1464311847216b40748311096a0abca7e8337015609c2188c239024208ee40b887b06ca236c14640e98472048407441e3ac52080a074c013105e551417f81e3045203a426f41e385fe12d4b20887d0fae0d6c31781e28473048400980ed073a08e41d0831128620e7cad04239873a0d4c090801301da214405f8361047208ec0e9818b039257dc10e829b02c21dac1ca81e686c3048400980ed062204bc19b8360873b048400980ed06220b74199837b06c30d843e7876507390e7e05f863902c20ac4ade829a873b4ac4139422b84561f721ccc16b20220a0a1cbc3d303f50e5642883530392087402d812d01850e4e17f8006871f1734ac68f6d28321094441438d842603b4114828d0b56147208ec71f0af61c6a019c033023900c61a8803087171c2c830870885ef0bdc0b9833f04790e1604f82ae8703004c16d4049809211cc008437d8d9e0fcc75f8104816302c40e7823305c90dee076823305b909b62d682ae816308b411c8172807708c4116819e806703fc0098153001200cc08483530076040c0e4821d02c2048411384b50162045c1d080bf04da0ab497295f70216060411d962884db14643b587cf1eb6042a058c1c90012004c0a980b1055a146420d87cf1e76042c13689628163004c0a992e50836042a01dc37b00260d240a940338242004c01982ad044e0ce41e982968067054c058803306f612d419981ab29fa1f3c01d81028067042c090822704660ccc01940b182a604341be810b25ee21f43eb80b106f50df61be833306f50df6126815306fa0dec18f87a50b321f3c474832702050df60ff82c1057e002c01a85890e3e49121bdc121044d0de60a788e686ef004c0e943758686542a1b6c1c3027207a203bc3470642093403b827c814314ac13e4079830a067c2d78186800b205c26f82af10e201e4050800481df46848b680ef219503d684e919d01ea4502180c301000209ea1b4c1d30c1e070a1b1c0130e3d0d6e16b82b30e2e08a21aac02303763a940c041e383a6073c38b81e280431c7c010434182ae08bc2b8824e865f0564118816a865b05d42d5817a86570bb48114053898603243fd400b8016014a048c00b0121004e005801281d3002c074432980160da2192c00b09f100d60058034862b002c689430f80163bda006c00b0019) (ReplayFast.packedGroup 6 0xa5c05680b5022e23dc0198251066a004c0a98009095a076408580c10ea615ec161800701c2156ca7e810300d60bc483840c184a20cd4391810c815b0ab40098153062602b47cf40b99e1a099205ac01302a60cdc189835f015b1f3c9648111117e001a022c0a90089026e26482a106960b2c76380eb0435025e00e8006812b0cb416e404186420102049c7110019020e25a803f071d01de189831d039d015602892d1019d0126b088276804f134c139400b825e0a6c20e82d8800f0e04003800b004e0572021c33b0f7e06fcb31400781f6010c003401586961324ac187070b8e18e400a404386420e04005815d018a0b34090822f06760c7c02187711f5a1e9c0a1870104ad010e1c084b525921b743b286570016057419d86c711d2090c3c881db12c6071a003c04304ae521c003822e80870e04109831300160574066819102c9002e00580fb008602541094043808608bc02a8143098a00040ba833f00160e0407d81b1009101561c0800b096a00040ba8043045e03ec05c81590e02216c12b404380ee010c9a680c48087010c0ba800b01f6084c06e87d10e661d743e787af00ee0d3c02a80832b8a05640b284610ffa546c05682430c723d7c07c40838426002c04b80fa808701dc00580fb0002084c00983810092010c1c880bf02b2102425a8093200a0b8cb14960f0342061203bc1430016048410980fd0701002e005809b045d002e1c0824d00aa03fc05c81591f76095c005817501a20302005c0770426093402a83330106002c31c86630196050a005c07704260ccc0ff834f070212d400980551d024d5c06d80f700163c94489878f0ab6181c05a962a81ef01541c0806b0183071c287816681070e0444192c10105026e03b9486810723a40608327038d01de009807701061c440218158810701dc19080010026572c021809b02b101de0a1838102420f9c117404987021b1c009805501f60c6403b822f01060d14000804302ea0564a6c833f0fda1d8c0a18049258a4b0426286690232142415b4083870203ec041821280ef03ec09082130702106c1d0814280ab03dc109807702860e0402a810502b1015607b807700aa084c0a185210fca095a02ac0f7070208bc08e805502b1047607b821300ee0e040a18105858603f607d820102c901de03b821301ef0b1c062c1590173004c021409781060b6a03bc013070201dc15280970586020c07d409786b2031203bc07701f602561c0808383b2059203bc077045e0e04189801306b21d4c38f8f0d26f6095a03bc3a107020c4c0098359017e0a941508741023a1c7c07d82c9030a12d4a6c84092c5202a4802876705c60684a59405584260cd4391816480870b6c8088164804f08340b2400180020724178832301060d1c10e82f30551000602a80270002020c31c8043033e06140c4831f096a04842d686dd02520672024c143045e03ec02482568087025416380831062010c9179269034e4332021c0430106009c04a82c710623a941588635002655b4a308076812b01540218013012d015601380010026020c31c80430242198c33a805501721fac04a80f703d2070c1b68159015208dc07e91c481ef12d408280f7245d041611780fb034a095a05cc05501060a8c23c802700860a8c00980b9012903de11b820f03864bdc308856b29e5015604186fd0df6198c013800100860d1c1b7837100aa551c1b88013012a03dcab6811e81ef004c31a809480ab004c81585290a464bec04a952300c2538c02a4061838616b40ac4027804e018407b4027858a0d1c013837281ef0b140bb801301061c5434f81ba809312d41ba402785de1d22000c0130002062c0bb804303ce020c31c812102ae565c09783050cea0b6412a845501920122000c0130086079c0418193015203dc000847903a6533c941946101fa1c9c1638328800300040c182a3004e03f40e9832303920aa207ec19303aa55b49419461020a43ec0f0915a81ef010c00981e70152020c07b82a301fa074c09c879481fb0c8ca5740f7802603dc23c81d281ef010c00981e70152064c0ea82db01fa03da041c0430106046e1b8800c817301c4941807380e640fc0ca811a812f1c5400640838106010c0908013026608fc04b93bb041d025e0f380b9012e50c40f24133802604840418043277604ca04bc0970fb904ce185834d02660b6c18a822f096a5364b07876304860b8c96282b70f4e02fc12b94550e5e050a099c0a9061603dca6c87630eda21f497b881703a2070cb2d8223024903de0c581d3046e17bca9a40838106010c00640e583a23db409240b98172079a041c36f0026010c04184f101ca05dc07480f7023f0bfc082d22724ce069c86540f781d213c402e924725060bfc8e8926b0272097c15781d281cb0d34072821c81d3062c0cf850f030d039610c939c812b062c0cf81a92cfa0612041c34d03920bc40f8407785fe03ba02ec1e7041e143c101404383ea0c8415f87df002603a404f80430ae607f402e82190106181c13c92470c6a039202ec0430ae6060c09080e90c2a0e0c00987df057e0d34ad8872f109e1c5401e802700ed010e074809f00261f7c09081f500ba0ac402181d303a23ccc1f381250e220da40e2408382ee060c126827d0fd2020a02ec0e9002604843ef82bf049a0c841a6905901ee1bec0829447278e)))) (q (q (ReplayFast.packedGroup 6 0x5ac095841d05bd01461258839047d013616e81190139012e14681eb11ae03b200bcf51002d008e234934f0045011e186831901d900ee92190ed222600b48f08ae724fe004c07a92912266011c03683ed000e4a9c955803b01121d543c4804b242617dca12886f0002030c38d402d83ba02b2001c0f3000614a4292857f002623ec0168281013500b600982ff0a52148c2bf809f00260abc16c81d301fe0262004c06105b1000e0018095005a01540d7852307da00241048205242d002601681af07da088402c805302f5000ea69857f009a000c04a8059005a01540d78529032642d485480630ef64b4402883ed21e9000e02c85290012477c02a8059001206bc908802d03be000c1f692a2812b01642bf8095001203e4026913081f315fc01680f9012a01540d7941b0a521434026846f223a448488d842d03be0a4489d40f98a46013489b409580b200b402a81af0a52148c0c9908d2116424c031877b108a0fb404a909480b315fc02685270a464a140098128809b0dc41b1402d802600b42bf8116805b13cc2bf85230a4e14a402a8059009a064c099927921ae475c016851b0ef64b44120912a809b06bc0c99203215e46fc016851b0ef64e1c90481af23fe42bc07c9201009a001c2f3920501f6481c2a483ad08324dd202cc0f300b103ee9da86fb0229016602c80f5001201540d785290a4615fc279819301f6482c8ec80630ef64b44025928b251e44b40b686cb050e152c9da928c80b301540d785290a4615fc279819300b2429485890dd01fa018a079c57f08e101660d7857f01e6047c02c84712165047e294857f0ef6047c23890a6823f0154291857f0326018c23890e880b3064c02a80f30afe4b442a686cb270e016420c846d212103f63bd92d1108a025486f908f02da1b2c143854b21c64ed487240958bce163c10385470ba5016602c884880ab02540d785270a460dc402a4095835e149c291857f06c6015608f83ed00260252029c57f00a60b2c291801304b203f40d785290a4e14340c9871f0252479c099921b02820fb43bd913700aa4aba094c8fb05fd014e2bf8053002623ec0d783ed0442045c00680e280a7004c00381290b5e16ac02988fb189104a629385230afe004c08b813281f704a486e80f321d103de011935d026a04e407b80fb21d104e686e80f1251104d6876929901f24a42099d0f3252e03d49424129801203d494441218fbe048a071c0e3000d0476193814881c70bfc27880b12491031e1cc82dc80eb08b403a401d803a004c06a80c7052602ac15785ab049d031e06380e301560a3a071c0c7003a004c06a82af0b560aca06ac157018e0a6a05bce7f0e5a015c00e801302ae0a6c16e80c70b020c1c137812e809f3e6c07140458026011406a8329016e170c8c0804f06e2029206ac013008a001c09080d503ce0aec46d8763003a4b1411f811d1f5a07b4070832481ab011400981212be20a6c18b8289253e09543b180e1258a04bc7d680d48243001c13982af0b560a52027c04f024209cc14781fb06621022090c121042e0aea090c1d905360cc41bf411fa46a48e407a90c081271c441a5859b0125047611f8e9505750466a71816a812b088492484f50129045e1b8871e822b0b1438e411182fe062420e81988103249c0ce406984960b7c0ce80691fd50196032824704920202086c19d2b1a0622085c0eb0be903360669014807f00740098273038a0a4c13884b5007d042642982e7024a0e3c0e8410584a6051c433812a80130f0c00441038ada002207fc467001103f61c4800881f70efc00440f9877a002207bc3bb001103d61dc800881e70ed400440f1878e0022075c5690011033e18b94b881870384222408d8642030a043c2cf010d014602880ce80730ce401c401781be005a00cc0190119038604b870102450306060800680930c7c36381d7102d0046054833b018e004423981bc802301240088689087d03769ce82b505da07e2068c01302ae03440ce80db859601aa068c01302ae03442b586170525034611a8711002903362a8868a819703d4062c81501e203cc84c40c1803a048a05cc0e7061e4652042c0e7061e465a00ac00d03260d2c00e83210b361f7c1b98235053a0cec06380152a8a0cbc0b58fdb02c63e248c480e72b0613242e387070c721a6c3dd87a1042a06fc4834015803a0d2c2cd87df038608dc31b8235053a031c0c9834b02d63f6c0b18015010902d63ef800c815b06840cf40a5816e170c194804522e1026e05284710b8602dc194804522f101a603480088047008c0044053870e0022019c4c50b9a56343e4822d110e1e843c540098012089c0098153015a014c0198251016a0ab400981530e22045c2628801052d014e0198251016a0ab419d80c70026054c003811500a6045c041841d098a04240868793068e166c08540538066094405a82ad0676004c0a9834b013608941328053052d026e1a5801302a60434a71810b06420dcc05a803304a20ab4063801302a60434a71810b018202e4165809b0302162403840c1a34e0b2c01a8589236102e6073846f0c9646b205ac01302a612d40198251000e04540008109067e020c08b80b526f60994a8587a70916042a05ac007022a00cc128801302a600040848083022e1c44056c10d20220a5a004c01302a60c4c01982510172) (q (ReplayFast.packedGroup 6 0xb9c00981d3000e0e3c092809703a2004c0e980270ee21e9c13380e1038640440e24027802600ac0e9401986c6038a008c3590181003e003833f0092214c12181370119002e2f487ac8007000c00880448007025c09180110016003c0d78555000e000c03580b68007002c00781ad012e00440d78321009e001c00e91910006027c009801905fe0aba00cc00b001e06b419081af004e54cc9948003013e025c008804f0026055c14d837701e60c6c00c831b0022004c14d809702ae002c00781ad035e573435b812f011e41d40ee8763020d009e001809f000e004400e800b001e06b404b81af0642013c3038f33004e019c079919a804f000c04f86071e660ddc18d801100260a6c04b81570d56006601380088007002c00781ad012e00440d78321009e000c009808d005e0a0403793d88013004c16c8009055d0046007800b002203040d6824d035e0c8413e87df0aaa5322008c0c1001e002c0098011035e0292008c00f068a002c0bb85550006037c0d78007012e004c00686b70d3e1c44008815703ce04bc01682dd062e00cc05f80c503a602ec15b82fd0079004604b8011002b08fcaf882928023003c00687110d56002c0bb8055001e002c0d680070026004479d88832b1a0c92008c09705f2002c00781af000e04240938083024a0794116804904b648aa007c00b0aaa0304031800f000206347928011003200342aa8f2500dd00463ef869f0705003e03180c100161554003809729ea50940c78347001e016c034949f010201e4166859b0d6e1a7c388843d061e005404780110bce077c07240818026148c0b885be80f3002c2aa818f00b6018c0608019001a01be35b86b9019501a60058555031e003ca7a8063018213844784063801615542c480030b010146009871b01c5005604b80e7061e01fc35c9190802346d435c91a08017030400380970026002c0088051000200740318015025e0384388807f01ce166c8c7909f00d2066c0c54015801600440288001000e007403180152a320a6403683710d56010c0f284e1024a16b4157809f07360872021c31f0d8e091402194d8802b1a140038097028e0384388801501ce166c034819c80c7025c031806f08f20742037c0970026055c287824e80c750bc7b640518016014418282c7016a1a7c15c80bf005a018c2b9807900220ad405482af0b4201bc06e928280df06cc09b824300dd01e60038097047e0794137809c805b001c04b8013005a055a037c0a9096a033a02ac2832be20272028c00b0022025c009805101c21c4403f830f01ce3d5c2cd918f213e066c03481a9034606740cc8055031501a638882d1060e0224184405180160044003809700a601b41b886b700a2018c09b810900dd018e0d980bd00b101460298007003a01a40288137036602f4031406980a6025c4b1877100d20b7ca2a812a80d3014c4b187712a7e0164003809704620ea404f82af0b5601a4039d4550261014625a8007012e00740288073098a09bc059809c80e70a6441c81e480b3001c04b819d037201640d1406d8b360032008c007012e0bd41758367068e0d2c1a2836b124e014c008806d00df0b7c09582bd05ca1ef47d6406d800e025c0848137024e06cc0ce805981060622029c007012e004c0ab80d5005b04bc13782dc8023249c0038097005a04dc0d98f3b0022068a016c4b5124e025c016819d2a7e0142016c927005a068c09582bd2a7e02bc04e402d924e001c04b800d11d254fc008c8830219002e0088053068e0d2c1a2836b001602040d98137005a54fc006400b812e004c0058156805b001c04b81090059014e0298011012e01bc001805900da15cc105812080db0164008805300de01cc336800300f20c8c036816902de05f415585a100523d4a036c01100b2014c037800300d901e602c801100a601bc0d980730006057c0368097123617fa039c0130e2a02d202cc0110026016438a83730642003202cc0450022014c03781b3012e004c0a2805902ae0ddc16c829b0636009a02cc01100a601bc0d9814500b2018603082af015609d202cc01100a601bc0d98145000e404402c85ad03890166008805300de06cc0a2801309e20abc04f8011012e03bc07384c900b101be00380970026062c0ce817f29c606a40538111003a01bc396943700f20e12037c17f0332025c9cb80cd284606dc07387a280a7004404b80130326249c05e836b0e2a14a481580cd0992014c18780e701b1014e04b80a7057217fca81401186e20d9c008819300e614a49cb901500de02d4029406f832614a42c184fb00dd014e04b80530326001c11891f7249a1734048402d812e014a008c36706e2025c008811b05960afc0ce8111202a148c29480c309be43cc8f3924911f600b2008c01305b2062c04b801302ae0b14165829b0022079a026c01303460b44165804c81e7001c0098377045a0b72061c0130316001c2d58186817b1a4c36b40b38f260f3419f82bc80c7025c0ce81990312018c0d44099812e0262025c01300960982056c097049e3c341314099847e0764149407f812e0c3c03f40958626001c97a88be8103025c4938111010100f608080b3007a0caa044c1b3037600f40af406d80da02f42c0406d8b12000c2c54063898a0f3202cc6810006162202ac3190071010e02187628073091401c4053857a) (ReplayFast.packedGroup 5 0xb402c80032ae23a92011c00f0016004405f802d00b2000c440837100e10066003809705be06744b4824a801f025c007801901ce1324008800b2ae24d6c05f80370696001c00280d10006004c011837100e21c1c0c58187086210d42d580f68047002c0028003000e004c75281a30316061c0bf833f12c616ac3b8884d022600d4085820904550066008834b000a002c19387df057e093401182f100323d4c0a884cd0061008e37f86fb027d006e1189188801f004401b834b0016000c003800f057e0dc47ed801d233646c48c7802b040a446a007c00505e200441a58007002600640a8814f0046006ca2d824d003a4cdc00791a28047001400c815106960c9c0fc81cd0116000c003801d266e467c2f591a080330014193801303ee0cac05088e6802300140018772801f000c00385e9233d0036096800480170014060805705960014aa280130182138438a8007000200741a381c90006025c9f3909f233646c40d381110339002638880e100fd0016002801305fd0016002800300260024007871509e2002c955800d00ce00d2007c00f002200240058005068e0dc40364011802613c402e80a9055e0ddc16b807d2211003e004800b000a004c27883030006001c166800f01d2040c01d400f8006052c043807b037600948d990690045002e00984f10022000c003809701da08f4114871b029a01dc258924900164aaa004c0050022025c0098637286213c4004951901c2198c14286a10ade0c3c8d5400986c60014000801309e2002403082d88013000c00380eb01fe4a64087801d235d00160098005018e006400280270006001c009822d0012003c01782d8801f002400380270636001404b800f046a510c149400f804e001c40b88710f3a0024429813b027a049c2d6822d06360064001833f009251dc15785c90b96027c032800f005f15ac4ff9588801f04dc00c800506da010414e4009812e00640028027002600bc16c8235001205fc04f80a9001e07a2017c007004e08b4001801305fe13c407592428057001c0b5856b009900660028013003100160138011000e0014058817300a2004404b823d000e038426681c1067e004c07685ad00ee1b1c2788229010a3a441a8866302f221c42e3879d0f7e51dc10a8243032e0584b114005804e001c04b801300560b7c16e85ad005e04ac18e80070b5a0012017c01305ba0d2c388859b0d5a0272015c093004e0c6c0038097002600ac0ab81470b5a12d44298075055e04dc125809f0152010411f402b804e0c6c003802b0b5a0abc055803e8057001c0098053025e00b41a282c7019200cc3348254804f0b9404b81d1067e))) (q (ReplayFast.packedGroup 4 0x1ca6c95f10ec64b04ac68270801308441c781e48007003400480e1000a000c170800b012e004c0ab80ed03ce1ffc12a400d800a000c00482e10016025c006809904790036006800901c2003c3ff81d905a9003e002800300120b84070800b0095003600480e1000a000c170800b03d61f6c0f640098016004c04d40038016004c001800905a60082004c00b0006004c052800b0235000e00580050006025c00980e1061e039c006830700121c448d8909f034e06740c58199036e06a425a805e801b0014aa280e1000e025c00982f7001a0dec0078313012a02b2007c00700260dec363800b012e08f40b982a703d6011c01c400d812e039c187800300fe02e48c886bb232603c484d400b8182003400780050026002c3ef82bf049a0d14a6287150cba199c17880168017003c0058007003a014c00d801100321f7497f80268037002c003809700261dc43bb92c9111215c41a0817b2b1a04c200cc00b001e014c003801d001a0014009801100520abc04f8019003e0d9c1b8826923690066007800b00a60014003801d01b6016400688df0032515409580910035004600380970b5601cc127400d801e002c00280bf002200b4011896311061dc40138025001a00141938013049a213c08e8378804f001c04b80d328aa0412012c0bf0016) (q (ReplayFast.packedGroup 2 0x523c1a040018182001c00083470006002c00280130012079c097829b273209140b080a2801303040038001068e000c005800529da07940218298800f002c009800700aa0b72003c009012e004c0ab8007000604bcac688830eca002c06b81e680130024005809700290026001800b000a075400380090006) (ReplayFast.packedGroup 0 0xb012e004c0008157047e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37869 : (runProg 6 (evenMask 217) (s37869,get4 s37869 0) p37869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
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
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h80 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z6534,(R u1 Z4 1)⟩,⟨Z1149,(R Z4578 u100 100),Z7590,Z1149⟩,⟨(R u109 Z2122 109),Z5443,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,Z3881,Z6704,Z314⟩,⟨Z1357,Z4722,(R Z7758 u64 64),Z1357⟩,⟨(R u45 Z2307 45),(R Z5522 u100 100),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3050,(R Z5978 u68 68),Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4314,(R Z6954 u70 70),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5266,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R Z5603 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3246,(R Z6152 u71 71),Z3246,Z3246⟩⟩,⟨⟨Z972,(R Z4450 u112 112),(R Z7291 u64 64),Z972⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2675 u100 100) u120 120),(R Z5699 u112 112),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3495,Z6392,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R Z6568 u64 64),(R u65 Z31 65)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z4616 u102 102),(R (R Z7634 u28 28) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2209,Z5462,Z2209,Z2209⟩,⟨Z2976,(R (R Z5812 u102 102) u120 120),Z2976,Z2976⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4206,(R (R Z6794 u68 68) u88 88),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1394,Z5205,(R Z7826 u64 64),Z1394⟩,⟨Z2329,Z5540,Z2329,Z2329⟩,⟨Z3084,(R Z6014 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4350 u112 112),(R (R Z7106 u64 64) u71 71),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5294 u106 106) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R Z5624 u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,(R Z6191 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z1001,Z4492,(R Z7348 u28 28),Z1001⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5376 u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2734,(R (R Z5721 u102 102) u120 120),Z2734,Z2734⟩,⟨Z3540,Z6432,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,Z6632,(R u65 Z71 65)⟩,⟨(R Z1227 u8 8),(R Z4670 u106 106),(R (R Z7672 u64 64) u88 88),(R Z1227 u8 8)⟩,⟨Z2241,(R Z5488 u106 106),Z2241,Z2241⟩,⟨Z3005,(R (R Z5849 u106 106) u120 120),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z513 12),(R Z4238 u120 120),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u12 Z513 12)⟩,⟨Z1441,Z5223,Z1441,Z1441⟩,⟨(R u45 Z2394 45),(R (R Z5568 u106 106) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3100,(R Z6052 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z907,Z4380,(R Z7177 u28 28),Z907⟩,⟨(R u29 Z1568 29),Z5310,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),(R Z5648 u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3353,(R Z6246 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4526 u106 106),Z7494,(R u29 Z1044 29)⟩,⟨Z1832,(R Z5404 u120 120),Z1832,Z1832⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z5744 u112 112),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3591,(R Z6468 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3856,Z6666,(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1328 u28 28),(R Z4699 u112 112),(R Z7714 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2258 12),(R Z5504 u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3031,(R Z5866 u112 112),Z3031,Z3031⟩⟩,⟨⟨Z558,(R Z4274 u100 100),(R Z6853 u68 68),Z558⟩,⟨(R u29 Z1472 29),Z5244,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2493 49),Z5584,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3195,(R Z6094 u70 70),Z3195,Z3195⟩⟩,⟨⟨Z936,Z4414,(R Z7234 u88 88),Z936⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5331 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z5673 u102 102) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3439,(R Z6356 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z1111,Z4548,Z7552,Z1111⟩,⟨(R Z1945 u40 40),Z5425,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u103 Z2833 103),(R (R (R Z5770 u100 100) u106 106) u120 120),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3639,(R Z6500 u28 28),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z6546,(R u1 Z13 1)⟩,⟨Z1158,(R Z4588 u100 100),(R Z7596 u64 64),Z1158⟩,⟨Z2151,(R Z5449 u112 112),Z2151,Z2151⟩,⟨Z2947,(R (R Z5800 u102 102) u106 106),Z2947,Z2947⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3885,(R (R (R Z6719 u68 68) u70 70) u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1374,Z4728,Z7777,Z1374⟩,⟨(R u109 Z2315 109),(R Z5527 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3055,(R (R Z5986 u28 28) u68 68),Z3055,Z3055⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4320,(R (R Z6987 u28 28) u70 70),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5274 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z5607,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3261,(R Z6160 u71 71),Z3261,Z3261⟩⟩,⟨⟨Z983,Z4458,(R Z7320 u88 88),Z983⟩,⟨Z1725,Z5361,Z1725,Z1725⟩,⟨(R (R Z2679 u100 100) u120 120),(R Z5703 u120 120),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3505,(R Z6402 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z6580,(R u1 Z36 1)⟩,⟨Z1202,(R Z4651 u106 106),(R (R Z7639 u28 28) u88 88),Z1202⟩,⟨Z2213,(R Z5467 u100 100),Z2213,Z2213⟩,⟨Z2987,(R Z5816 u102 102),Z2987,Z2987⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4213 u100 100),(R (R Z6805 u64 64) u68 68),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1401,Z5209,Z7835,Z1401⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5545 u100 100),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3088,(R Z6022 u68 68),Z3088,Z3088⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4356 u120 120),(R (R (R Z7127 u28 28) u64 64) u71 71),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5298 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z5636 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3321,Z6198,Z3321,Z3321⟩⟩,⟨⟨(R Z1013 u28 28),(R Z4496 u112 112),Z7358,(R Z1013 u28 28)⟩,⟨(R Z1788 u39 39),(R Z5380 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2743,(R Z5732 u106 106),Z2743,Z2743⟩,⟨Z3555,Z6440,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,Z6640,(R u1 Z90 1)⟩,⟨(R u29 Z1267 29),(R Z4676 u112 112),(R (R Z7681 u64 64) u88 88),(R u29 Z1267 29)⟩,⟨Z2245,(R Z5492 u106 106),Z2245,Z2245⟩,⟨Z3009,(R Z5854 u112 112),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z519 12),Z4246,(R (R Z6833 u28 28) u68 68),(R u12 Z519 12)⟩,⟨Z1448,Z5229,Z1448,Z1448⟩,⟨(R u109 Z2420 109),(R Z5572 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6060 u28 28) u70 70),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z922,(R Z4384 u100 100),Z7182,Z922⟩,⟨(R u93 Z1582 93),Z5314,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),Z5657,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3372,Z6258,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1070 93),Z4532,(R Z7506 u88 88),(R u93 Z1070 93)⟩,⟨(R Z1839 u40 40),(R Z5409 u112 112),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2791,(R Z5748 u120 120),Z2791,Z2791⟩,⟨Z3596,(R Z6476 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3861,Z6674,(R u12 Z161 12)⟩,⟨Z1335,(R Z4704 u112 112),(R (R Z7722 u28 28) u64 64),Z1335⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z5508,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3035,(R Z5871 u120 120),Z3035,Z3035⟩⟩,⟨⟨(R Z562 u76 76),Z4292,(R Z6864 u68 68),(R Z562 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5249 u102 102),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2502 49),(R Z5588 u100 100),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3207,(R Z6114 u71 71),Z3207,Z3207⟩⟩,⟨⟨Z953,Z4420,(R Z7241 u28 28),Z953⟩,⟨Z1639,(R Z5336 u120 120),Z1639,Z1639⟩,⟨Z2645,(R Z5677 u102 102),Z2645,Z2645⟩,⟨Z3455,Z6364,Z3455,Z3455⟩⟩,⟨⟨Z1119,Z4552,(R (R Z7567 u28 28) u88 88),Z1119⟩,⟨(R Z1950 u40 40),Z5429,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2847,(R (R Z5774 u100 100) u112 112),Z2847,Z2847⟩,⟨Z3645,(R Z6512 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z6554,(R u65 Z20 65)⟩,⟨Z1167,(R (R Z4596 u102 102) u106 106),(R Z7617 u64 64),Z1167⟩,⟨Z2159,Z5453,Z2159,Z2159⟩,⟨Z2959,(R Z5804 u102 102),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z421 1),(R Z3958 u120 120),(R (R Z6741 u68 68) u71 71),(R u1 Z421 1)⟩,⟨Z1380,Z5193,Z7782,Z1380⟩,⟨(R u109 Z2320 109),Z5531,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z5994 u68 68),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z724,Z4328,(R (R Z7021 u64 64) u70 70),Z724⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5279 u102 102),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2524 49),(R Z5614 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3297,Z6170,Z3297,Z3297⟩⟩,⟨⟨Z988,Z4466,(R (R Z7332 u28 28) u88 88),Z988⟩,⟨Z1734,(R Z5366 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2687 49),(R (R Z5708 u100 100) u102 102),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3521,Z6410,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,Z6588,(R u1 Z40 1)⟩,⟨Z1208,(R (R Z4656 u106 106) u112 112),(R Z7643 u88 88),Z1208⟩,⟨Z2225,(R Z5471 u100 100),Z2225,Z2225⟩,⟨(R Z2995 u106 106),(R Z5841 u106 106),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4220 u102 102),(R Z6809 u68 68),(R u14 Z478 14)⟩,⟨Z1406,(R Z5215 u106 106),Z7846,Z1406⟩,⟨(R u45 Z2337 45),(R Z5553 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3092,(R (R Z6030 u70 70) u71 71),Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4366,(R (R Z7157 u64 64) u71 71),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5302,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z5640,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3331,Z6212,Z3331,Z3331⟩⟩,⟨⟨Z1030,Z4506,(R Z7387 u64 64),Z1030⟩,⟨(R u103 Z1809 103),(R (R Z5385 u102 102) u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2751,(R Z5736 u106 106),Z2751,Z2751⟩,⟨Z3566,(R (R Z6450 u28 28) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R Z6651 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z4686,(R (R Z7687 u64 64) u88 88),(R u93 Z1287 93)⟩,⟨(R u12 Z2249 12),Z5496,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3018,(R Z5858 u120 120),Z3018,Z3018⟩⟩,⟨⟨Z525,Z4254,(R Z6841 u68 68),Z525⟩,⟨Z1457,Z5233,Z1457,Z1457⟩,⟨(R u109 Z2424 109),Z5576,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6074 u70 70),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z927,Z4398,Z7209,Z927⟩,⟨(R u93 Z1592 93),Z5321,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),Z5661,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3385,Z6274,Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4536 u112 112),(R Z7517 u28 28),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),(R Z5413 u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2805,Z5752,Z2805,Z2805⟩,⟨Z3616,(R Z6484 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3873,Z6684,(R u1 Z206 1)⟩,⟨Z1347,(R Z4708 u112 112),(R (R Z7729 u28 28) u64 64),Z1347⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z5514 u106 106),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3042,(R (R Z5956 u68 68) u70 70),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z569 12),(R Z4296 u112 112),(R Z6876 u68 68),(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),Z5255,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R Z5594 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3232 u64 64),(R (R Z6128 u28 28) u71 71),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z959,(R Z4433 u102 102),(R Z7245 u28 28),Z959⟩,⟨(R u80 Z1651 80),Z5341,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2649,(R (R Z5689 u106 106) u120 120),Z2649,Z2649⟩,⟨Z3462,Z6376,Z3462,Z3462⟩⟩,⟨⟨Z1139,(R (R Z4563 u100 100) u106 106),(R Z7573 u88 88),Z1139⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z5433 u100 100),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z5780 u100 100) u112 112),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,⟨Z3656,(R Z6520 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z6562,(R u65 Z25 65)⟩,⟨Z1187,(R (R Z4604 u102 102) u112 112),Z7625,Z1187⟩,⟨Z2189,Z5458,Z2189,Z2189⟩,⟨Z2967,(R (R Z5808 u102 102) u112 112),Z2967,Z2967⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R (R Z6753 u28 28) u68 68),(R u65 Z441 65)⟩,⟨(R Z1384 u28 28),(R Z5201 u106 106),Z7818,(R Z1384 u28 28)⟩,⟨(R u109 Z2324 109),Z5536,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3079,(R Z6006 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4336 u102 102),(R (R Z7057 u28 28) u71 71),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5283 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R (R Z5620 u102 102) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3313 u112 112),Z6184,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z993,(R Z4477 u102 102),(R Z7341 u88 88),Z993⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5370,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2713 113),(R Z5716 u100 100),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3531,Z6424,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,Z6596,(R u1 Z44 1)⟩,⟨Z1216,(R Z4663 u106 106),(R (R Z7659 u64 64) u88 88),Z1216⟩,⟨Z2237,(R (R Z5477 u102 102) u120 120),Z2237,Z2237⟩,⟨Z2999,(R (R Z5845 u106 106) u112 112),Z2999,Z2999⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4232,(R (R Z6819 u68 68) u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨Z1410,Z5219,Z1410,Z1410⟩,⟨Z2382,(R Z5557 u102 102),Z2382,Z2382⟩,⟨Z3096,(R Z6038 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z894,Z4373,(R (R Z7169 u64 64) u71 71),Z894⟩,⟨(R u29 Z1564 29),(R Z5306 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R Z5644 u112 112),Z2575,Z2575⟩,⟨Z3339,(R Z6232 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4514 u100 100),(R Z7397 u64 64),(R Z1039 u68 68)⟩,⟨Z1822,(R (R Z5398 u106 106) u112 112),Z1822,Z1822⟩,⟨Z2769,Z5740,Z2769,Z2769⟩,⟨Z3575,(R Z6456 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z6658,(R u1 Z104 1)⟩,⟨Z1307,(R (R Z4694 u112 112) u120 120),(R Z7698 u28 28),Z1307⟩,⟨Z2254,(R Z5500 u112 112),Z2254,Z2254⟩,⟨Z3026,Z5862,Z3026,Z3026⟩⟩,⟨⟨Z554,Z4262,(R Z6849 u68 68),Z554⟩,⟨(R Z1465 u76 76),(R Z5238 u102 102),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5580 u112 112),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3180 u64 64),(R Z6084 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z931,(R Z4404 u112 112),Z7224,Z931⟩,⟨Z1606,Z5326,Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R (R Z5668 u100 100) u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3432,(R Z6292 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z1101,Z4542,Z7532,Z1101⟩,⟨Z1930,Z5420,Z1930,Z1930⟩,⟨(R u103 Z2829 103),(R (R Z5759 u100 100) u102 102),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3620,(R (R Z6492 u64 64) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3877,Z6694,(R u14 Z264 14)⟩,⟨Z1353,(R Z4715 u120 120),(R Z7740 u64 64),Z1353⟩,⟨(R u45 Z2300 45),Z5518,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3046,(R Z5964 u68 68),Z3046,Z3046⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4306,(R (R Z6905 u70 70) u88 88),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1491 93),(R Z5261 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R Z5598 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,(R Z6142 u71 71),Z3237,Z3237⟩⟩,⟨⟨Z968,(R Z4443 u106 106),Z7275,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5347 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2653,Z5695,Z2653,Z2653⟩,⟨Z3467,Z6384,Z3467,Z3467⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R (R Z4570 u100 100) u112 112),(R Z7581 u28 28),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u45 Z2095 45),(R Z5438 u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2895 49),(R (R Z5785 u100 100) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3677,(R Z6528 u28 28),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,Z6536,(R u1 Z6 1)⟩,⟨Z1151,(R Z4580 u100 100),Z7592,Z1151⟩,⟨Z2144,(R Z5445 u102 102),Z2144,Z2144⟩,⟨(R u113 Z2939 113),(R (R (R Z5797 u102 102) u106 106) u112 112),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z317,Z3882,(R Z6708 u64 64),Z317⟩,⟨Z1358,Z4724,Z7761,Z1358⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5523 u102 102),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3051,(R Z5980 u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4316,(R (R Z6959 u70 70) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5270 u100 100) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R Z5604 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3258,(R Z6154 u71 71),Z3258,Z3258⟩⟩,⟨⟨Z979,(R Z4451 u112 112),(R Z7308 u88 88),Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5357,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2676 u120 120),(R Z5700 u112 112),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3498,Z6394,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z6574,(R u65 Z32 65)⟩,⟨(R (R Z1198 u71 71) u88 88),(R Z4618 u102 102),(R (R Z7636 u28 28) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2210,Z5463,Z2210,Z2210⟩,⟨Z2979,(R (R Z5813 u102 102) u120 120),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z465 14),Z4208,(R (R Z6795 u28 28) u68 68),(R u14 Z465 14)⟩,⟨Z1395,Z5206,(R Z7829 u64 64),Z1395⟩,⟨(R u45 Z2330 45),Z5541,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3085,(R Z6016 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),(R Z4351 u112 112),(R (R (R Z7107 u28 28) u71 71) u88 88),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112)⟩,⟨(R u93 Z1528 93),(R Z5295 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z5632 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,(R Z6192 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z1002,(R Z4493 u112 112),(R Z7349 u28 28),Z1002⟩,⟨Z1765,(R (R Z5377 u100 100) u112 112),Z1765,Z1765⟩,⟨Z2736,(R Z5722 u102 102),Z2736,Z2736⟩,⟨Z3545,Z6434,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3816,Z6634,(R (R Z87 u68 68) u70 70)⟩,⟨Z1254,(R Z4671 u106 106),(R Z7673 u88 88),Z1254⟩,⟨Z2242,(R (R Z5489 u106 106) u112 112),Z2242,Z2242⟩,⟨Z3006,(R Z5850 u106 106),Z3006,Z3006⟩⟩,⟨⟨(R u12 Z515 12),(R Z4240 u120 120),(R (R Z6829 u28 28) u68 68),(R u12 Z515 12)⟩,⟨Z1443,(R Z5225 u100 100),Z1443,Z1443⟩,⟨(R u45 Z2395 45),(R Z5569 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3101,(R (R Z6054 u70 70) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z908,(R Z4381 u100 100),Z7178,Z908⟩,⟨(R u29 Z1569 29),Z5311,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2586 49),(R Z5649 u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3355,(R Z6250 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4527 u106 106),(R Z7500 u64 64),(R u29 Z1056 29)⟩,⟨Z1833,Z5406,Z1833,Z1833⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z5745 u112 112),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3593,(R Z6470 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3858,Z6668,(R u12 Z149 12)⟩,⟨(R Z1329 u28 28),(R Z4700 u112 112),(R Z7716 u28 28),(R Z1329 u28 28)⟩,⟨(R u12 Z2260 12),(R Z5505 u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3032,(R Z5867 u112 112),Z3032,Z3032⟩⟩,⟨⟨(R Z559 u76 76),(R Z4278 u102 102),(R Z6854 u68 68),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),Z5245,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),Z5585,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3197,(R (R Z6098 u64 64) u70 70),Z3197,Z3197⟩⟩,⟨⟨Z941,Z4415,(R Z7235 u88 88),Z941⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5333 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2626,(R Z5674 u102 102),Z2626,Z2626⟩,⟨Z3451,(R Z6358 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z1114,Z4549,(R Z7556 u64 64),Z1114⟩,⟨(R Z1947 u40 40),(R Z5426 u112 112),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2835 u120 120),(R (R Z5771 u100 100) u106 106),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3641,(R Z6506 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z6548,(R u1 Z14 1)⟩,⟨Z1160,(R (R Z4593 u102 102) u106 106),Z7598,Z1160⟩,⟨Z2152,(R Z5450 u120 120),Z2152,Z2152⟩,⟨Z2949,(R (R Z5801 u102 102) u106 106),Z2949,Z2949⟩⟩,⟨⟨Z406,Z3886,(R (R Z6734 u68 68) u71 71),Z406⟩,⟨Z1375,Z4730,Z7778,Z1375⟩,⟨(R u109 Z2316 109),(R Z5528 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3060,(R (R Z5988 u28 28) u68 68),Z3060,Z3060⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4321,(R (R (R Z6991 u28 28) u64 64) u70 70),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1500,(R Z5275 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R (R Z5610 u100 100) u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3263,(R Z6162 u71 71),Z3263,Z3263⟩⟩,⟨⟨Z984,Z4462,(R Z7321 u28 28),Z984⟩,⟨Z1729,Z5362,Z1729,Z1729⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z5704 u120 120),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3506,(R Z6404 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z6582,(R u1 Z37 1)⟩,⟨Z1203,(R Z4652 u106 106),(R (R Z7640 u28 28) u88 88),Z1203⟩,⟨Z2214,(R (R Z5468 u100 100) u112 112),Z2214,Z2214⟩,⟨Z2990,(R (R Z5838 u106 106) u112 112),Z2990,Z2990⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4216 u100 100),(R (R Z6806 u68 68) u88 88),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1402,Z5210,(R Z7836 u64 64),Z1402⟩,⟨(R u45 Z2334 45),(R (R Z5546 u100 100) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3089,(R Z6024 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4358,(R (R Z7136 u64 64) u71 71),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5299 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),(R Z5637 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,Z6200,Z3325,Z3325⟩⟩,⟨⟨Z1017,(R Z4498 u120 120),Z7378,Z1017⟩,⟨Z1789,(R Z5381 u100 100),Z1789,Z1789⟩,⟨Z2748,(R (R Z5733 u106 106) u112 112),Z2748,Z2748⟩,⟨Z3561,Z6444,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,Z6644,(R u1 Z91 1)⟩,⟨Z1278,(R Z4680 u120 120),(R Z7683 u88 88),Z1278⟩,⟨(R u12 Z2246 12),(R Z5493 u106 106),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3011,(R Z5855 u112 112),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z520 12),Z4248,(R (R Z6834 u28 28) u68 68),(R u12 Z520 12)⟩,⟨Z1450,(R Z5230 u112 112),Z1450,Z1450⟩,⟨(R u109 Z2421 109),(R Z5573 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6062 u70 70),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z923,(R Z4386 u102 102),(R Z7187 u64 64),Z923⟩,⟨(R u93 Z1583 93),Z5315,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),(R Z5658 u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3375,Z6268,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4533 u112 112),(R (R Z7511 u64 64) u88 88),(R u93 Z1076 93)⟩,⟨(R Z1843 u40 40),(R Z5410 u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2794,(R Z5749 u120 120),Z2794,Z2794⟩,⟨Z3613,(R Z6478 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3864,Z6676,(R Z164 u8 8)⟩,⟨Z1341,(R Z4705 u112 112),(R Z7724 u28 28),Z1341⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5509,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3037,Z5872,Z3037,Z3037⟩⟩,⟨⟨(R Z563 u76 76),(R Z4293 u112 112),(R (R Z6868 u64 64) u68 68),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),Z5252,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2504 49),(R Z5589 u102 102),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3208,(R Z6118 u71 71),Z3208,Z3208⟩⟩,⟨⟨Z954,Z4422,(R Z7242 u28 28),Z954⟩,⟨(R u80 Z1642 80),Z5338,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2646,(R Z5678 u102 102),Z2646,Z2646⟩,⟨Z3456,Z6366,Z3456,Z3456⟩⟩,⟨⟨Z1120,(R (R Z4553 u100 100) u102 102),(R Z7568 u88 88),Z1120⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5430,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2853,(R Z5776 u100 100),Z2853,Z2853⟩,⟨Z3649,(R Z6514 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z6556,(R u65 Z21 65)⟩,⟨Z1169,(R Z4600 u102 102),Z7618,Z1169⟩,⟨Z2160,(R Z5454 u100 100),Z2160,Z2160⟩,⟨Z2962,(R Z5805 u102 102),Z2962,Z2962⟩⟩,⟨⟨(R Z429 u13 13),Z3963,(R (R Z6743 u68 68) u71 71),(R Z429 u13 13)⟩,⟨(R Z1381 u28 28),Z5194,(R Z7786 u64 64),(R Z1381 u28 28)⟩,⟨(R u109 Z2321 109),(R Z5532 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3076 u28 28),(R Z5996 u68 68),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4332 u100 100),(R Z7022 u70 70),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5280 u102 102) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R Z5615 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3303,Z6172,Z3303,Z3303⟩⟩,⟨⟨Z989,Z4468,(R Z7336 u88 88),Z989⟩,⟨Z1735,Z5367,Z1735,Z1735⟩,⟨(R u49 Z2694 49),(R (R Z5710 u100 100) u106 106),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3522,Z6412,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,Z6590,(R u1 Z41 1)⟩,⟨Z1210,(R (R Z4659 u106 106) u120 120),(R Z7646 u88 88),Z1210⟩,⟨Z2230,(R (R Z5474 u102 102) u106 106),Z2230,Z2230⟩,⟨(R Z2996 u106 106),(R Z5842 u106 106),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4226 u106 106),(R Z6811 u68 68),(R (R Z506 u76 76) u78 78)⟩,⟨Z1407,Z5216,(R Z7847 u64 64),Z1407⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5554 u102 102) u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3093,(R Z6034 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4368,(R Z7158 u71 71),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5303 u112 112) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z5641,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3333,Z6214,Z3333,Z3333⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4507,Z7390,(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z1815 u100 100),(R (R Z5386 u102 102) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2752,(R Z5737 u106 106),Z2752,Z2752⟩,⟨Z3570,(R (R Z6451 u28 28) u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R Z6652 u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z4687,(R Z7690 u28 28),(R u93 Z1292 93)⟩,⟨(R u12 Z2251 12),Z5497,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3019,(R Z5859 u120 120),Z3019,Z3019⟩⟩,⟨⟨Z531,Z4255,(R Z6842 u68 68),Z531⟩,⟨(R Z1462 u76 76),Z5234,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5577 u112 112) u120 120),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6078 u70 70),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z928,Z4400,(R Z7214 u64 64),Z928⟩,⟨(R u93 Z1593 93),(R Z5322 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),Z5662,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3386,Z6278,Z3386,Z3386⟩⟩,⟨⟨Z1091,(R Z4538 u120 120),(R Z7520 u28 28),Z1091⟩,⟨(R Z1894 u39 39),Z5415,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2810 u39 39),(R (R (R Z5754 u100 100) u102 102) u106 106),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3617,(R Z6486 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3874,(R Z6688 u64 64),(R (R Z244 u70 70) u71 71)⟩,⟨Z1348,(R Z4709 u120 120),(R (R Z7731 u28 28) u64 64),Z1348⟩,⟨(R u45 Z2297 45),Z5515,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R (R Z5958 u68 68) u71 71),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z574 12),(R Z4298 u120 120),(R (R Z6877 u64 64) u68 68),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),Z5256,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z5595,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3233 u64 64),(R Z6130 u71 71),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z960,(R Z4434 u102 102),(R Z7246 u28 28),Z960⟩,⟨(R Z1654 u88 88),(R Z5342 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2650,(R Z5692 u106 106),Z2650,Z2650⟩,⟨Z3463,Z6378,Z3463,Z3463⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R Z4564 u100 100) u106 106),(R Z7575 u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2083,(R Z5434 u102 102),Z2083,Z2083⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z5781 u100 100) u112 112),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,⟨Z3661,(R Z6522 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,Z6564,(R u65 Z26 65)⟩,⟨Z1192,(R (R Z4605 u102 102) u120 120),(R Z7626 u64 64),Z1192⟩,⟨Z2197,(R Z5459 u112 112),Z2197,Z2197⟩,⟨Z2970,(R (R Z5809 u102 102) u112 112),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R (R Z6767 u68 68) u88 88),(R u65 Z446 65)⟩,⟨(R Z1385 u28 28),Z5202,(R Z7822 u64 64),(R Z1385 u28 28)⟩,⟨(R u109 Z2325 109),(R Z5537 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,(R Z6008 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R Z750 u13 13),(R Z4342 u106 106),(R (R Z7067 u64 64) u71 71),(R Z750 u13 13)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5284 u102 102),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2529 49),(R (R Z5621 u102 102) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z6186 u88 88),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z995,(R Z4478 u102 102),(R (R Z7342 u64 64) u88 88),Z995⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5371,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2714 113),(R (R Z5718 u102 102) u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3533,Z6426,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R Z6598 u64 64),(R u1 Z45 1)⟩,⟨Z1219,(R Z4666 u106 106),(R Z7667 u88 88),Z1219⟩,⟨Z2238,(R Z5478 u102 102),Z2238,Z2238⟩,⟨Z3000,(R (R Z5846 u106 106) u112 112),Z3000,Z3000⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4234 u112 112),(R (R Z6820 u68 68) u88 88),(R (R Z510 u78 78) u106 106)⟩,⟨Z1411,Z5220,Z1411,Z1411⟩,⟨(R u45 Z2383 45),(R Z5558 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3097,(R Z6046 u70 70),Z3097,Z3097⟩⟩,⟨⟨Z895,Z4374,(R (R Z7172 u64 64) u71 71),Z895⟩,⟨(R u29 Z1565 29),(R Z5307 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),(R Z5645 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3341,Z6238,Z3341,Z3341⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z4515 u100 100),(R Z7489 u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1826,(R Z5400 u106 106),Z1826,Z1826⟩,⟨Z2778,Z5741,Z2778,Z2778⟩,⟨Z3577,(R Z6458 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,Z6660,(R u65 Z128 65)⟩,⟨Z1316,(R (R Z4695 u112 112) u120 120),(R Z7699 u28 28),Z1316⟩,⟨(R u12 Z2255 12),(R Z5501 u112 112),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3028,(R (R Z5863 u112 112) u120 120),Z3028,Z3028⟩⟩,⟨⟨Z555,Z4265,(R Z6850 u68 68),Z555⟩,⟨(R u29 Z1468 29),Z5241,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5581 u120 120),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3181 u64 64),(R Z6086 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z932,(R Z4406 u120 120),(R (R Z7227 u28 28) u88 88),Z932⟩,⟨(R (R Z1627 u16 16) u28 28),Z5328,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2614 113),(R Z5669 u100 100),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3433,Z6350,Z3433,Z3433⟩⟩,⟨⟨Z1105,Z4543,Z7546,Z1105⟩,⟨Z1931,(R Z5421 u100 100),Z1931,Z1931⟩,⟨(R u103 Z2830 103),(R (R Z5760 u100 100) u102 102),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3632,(R Z6494 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3878,Z6696,(R u14 Z265 14)⟩,⟨Z1354,(R Z4716 u120 120),Z7748,Z1354⟩,⟨(R u45 Z2302 45),Z5519,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3047,(R Z5966 u68 68),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4310,(R (R Z6906 u28 28) u70 70),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1492 93),Z5262,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R Z5599 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3242,(R Z6146 u71 71),Z3242,Z3242⟩⟩,⟨⟨Z969,Z4446,(R Z7277 u64 64),Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5348 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,Z5696,Z2654,Z2654⟩,⟨Z3488,Z6386,Z3488,Z3488⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z4572 u100 100) u112 112),(R Z7582 u28 28),(R Z1146 u70 70)⟩,⟨(R u45 Z2096 45),(R Z5439 u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2902 49),(R Z5786 u100 100),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3679,(R (R Z6530 u28 28) u64 64),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,Z6542,(R u1 Z7 1)⟩,⟨Z1154,(R Z4584 u100 100),Z7593,Z1154⟩,⟨Z2147,(R Z5447 u106 106),Z2147,Z2147⟩,⟨Z2942,(R (R (R Z5798 u102 102) u106 106) u120 120),Z2942,Z2942⟩⟩,⟨⟨(R Z321 u8 8),Z3883,(R Z6710 u64 64),(R Z321 u8 8)⟩,⟨Z1359,Z4726,(R Z7762 u64 64),Z1359⟩,⟨(R u109 Z2313 109),(R Z5525 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,(R (R Z5982 u68 68) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z689 14),Z4317,(R (R (R Z6971 u28 28) u70 70) u88 88),(R u14 Z689 14)⟩,⟨(R u93 Z1497 93),(R (R Z5272 u100 100) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),Z5605,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3259,(R Z6156 u71 71),Z3259,Z3259⟩⟩,⟨⟨Z980,(R Z4452 u112 112),(R Z7309 u28 28),Z980⟩,⟨Z1712,(R Z5358 u112 112),Z1712,Z1712⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z5701 u112 112),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3500,(R Z6398 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z6576,(R u65 Z34 65)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4620 u102 102),(R (R Z7637 u28 28) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2211,(R (R Z5464 u100 100) u102 102),Z2211,Z2211⟩,⟨Z2983,(R Z5814 u102 102),Z2983,Z2983⟩⟩,⟨⟨(R u14 Z466 14),Z4210,(R Z6797 u68 68),(R u14 Z466 14)⟩,⟨Z1396,Z5207,(R Z7831 u64 64),Z1396⟩,⟨(R u45 Z2331 45),(R (R Z5542 u100 100) u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3086,(R Z6018 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z830,(R Z4352 u112 112),(R (R Z7111 u71 71) u88 88),Z830⟩,⟨(R u93 Z1530 93),(R Z5296 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),(R (R Z5633 u106 106) u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3319,Z6194,Z3319,Z3319⟩⟩,⟨⟨Z1005,(R Z4494 u112 112),(R Z7351 u28 28),Z1005⟩,⟨(R Z1786 u39 39),(R (R Z5378 u100 100) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2737,(R Z5723 u102 102),Z2737,Z2737⟩,⟨Z3546,Z6436,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3818,Z6636,Z88⟩,⟨(R u29 Z1255 29),(R Z4672 u106 106),(R (R Z7677 u64 64) u88 88),(R u29 Z1255 29)⟩,⟨Z2243,(R (R Z5490 u106 106) u120 120),Z2243,Z2243⟩,⟨Z3007,(R Z5852 u106 106),Z3007,Z3007⟩⟩,⟨⟨(R u12 Z517 12),Z4242,(R (R Z6830 u28 28) u68 68),(R u12 Z517 12)⟩,⟨Z1444,(R Z5226 u102 102),Z1444,Z1444⟩,⟨(R u45 Z2398 45),(R Z5570 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3102,(R (R Z6056 u70 70) u88 88),Z3102,Z3102⟩⟩,⟨⟨Z920,(R Z4382 u100 100),Z7179,Z920⟩,⟨(R u93 Z1580 93),Z5312,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),Z5652,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3357,(R Z6252 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4528 u106 106),(R (R Z7501 u28 28) u88 88),(R u29 Z1057 29)⟩,⟨Z1834,Z5407,Z1834,Z1834⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z5746 u112 112),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3594,(R Z6472 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3859,(R Z6670 u64 64),(R u12 Z150 12)⟩,⟨(R Z1330 u28 28),(R Z4702 u112 112),(R (R Z7717 u28 28) u64 64),(R Z1330 u28 28)⟩,⟨(R u12 Z2261 12),Z5506,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3033,(R Z5868 u112 112),Z3033,Z3033⟩⟩,⟨⟨(R Z560 u76 76),(R Z4286 u106 106),(R (R Z6855 u64 64) u68 68),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),Z5246,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2498 49),Z5586,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3201,(R (R Z6100 u64 64) u70 70),Z3201,Z3201⟩⟩,⟨⟨Z942,Z4417,(R (R Z7237 u64 64) u88 88),Z942⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5334,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2628,(R (R Z5675 u102 102) u112 112),Z2628,Z2628⟩,⟨Z3452,(R Z6360 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z1117,Z4550,Z7559,Z1117⟩,⟨(R Z1948 u40 40),(R Z5427 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2841,(R (R Z5772 u100 100) u106 106),Z2841,Z2841⟩,⟨Z3642,(R Z6508 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z6550,(R u1 Z18 1)⟩,⟨Z1161,(R (R Z4594 u102 102) u106 106),Z7612,Z1161⟩,⟨Z2156,Z5451,Z2156,Z2156⟩,⟨Z2957,(R (R Z5802 u102 102) u112 112),Z2957,Z2957⟩⟩,⟨⟨(R u1 Z408 1),Z3922,(R (R Z6735 u68 68) u71 71),(R u1 Z408 1)⟩,⟨Z1376,Z4731,Z7780,Z1376⟩,⟨(R u109 Z2317 109),Z5529,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3066,(R Z5990 u68 68),Z3066,Z3066⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4322,(R Z6996 u70 70),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5276 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,(R Z5611 u100 100),Z2522,Z2522⟩,⟨Z3291,(R (R Z6166 u64 64) u71 71),Z3291,Z3291⟩⟩,⟨⟨Z985,Z4463,Z7330,Z985⟩,⟨Z1730,(R Z5363 u100 100),Z1730,Z1730⟩,⟨Z2681,Z5706,Z2681,Z2681⟩,⟨Z3508,(R Z6406 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,Z6584,(R u1 Z38 1)⟩,⟨Z1205,(R (R Z4654 u106 106) u112 112),(R (R Z7641 u28 28) u88 88),Z1205⟩,⟨Z2223,(R (R Z5469 u100 100) u120 120),Z2223,Z2223⟩,⟨(R Z2993 u106 106),(R (R Z5839 u106 106) u120 120),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4217 u102 102),(R (R Z6807 u28 28) u68 68),(R u12 Z475 12)⟩,⟨Z1403,(R Z5212 u100 100),Z7844,Z1403⟩,⟨(R u45 Z2335 45),(R (R Z5547 u100 100) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3090,(R (R Z6026 u64 64) u68 68),Z3090,Z3090⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4362,(R Z7138 u71 71),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1552 u78 78),Z5300,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2554 113),(R Z5638 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,Z6208,Z3326,Z3326⟩⟩,⟨⟨Z1019,Z4502,(R Z7382 u64 64),Z1019⟩,⟨(R Z1791 u39 39),(R (R Z5383 u102 102) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2749,(R (R Z5734 u106 106) u120 120),Z2749,Z2749⟩,⟨Z3563,(R Z6446 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,Z6648,(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z4683,(R (R Z7684 u64 64) u88 88),(R u93 Z1281 93)⟩,⟨Z2247,(R Z5494 u112 112),Z2247,Z2247⟩,⟨Z3012,(R Z5856 u112 112),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z522 12),Z4250,(R (R (R Z6838 u28 28) u64 64) u68 68),(R u12 Z522 12)⟩,⟨Z1452,(R Z5231 u120 120),Z1452,Z1452⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5574,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6066 u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z924,(R Z4388 u102 102),(R Z7203 u88 88),Z924⟩,⟨(R u93 Z1590 93),(R Z5317 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R Z5659 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3382,Z6270,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4534 u112 112),(R Z7515 u28 28),(R u93 Z1077 93)⟩,⟨(R Z1844 u40 40),(R Z5411 u112 112),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2796,Z5750,Z2796,Z2796⟩,⟨Z3614,(R Z6480 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3866,Z6678,(R u1 Z195 1)⟩,⟨Z1344,(R Z4706 u112 112),(R Z7725 u28 28),Z1344⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5510,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3038,(R Z5875 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z564,(R Z4294 u112 112),(R Z6869 u68 68),Z564⟩,⟨(R u93 Z1485 93),(R Z5253 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z5592,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,(R (R Z6122 u71 71) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z957,Z4426,(R Z7243 u28 28),Z957⟩,⟨(R u80 Z1644 80),Z5339,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2647,(R Z5679 u102 102),Z2647,Z2647⟩,⟨Z3458,Z6368,Z3458,Z3458⟩⟩,⟨⟨Z1121,(R (R Z4556 u100 100) u102 102),(R Z7571 u88 88),Z1121⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5431,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z5777 u100 100),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3651,(R Z6516 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z6558,(R u65 Z22 65)⟩,⟨Z1170,(R (R Z4602 u102 102) u112 112),(R Z7622 u64 64),Z1170⟩,⟨Z2161,(R Z5455 u102 102),Z2161,Z2161⟩,⟨Z2964,(R Z5806 u102 102),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R (R Z6744 u68 68) u71 71),(R u65 Z434 65)⟩,⟨(R Z1382 u28 28),Z5195,Z7789,(R Z1382 u28 28)⟩,⟨(R u109 Z2322 109),(R Z5533 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6002 u68 68),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4333 u102 102),(R Z7029 u70 70),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5281 u102 102) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R (R Z5618 u102 102) u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6178,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z990,Z4470,(R Z7337 u88 88),Z990⟩,⟨Z1736,(R Z5368 u112 112),Z1736,Z1736⟩,⟨Z2705,(R (R Z5712 u100 100) u112 112),Z2705,Z2705⟩,⟨Z3527,Z6414,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,Z6592,(R u1 Z42 1)⟩,⟨Z1212,(R (R Z4660 u106 106) u120 120),(R (R Z7651 u64 64) u88 88),Z1212⟩,⟨Z2235,(R Z5475 u102 102),Z2235,Z2235⟩,⟨(R Z2997 u106 106),(R (R (R Z5843 u106 106) u112 112) u120 120),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4227 u106 106),(R (R Z6817 u64 64) u68 68),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1408,(R Z5217 u112 112),(R Z7848 u64 64),Z1408⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5555 u102 102) u120 120),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3094,(R Z6035 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4369,(R Z7165 u71 71),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5304 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),Z5642,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3335,Z6218,Z3335,Z3335⟩⟩,⟨⟨(R Z1037 u88 88),Z4510,(R Z7391 u64 64),(R Z1037 u88 88)⟩,⟨Z1820,(R Z5388 u102 102),Z1820,Z1820⟩,⟨Z2754,(R Z5738 u112 112),Z2754,Z2754⟩,⟨Z3572,(R (R Z6452 u28 28) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,Z6654,(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z4691,(R Z7691 u28 28),(R u93 Z1293 93)⟩,⟨(R u12 Z2252 12),Z5498,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3023,Z5860,Z3023,Z3023⟩⟩,⟨⟨Z550,Z4257,(R Z6846 u68 68),Z550⟩,⟨(R Z1463 u76 76),Z5235,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5578 u112 112),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3158,(R Z6080 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z929,(R Z4402 u112 112),(R Z7215 u88 88),Z929⟩,⟨(R u93 Z1594 93),(R Z5323 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),(R Z5666 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3388,Z6282,Z3388,Z3388⟩⟩,⟨⟨Z1095,(R Z4539 u120 120),(R (R Z7521 u28 28) u64 64),Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5418,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2827 103),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3618,(R Z6488 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3875,Z6690,(R u14 Z255 14)⟩,⟨Z1349,(R Z4712 u120 120),Z7734,Z1349⟩,⟨(R u45 Z2298 45),(R Z5516 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,(R (R Z5960 u68 68) u71 71),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z580 12),(R Z4300 u120 120),(R (R Z6880 u64 64) u68 68),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),Z5257,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z5596,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),(R Z6132 u71 71),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z962,(R Z4436 u102 102),(R (R Z7247 u28 28) u64 64),Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5343 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,(R Z5693 u112 112),Z2651,Z2651⟩,⟨Z3464,Z6380,Z3464,Z3464⟩⟩,⟨⟨(R Z1143 u88 88),(R Z4568 u100 100),(R Z7576 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5436 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z5782 u100 100) u112 112),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,⟨Z3672,(R Z6524 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R Z6566 u64 64),(R u65 Z27 65)⟩,⟨(R (R Z1195 u71 71) u88 88),(R Z4609 u102 102),(R Z7629 u64 64),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2198,(R Z5460 u120 120),Z2198,Z2198⟩,⟨Z2971,(R (R Z5810 u102 102) u112 112),Z2971,Z2971⟩⟩,⟨⟨Z455,Z4200,(R (R Z6768 u28 28) u68 68),Z455⟩,⟨Z1386,(R Z5203 u112 112),Z7824,Z1386⟩,⟨(R u109 Z2326 109),(R Z5538 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3082,(R Z6010 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u80 Z756 80),Z4346,(R (R Z7094 u64 64) u71 71),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),(R Z5292 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R Z5622 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3315 u112 112) u120 120),(R Z6188 u88 88),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨Z996,(R Z4486 u106 106),(R Z7346 u28 28),Z996⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5373 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2720 113),(R Z5719 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3536,Z6428,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R Z6600 u64 64),(R u65 Z69 65)⟩,⟨(R Z1222 u8 8),(R Z4667 u106 106),(R Z7668 u88 88),(R Z1222 u8 8)⟩,⟨Z2239,(R Z5479 u102 102),Z2239,Z2239⟩,⟨Z3002,(R (R Z5847 u106 106) u120 120),Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4235 u112 112),(R (R Z6822 u68 68) u88 88),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1412,Z5221,Z1412,Z1412⟩,⟨(R u45 Z2385 45),(R Z5566 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3098,(R Z6048 u70 70),Z3098,Z3098⟩⟩,⟨⟨Z896,Z4376,Z7175,Z896⟩,⟨(R u29 Z1566 29),(R Z5308 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),(R Z5646 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3351,Z6242,Z3351,Z3351⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z4516 u100 100),(R Z7490 u28 28),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1827,(R Z5401 u106 106),Z1827,Z1827⟩,⟨(R (R Z2781 u102 102) u120 120),Z5742,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3578,(R Z6460 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z6662,(R u65 Z129 65)⟩,⟨Z1317,(R (R Z4696 u112 112) u120 120),(R (R Z7704 u28 28) u64 64),Z1317⟩,⟨Z2256,(R Z5502 u112 112),Z2256,Z2256⟩,⟨Z3029,(R (R Z5864 u112 112) u120 120),Z3029,Z3029⟩⟩,⟨⟨Z556,Z4266,(R Z6851 u68 68),Z556⟩,⟨(R u29 Z1469 29),(R Z5242 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5582 u120 120),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3182 u64 64),(R Z6090 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z933,(R Z4408 u120 120),(R Z7231 u88 88),Z933⟩,⟨(R (R Z1628 u28 28) u64 64),Z5329,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2615 113),(R Z5670 u100 100),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3434,Z6352,Z3434,Z3434⟩⟩,⟨⟨Z1107,Z4546,Z7547,Z1107⟩,⟨Z1934,(R Z5422 u102 102),Z1934,Z1934⟩,⟨Z2831,(R (R Z5768 u100 100) u106 106),Z2831,Z2831⟩,⟨Z3633,(R Z6496 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3879,(R Z6698 u64 64),(R u14 Z267 14)⟩,⟨Z1355,(R Z4718 u120 120),(R Z7753 u64 64),Z1355⟩,⟨(R u45 Z2303 45),Z5520,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3048,(R Z5968 u68 68),Z3048,Z3048⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4312,(R (R Z6947 u70 70) u88 88),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),(R Z5263 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R Z5601 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3243,(R Z6148 u71 71),Z3243,Z3243⟩⟩,⟨⟨Z970,Z4447,Z7280,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2663,Z5697,Z2663,Z2663⟩,⟨Z3489,Z6388,Z3489,Z3489⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R (R Z4574 u100 100) u120 120),(R (R Z7587 u28 28) u64 64),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2107,Z5441,Z2107,Z2107⟩,⟨(R u113 Z2921 113),(R Z5787 u100 100),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3701,(R (R Z6531 u28 28) u64 64),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3715,Z6544,(R u1 Z10 1)⟩,⟨Z1155,(R Z4586 u100 100),Z7595,Z1155⟩,⟨Z2150,Z5448,Z2150,Z2150⟩,⟨Z2946,(R (R Z5799 u102 102) u106 106),Z2946,Z2946⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3884,(R Z6712 u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨Z1360,Z4727,Z7776,Z1360⟩,⟨(R u109 Z2314 109),Z5526,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,(R (R Z5984 u68 68) u88 88),Z3054,Z3054⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4318,(R (R Z6975 u70 70) u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5273 u100 100) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),Z5606,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3260,(R Z6158 u71 71),Z3260,Z3260⟩⟩,⟨⟨Z981,(R Z4454 u120 120),Z7318,Z981⟩,⟨Z1723,(R Z5359 u120 120),Z1723,Z1723⟩,⟨(R Z2678 u100 100),(R Z5702 u120 120),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3501,(R Z6400 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z6578,Z35⟩,⟨(R Z1200 u71 71),(R Z4650 u106 106),(R (R Z7638 u28 28) u88 88),(R Z1200 u71 71)⟩,⟨Z2212,(R (R Z5466 u100 100) u106 106),Z2212,Z2212⟩,⟨Z2985,(R Z5815 u102 102),Z2985,Z2985⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4212,(R Z6799 u68 68),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1400,Z5208,Z7833,Z1400⟩,⟨(R u45 Z2332 45),(R (R Z5544 u100 100) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3087,(R Z6020 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4354 u120 120),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5297 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R (R Z5634 u106 106) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3320,Z6196,Z3320,Z3320⟩⟩,⟨⟨Z1008,(R Z4495 u112 112),(R (R Z7352 u28 28) u64 64),Z1008⟩,⟨(R Z1787 u39 39),(R Z5379 u100 100),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2742,(R Z5724 u102 102),Z2742,Z2742⟩,⟨Z3547,Z6438,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,Z6638,(R u1 Z89 1)⟩,⟨(R u29 Z1266 29),(R Z4675 u112 112),(R Z7680 u88 88),(R u29 Z1266 29)⟩,⟨Z2244,(R Z5491 u106 106),Z2244,Z2244⟩,⟨Z3008,(R (R Z5853 u112 112) u120 120),Z3008,Z3008⟩⟩,⟨⟨(R u12 Z518 12),Z4244,(R (R Z6832 u28 28) u68 68),(R u12 Z518 12)⟩,⟨Z1446,(R Z5228 u106 106),Z1446,Z1446⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5571 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6058 u28 28) u70 70),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z921,(R Z4383 u100 100),Z7181,Z921⟩,⟨(R u93 Z1581 93),Z5313,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),(R Z5654 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3359,Z6254,Z3359,Z3359⟩⟩,⟨⟨Z1065,Z4531,(R Z7505 u88 88),Z1065⟩,⟨Z1838,(R (R Z5408 u112 112) u120 120),Z1838,Z1838⟩,⟨Z2787,(R Z5747 u120 120),Z2787,Z2787⟩,⟨Z3595,(R Z6474 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3860,(R Z6672 u64 64),(R u12 Z156 12)⟩,⟨(R Z1333 u28 28),(R Z4703 u112 112),(R Z7718 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2262 12),Z5507,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3034,(R Z5869 u120 120),Z3034,Z3034⟩⟩,⟨⟨(R Z561 u76 76),Z4290,(R Z6863 u68 68),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5248 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2500 49),Z5587,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3206,(R Z6106 u71 71),Z3206,Z3206⟩⟩,⟨⟨Z943,Z4418,(R Z7238 u28 28),Z943⟩,⟨(R u80 Z1638 80),(R Z5335 u112 112),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2637,(R (R Z5676 u102 102) u120 120),Z2637,Z2637⟩,⟨Z3454,Z6362,Z3454,Z3454⟩⟩,⟨⟨Z1118,Z4551,(R Z7560 u64 64),Z1118⟩,⟨Z1949,Z5428,Z1949,Z1949⟩,⟨Z2844,(R (R Z5773 u100 100) u106 106),Z2844,Z2844⟩,⟨Z3644,(R Z6510 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,Z6552,(R u65 Z19 65)⟩,⟨Z1164,(R (R Z4595 u102 102) u106 106),Z7614,Z1164⟩,⟨Z2158,Z5452,Z2158,Z2158⟩,⟨Z2958,(R (R Z5803 u102 102) u120 120),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z420 1),Z3927,(R (R Z6739 u68 68) u71 71),(R u1 Z420 1)⟩,⟨Z1378,Z4732,(R Z7781 u64 64),Z1378⟩,⟨(R u109 Z2318 109),Z5530,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z5992 u68 68),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4326,(R Z7017 u70 70),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1502 29),(R (R Z5278 u102 102) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R (R Z5612 u100 100) u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3294,(R (R Z6168 u64 64) u71 71),Z3294,Z3294⟩⟩,⟨⟨Z986,Z4465,(R Z7331 u64 64),Z986⟩,⟨Z1733,(R Z5364 u102 102),Z1733,Z1733⟩,⟨(R u49 Z2682 49),Z5707,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3517,(R Z6408 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,Z6586,(R u1 Z39 1)⟩,⟨Z1206,(R (R Z4655 u106 106) u112 112),(R (R (R Z7642 u28 28) u64 64) u88 88),Z1206⟩,⟨Z2224,(R Z5470 u100 100),Z2224,Z2224⟩,⟨Z2994,(R Z5840 u106 106),Z2994,Z2994⟩⟩,⟨⟨(R u14 Z476 14),(R Z4218 u102 102),(R Z6808 u68 68),(R u14 Z476 14)⟩,⟨Z1404,(R Z5213 u102 102),(R Z7845 u64 64),Z1404⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5552 u102 102) u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3091,(R (R Z6028 u64 64) u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4364,(R Z7154 u71 71),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R Z5639 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,Z6210,Z3327,Z3327⟩⟩,⟨⟨Z1024,Z4504,Z7383,Z1024⟩,⟨(R u103 Z1808 103),(R Z5384 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2750,(R Z5735 u106 106),Z2750,Z2750⟩,⟨Z3564,(R Z6448 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R Z6650 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z4684,(R (R Z7686 u64 64) u88 88),(R u93 Z1286 93)⟩,⟨Z2248,(R Z5495 u120 120),Z2248,Z2248⟩,⟨Z3015,(R Z5857 u120 120),Z3015,Z3015⟩⟩,⟨⟨Z524,Z4252,(R Z6839 u68 68),Z524⟩,⟨Z1454,Z5232,Z1454,Z1454⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5575,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6068 u70 70),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z926,(R Z4394 u106 106),(R Z7204 u28 28),Z926⟩,⟨(R u93 Z1591 93),(R Z5318 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),Z5660,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3384,Z6272,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4535 u112 112),(R Z7516 u28 28),(R u93 Z1082 93)⟩,⟨Z1871,(R Z5412 u120 120),Z1871,Z1871⟩,⟨Z2802,Z5751,Z2802,Z2802⟩,⟨Z3615,(R Z6482 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,Z6682,(R u1 Z200 1)⟩,⟨Z1346,(R Z4707 u112 112),(R (R Z7726 u28 28) u64 64),Z1346⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5512 u102 102),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3041,(R (R Z5954 u68 68) u70 70),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z567 12),(R Z4295 u112 112),(R (R Z6873 u64 64) u68 68),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),(R Z5254 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z5593 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,(R (R Z6126 u28 28) u71 71),Z3211,Z3211⟩⟩,⟨⟨Z958,(R Z4432 u100 100),(R Z7244 u28 28),Z958⟩,⟨(R u80 Z1648 80),Z5340,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2648,(R (R Z5688 u106 106) u112 112),Z2648,Z2648⟩,⟨Z3460,Z6374,Z3460,Z3460⟩⟩,⟨⟨Z1128,(R (R Z4561 u100 100) u106 106),(R Z7572 u88 88),Z1128⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5432,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2862 u64 64),(R (R (R Z5779 u100 100) u112 112) u120 120),(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3654,(R Z6518 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,Z6560,(R u65 Z23 65)⟩,⟨Z1172,(R (R Z4603 u102 102) u112 112),Z7623,Z1172⟩,⟨Z2162,(R Z5457 u106 106),Z2162,Z2162⟩,⟨Z2965,(R (R (R Z5807 u102 102) u112 112) u120 120),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R Z6751 u68 68),(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),Z5196,(R Z7790 u64 64),(R Z1383 u28 28)⟩,⟨(R u109 Z2323 109),(R Z5535 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6004 u68 68),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4334 u102 102),(R (R Z7042 u28 28) u71 71),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5282 u102 102),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2527 49),(R Z5619 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3312 u120 120),Z6182,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z992,Z4472,(R Z7338 u88 88),Z992⟩,⟨Z1737,(R Z5369 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R Z5715 u100 100),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3528,Z6416,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,Z6594,(R u1 Z43 1)⟩,⟨Z1214,(R Z4662 u106 106),(R Z7654 u88 88),Z1214⟩,⟨Z2236,(R (R Z5476 u102 102) u112 112),Z2236,Z2236⟩,⟨(R Z2998 u106 106),(R (R Z5844 u106 106) u112 112),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4228 u106 106),(R (R (R Z6818 u28 28) u68 68) u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1409,(R Z5218 u120 120),Z1409,Z1409⟩,⟨(R (R (R (R Z2381 u78 78) u102 102) u106 106) u112 112),(R Z5556 u102 102),(R (R (R (R Z2381 u78 78) u102 102) u106 106) u112 112),(R (R (R (R Z2381 u78 78) u102 102) u106 106) u112 112)⟩,⟨Z3095,(R Z6036 u70 70),Z3095,Z3095⟩⟩,⟨⟨Z883,Z4370,(R (R Z7166 u64 64) u71 71),Z883⟩,⟨(R u29 Z1557 29),(R Z5305 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,(R (R Z5643 u112 112) u120 120),Z2574,Z2574⟩,⟨Z3337,Z6228,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4512,Z7392,(R (R Z1038 u68 68) u88 88)⟩,⟨Z1821,(R Z5389 u102 102),Z1821,Z1821⟩,⟨Z2757,(R Z5739 u120 120),Z2757,Z2757⟩,⟨Z3574,(R Z6454 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3845,Z6656,(R u1 Z103 1)⟩,⟨Z1304,Z4692,(R (R Z7696 u28 28) u64 64),Z1304⟩,⟨Z2253,(R (R Z5499 u112 112) u120 120),Z2253,Z2253⟩,⟨Z3025,Z5861,Z3025,Z3025⟩⟩,⟨⟨Z551,Z4258,(R (R Z6847 u64 64) u68 68),Z551⟩,⟨(R Z1464 u76 76),Z5236,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5579 u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z6082 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z930,(R Z4403 u112 112),(R Z7216 u28 28),Z930⟩,⟨(R u93 Z1595 93),Z5325,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2612 113),(R (R Z5667 u100 100) u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3403,(R Z6291 u64 64),Z3403,Z3403⟩⟩,⟨⟨Z1096,(R Z4540 u120 120),(R Z7530 u64 64),Z1096⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5419,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2828,(R (R (R Z5757 u100 100) u102 102) u120 120),Z2828,Z2828⟩,⟨Z3619,(R (R Z6490 u64 64) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3876,Z6692,(R u14 Z256 14)⟩,⟨Z1350,(R Z4714 u120 120),Z7735,Z1350⟩,⟨(R u45 Z2299 45),(R Z5517 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,(R Z5962 u68 68),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4302,(R Z6903 u70 70),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),(R Z5259 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z5597,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),(R Z6134 u71 71),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z967,(R Z4442 u106 106),Z7272,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5345 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,(R Z5694 u120 120),Z2652,Z2652⟩,⟨Z3465,Z6382,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R (R Z4569 u100 100) u112 112),(R (R Z7577 u64 64) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u45 Z2090 45),Z5437,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2893,(R (R Z5784 u100 100) u120 120),Z2893,Z2893⟩,⟨Z3675,(R Z6526 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R Z6567 u64 64),(R u65 Z30 65)⟩,⟨(R Z1196 u88 88),(R Z4610 u102 102),(R (R Z7633 u28 28) u88 88),(R Z1196 u88 88)⟩,⟨Z2199,Z5461,Z2199,Z2199⟩,⟨Z2973,(R (R Z5811 u102 102) u120 120),Z2973,Z2973⟩⟩,⟨⟨Z459,Z4202,(R (R Z6778 u64 64) u68 68),Z459⟩,⟨Z1388,(R Z5204 u120 120),Z7825,Z1388⟩,⟨(R u109 Z2328 109),Z5539,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,(R Z6012 u68 68),Z3083,Z3083⟩⟩,⟨⟨(R Z776 u71 71),(R Z4349 u112 112),(R Z7100 u71 71),(R Z776 u71 71)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5293 u106 106) u112 112),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2531 49),(R Z5623 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6190 u28 28),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z999,(R Z4487 u106 106),(R Z7347 u28 28),Z999⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5375 u100 100) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2731,(R (R Z5720 u102 102) u112 112),Z2731,Z2731⟩,⟨Z3538,Z6430,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,Z6630,(R u65 Z70 65)⟩,⟨(R Z1224 u8 8),(R Z4668 u106 106),(R Z7669 u88 88),(R Z1224 u8 8)⟩,⟨Z2240,(R Z5480 u102 102),Z2240,Z2240⟩,⟨Z3003,(R (R Z5848 u106 106) u120 120),Z3003,Z3003⟩⟩,⟨⟨Z512,(R Z4236 u112 112),(R (R Z6823 u68 68) u88 88),Z512⟩,⟨Z1440,Z5222,Z1440,Z1440⟩,⟨(R u45 Z2386 45),(R (R Z5567 u106 106) u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3099,(R Z6050 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z906,Z4378,(R Z7176 u88 88),Z906⟩,⟨(R u29 Z1567 29),(R Z5309 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),(R Z5647 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3352,Z6244,Z3352,Z3352⟩⟩,⟨⟨Z1042,(R Z4517 u102 102),Z7491,Z1042⟩,⟨Z1828,(R Z5403 u112 112),Z1828,Z1828⟩,⟨(R Z2782 u120 120),(R (R Z5743 u112 112) u120 120),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3589,(R Z6466 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,Z6664,(R u65 Z130 65)⟩,⟨Z1327,(R Z4698 u112 112),(R Z7712 u28 28),Z1327⟩,⟨(R u12 Z2257 12),(R Z5503 u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3030,(R (R Z5865 u112 112) u120 120),Z3030,Z3030⟩⟩,⟨⟨Z557,Z4270,(R Z6852 u68 68),Z557⟩,⟨(R u29 Z1470 29),(R Z5243 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),(R Z5583 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3183,(R Z6092 u70 70),Z3183,Z3183⟩⟩,⟨⟨Z934,Z4410,(R Z7232 u88 88),Z934⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5330 u100 100),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),(R Z5671 u100 100),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3436,(R Z6354 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z1108,Z4547,(R Z7551 u64 64),Z1108⟩,⟨Z1943,(R Z5424 u106 106),Z1943,Z1943⟩,⟨(R u103 Z2832 103),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3635,(R Z6498 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3880,(R Z6700 u64 64),(R Z270 u8 8)⟩,⟨Z1356,(R Z4720 u120 120),Z7754,Z1356⟩,⟨(R u45 Z2304 45),Z5521,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3049,(R Z5974 u68 68),Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4313,(R Z6952 u70 70),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5264 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z5602,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3245,(R Z6150 u71 71),Z3245,Z3245⟩⟩,⟨⟨Z971,(R Z4449 u112 112),Z7285,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5351,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,(R (R Z5698 u112 112) u120 120),Z2669,Z2669⟩,⟨Z3491,Z6390,Z3491,Z3491⟩⟩,⟨⟨Z1148,(R (R Z4576 u100 100) u120 120),Z7588,Z1148⟩,⟨(R u109 Z2121 109),Z5442,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z5788 u100 100),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3706,(R (R Z6532 u28 28) u64 64),Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37869 ok37869)
