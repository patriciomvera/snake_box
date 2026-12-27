import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s28235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112161126056012) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 7084324430306089467934) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579145) (lf 123159530176596) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 107756703383560) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155085) (lf 900827140743299136) (lf 1155085) (lf 1155085)) (node (lf 135252212596902) (lf 9298023796645367906344) (lf 135252212596902) (lf 135252212596902)) (node (lf 8389402717) (lf 1130531059214909452) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 9076734911060837531662) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 11543085072) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 864786791201767470) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 1130511269750145062) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 1107982276497424422) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174537) (lf 819749700650844204) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638077641) (lf 8265060184905422045248) (lf 15638077641) (lf 15638077641)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819)) (lf 3359063))) (node (node (node (lf 1204363) (lf 107212987547678) (lf 1204363) (lf 1204363)) (node (lf 132504104607913) (lf 8855256897381701435422) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308438262509879316) (lf 129752774959212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913395) (lf 1107999865461932040) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828892453707908) (lf 963880284506996808) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1007679) (lf 1080956277062484008) (lf 1007679) (lf 1007679)) (node (lf 6376054863) (lf 1044920335231418382) (lf 6376054863) (lf 6376054863)) (node (lf 1148555359906676926) (lf 936839987327189014) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1843393) (lf 12885426192) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 138001864065092) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375405) (lf 1044942877501489220) (lf 3375405) (lf 3375405))) (node (node (lf 1400875) (lf 918834390011314230) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 123158187999296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091621) (lf 1071984265065775208) (lf 139104396091621) (lf 139104396091621)) (lf 3342691))) (node (node (node (lf 13221798021) (lf 1080956280485314600) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579221) (lf 8855355976573503766558) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761493) (lf 107762541953032) (lf 1761493) (lf 1761493)) (node (lf 139104664330421) (lf 747675606019391502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95668115988614) (lf 15033983072) (lf 95668115988614) (lf 95668115988614)) (node (lf 2056363) (lf 7527082324569524437036) (lf 2056363) (lf 2056363)) (node (lf 1843409) (lf 138004682096660) (lf 1843409) (lf 1843409)) (node (lf 3219847) (lf 1044943972181000214) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 15033171984) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 7527136373262611120182) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 138001863180344) (lf 16577847527) (lf 16577847527)) (node (lf 3473723) (lf 1108015258624950328) (lf 3473723) (lf 3473723))) (node (node (lf 11068532865973856010252) (lf 1135017067730141256) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898083468) (lf 9298167929425630068808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 1130538762775740532) (lf 69826572574799) (lf 69826572574799)) (lf 3228021))) (node (node (node (lf 22541129293831) (lf 95668451000366) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339772698647) (lf 7379472340983537303592) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 137998104690700) (lf 1827037) (lf 1827037)) (node (lf 13798732086115580952630) (lf 9076545759876487626766) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47830836371475) (lf 10469621776) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992669) (lf 112161729380396) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 138004682096662) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 936838887815708708) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 86871888216094) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 8855446061760190873654) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 936856485035114564) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227975) (lf 9076861042636729712710) (lf 3227975) (lf 3227975))) (node (node (lf 61026049810471) (lf 14362574934) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412361) (lf 123158993305676) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796782) (lf 747687700647411720) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 109955994902544)))) (node (node (node (node (lf 286727) (lf 131952335356016) (lf 286727) (lf 286727)) (node (lf 8781505959783715651726) (lf 7084333437505344225310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131955422757064) (lf 131955757547606) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507191877809) (lf 134148203675656) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000834017446539126980612) (lf 954870336271843392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772813353) (lf 7822320299542938452008) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 1130537656284774412) (lf 16980386013) (lf 16980386013)) (node (lf 8389566573) (lf 96768029392916) (lf 8389566573) (lf 8389566573))) (node (node (lf 12819095695) (lf 1080959575597105168) (lf 12819095695) (lf 12819095695)) (node (lf 17114325175) (lf 109962840309806) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 1044926383417786406) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 7674728331454972461094) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999397) (lf 94568469610540) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302214667) (lf 1008911876090347584) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930667) (lf 1044949473161969744) (lf 68727060930667) (lf 68727060930667)) (lf 3473755))) (node (node (node (lf 1089541) (lf 774711505823563816) (lf 1089541) (lf 1089541)) (node (lf 1080969475564880040) (lf 864777995108745246) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1098999269653364932) (lf 137998104625160) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880275) (lf 792711609138135052) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863553039) (lf 112161125417036) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548467) (lf 117659019165736) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1130534357884059662) (lf 6375989279) (lf 6375989279)) (node (lf 8523849793) (lf 1107976775717404694) (lf 8523849793) (lf 8523849793))) (node (node (lf 352291) (lf 954875276826345488) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 138002669371472) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 1071965574777389126) (lf 3359023) (lf 3359023))) (node (node (lf 15772000427) (lf 900825489059938368) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 9372026958916594040896) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 1130538761970434152) (lf 139104396091565) (lf 139104396091565)) (lf 3260777))) (node (node (node (lf 1543577607) (lf 783720904101576748) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864341) (lf 1008893184392675358) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843413) (lf 138002668584968) (lf 1843413) (lf 1843413)) (node (lf 1135041812513849524) (lf 891790796242731022) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 44531361898505) (lf 1144037463741677664) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 137999849668630) (lf 827459) (lf 827459)) (node (lf 3449251) (lf 1044949469739221014) (lf 3449251) (lf 3449251))) (node (node (lf 125906229502117) (lf 1144046255204073488) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 8855301946572114755638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 138002668585016) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9076689904751377694788) (lf 3408193) (lf 3408193))) (node (node (lf 103915728511141) (lf 963882480913006668) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028197556295) (lf 138551887888456) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 78069083783176) (lf 69826438094895) (lf 69826438094895)) (lf 3277175))) (node (node (node (lf 9740205138888510980100) (lf 11678277678) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307581975) (lf 7379508369780556333096) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810587) (lf 1130494775330652172) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 936845489046421518) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777031044682629126) (lf 900806791724777488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 123156845821996) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 7674737337554715590692) (lf 3408145) (lf 3408145))) (node (node (lf 100616656707719) (lf 10604478494) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 131953610063926) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 1062957274601717828) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375437) (lf 9076861061328427384936) (lf 3375437) (lf 3375437))) (node (node (lf 11142328850567594852366) (lf 16107405424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412305) (lf 139651667968076) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 936838887815544840) (lf 1974385) (lf 1974385)) (lf 138549404860432)))) (node (node (node (node (lf 1138821) (lf 139648916750462) (lf 1138821) (lf 1138821)) (node (lf 106114751783085) (lf 8855220868584682405918) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 138553498501216) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 1098986069003108360) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (node (lf 1405154423445291048) (lf 9298059825442386935848) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14832738461) (lf 747682759824424974) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054572732) (lf 1044943972181000212) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12953313437) (lf 12080021520) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 1080959575597367342) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1071947981182058534) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 107763951239224) (lf 3309861) (lf 3309861))) (node (node (lf 128104447402149) (lf 864786796436258862) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 8855392024062220468288) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1071971070926241872) (lf 62129722466349) (lf 62129722466349)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 900827139132686376) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 8855301933377975222302) (lf 12282405043) (lf 12282405043)) (node (lf 12617996332616565440534) (lf 16844505096) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329415253) (lf 96766418944012) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 81605370651179753903570950) (lf 13691805772) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1564851) (lf 131952670539816) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 16844783636) (lf 14967038111) (lf 14967038111)) (node (lf 8389533793) (lf 114361021104150) (lf 8389533793) (lf 8389533793))) (node (node (lf 1466531) (lf 1144026463994478608) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 918833285265195060) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 138004548419692) (lf 7449927719) (lf 7449927719)) (node (lf 3391797) (lf 936856480001851448) (lf 3391797) (lf 3391797))) (node (node (lf 1417261) (lf 1008911880117026880) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 8855355999663247949896) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 1130537662727225452) (lf 139104127393965) (lf 139104127393965)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 918841537910636588) (lf 4764852231) (lf 4764852231)) (node (lf 103366241173668) (lf 117658348077086) (lf 103366241173668) (lf 103366241173668)) (node (lf 778333) (lf 138004547862536) (lf 778333) (lf 778333)) (node (lf 69826975260759) (lf 1107963581577740302) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1204243) (lf 1144046257687216240) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 8265006130714777223212) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 138001863180310) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 7305658340891777351716) (lf 3178761) (lf 3178761))) (node (node (lf 8412490009117514285188) (lf 756691609286148126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 109963377180726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227529) (lf 138004547862584) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178821) (lf 9076843027138708570180) (lf 3178821) (lf 3178821))) (node (node (lf 130303739076749) (lf 1135019266753396812) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 1008918473160114252) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 108856348934152) (lf 132507192090799) (lf 132507192090799)) (lf 3187075))) (node (node (node (lf 9740205152083120300036) (lf 878307492667850806) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93696104730989123407855638) (lf 8264961092519480180776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 137998104985612) (lf 2056403) (lf 2056403)) (node (lf 1144050111280234678) (lf 1098975075632054286) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269787) (lf 10603446288) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 139649520484396) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 1130517866685792292) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 8781587017975575740452) (lf 3227925) (lf 3227925))) (node (node (lf 8486322024707362447522) (lf 900812294920405032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512069) (lf 139650191573046) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 1107993270875504708) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975)) (node (node (lf 131403519221931) (lf 6420223629252828135454) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750395921) (lf 1080987063388209230) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211049) (lf 891803990382395400) (lf 7584211049) (lf 7584211049)) (lf 107213659275304)))) (node (node (node (node (lf 1138823) (lf 819744752982736926) (lf 1138823) (lf 1138823)) (node (lf 132504104607919) (lf 810734799580200990) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309182611) (lf 139654083887216) (lf 16309182611) (lf 16309182611)) (node (lf 1085498367919390896) (lf 1098987168514752520) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 918820095354028164) (lf 918844286085726280) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 499763) (lf 8855355982071061905448) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 85221681070094) (lf 6510338135) (lf 6510338135)) (node (lf 8523800687) (lf 936838887815544854) (lf 8523800687) (lf 8523800687))) (node (node (lf 15101075615) (lf 918839882200645648) (lf 15101075615) (lf 15101075615)) (node (lf 106115624304816) (lf 117659421818926) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676901) (lf 1130538757541249062) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 134152230699064) (lf 3227943) (lf 3227943))) (node (node (lf 1044931881915957412) (lf 1008905283047260212) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 59928820162573) (lf 117660629778496) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 1107999867945271376) (lf 132507057873101) (lf 132507057873101)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 107213658636328) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 109961766567966) (lf 16308953267) (lf 16308953267)) (node (lf 14967038151) (lf 11812429832) (lf 14967038151) (lf 14967038151)) (node (lf 139104664576213) (lf 9076861010750892507148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 783713206178758790) (lf 123156241842254) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466539) (lf 139649252048936) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 138002668584980) (lf 1843423) (lf 1843423)) (node (lf 1729451534465105984) (lf 891820483057057814) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 88255274378863047984037892) (lf 638992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 9298167918430513791028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 138005085290612) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 1044943972181000248) (lf 3277113) (lf 3277113))) (node (node (lf 11068316684945203691532) (lf 963880281889751112) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8117504253868195217548) (lf 13422411848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 1130538762238869612) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342703))) (node (node (node (lf 11208351879) (lf 1144008874291871788) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319574692) (lf 9371954882630858309662) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778315) (lf 138005219033096) (lf 778315) (lf 778315)) (node (lf 13798732086116386390102) (lf 8560027918612425900046) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1243039678052057092) (lf 17047249022) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980123837) (lf 8265042159511796252716) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 138004279394326) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 936845490522816548) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 819742004069449758) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 12214452278) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 134148673929272) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 9002947965552190685254) (lf 3293509) (lf 3293509))) (node (node (lf 8707709976289488486540) (lf 1278030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 9298113888429124780108) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 107756703105032) (lf 140203773485231) (lf 140203773485231)) (lf 3473789))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 135802505322663) (lf 7379562412976084877352) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 1130512367516958732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 7674728318260832927758) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 92364211552272) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 96768164585510) (lf 7315726437) (lf 7315726437)) (node (lf 3293463) (lf 96768163774502) (lf 3293463) (lf 3293463))) (node (node (lf 1384489) (lf 1008898685977493544) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 9371846814931498893376) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 1044943975603830854) (lf 7449976939) (lf 7449976939)) (lf 3211601)) (node (node (lf 105015240155279) (lf 7895963155152276619294) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843385361) (lf 16107044942) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 107763951239176) (lf 62129722695761) (lf 62129722695761)) (lf 98966986522676))))) (node (node (node (node (node (lf 155653) (lf 112163273539660) (lf 155653) (lf 155653)) (node (lf 7010555477762724118670) (lf 7379472335485979164702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353741) (lf 9371954912317672259668) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107185) (lf 108856349229064) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42334217707533) (lf 918841539252813888) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682399910) (lf 9371810772940340330536) (lf 135252682399910) (lf 135252682399910)) (node (lf 6241820749) (lf 1062934733606715404) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 9076861011850404134926) (lf 2056435) (lf 2056435))) (node (node (lf 10551816850382935736334) (lf 864786790262095888) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 7822284274044454305838) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 891803996086911014) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 936839987327336486) (lf 3473695) (lf 3473695))) (node (node (lf 57728185999399) (lf 864785696924631084) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044949476249747652) (lf 112163071557696) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787)) (lf 3424599))) (node (node (node (lf 1335435) (lf 1008895937332641822) (lf 1335435) (lf 1335435)) (node (lf 864788446912544936) (lf 100066161770526) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916741) (lf 138005084799003) (lf 14295916741) (lf 14295916741)) (node (lf 16577896691) (lf 1099005860212703240) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 13422362659) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 11274928168) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1130531059349127182) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 1044926379994693654) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123158188507292) (lf 918844280247222288) (lf 123158188507292) (lf 123158188507292)) (node (lf 1663171) (lf 139649654702126) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 108863463579718) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 936857585956028486) (lf 3391789) (lf 3391789))) (node (node (lf 3154485291) (lf 100066027749430) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 9298167925027583557696) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 1130534363923857512) (lf 132507057823949) (lf 132507057823949)) (lf 3178857))) (node (node (node (lf 107763146522757) (lf 13087604776) (lf 107763146522757) (lf 107763146522757)) (node (lf 64325255864371) (lf 112160789856286) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843415) (lf 138001863180296) (lf 1843415) (lf 1843415)) (node (lf 134705544077493) (lf 96766552883214) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 783713206178758790) (lf 1135030262339436640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056347) (lf 98967589650476) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 138005084798996) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 1062958370958917654) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063557) (lf 1135030259721961488) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 864791189248278582) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 108862053597240) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491))) (node (node (lf 97318390292645) (lf 1144024266984898632) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028331806791) (lf 9371954905720602493000) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574767) (lf 96766418583560) (lf 69826572574767) (lf 69826572574767)) (lf 3342709))) (node (node (node (lf 40133315338247) (lf 107214061289518) (lf 40133315338247) (lf 40133315338247)) (node (lf 65424767508519) (lf 7527046293573482151976) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 85221546573836) (lf 1810643) (lf 1810643)) (node (lf 140204310421719) (lf 96766553161742) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832446984211) (lf 1277968) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091053) (lf 1008900880974069804) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 138005084798998) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 1044925280483213348) (lf 3211535) (lf 3211535))) (node (node (lf 100617059377319) (lf 963857192145567774) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404841) (lf 1130517868833275972) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260743) (lf 9003056057440805912656) (lf 3260743) (lf 3260743))) (node (node (lf 61026049777679) (lf 1080987066341130336) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434569) (lf 9371954907919625748556) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374702) (lf 96768029392904) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 123156241842192)))) (node (node (node (node (lf 548871) (lf 1335452) (lf 548871) (lf 548871)) (node (lf 8781505959783715618958) (lf 7527055295275178770462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429430988) (lf 138552827412566) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057856721) (lf 891820483057057800) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887797121270128132100) (lf 1008911880586788928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737953558569) (lf 8265042157312772997160) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 1107970729880502284) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 936838887815544852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966579343) (lf 11677319184) (lf 14966579343) (lf 14966579343)) (node (lf 12819226783) (lf 7822338317239982850094) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1130531060959739942) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 7674737338654227218470) (lf 3195173) (lf 3195173))) (node (node (lf 57727112224777) (lf 963864888726962220) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 1080969471202017344) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 1130531063778312272) (lf 68726792478797) (lf 68726792478797)) (lf 3490139))) (node (node (node (lf 872488965) (lf 864783498371137576) (lf 872488965) (lf 872488965)) (node (lf 1080969475564863656) (lf 7822284265248361283614) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1761367) (lf 85221680726024) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 9002650696090946486284) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 112163272900684) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548459) (lf 123156577386536) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 16844505108) (lf 8523603999) (lf 8523603999)) (node (lf 8523751521) (lf 11811618838) (lf 8523751521) (lf 8523751521))) (node (node (lf 1351843) (lf 1008918473160097808) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 105565196386356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 127555161251944) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 1044949474571255888) (lf 3457327) (lf 3457327))) (node (node (lf 11745452171) (lf 918839887569453120) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 138551351017536) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057627309) (lf 1071986464089030764) (lf 132507057627309) (lf 132507057627309)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 878297596391964716) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 1080950779504345118) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745097) (lf 127553751547912) (lf 1745097) (lf 1745097)) (node (lf 1103514964915290292) (lf 936826793187524622) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44531361882121) (lf 16107462768) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389140541) (lf 100067101294636) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 11812429846) (lf 827427) (lf 827427)) (node (lf 3482023) (lf 1108015258624950294) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565637) (lf 16912449552) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 105565330604086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 127553751547960) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 8560226106682844512324) (lf 3473729) (lf 3473729))) (node (node (lf 97318390243469) (lf 1008918477186793548) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 139651399532616) (lf 43435743043599) (lf 43435743043599)) (node (lf 110621361578709332567834670) (lf 936826793187459080) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3309943))) (node (node (node (lf 79791760605864921497911300) (lf 1135002774548742190) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633159703) (lf 7822230227550390878248) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 96767426265100) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 1044931880103510030) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044239291965458) (lf 86866653331472) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 96768030367780) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8560181053094384680996) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 1134993977985957918) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 9298239977124063477814) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 1130533261996294212) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 9076870070726705397868) (lf 3391821) (lf 3391821))) (node (node (lf 11142328850567594819598) (lf 16912711804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434513) (lf 14227767374) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 1044925280483049480) (lf 62129856946281) (lf 62129856946281)) (lf 89620802142238)))) (node (node (node (node (lf 1204357) (lf 756694358199435294) (lf 1204357) (lf 1204357)) (node (lf 132503030849709) (lf 95668115193886) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 139653010145376) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587536) (lf 1107993268392067080) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 112711552835717) (lf 1135012670153392192) (lf 112711552835717) (lf 112711552835717)) (node (lf 1405158271937331240) (lf 9371846801737359360040) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16980353181) (lf 1130494775464869902) (lf 16980353181) (lf 16980353181)) (node (lf 1139548160517701820) (lf 1044949469739221012) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15100797085) (lf 900819985864507408) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047702584) (lf 11677581358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1130534359494672422) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 114361021104184) (lf 3326245) (lf 3326245))) (node (node (lf 128104984289447) (lf 11678220334) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 116561118134336) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1130534362313244752) (lf 68726792233005) (lf 68726792233005)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 918826688060915747) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 105563719991326) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 90170355646472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415221) (lf 936845488912203788) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 81605370723237347941498886) (lf 1135019267223158860) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1564843) (lf 9298239969427482083368) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 107762541953044) (lf 17114587295) (lf 17114587295)) (node (lf 8389533761) (lf 135251742343190) (lf 8389533761) (lf 8389533761))) (node (node (lf 1351717) (lf 116553870327824) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 112162266251316) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 130853696135278) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 1044942872669356088) (lf 3424567) (lf 3424567))) (node (node (lf 24741897609229) (lf 12886179904) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 112163608428616) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 1108015258624950299) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162479))) (node (node (node (lf 2617434119) (lf 94568939372588) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319574692) (lf 9298122870339612098590) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761939) (lf 130852286480392) (lf 761939) (lf 761939)) (node (lf 69826975260727) (lf 792723703900438542) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (node (lf 12953559221) (lf 105564659515436) (lf 12953559221) (lf 12953559221)) (node (lf 876611) (lf 108862053597206) (lf 876611) (lf 876611)) (node (lf 3211529) (lf 7674593222366639472676) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 774706007795662878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 112162400469046) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731139051561) (lf 130852286480440) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195205) (lf 9076861041537218084932) (lf 3195205) (lf 3195205))) (node (node (lf 6936768500368374268044) (lf 1144026466008154188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100948774286038799349235726) (lf 1080976068271784012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 114354578161672) (lf 140203907735783) (lf 140203907735783)) (lf 3219847))) (node (node (node (lf 1138699) (lf 900827140072210486) (lf 1138699) (lf 1138699)) (node (lf 93696104703966975552176150) (lf 8855256902879259574312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 882790748511567884) (lf 1728667) (lf 1728667)) (node (lf 1112522164304265398) (lf 936826793187803150) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 1144001175226662928) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 810743595673223214) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 9002947946860493013028) (lf 3277077) (lf 3277077))) (node (node (lf 8486285992611741450374) (lf 918826693429919784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 8265042170506912530496) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 1130538759554515012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457359)) (node (node (lf 105015240155303) (lf 7084306415907579953182) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418129) (lf 15033172046) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 936839987327189000) (lf 62129856913489) (lf 62129856913489)) (lf 94568940011564)))) (node (node (node (node (lf 1204359) (lf 864780749256523806) (lf 1204359) (lf 1204359)) (node (lf 106114751766697) (lf 98966650126366) (lf 106114751766697) (lf 106114751766697)) (node (lf 8929188018558074372242) (lf 139654889193596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367650955440) (lf 1107994367903711240) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 918828891447050372) (lf 918844288233209928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499755) (lf 112161460944936) (lf 499755) (lf 499755)) (node (lf 6510338127) (lf 137998239203342) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443678942) (lf 96768163627030) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1581213) (lf 105558351282192) (lf 1581213) (lf 1581213)) (node (lf 565315) (lf 123156980039726) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 11812429880) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 135251742343224) (lf 3260711) (lf 3260711))) (node (node (lf 127554691580068) (lf 12080873524) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928551661581) (lf 9298122889031309770816) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 1130538760359821392) (lf 132507057873069) (lf 132507057873069)) (lf 3539297))) (node (node (node (lf 4630814725) (lf 954870334661230632) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 9371846796239801221150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650887) (lf 16845766664) (lf 16577650887) (lf 16577650887)) (node (lf 139104664576181) (lf 738668406630416398) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86871016292486) (lf 1597518) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466523) (lf 9372080988917983051816) (lf 1466523) (lf 1466523)) (node (lf 15101321425) (lf 138004279394324) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 936856480001851414) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 139646433083408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 131953475846196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 135251742646390) (lf 16577798375) (lf 16577798375)) (node (lf 3309881) (lf 1098987168514752568) (lf 3309881) (lf 3309881))) (node (node (lf 11068532865973856059428) (lf 1008916278163537992) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707800064226900869260) (lf 1144024264971239496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 1130537662861443182) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3375473))) (node (node (node (lf 13355835527) (lf 864786796906020910) (lf 13355835527) (lf 13355835527)) (node (lf 134153036538020) (lf 131951999451166) (lf 134153036538020) (lf 134153036538020)) (node (lf 1007711) (lf 698136016963354636) (lf 1007711) (lf 1007711)) (node (lf 13798732086116386390070) (lf 792724803412082702) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10182981059645083369476) (lf 1144052854756982908) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 9298059827641410191404) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 129752774836246) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1044931881579905060) (lf 3178765) (lf 3178765))) (node (node (lf 88858040197222780681601030) (lf 864778000343236638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 8855401025763917086774) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 138005084799032) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 9076734941847163109446) (lf 3342661) (lf 3342661))) (node (node (lf 8707709974640019669132) (lf 14228357204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 117661435084876) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 108856348950536) (lf 140203773452463) (lf 140203773452463)) (lf 3383707))) (node (node (node (lf 13624254603) (lf 13087719478) (lf 13624254603) (lf 13624254603)) (node (lf 104465887019174) (lf 864783492666884136) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810525) (lf 936833944040112140) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 7674737325460087685134) (lf 1024123) (lf 1024123))) (node (node (lf 1269899) (lf 954855485616750608) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 100067235512366) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 138000521805862) (lf 7852597349) (lf 7852597349)) (node (lf 3326231) (lf 936845490657034278) (lf 3326231) (lf 3326231))) (node (node (lf 31338833174565) (lf 1080956280015552552) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399365) (lf 918839882334961728) (lf 14027399365) (lf 14027399365)) (node (lf 16040960235) (lf 1130531063107223622) (lf 16040960235) (lf 16040960235)) (lf 3244369)) (node (node (lf 131403519221903) (lf 8264898036627138740254) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 16912449614) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 108863462883336) (lf 7584161873) (lf 7584161873)) (lf 100066498150454))))) (node (node (node (node (node (lf 90119) (lf 10940022862) (lf 90119) (lf 90119)) (node (lf 8781505959783715651750) (lf 8264916051025648255006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 138552693194836) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 114354578456584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887652990688889487364) (lf 105564055650368) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107989974220161190) (lf 7527172394363048755240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369933) (lf 1130533258238197772) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 91262015422484) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 900815587817930768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 8265006131814288850990) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1130512369261789222) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 1044926379994841126) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 900814493943660588) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9371864829330008408128) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1107994370387132486) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067))) (node (node (node (lf 1597579) (lf 1080953531370700830) (lf 1597579) (lf 1597579)) (node (lf 1080961229026328744) (lf 7379562407478526738462) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832804037) (lf 135250333098102) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 1108013059601661960) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603766799) (lf 1135017070347386952) (lf 25840603766799) (lf 25840603766799)) (node (lf 94905178124558540946620442) (lf 8855392010868080934952) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1062934733740933134) (lf 6376054815) (lf 6376054815)) (node (lf 8523849841) (lf 1062940778772611094) (lf 8523849841) (lf 8523849841))) (node (node (lf 303139) (lf 1080973869248479248) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 819754093462863924) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 138001998282822) (lf 7449944167) (lf 7449944167)) (node (lf 3440941) (lf 1044943977013116998) (lf 3440941) (lf 3440941))) (node (node (lf 11745468587) (lf 1080963976596946998) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 9371954901322555981888) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823917) (lf 1130537662458789992) (lf 132507057823917) (lf 132507057823917)) (lf 3211625))) (node (node (node (lf 1105927) (lf 1134999476013858856) (lf 1105927) (lf 1105927)) (node (lf 31339638464533) (lf 9371864810638310735902) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761481) (lf 138001997414408) (lf 1761481) (lf 1761481)) (node (lf 1135041812513980628) (lf 78069083848718) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9346855575561) (lf 1135030264486920288) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150015983770) (lf 9297969755648862617644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876645) (lf 138005219033108) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1071965570347876374) (lf 3285391) (lf 3285391))) (node (node (lf 125906229469349) (lf 16107044880) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 7896071254737473241142) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 138001997414456) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935))) (node (node (lf 95119232770189) (lf 112160655654988) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 9298239987019668127816) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 738668406630367240) (lf 62129856700463) (lf 62129856700463)) (lf 3211639))) (node (node (node (lf 40134926016521) (lf 1008901984982138926) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424767508503) (lf 7379481348182792060968) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1130493675819008012) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 882802293517877262) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 756691601501437968) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 11543363628) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 138005219033110) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 1098968476816965668) (lf 3244303) (lf 3244303))) (node (node (lf 96218610196615) (lf 1008893188419354654) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 9298167919530025418806) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 1044942876092203076) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293511) (lf 9076843033735778336848) (lf 3293511) (lf 3293511))) (node (node (lf 11142112669538808283150) (lf 15033663584) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535523123217) (lf 131955086458956) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144046262788341934) (lf 90163711868936) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1335312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 7895990176750040891422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429430984) (lf 139652339056726) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856689) (lf 936856480001851400) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95118293049483) (lf 1080969474624847936) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737953542185) (lf 8855337967672552390696) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 738675560569667598) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054703836) (lf 127555160834068) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999903581552459918) (lf 1144009971319816208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 112161863598126) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1062940781927301158) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 8560226090190170095654) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999369) (lf 11544002604) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 12885540928) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1062963871671484496) (lf 68727060930637) (lf 68727060930637)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 878307491728326696) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 7896071241543333707806) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 137998238859272) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 792723703766220812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43433863667727) (lf 1080976071694614604) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548443) (lf 9298167911833444024360) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 137999849668628) (lf 17114603743) (lf 17114603743)) (node (lf 8523751489) (lf 107763951239190) (lf 8523751489) (lf 8523751489))) (node (node (lf 1368227) (lf 1080976068271767568) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 8265042163909842763828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 138004279984232) (lf 7986864231) (lf 7986864231)) (node (lf 3506479) (lf 1108015262517346412) (lf 3506479) (lf 3506479))) (node (node (lf 15772016811) (lf 105563585888320) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323589) (lf 139650862661696) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 1130534364192292972) (lf 139104127590605) (lf 139104127590605)) (lf 3342697))) (node (node (node (lf 4764803079) (lf 878307491996762156) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337380) (lf 10603839518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843401) (lf 138004279394312) (lf 1843401) (lf 1843401)) (node (lf 1135041811574325428) (lf 1044913185855029262) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1225023080250851340) (lf 16107724912) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4094074925) (lf 7379562415175108132908) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 16845766678) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 792724804888477732) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 17046683664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 9298023804341949300790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 138004279394360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 9002947964452679057476) (lf 3506497) (lf 3506497))) (node (node (lf 130304007577765) (lf 1080976071224852556) (lf 130304007577765) (lf 130304007577765)) (node (lf 61029271330887) (lf 9372081006510169096264) (lf 61029271330887) (lf 61029271330887)) (node (lf 110620845065368920025317422) (lf 1044913185854963720) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342711))) (node (node (node (lf 9740205152082650513412) (lf 1144009973803499566) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93694038668630720082395158) (lf 7379517376979811090472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 138000521592844) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365782) (lf 1062946278613024782) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10256777044238822162438) (lf 1008893184392282128) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592287) (lf 131952938975276) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 90170355810340) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 8560226089090658467876) (lf 3522833) (lf 3522833))) (node (node (lf 127005875364007) (lf 1144001177240715294) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 9372026953419035902006) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 1130534361507938372) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457357) (lf 9076897092324469669996) (lf 3457357) (lf 3457357))) (node (node (lf 91277957943849737030778894) (lf 17046929534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388905489) (lf 14362001486) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211053) (lf 96768163627016) (lf 7584211053) (lf 7584211053)) (lf 107212988186654)))) (node (node (node (node (lf 1335429) (lf 774708756708950046) (lf 1335429) (lf 1335429)) (node (lf 106114751783081) (lf 9371729702649489375262) (lf 106114751783081) (lf 106114751783081)) (node (lf 16309199059) (lf 9372081019704308629600) (lf 16309199059) (lf 16309199059)) (node (lf 1085498367919587504) (lf 936857579513495560) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112711552966797) (lf 1135014321366990912) (lf 112711552966797) (lf 112711552966797)) (node (lf 1405158271937314856) (lf 918826688195428392) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9298167940976408625308) (lf 96767426281486) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 1108015258624950292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1581215) (lf 1080963973643681808) (lf 1581215) (lf 1581215)) (node (lf 12953575601) (lf 1144009971320078382) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 127555160834104) (lf 3162407) (lf 3162407))) (node (node (lf 128104984289445) (lf 918833290499686452) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 9298113881832055013440) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1098992668690514000) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 918841537642201128) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 9298023791147809767454) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 91269867290632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 936825693676175372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911371) (lf 1144026466477916236) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564827) (lf 9372026945722454507560) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 138001863180308) (lf 1843297) (lf 1843297)) (node (lf 8389402689) (lf 108856349229078) (lf 8389402689) (lf 8389402689))) (node (node (lf 29140078370853) (lf 123151745400848) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 117659824472116) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 138004682637422) (lf 7986798631) (lf 7986798631)) (node (lf 3178809) (lf 1098986069003108408) (lf 3178809) (lf 3178809))) (node (node (lf 33538124849165) (lf 1144019868938387520) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 9371864833728054919240) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 1108015261108060268) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3285391))) (node (node (node (lf 4764917767) (lf 107213927071788) (lf 4764917767) (lf 4764917767)) (node (lf 134153036538034) (lf 9371909846634584522782) (lf 134153036538034) (lf 134153036538034)) (node (lf 761931) (lf 138004682096648) (lf 761931) (lf 761931)) (node (lf 65428660084791) (lf 738668407972724750) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 115460667555987) (lf 16913031292) (lf 115460667555987) (lf 115460667555987)) (node (lf 12953559213) (lf 9371810775139363586092) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 138001997414422) (lf 942147) (lf 942147)) (node (lf 3260681) (lf 8560036937906308562980) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113556504708) (lf 783713207050420254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1008906378532208694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 138004682096696) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227973) (lf 8560226107782356140102) (lf 3227973) (lf 3227973))) (node (node (lf 8707709976289488486564) (lf 117658213859406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 13690847308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058031) (lf 127550328307720) (lf 132507192058031) (lf 132507192058031)) (lf 3375485))) (node (node (node (lf 1006739467) (lf 1008906383028650038) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730988573316399126) (lf 100066832859176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056395) (lf 1130511268005314572) (lf 2056395) (lf 2056395)) (node (lf 1144050110474928310) (lf 1044913185855307790) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1286299) (lf 900812289282998288) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 98967723868206) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162391) (lf 9076734923155465437220) (lf 3162391) (lf 3162391))) (node (node (lf 8486322021408760414342) (lf 92369446354984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 109964048269376) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110232232) (lf 936857584546742342) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539279)) (node (node (lf 97318524477583) (lf 7379454321087469649950) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 1135030259721961550) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211025) (lf 1044926379994693640) (lf 7584211025) (lf 7584211025)) (lf 95668451639342)))) (node (node (node (node (lf 1335431) (lf 878307491057238046) (lf 1335431) (lf 1335431)) (node (lf 132503030833321) (lf 7896026205547059920926) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 85221547401228) (lf 1744981) (lf 1744981)) (node (lf 1085497268139327664) (lf 1044949469739221000) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 918828892453707914) (lf 109962102161480) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 516147) (lf 9298077839840896450600) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 1130511268139532302) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678910) (lf 882796790993436694) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1843357) (lf 1008911876090232848) (lf 1843357) (lf 1843357)) (node (lf 581699) (lf 9371954891426951331886) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 16845766712) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 891820490170613828) (lf 3309863) (lf 3309863))) (node (node (lf 127555161366694) (lf 864791194482769974) (lf 127555161366694) (lf 127555161366694)) (node (lf 100344827885064449117683724) (lf 9371909865326282195008) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 1062977065811017832) (lf 139104127639757) (lf 139104127639757)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 1008898686447255592) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 7822338308443889827870) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 10402332680) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 96766552866830) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95667109314694) (lf 138549404860494) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056371) (lf 7084333445201925619756) (lf 2056371) (lf 2056371)) (node (lf 1843421) (lf 129752774836244) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 1044942872669356054) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 14362001424) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 138550545711156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 138005219508342) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 1044949469739221048) (lf 3359035) (lf 3359035))) (node (node (lf 11068532857727317475340) (lf 1080973872201597000) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 8855446071655795523656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 1108016360619688046) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 878307492130979886) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 138549069316126) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 1130481581190922252) (lf 680011) (lf 680011)) (node (lf 13798732086116386258998) (lf 747675607227482126) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1243039680132456452) (lf 1144052856904466556) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 12685058205) (lf 9371846803936382615596) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 138004547862550) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 1062946280089419812) (lf 3195149) (lf 3195149))) (node (node (lf 88859811084653856798556166) (lf 900806797362266142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 9298122883533751631926) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960348811304) (lf 138005219033144) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162439) (lf 9003056051943247773766) (lf 3162439) (lf 3162439))) (node (node (lf 8707709976289488437388) (lf 1135023664799907924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 9371909871923351961676) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788374758) (lf 114354578178056) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3211649))) (node (node (node (lf 11476787339) (lf 1135007172595253302) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161190) (lf 8265006128515753967656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 1130517865075179532) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 8560226076996030562318) (lf 1040507) (lf 1040507))) (node (node (lf 12684861581) (lf 11274616848) (lf 12684861581) (lf 12684861581)) (node (lf 12953575607) (lf 7379562416274619760686) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 91269867438118) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 1044931881714122790) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 11275567144) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 7822338327135587500096) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1062958374113345606) (lf 15906726091) (lf 15906726091)) (lf 3375445)) (node (node (lf 131403384971431) (lf 6420241643651337650206) (lf 131403384971431) (lf 131403384971431)) (node (lf 101553901283135817486237712) (lf 17046683726) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 114361021104136) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 105564056289344))))) (node (node (node (node (node (lf 155655) (lf 123156242333792) (lf 155655) (lf 155655)) (node (lf 8781442908838841073806) (lf 94568603549726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329734856) (lf 123159664394326) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192074417) (lf 127550328602632) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9887797105876965343236) (lf 107215269249088) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737953558581) (lf 900812289685913640) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 11811340308) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 1008901980485435408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 105564793733166) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1130517866820010022) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 1098969576328593446) (lf 3522847) (lf 3522847))) (node (node (lf 31338833158153) (lf 918828892453175340) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 963875879145553984) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1130538759688732742) (lf 1941613) (lf 1941613)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 1134996726899245086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1080969475564880044) (lf 7527136360068471586846) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443416773) (lf 85221546491912) (lf 16443416773) (lf 16443416773)) (node (lf 16443662515) (lf 1108015258624950280) (lf 16443662515) (lf 16443662515))) (node (node (lf 43432789811215) (lf 1144024269602144328) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564861) (lf 9298113868637915480104) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1130533258372415502) (lf 8523604047) (lf 8523604047)) (node (lf 8523849825) (lf 1071947978161569814) (lf 8523849825) (lf 8523849825))) (node (node (lf 319523) (lf 112155421147152) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 7896026217641687826484) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 114361021718608) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 1062958375522631750) (lf 3457325) (lf 3457325))) (node (node (lf 11611234443) (lf 12215091254) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 131954281152576) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 1108013062084804712) (lf 139104396091597) (lf 139104396091597)) (lf 3228009))) (node (node (node (lf 1006706695) (lf 1144006675268616232) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864357) (lf 963857187447881758) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101239497) (lf 114359611817992) (lf 15101239497) (lf 15101239497)) (node (lf 1135041812513980596) (lf 882783596853772302) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 44531361898509) (lf 1144037461594194016) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575925) (lf 7084369473998944649260) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 91269867290646) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1107994367903711254) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 1135039055815114768) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 8265006136212335362102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 114359611818040) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 9002902928456405270596) (lf 3375425) (lf 3375425))) (node (node (lf 130303739125901) (lf 954875281658249292) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806735) (lf 9372026963314640552008) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 96766552817672) (lf 69826438324303) (lf 69826438324303)) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 1080959579020197934) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239992635415) (lf 783718699374067752) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 747682759690207244) (lf 2056413) (lf 2056413)) (node (lf 140204310323415) (lf 891809492772634638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256632915856606773254) (lf 864777994168942608) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 7674728330355460833316) (lf 3375377) (lf 3375377))) (node (node (lf 127005338443943) (lf 1080950782457413662) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 9371954895824997842998) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 1130531062973005892) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342663) (lf 9076861048134287851600) (lf 3342663) (lf 3342663))) (node (node (lf 11142328842320922066958) (lf 1144037461124431968) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192783) (lf 138552156323916) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983726) (lf 891802890870751240) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1597456)))) (node (node (node (node (lf 1106053) (lf 138549405122684) (lf 1106053) (lf 1106053)) (node (lf 97318524526761) (lf 8264925058224903012382) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898653896) (lf 131956428636256) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057660081) (lf 1044942872669356040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95118293049477) (lf 12886237248) (lf 95118293049477) (lf 95118293049477)) (node (lf 11511056563710617616424) (lf 109962437656616) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980353229) (lf 1130493675953225742) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 936857579513495572) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302685) (lf 98961281417232) (lf 1302685) (lf 1302685)) (node (lf 17114325151) (lf 1008901980485697582) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1130533259983028262) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 9076861025044543668262) (lf 3260709) (lf 3260709))) (node (node (lf 97318121824421) (lf 1135001674567352364) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053954476615417994) (lf 8265096213702441074752) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 1130533262801600592) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 900812295390167080) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 16844488712) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 792724803277864972) (lf 2007157) (lf 2007157))) (node (node (lf 81604190059559036492267526) (lf 1080976073842098252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 2056381) (lf 9371954888128416448552) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 11812429844) (lf 17114587351) (lf 17114587351)) (node (lf 8523620417) (lf 108863462883350) (lf 8523620417) (lf 8523620417))) (node (node (lf 1400995) (lf 13690830864) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 109963242962996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 129754184507500) (lf 7449927751) (lf 7449927751)) (node (lf 3522863) (lf 891820483057057848) (lf 3522863) (lf 3522863))) (node (node (lf 8633859947400709554314) (lf 954868684588482624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 918844280381472840) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 1099008061853302892) (lf 139104127590573) (lf 139104127590573)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 918828892922937388) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 1144001175227056158) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159665344712) (lf 129752774836232) (lf 123159665344712) (lf 123159665344712)) (node (lf 2023543) (lf 1071934784021905422) (lf 2023543) (lf 2023543))) (node (node (lf 1225023080250851336) (lf 1135039058432458864) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8389107765) (lf 7896071249239915102252) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 16844783638) (lf 843843) (lf 843843)) (node (lf 3383707) (lf 747687701855387684) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855906) (lf 1144052852273938448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789314) (lf 7896107283534492270646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 129752774836280) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 9076734940747651481668) (lf 3547567) (lf 3547567))) (node (node (lf 130304007577741) (lf 13691486284) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 954875276826361932) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735787) (lf 1098956382188716040) (lf 140203907735787) (lf 140203907735787)) (lf 3449251))) (node (node (node (lf 9740205152083120300038) (lf 1144013272338382900) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93696104730989123407855654) (lf 7527091329569755938856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 85221546852364) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365750) (lf 1071953477867782158) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10256777044239291965446) (lf 1080950779503951888) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523358271) (lf 138550008840236) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 137999715598372) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 8707800041680603316260) (lf 3195157) (lf 3195157))) (node (node (lf 6715398561535624495238) (lf 774711505353801768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455614661) (lf 138550679928886) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461608) (lf 1130537660042870852) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359055)) (node (node (lf 97318524510375) (lf 6346436652957855711262) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 1144031961552699470) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 91263223513096) (lf 62129856946257) (lf 62129856946257)) (lf 92369916756008)))) (node (node (node (node (lf 1597573) (lf 783715955963707422) (lf 1597573) (lf 1597573)) (node (lf 132503030849705) (lf 7084360459103108497438) (lf 132503030849705) (lf 132503030849705)) (node (lf 16309215443) (lf 138554572243056) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 1044943972181000200) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 774704907278172292) (lf 1144019869408149568) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 516157) (lf 7822338313941447966760) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 96766553710606) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 891802890870751254) (lf 2089087) (lf 2089087))) (node (node (lf 1843359) (lf 12214255632) (lf 1843359) (lf 1843359)) (node (lf 12953559217) (lf 116559910174766) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 1107976778201088038) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 129754184122424) (lf 3211559) (lf 3211559))) (node (node (lf 96768366002340) (lf 98966516121652) (lf 96768366002340) (lf 96768366002340)) (node (lf 44535388872717) (lf 9371900858127027437632) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 1130537660848177232) (lf 139104396091627) (lf 139104396091627)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 92369916117032) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 9371810767442782191646) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 137999849668616) (lf 14430134471) (lf 14430134471)) (node (lf 13724904574675183108148) (lf 7674737324360576057356) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938911367) (lf 1144026468625399884) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056383) (lf 138549740404776) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 138001997414420) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 7584096321) (lf 134148203675670) (lf 7584096321) (lf 7584096321))) (node (node (lf 88253503491431971867082756) (lf 131948912164880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 123157382692916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 134152231018612) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 936857579513495608) (lf 3211577) (lf 3211577))) (node (node (lf 59926403915789) (lf 109961632399432) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 1080973869248528456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 1108015258960576620) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309935))) (node (node (node (lf 4765048839) (lf 11544059948) (lf 4765048839) (lf 4765048839)) (node (lf 134152566751396) (lf 123155906297886) (lf 134152566751396) (lf 134152566751396)) (node (lf 778323) (lf 138005084798984) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 7674584203072756809742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243022085866012676) (lf 17046986878) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953559197) (lf 900814488709169196) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 127553751547926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 96768029556772) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 810734804814692382) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1080963973643878454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 134148203675675) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260741) (lf 8707800060372300988486) (lf 3260741) (lf 3260741))) (node (node (lf 8707655931444491223180) (lf 123155772080206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 1135019264605536332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 91262015422472) (lf 140203907735727) (lf 140203907735727)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 1080963977066709046) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 9371765736944066543656) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 891797947766325260) (lf 1663131) (lf 1663131)) (node (lf 9372058511608756486326) (lf 1107963581578018830) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 918826688060915728) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 7084369475098456277038) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 9076861023945032040484) (lf 3277079) (lf 3277079))) (node (node (lf 8486322024707295297670) (lf 963862689703706664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 9298059838636526469184) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992018976014504) (lf 1130517868967493702) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3178833)) (node (node (lf 131403519221927) (lf 756691604051656734) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750363153) (lf 1144037459110920270) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194665) (lf 11811618824) (lf 7584194665) (lf 7584194665)) (lf 107214061928494)))) (node (node (node (node (lf 1597575) (lf 89620801503262) (lf 1597575) (lf 1597575)) (node (lf 132504104607917) (lf 8264961087021922041886) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 11812429947) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 1098992666072973320) (lf 1990771) (lf 1990771))) (node (node (lf 7527046286980775231620) (lf 109964249645128) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516139) (lf 9371864816135868874792) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 936833944174329870) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443547838) (lf 891803990382395414) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15101075613) (lf 1080969471201902608) (lf 15101075613) (lf 15101075613)) (node (lf 1614019) (lf 131953073193006) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 107763951951940) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 936856486444400708) (lf 3326247) (lf 3326247))) (node (node (lf 127555161366692) (lf 900819991501799478) (lf 127555161366692) (lf 127555161366692)) (node (lf 100344827939109294114947084) (lf 8855446067257749012544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 1080956277062172707) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579237) (lf 8265060166213724373022) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150857) (lf 16844783624) (lf 14430150857) (lf 14430150857)) (node (lf 139104664461493) (lf 1098956382188765198) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95668115988618) (lf 15033720928) (lf 95668115988618) (lf 95668115988618)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 138004547862548) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 936857579513495574) (lf 3195139) (lf 3195139))) (node (node (lf 95119098552453) (lf 1080987063388209168) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 139650057355316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 107762541953080) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 1099005860212703288) (lf 3391803) (lf 3391803))) (node (node (lf 11068532865973856059404) (lf 13423050824) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 123158724870216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1130538762373087342) (lf 1957999) (lf 1957999)) (lf 3178869))) (node (node (node (lf 108862792384647) (lf 918829992434565166) (lf 108862792384647) (lf 108862792384647)) (node (lf 31339772796967) (lf 139648580960286) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608356753915930) (lf 85221546557452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798700558169410289718) (lf 7674593210272011567118) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650327059) (lf 109961632350224) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091061) (lf 8265060173910305767468) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 130852286480406) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 1098975077108449316) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 918821195871780894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 9371909859828724056118) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960214593576) (lf 1130512371275055172) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211591) (lf 9076843028238220197958) (lf 3211591) (lf 3211591))) (node (node (lf 1433647) (lf 1080981568782991446) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 8855446073854818779212) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762366017710) (lf 127550328324104) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 92369915805712))) (node (node (node (lf 13624270987) (lf 1144014371850010678) (lf 13624270987) (lf 13624270987)) (node (lf 135252682399922) (lf 105564391079976) (lf 135252682399922) (lf 135252682399922)) (node (lf 6510321741) (lf 1044920335097200652) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 9002947934765865107470) (lf 2072827) (lf 2072827))) (node (node (lf 990895282651873420) (lf 1008900880973791248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 7527136368864564609070) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 137999849816102) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 1062946280223637542) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241189) (lf 1144006674798854184) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012101) (lf 7896125303430559924288) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059)) (lf 3424597)) (node (node (lf 131403384971407) (lf 6641602572536254922782) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556937) (lf 117661971955796) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 127555160834056) (lf 132507192107241) (lf 132507192107241)) (lf 107215269888064))))))
set_option maxRecDepth 524288 in
private def p28235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13402380d903760bcc17882e905ea0b9c3798a2513e628242188a01041e1eea218c2f105e60ba45048a250102020c513896d0ee2256c24880f5086225ac517496d85e60ba44ad8a27092203d42188a2f05e22824756896b842e28c43588a3505ca03fa4b3c1f51c8d259634081770a8a1524351495f9d5e3a6c3bec54b06a51bce4af87bb0efa1bca4afc10f13511df63be8a368bfb04b40bb41bb83760bcc17882e7022a17f44fe89f10fbb0b5410d83188bfb06ec08a82f30bfa0b9c756811905e617f43b88a028f773ab43b8ceb106de3aba0ddc08305e60bc408a81bb02360bcc4a8895d12be085475687711cd20dbc73347719d6210041d6837d06de259c0ce8f251e4e08042f58f28852f0f5c2df86a081b30bcc174829701b210c608b811d12b5036617482f3052e036421846f180920134758811386ea3aba06cc0d9052e044c17982e90196020402680470ee228bc0918a010de203d41708a2b091a03fa3b8c29702260bc417480cb00c601340238771160a2bf4378844b16051dc606c829702260bcc17482f505ce032c03080630092012c02680470ee21eec72184b30d023a6c10086a08f772e945bc86f108962e5a3b8c77d0ee11e063ed87908efb12cc34080f70d4207ec086477195aa083c54140d9852e044c17982f105d20bd406580630106011c026877101b228da3b8ca2f144a1bc42258a2a81b30364379c10f132103663b88049009a011c00580070002043c4d886f106561d5c36286f301b23a1a3b8c4b301ee0b9c024804b009a011c00580070002043c4d886f106561d5c36286f301b204340fa8e84852f048414b476f834a082214bc047009a01840658113052d1bc624d847d07a61b3e3b786cf0f2212da14bc2f3052e045408d89608d730c841ab429785e60bc435c81150376126c1e9876f0d9e1e4417982e70236254410a8297090212da35cc11b022a25922fec211042a27ba1c9c3210a960d5a089c11305e60ba41c984319452043c4d6439382260bcc17882e700c20e4c4fb811112e90e4e0dd821506320b5c08a8960852f0c6416b82d9022a25aa139c12d0a9605da0ddc11b022a255208cc2d50631044e35c84310726116417982f105d20bd417380cb00c2018c024804b009a011c005800500020a5c3ee8681139612b435082730b7e0f5c3b786cf0f76046408981bb01161b7c3618755065a13f428185fc8377163c0dd41198bae2bfc08c8a0a822727340898a40852f1ae4218839308b211541c2832705e60ba417a82e705420a5c065806301020134023800b000a00047d886810de2022c36f86c30eaa0cb428185070d161f54367876f07ae16fc4b646f18102018c17a82e905e60c9c1c284311f621a0435c845905ce032c03080490096013402386f1095a121c3508273077e16fc2c383d71f3e06ea378c08100c60bd417482f3064e0e142188fb10d021ae422c82e701960184024804b009a011c3c086a104e616fc1eb876f0d9e06ec2c3858f13c506ee3ea872108aa0a8414f82970de206ec123868a8de31df4390839308ba115414f82970016001c00280011f4a06ec04586df0d861bc43aa80d7065a0cac28384208d7310c41c982f305d21ae44e589cf0226290a35cc081064e0e1421886b90b0e1dc24b6c6a1095a1e062598a2f02362592218c96d08b2011c065804d08aa12dc3c886cf0ede0f5c2df804908ba1e042188393070a020435882f305d20b9c4da8681141926d619382f305d20bd403189b5022a28ec2228a549f671f1c36f496d88b2011c065804d08aa12dc3c886cf0ede0f5c3c0896c9f3b14947cd496d8b7e01844b649f98de6036a4b6c049009a0bcc17482f513f225b251bcf9d146d278e1dd83bf092226ec20089e29f632e9424383b907fe2de44e1811114752e9652c811517493e7e3ed876e948b1ed437947b18f8e1ec24e9c6230c89272e4e58b81022228fa3eecbe3148a044c4e946b987260bcc17482f5053e0a5c065806100c60124026804700160014000896d1f3e1b3c39086b90fba1b0436e875301160cb428581ba9f3f11647cf4faf89120b7c7d6c67f0d253eae3e987529f53152c0ba4a0d941a1a827cfc76f0f0227e42df83d6941b12bc2598a0c97530f5c5c2c6cb0ee51c8e3eb8722936b2de44da8b851752124420083b894a71b243c14771877e3e8424889ea84e71a04173829d0d3e1a8432785bf04e60f5c39987cf0ee12836516811b12c525b67cf8a37023625b24fcc45d08b20bcc17882e905ce1a0434e86a10c9e12bc2598435145a294c4fc8a0d05b23e9e10a83189f4b002c00480010a160cb409d8fa38eb21e3c3884fa1891e0efa7cfc1151f3b043c4da469d8d021a727cdc00b000213f4196855b1f331d4c3e987a49f2f03dc07d80ba9f2b069410245778a7615b22bac57509b215da7c9c4d909b617727c8c5410cdd3e3e15c820c9f1b04bc09882c49f1706940ec4f89855608127c3c6cb0dd603327c2c13d05b6074a398c7d70e613e0e191832508f13e061188f7f834a0b6c1624f7d8a360cf27bdc7090e5f1f4438a45e5810203322f1c5e309c6179205fc0bf00320302366c6cd0e5d3de635e879d09ad1cae3de872a8e531f6c3944f778e8e3dd63ed86fc8e0b1e643824f7381e6127c17681049ee33dc45f283db17f13dc61f383ef17a93dbe2c282bf08f1) (q (ReplayFast.packedGroup 6 0x26162348477077125fe092813892f31a0c4bc497b863613f41b3832c92f3189423c4037848a13fc01b813a92ef049c029826102ba1cd614887150fa21cd2350c6410d2112c6258810c814312cc18786a0813b027400880a092e30fc4066496d8d0212bc335869e92d703cc17b80ad020d259e31e863909e91a4e3408303095a1a7c2a082d909121a4c2bd86c0874312b44ae439d873a11541d0495d8d020c0c35047398866294c38046fd891e1a4a360c67f0d221a4c311851509e91afe00686c10d7d1b16186810a82df144419b40c18a2606442b840638d322a4a005c4ff02710026030804901820134022804b1d3e3abc0238e4903ea1dcc760812d00163b142a28173031e3a5c27f80010012032c75f86090bc215ec76181b702721c2c36087a500c617dc2af400b80920304026804500963a7c75780471c9207d43b98ec10a4a16fc0968061001605cc0b785491d8e1a6455c81f986121a72005c04901820134022804b1d3e3abc0238e4903ea1dcc76080cb1d7e002c0308063001200040c78e971d6a13fc2ad87a50f521b04362870b0e7204e414981b1036e0c44113860f1d85030606580490096011419080c11d42152c1ab84450dbd04262a1895c8183012c37e8049008a011c72081f9018204244b341f980961bf402480471c823a6c0fc896792ce011419082830a8e10ec1ab49678016018c1ba8b5092bf18242f146fd808a1bf24aec3750dbd1eee30883770ae91ece21d83548f3b0b940914781896a048a3b9c12d0a7e064c0b947598cbe131c2ad4713804202ea365c23905891b1e118827c8d87117439b46a384923bca2e5c1b1044d06ee4e7817781062632085c6810d45022e3da873880170974065806100c60124025804d008e011400480010116002c75f8e491d723abc74f81f5025a05dc0b784d909c6148c29f818f1d823a5c27f855b0f4a1b043858139036206dc3638ec280170974024804b008e01140058eb11d4206ec139400b86420974024804b008e01142e58e9d198e3a6c7208cc906de0d4425f86df09b2150c2a38ea71d521b0c752800b018202f4085801100fe1b2a005c04b009201142018ea300c2018c0ef800a8b97012402380450a9609cc2e589671d591b6e18f812b0082009a365c33d082611e2363c3ad0c1e16da25fc4bf0756101a361c3ad0c1e102235ec7d30ddd172e1b786de8977147c020833a801714b4005800909f217ac2bc855b0f461af43ce87b309ae194c2e5438d8f1e1d62045c08b04ba032c024804b009a01141c68ebf04e63a821c6c08b04ba018403180490096013402284bb1d5e3a7c096817702de151429f818f1d8a3b041c68e9689770974045806100c601240258047008a09cc7208403017e3a8c08b83750dbe101c29183911f3511763e9870a88070ddc1ffc53d0dbd0e3629284fd001200047ce855b01061eb409c81ef8d8e1c4a06cc1f303de0b12045c08b01960124025804703761eea045c08b00c2018c024804b009a011c022838d07fe036420486df0c1e085c2a58ea507362a1206cc047009a012c02480d887ff39240fa8e9e871b0124025804d008a25aa089c07f0175022e06580490096011c045811303763ac214bc32106a106ee72581f51d41044e08b810f00c2018c024804b009a0114089840d0d86085c4b841138092012c0268047022603663c081f506ea3922045c1bb064e03640658063010201240268047008a022c0d8838d023a121c36d840307fe12ec4de89a912ba26dc079810309521ab438189c30d960a5a1c6c32704ba012c0268047008a048c248896d08ba0ee41c680bb1cf6397c2a5812d0ee605d222ec12309220c9c030806300920134023895f081a183c10b83bf151629e454389f5070a3dcc24d845c92bf0124025804d080208ac3b9878186ea3a7a3b9c39100c2018c024804703ee07d40c98e4d1f3a393a36fc32106a5022e065806100c6022c08e896d089a25c410789848db70ee41c680bb1c951b0e757832112bd13162a58204852f1dcc340830d052d022e1c881bb04ba032c03080630102002c0028001024603d4248808b0db61b7c35e86c30f661d5419684c3098a13f4285878105c203fa4b6c049009601340228eb112d73abc74d81130efb0c843be4781824612440ef804900960134023804512d63ac43c08113159a2b6456b840d14063dcc24d85e90e06172c5d4496b82461244193896d07720e3405d8e7b1cbe04b42a5896b02e925b64b68a61042e10324b6c401045625ac7518377032a3b424b5c1f5031e064c72c478181ea012475880ff05ca044c3c047bb80923ac23c0cad90d4e2b6a3b8cf9719291bf6190854b06ea0d4a378c2ff06311b263c086fc88bb0f4c21acb850e050f5e17f81188377045406c80cb00c2018c1eb8047009a01240dd82ff0242046c37889bb0d4e0c6416c89c087af0bfc024804d008e048408d86f1138625744dd80f30206127c38087030d921b2c3c18773136e1a041e983d708ba16fc350869d095e193c21a89b88de30134023804903761bc2379c455096d044e024804d022510c625782f58d021a820ddc215043206ec090811b12f21aac4bd41bb842a0bfc090811b12a225e44bf80f3093e040c34087010e0625d436486cb0f061dcc1e983d708ba16fc34e86a10c9e12bc21a897681b3032c03080630092) (ReplayFast.packedGroup 6 0xc7c01f8fcc8693132426384c3085e3a9413287650f96197a030c0611fae3ba40308ed9009a1eda030cee91db23b847b9804d00c2132c261806d0ea61b6476987450ee61d9c1a44753809a01b436b878f0e3a3ef40af4071824e01c232ccf731c9914b62bc859480c31d4c7eb875300c205e429f8ed91f623bc43db8fdd1dce0c6c19083790f663a5c1aa85731dea3bcc215850d0a5a188477785790d32228c32c47b79f623bc429f812d02f205cc0ef8ee91fbe3f2c1a4852f0f6e3bba7f3c0491d311d4e3a98fc51dd13f960fa87729fc7139c27480269f770c741358ea51f863ca679487648ea71d4c77a804d1f761d763ae87d10da23dcc7eac04d00d93eee18e8fba9fa30c84286803f06e63f361da833a9f9301240364fb58a223f423a9cfb50ea63b4c7b9804b1dc239347e18fbd84c23a623a9c7531f6b3ba43d9c3210a760de43d94753825a14ec0268fbf02e61d4c4e1cf7300d91d4e02686d90e8a1d9c76c83499f623f2c778852f13e509e6776875304f23f5c13c817909ee14fc2b785731dc23b64306837906923bba4dac7150fa21b4400045018c4e0b1213ccfc50a0109de13b827905891406774804d0a0214fc29d8ed31dea3dcc7e6806a8a033ba42808ef5009a13244e145018a023ba2330c5ff1f9d1406026850109ee3dcc03586d90dae1d143c787670e3a19847698fb90c463bcc2838ee71f6a26d2330c4f71f91140677785031dce0c7c280853d0cc114062648ee9009a140429d8ef513873dcc4e1806a8a033bbc2818ee70a023bcc27b84c90986013418f8f7306fe109c035833d02de1b6400a803f0e8a1d9c1a5842b089e121c1de838b1d6a3ef23a9ceed1faa1d4a7f0c3730ae13f663a287cc9fab3f547ec8fde8f3f1f4c3cf84d68f971e3c3e54fdf8a1a05e47da856e82eb04b40ba4fdd8a7a0dcc28885729fb719740344fd59f8a3f527ecc53f1faf3b4c0c08ee08f6f15e43db4fd59dde0d247704fd380ee02f21a4cee9009a0c740bc81811da63b64096853f02e63ec47e581df1de215e429783490f6f1d943c787b70bda17323a9ceed1f8a1d4a505c127009601c629a8a0a80df15ec2db400180de00040384fd186e615b27e0c31b00620cba3a9c7531f823b4a7e7c57b0bc13f3677086d704c61e3c38e8fc29f833f047704fc78bfe14e42f04fc19dd214dc0268fb71d31270e36c87450ece3eea3a9cee11dda14fc09689c31f823ba40268f7300d61b5c3c7873b0db21d143b386d30fa61d4c18e8fbd1ee61434148823d1f8e3bcc1248e8a9f8f188c7e34fc184ba3f027e4cfb51f7e15ba7dac60d1db1270e7768fc51f6919861b983528cbb270c3a944cd8cc2133432e4fc58a7a0c841bc83529f6b3bbc7748eed009a3dcc03586d70f1e1c747da825d1f863b4c7e2804d1dda3dcc03586d70f1e1c747da825d1f863b4c29f812d137a3f240b98ed91f973ec40fa8ef107a2395a7e4cfbf1dd93f1e325841d084e3f1a7e1c1270a6e057a7dac04d1ee601ac36c87450ece0c7474c8ea51dea3f0c7da8ed29f8f0cbc7734fc58a5e3bc47d88ed89f8714fc0968fc182ea3efe0c98ed89f7b3bd47ddcea51d313ed67da8ed89f6f049c130815f1f6e1c527dac53b0a6e049c18e86d30db21b5c7da87d30e8a1e3c303879f0ece1c747788fb90af2187c26b4fb9863a049c29b815f0696097421586729f6b14dc093831d0da61b6436b87d30e8a1e3c3cf87670e3a0d2c0ae842b03be3ed43394fb78fa21b440374fb589d6187c2f084d70af23bc27d8c1f70ee53ea611e82909f4b06347704ea99d521c7a724c26104921cd47244f9d801e007c28d842706793e6e3ae87d11efb1b440364f73805a3a2a794c78f0e393c9e27c855a9da313ac2f34ec793521e8a762c24901b53b0e11e864a8efb01743be4eb58c46146c27a47639d4a1d8c0764eb1863e3df2757c04901da000c0364ead84d63922754c7450f5a155a753c35906e2156c27e8ee68ec72e5c3b14ea58a6610bc1a54ea396a20134750c7ab1d3b01b4141c78f0dad0a0614082b105053a5e2878572806f049401b4e878c8a08d42de4e49824e3922742c12704c6060c0af89c10ab91c6638c86e58f8e1b92727c12703020574726c9cd00d93926295805302bd391e190834e9753049c069826102be2e96076871b172f1ed437b425b80b60d4a12bc25b0552095a5bcc05d1f511f1621d834e8cb3135c32c879f0fa61f12557c37d0a2215b2556caad0d6a1abc55d4aad955a1aa4557464d88ce1184184869e8c9304ac01e814c8b7b193426e86488b7316f426d85b88e4f1ef43934b518a52156a57ec1a303d12b6e28f815495af01dc04b4ad58c46191a566c30504f52a0e279802694a70fac1fd83f317a129063a287ac8273049401981b7027128ee03b80b8946f01dc04d46758c46192a338c67109ca19d251ac0bd034e01dc0ed47338f9e1cca518c1d503ba069c04c4a2b80ee0262512c0fb01ea026220ac4150c59283603b80ba937b01344de4a0b84c6057a501c01d09e927f629b89f3863a0d224f8c31d00ae0d2a4f7c2310589278e096854509e9273639786d0939701ac385c70b13871f4c36949c18e5e1e8a4dec31d069201ac4dcc75d0fa21b42389c01b0e251dfe3e7877e936f13d4341862908f126d61bf856c936314e42b7432d86360cb24d4c7d10eb9))) (q (q (ReplayFast.packedGroup 6 0x1e5e3428f6e8df30c7c37c475384c61d4a3c7c31f1d691e3602b8fba8f130c74752474f80ae1eda005c12500151a8633f86a08d271a4c1d0410381e6040a083c0f3020d1a2e33d868a826f049409b413b824a04ea195c31b06550416079810482c3049c0b0415b824e056a1a5c31d06950576093815c868f0c741a3434d863a0d32383c74f0e0d1bb63a786ec8e8b1e643cb46d98e8a1b623b2c78f0ec91db63de876c8dd71ef437546bb8fae1aea3b5c7d70ed51d063ed87408f0b1ed43e4477b8f8e1dea36ec7d30db900363e8800c89af1e8426b445f8f1a117a3a1c78908bd1d063c2845e854b1d0c152473f8e820a9235dc73f0549003635d800c93f314dc02b83c513e5270e2a18e46938301444fc496d80ae3f0a12dc32104b525ae0958ada882b1a0c20a41398a0a04e2451c05713f912c607b84b08dfb19fc37e47cf895225aa01bc189006d05be18f816e818314fc06040d581f20352316c6830c5906be09781ae8d371a0434d469f8d021a7a0b9c12d02e505c60968170871f0c8c1c740ff81ea03fa0aac12b02a9054e0958152829f04ac0a741518256054219cc31f06710cfe18f833e8b0b1a142c246918cfe1a42347c67f0d1d1a3633f868c86ab0c841aa423b826208ea20dc32508350536095814c821b03dc08646958cfe1a5219dc31f06750cde18f83368f9b01647f247c5861225b2050c681014109ce02e827289770c7c25d46f9875e0cea0eec2b9056609f20afc52b024e1be40af41d783ae0aac0ee478b8bd6155239dc45f054a1cec3c54351864210ac1a847af8a861b7a264c51709911e0e1828f808e771e643a1471f8e8a1c7a265c18309951cd64e085588e2b060c724443388be1c5421946fb830601c437cc9c10ab50a4e76385588007000c6f48fa51bd23f9c14946f78be2155a266c5470f890d5e02e86de85273b846f48e8b06ae000c1b28ee91d32034c39a842b08763bd4293826501da1bdc37d86f90f6a1d143c787a90f9a1cec266865f0526131c35685568e6b0d5c1ac80031bd20d947748ee11d160dac7738e990e6a0c7c2a783550a96066c3c1475d806201b23acc10102450d5e6f480030eba0d5c215843b1dea3a6477082650f5e149c3ac47b9883e0cbe18d832e8f5b17c42ac435786ae3f9c6f443579dc20d5c4e18de886af37a47f383568daf049c0af43578dae1e3c38e86d90e8a1eb43ae832100063a642658ed300ba152c1ab83551dea149c75344cb824e14ac265435786ae1d767748ee10eba3b4c74c8de9009a228a3aecde9009a000c294831d0eba3a643dc87cf1dea10bc55447cf8f7237a40268ed90f9e1d1436c89c28f9f152409680030a521d9c3d687cf02e6016472b89f91de23c9c2ae8eef0bd23f3a3dccde9009a000c294831d0f721d76215875d06952906062806a8f7337a402687b913851f3e0fa81f71cae27e477847b99bd23b8474c80030a9e066c026831d0db21b5c3a2878f0ece1eb439d8ea51dea15245a884f709f613f47798ee70c46109c339864b04ba3ea23acc7ad0f9a1d623d7c7450db21bec7574787805a01b21abc54706420d5a3c1cee106423a6439a83550a8e152c77a828104ca29d239ac00300ba3e747698e491de50d5e02e83568e2b1e0c3e787868cb313ec5a8439380ba0e4a2e6c69918310d4e36c8a410ab10d3e4e6806680c3014c5d4400386a63b4c7708de900963bb4001850f1de6018477a87351d1501860308eed0cb214f419083590f89000e7708de90cb21ebc74c83531da6098402d8e570302012c0938eed0a7a0c8403083590ae615b40cb85e90c0e18347788eef0a62078c2bc815f0e3e1c5438d87450fa21ed43dc86d10dee17341a7842b01de03b4053800300cd1d4e0c0804b0a6a1d4a3d7c65900c20d641ff8eec86a73bb432c853d064201841ac805d06a51cd612486ee8e2f1f4c3d746ef8302098c39a80708dc31f4437046a3809a034c135842f174a3f0a32ccde91dd233c47698e991dda01841af8ee71dc206047b9853700ae1edc38b87d30dde19647458ba901a610ac2178ef50a762de435180d68f871c7c31b87450f8533c6776853f00c20d6476c81930ae61444773835f1bd11cf63ed873d05491d8e37b87b50da9196620e84271d163bcc0698ec480c33bb4030876300ba37a40228ed31dc23a6476c86590a6a14c477a8ef10c0e33c27dac53d1f6933c629e8cf106f210ec2b684dd0a1e143433686731de63bbc184827b05521a243478bc88cb3060413081270cb2057a3b1c0610ec63bb27dec4e30add3ec6311866c9c9b040405f46e587a21b944fc4b2f8a1a15ec2ff85b693f314bc1e889f28f9713ac2f047639bd23ba474c87cb1dc201147b9837f088a112c7738b2f1ee63b8418e80450a7e3a2c06989f91dea10bc132876293f33a2c7708e4d16f21d5c77987b50492107c4fc4e4d9d162de47798507083e0cba5bcc50f0c46192c322867304620b7c12848a38cb21eda3e5ce991bd23ba43e58ee1008a3dcc4518b2f9da6060403689cd0f6d228e770853f1d2e3bcc745825704922cba3e5c1791d3237a477080451ee601b436b878f0e3a1edc7df8ed28f6f09847e1406180c237a23b0c12d16f11d4e03886210cbe3f6438f433d863e0cf2372c0b30dca1d8237ac4db0bc109e63e886f480c33bb413c8fc500c1132e130815e8993) (ReplayFast.packedGroup 6 0xcb27f6c53d1fe13f0e298802b018a3fb20f9c7730f763f0c8068e391c4e3d9c06581f31dee00ac3878e95201e0d8c7a08f61048a14f40338e970da63db422e90118a1204ea807c7730f763f0c8068f671c72389c06588f4a01b3f0c7f4c61120053f7636c806c9f8707cc77b8fe906b2389c3dd8e3900561c3c3b98f6b019601ac3698fab1c9e40347a94e4f8a16393a0f9ce270f7638e43b98f6b03e63f74291853d1ec23edc7b383811f853f762898fdd1ece18442b88fdd1fd30e047b34fdd9fba3d4c71387bb1c721dcc1ec8fe89fbb07cc28987bb1c721dcc7b58e271fba40147b380cb11ea40361b98f61201714bc7db50058c2240061be85709fbb07cc3dd8e390ee63dac71385230a7a14fc7b08f0f1f6e3d9c1be8ffa9f6f00ac06583c3137907ce0f981c30392144c0958e2706b23edc7a9831f008212ec0a9833d084e095411a838b09ea14f47b083631ece3f0e308857487170e2c2c24fb786b2389c1b4835f1f6d07ce2898151029e003c7e18f0f0a7e05cc0ba81f3046209fa7e1c51302a201047b585311ea61eec71c870f0ee6389c7e186d10e5e05740ef8fdd1ece3fa61dd80cb11ed3f7630882249f87389c015806d00ce0d641af80c51ec2400474147bb9c4e40143dd8029005e3fa477b47bb9fba4014308870f0ee63dac71387bb1e1e14c480686d100da0d647e18f610a7a096c2b88e830a26078c77b900b02b940367b585311e821dcc80347bb9fba4014308870f0ee63dac71387cd1d06403403686d1135227043dd8f60a01b0d642ba46c38d860a42387ce270096011c78787cd1d05036e38780daa00b3dac0c98f0f0a62389c02581951dee3d047ee86110ee64014805ce27005e1c74141900980da0d648014fc39c4e3f0c1af803f1ea5400e260840c9fbb1dcc7b58e271ece3f740ca81931dee3d04787802f0a62400c1ac83691ea600fc288833d1d2a107476580d3048a3f7c06d8a450e35400e7b58fdd1fef064c78785311c4e012c0ca8ef7005e3d043b990088b97172c09b4fdd9ece389c7fb8f0f0f9a3a0c0648fdd1c4e1f3474180470a7e1dcc7b590031ea600c403586d1135227047b0837911e9400e288837f0ae53f76713836906c63d4c7ee8f609fef3dac2988e2700963d043b98ff71ff6400c7b083731ea600c4804c06d0da2401e39790059fbe3b2a801cf6b0ee60f0c56d8eca92cb077c4b2500180b60ffa7fdc1571e823b2c140826114d93fde71383631fee3d827fac5111ea53fbe298804b01923fb60f18feb80d627340ae47739ed6389c7f58fed1ed23fd43b98e39007a3fba7fac00f002600447138f2d1ff63d4c1b48ff50c223d9a7fdce270db63fba7fac35902f2389c1af8f610a7a15c47a08513030e3bda3b9cf2d1fda3da4014800f1c4e1dcc7fa4ff186ee096a3b9ce270f9a1dcc74181df008e01d406286e51ec201a436886e120053fb67fd8e268f731ee47b64feb9ed6389c7f58e391fe23ff47f68ef706b205e47138db91b6a3d040c08f2d1e1e3efc060805d0c223d841b18f669f6f3d847b3853d1f6d3fb67f68e269fef389c7ee87bb1ea60da47b34ff19c4e00ac7f88f611fee3a0c02380c500d21b4c36886dd0dc23ff471380c500ea011c8008ef702fa3c3c796805d0ee6077c801c0b3078e100c7b350018a7a389c01581790a2605440d8808907223ffc7a983971ece0ddc2b886111e593ffe1b9833a9fef389c7ff8ff71ed13ffe02d81791c4e06147878f2d03ea3fe62a581729fe3389c7f88e831ff23ff67b48ffb831a3d027fcce271fef3cb43e68ff59e1e3fce0c08f409fe300ac0628fe6937326e44f94feb9c4e3fac7f7cef71fdb061c7a04fc39c4e0d641b1835f1f853f9e0238fe69fd73d040bc8e27031a3cb47b48fe983963f127f3c9c1137326e40344293852627ca7f2c039048a04ea7efc05304c21b5a7ecc51d02a53f5e118830504fd3f3626c86de9f970b6c7c54fc58a2605427e1cf671ea6144437c4fbf8a7e144c7ddc17502e6054c3c181509f73147c0a94fb78c2215c27d4c51f02a13e960e581509f030184765470f948a1c3a7b9c3af081d3dbe79681fb1fa523de1cb88f69e530d641b883751ea63d9c2f98ba4878314ac0c2815c87770eec23283c09dd308042a285fc8faf08043eb4de99bd22aa220cc4190c560352724c5290f4a1e8c7d589a912f60f7c4f940e781a6039a2bfc57f1dd11de617e83188eef00d41cb83fd0ef21ddc7d589a91c913bd611882509de7197c3c287a89de308e420a4eef835a13d2776c5831dd301e40d74ee78a7214342ff856e9dc30e544bd455f92f6157c1fe4ed98c0e26c2769c53b0add3b1618482c49d6b12243464ea789f217e42aa4ea580a6132a751c0e10d7d121e24383b69d3313ec2ad4aa9806a2aa2745c507065d2b6e1308ada9d0b14ec7d8455f8ef61d522aec55f0986157272bc4b30219393e1cb832c9c930cb426189f29bd33e645d24cf1974a13f401c87a51f560cba5d4c52913e52e9627e855896f3150c1aa4adb91463ca44b64aa9872e25ea4b2c965114527f631684f48e3302cc38c815c92cb1d9c38f815c8fb707dc3ebc54502e51f4e2a583548fa314f41aa47c981561afa3e3c0571f711ef62958e848f6f012c72747b586ca3a8a3d0c1811f6d1bee29586fa8ddf012c377434980aa0d223ccc12d12c9)) (q (ReplayFast.packedGroup 6 0x72c77b81370e220a0c6dc44cb9e5a3a54713802d1e820724787818103623a0c02380c900ce1b4c22e85ca884b3a547138f4103923c3c0c0802d1d06011c26584c3084a3d9c06480670da61b44141845d0e5e1eac0ae8f2d03be1dcc11381b10b97172c09b8ef68ee7034471385e90c0e3da41b6855c8b97389c74a802d03923c3c7a081811d06011c06480670da226a436986dd0362072c71c807501120e441cb8f5309760d644fc83711ec1109626584c31d2a389c7a081c91e1e06040168e83008e2904796842500da1edc36981df0dba11741148227036204dc77b819503963da471c84fd00ea03147a9808907220dec25d4137848a04da212cf2d1d2a290426584f71c4e3d040e48f0f030200b474180d106b210947b485391b7215c436986d1032a11743978ef712be09140ef85ca884b0d6427b84fd09fe13ec2128f5289973a547138f4103923c3c0c0802d1d06011c3d68f6714821ee47b484cb00ce01b4062836b1c723d4c26087728997072478787b91ed2389c7a08e83008e1b4439784cb1d951ee63d68f671e5a3a545208e271e8207247878181005a3a0c6dc86d30da2117439787b903be257a6dcce27008e40224afc1c91e1e389c0c08e83008e257a520c0d10c123cb23d6ce951c4e3d040e48f0f030200b4741804701a2032403382830f561eb42f48f2d0c0e3da4295836d0ab11eb679687ad1ed2389c74a802d03923c3c7a081811d06011c06480670da21cbc369845d0f72077c4afc15b04c23b2a3dcc229044e06540d8897f1ded1eb67138e95005a07247878f4103023a0c02380c900ce0a0c3d5852b06da156a3b9c37b1ee50eae28f83aa8b0718147b344d18322054a21bc4371fca3bda21bc4f70a3e14743dc8f52884b3bdc2128f6c8393072479643398a3e010419f41c981a2389c19c81c90c0e3ff21d1c583035d072606881f70a8a1bd406881f70a8a05e40b9800f02e205e471380d11b7236d47a081871dee05440a981c9038608c416283090bc502c64f9834701621344751433981a207dc2a283391ed2064c30389b101a2181c37a43579c4e0d641af8ff50ae10ce606885451d06389c19c83a306b20d941ab8f608747389c02384391c720e8c77b802f00d90e8e713818f039600f40a8851f0eba3d4a19cc0d103ee15147138e83008e36e46da86d113520ce477b818f02e605c4007805d1ec20d9429489f3078a3d9c304895f0bc20c2426d858302a2054c0e489ee86731b4c22e8f41006e3a520f9c4eb09b6192a068c1f30672034471c87731c4e1eac14180091c4e1dcc0688e3906720e8a0f9cf6b0ee60ce40f98f69086e3bdc27f85250f5912fe0fa8224887300ac0238a40886f3dac0f98f690be210e414187ab0672034471c8f6b03e63da429287731c4e2e942ac84371ea613dc27d8f6700823db47db84271ec23ca419e44398672034471c87731c4e10e4004c009000110e619c8e2701a238e4015877300d910de19c8f6b03e63da429287730ab22e9427b84fb1ea63db41bd8425884e0eae020833c874700ac75043538056149406585f306a601aa19cc1f31ed23b2c19c8ef709fe109219cce271d9601240688e3906b207cc7b4836d1ece0d947b0836b1ea60ce401587731b7236d425d83a3075610dc03382970da21cbc21c442581a238e41ac81f31ed2389c1b68f6706ca3d841b58f53067200ac3b9804900ce389c0f98f6906d63d4c1b28f6106da3d9c1ac80d11c7200ac3b98db91b6a1b4c368845d0e5e04ec21c84bf084a10dc1d186df09b2138c19d8011071d10961d58425066e146c74a824b1ed910e60f98f691ed6389c02e805b087112fe71381f31ed20d947b08359052d10e678790211d0510de21c843708f10ce67138db91b6a0314741805b09820a5c25f8407087210dc1d1847881a307cc7b487731c4e03441ac836d06ca0dac7b38f611ea600fc1d7901f09760ce427b851b1dee10747b6802f1d2a3b2c12580d301b7036c09d40d19c4e3fa406840e983ea3f4a068c1f31ed2034477b84ff202e3dac29287731c4e01b414187ab0f59034680b87731c4e0344741804700da0344741901b1e59034601e812b202e3e6c7b0832103e63da43b98e2700ee016c01380d1141a0404811806d0da21cbc13c901d085603a476550239fd2389a80ec05b1c4e02f435c81df0a96407280dce27008e00f40f98f691ed61b44141872f0f56406c787902183c60f0280fc36f201940761e08f0ea0373dac0f98f690a4a1dcc0e5818f02a213dc2ad4ff789fa3fda80bc70f1c4d3e6e713870f202e3d4c7cd901b1ecd3e6e713804d1ed607cc7b485250ee60f0c7cd89f2a0370dec26083af080d0a4e29285f307860a4a80bcf6b03e63da4292877309fa405c80ccfab0f4a1eb280bc1f31ed213f4713804d01023dac29287731b6636dc03686d1135227cc1a583c9079a0f0c7fb41f383e63cb280ac4c1080d404e285832d12fe0e440d88a36a02314441be900ca01f00ac033500d807e1be27fbc32f065a120c208839f0eda1d0a7f4c0491d953efe7278f529f0306447df47bb8da2019a387c02d1d290d3e123901083e71dcc7b58e270e1e1eec71c802b03e6064c7a08f0f0a623fdc7c08e83018a078c1a7815c9f030d647f48f6100b61f442158f811d293fa61ac8e2706c63fa47b34ff79ed63fdc0f94ff18a16) (ReplayFast.packedGroup 6 0x20a40bf8d2b0c0a4002427cceb036e03e407d884f07320e6c6938d1f063e009c09684e119f20cec1be8c39033205f4414480398d634bc23b80f901ea11a407d812b0db6009c1df8d1f0736200a427c0f901f6213c42880269fc33e5c101484b8dbe0dcc0cc484981f203ec4258849004d1a8624582df0d413f7e0b1819c8b4716642d184f49fa71a147dfc58108f13ede23f8e4c9f3716842cb84f49ee718ec31f84f49edf139426c864a8f370334376c6ed0f350a6e28d833d0383024407f41bd83820a6c0de4f6d881a0eea7a5cf4b1c3a0d7c7aa406f8c0201ba7b5c35b06d2380a7b4c163040d3d9e17286909d07124c7414e8b85923a2a7b0c51d02a905960b28196841712bc34f420784160acc103474188221d027a9c5d7124919ae335827e83bb058c0ee82049e8312b4492c30d05e92416492821912093cb62a481709e530b647d64f0f834602b40f44ef7895e2572774c08103713b2e28c8150884b07a421283d49d8718a420d4ea19d4207a2751c519029d3a86382872c9d3f05640f2439f81060e7a74ac51d0a321a52745c1a3037d1a2e2c984850d153a0e1728fac9c9b0e1c1cf4e398a2a01ba713c16b159937c633286691baf16942cd84f489130b8c2444db988d60ef26dbc517067936ce3998700891312243ba4adb8a8a05c2557c5d7061a081402c8208948305f477e49718a32054a4afc15904dd1f5e1c383d48f93016401347758b523eb236ac43507a91b362a38e468997195c604445988b20e7a212c6cd0ee90d5e0b18202851f144c0a7427981060294083897103db1bac3814137826e07b402b80551bad07b609b8df100a6376a09bc0490096013474f40e78a223f82068c34f048e1b0a042cfe50e160002039ce951e821f2413c8133202e034404280e70b063d84811807306ae1094713824500da1b4c36886d508ba1cbc0458137027607b40d884f7051e0c4426582271e59132e03984cb01a10a3e29c828f04ba03842b68607032d1f26068808501ce160c7b080731c4e0d8c7b3870f8c0a400a13cc07306ae3bdc0ca8f2c81cf01cc1bf80e683db408c212808501a2077c1008f0f025314dc0ae40e780e60d5c2b5856906b2034429c8425010a389c7a980311e5a07ec0ca8f411dee142c2f084eb01ce1b4c7d5845d065e0d3c09d841d1d863db2073d0230f9101ce7138fe900e63d840688543010a016c35c84450b0501ce713870f1c4e3da41b2808501a21f24368872f04f23b2c03983c11e1e0804070825d010a3a5472680e680e7389c7b483650f921b44765872f084a0214068807304ba0384787874f1e81038602c8ee880e7389c7b483650f921b444d485291d961cbc1a589f304f21b4c18e8425010a03442df896d1e1e016403980e71d2901ce0ef80a302021f3c07082f701861c0c039872b0d7e04a40f647c9884a01b4713473f89fe00bc36986d108ba1cbc005813b07820b340d183768b971c441418009801201b21bbc52b00960f0439f86d686af109404280a301a216fc7138db31b6e10dc787804b0b963bdc01783570f92016c3eb806b0da61b4422e872f12be3f4c71c83771ed214ac27f800b07821b5c09d81b503661cfe11782f103d21cac39f437781a202143e4895f00b63f4c71c83571c4e10dc787804b084a172c77b802f0fae01ac3698fab0b060ddc1b98fbf1ecd257e1ab8e2701a2021421b8f0f009610942e58ef7005e1f5c03586d10e5e1f242c181df07820de47b447d781a202143e485830fae0dd47b347d7810a016c0688e2701963dbc71c47c986ae389c2e58ef7005e034404284371e1e012c21287c91ef91f2e18784b30d3d1f267b080d1010a10dc7878537084a401c7a04773895a1a7a1abc08501a2389c1ac85831ec20d941ab8f688b07016c3d7435781a214e471383630b060d5a2e5c0d11c4e172c3b983590f5e3d841b283631ed23d9c29c85130f7318142b847738b9603443b98f610a861ebc3dbc4450d711d0e20f8e8a8b97021402d8f611c4e172c7b483650ee50e267d5804b024e00c427e86bf065e0cb41c4848307aa2e143a147ad8a3e0dec806477381a2021421b8f0f0a6e3b2c713804b084a3d041408ffb0e9e098456d87a10e3a0a0c226806d14e200c41f48f5306f63d9a2e5c0d10a2626c4265c6071e59109604280d102f210dc2128f0e886f01643eb44259fe6389a14ac4e50f95072601e8150810b3a0c713804703923c3c74a802d1e8206040428f670192019c76580dd8da209e439786d3024e3f7c13080d3099e056c3e480e6810b02142128e951c4e3d040e48f0f030200b47418a41052a031471c80dd1b710a567968e951482021421283111c4e3d040e48f0f030200b4741804700ce1b54141808b0f5610dc77b84cb1ea60a5411e82491eda14740a781951ed214ac1b584fd0ab5132e02084cb12d510de369845d1c4e00b40688245006e04ec7b4850b0a722abc7a940dd8da61174713802d01ba3bdc122803702763da428590111ea5037636986bd1c4e00b401e84371ea6147c1d7896b067e08f420e80dc886f1b4c22e8fab1c4e00b42e584f70a2610dc1b58f688b9700f436a808b06220554265c23d0529021674a8e271e8207247878181005a3a0c02381b109963d9c5208f2d0b96019c36986dd08ba04dc77b81cb1c7201d404245cb8362389c01680c51c72)))) (q (q (q (ReplayFast.packedGroup 6 0x6142ac40c381f603dc02c80c29fdb15547cc8aa89fc725047e3c94d0d5e24827d9c205017d3dee23782b505e936f669383c31a45345e69583651a45344602e8ff8993f0db427f818b06a531066208c9f018a031c6234c9f984e032463d4c419856316c0658c9e958b03d407b81229583248c47e4a839a1a336c6be8d4f1b1a14dc1b187a08273143429c8138948b017c07649858a1a15c24b9c1df017d248e6358c390196200c69348b58af63f1a454c02b006231ca44dc53f032215ba42fcf7b02b9187e15684690c3d213e29c85dc9097212c1b5836d1ac1212e62383671881131615f82b501f603dc06184c504b5200e15680f5056a03dc26083190245002601580088e1b1c342a285411a2d1c366de85491a211a8e026834a8b9715ec4f141b39a3e349c0a7c517036503b60768d2b029e1d8c61c414f81da34ac0a787b50d4600a46358005057e0ab4234870d06b230e41b5836d06ca347c6938d2300820eb40e98ceb066e109c401813b0e220a0c2e584e30d2216ea386c0ed1a56053c0148c6b187200243868d1a8f6b13f427f8d1f008233aa386c2830f561b4c22e8fab0e1a347c27e8aa91a4e156c29285291a660424691470d808233ac01b8cae8d47053c00285170a32010a0a7c14f01da001407d80f90e1a1a8c0134763831a346a386c0ed1a5604ac675812d19f205fc07a81990fdd1a8e69581b51a3e0c8469184fd18d600d461c8d1b031a1ed21bbc0f901f613c454141b58a2e0dec0d9c3ad0675053e0768d2b183e31ac00282bf01f203c415680fb1a4e053c013812b025a138427781d319d633e401984ff0a5605fc351870d0ec615643d287a30f561174397828312fe04ec0da81b3100636dc1b88c391a46402c21c83769007109c657824b1a6d1d8e1b68c388e1b03b469585fb1a4d1a8e6938c6b08ee11a468f83b906ce37a42f485b6829f349c0768d2b18d611dc234831f0642347c1dc8367072e0e0c44d40ed88ee03e423480fb01da053c013831f0d46349c1dc8c6b063e347c1cb88b08d4703b409285050009053e0768125000a143415f82ad08d204ac27781d3029e182c1c085b50c3f3fa4348414f855a0afc09581d309de04b407680050a1a31ac23b846f056a11a4693814f1a3e0ee41cb85b70bfe34cc10282f510be22d42e488a8829f04ac67582ad01ea0aec1bf8caf067a109c69b825904961fe2092c0f901f63f8a076cc3901da05e40928d1f18d600140a78d2701960da430f83791a4601342fac5f51dce34ca2fac3c30bea1dda30fcc39024a347c00280ed029e349c1b48c6b072e032c4c2892287ff1a645da414f82f2143430583810ae2346c29f818119f103b60928d1f18d60afc15a80ed0a7214fc29e8d3319f208146918c3900ae03ec07b835f1f86212a09fc35906f20e04691900b1a4d03b60928d1f000a143463580f501da17fc2bd814f0702349c4c28043072e16dc09f897281db32bc0928d1f005200142868c6b1a660ffc61c85051a4e032c1b4900b1a460de42b980ed032233e2282c50d0c16213a1ffc043024b001428682ad08de0ad415d804119d630e4657808906fe04940a7856d05ea346c1288319048a0ffc21385bd0b4e05ba1ffc2ad08d21a445958b3d0d522cfa0a7c50d027317fc2b640ed80961f443d98ccb085634ec0698ff304d61d8c0764125995e30e429f853d0a7633e43518d22800b200c0a78d1f008233ac61c80050113061c68d4005900634bc635814f1a3e010467581b7187200a409c870d0e223ecc14181251a560ffc693839901960db4044800500d50ffe6958ceb02721c441418c3906f614142e58d2306ca0ffa2e5c25b0b9514166958ceb027211743d285051872148c30f83651a46042469987578bd6155a30fcceb07fe30e2092c04119d634bc63581390e220a0c6578c390052005400b82ad057e076430f8757024a348c29f853b19f21a8e69d86a31995187e1bf8c6b1a5e33ac0db8caf055a0afc0ec847708d20aec1de8d2702de0e642138d3704b2092c560412586fe14446758d2f02721c441418709036e14140928caf055a11a415d87571a46187c3028fe90d2a34dc12c824b0d122b1230fc31d1a5e11dc237846908e61e5c69984f50af214bc30f47579fda172e6658c95018a3fca1ffc5cb0271053e6358d2f10060ab415f81d908ee11a4193850307360efc7fd81b719d632bc61c8327005203d423484730eae0ffc196875b0db229140a7851d1a6e10a420f89c6948b30e4014817900110ffe1ac836b06be0ffc695475798720ab415d81430eae0dac1af8d2b1a4614f47fe82548eaf08f46578029065a1d5c52280d701a6332a803c04919953fee2348477064e0efc6358d2f07360ab415f81d91ff5400602680cb00d13ff61ac8e969ff703d44c343ff87fe348a7facf9719493fce02480669fd3143c2b6485387360dac196485186b20db42c18d78909f0e042b6461f8c3e3de2424cc41008230ca414c43b04fd200e4018829055a0afc0ec847701f20ad423480fb01ee34bc6358d3319d6213c0db83bf063e009c096820519f221240f1884b81863252414c2ad057e076423b80f908d203ec07b8d2f18d6200c67581b7109e0ef41df831f004e04b4274881519f220a40bc884b0272348c384853700ae1cbc0ae81df0186214c0568c94905304b467c84e909c2) (ReplayFast.packedGroup 6 0x146c680e7018a037464140e781be00cc051805f00d235a40028d8d1a5e05a47fc853d0c22039a0b4c0df006634340348d69008a00146c680dd190601d40b4800d0f7505a607b88e5015a23e206fc0d100d235a401980051b1a01746be8c4f06ca3674288853f01be401469740df832634ba068c03301a201746be831d19b601646528c4f064e01a46b48045000a363407b80dd190600ac062843900ea23a43f088f50da605a435f80df122503460688d0c86771cbc0ae4327989e05e40348d69000a363423782b5057611cc0498d9d0a2234bc802853f0a7a14ec6868d7d00e60a1421e8cdb085e09ac5a74093831a353a034c069000a200c6c64069989e353c19d8d0d000a3634034818d030e367467a8611018101a6019833b1a1a01746be8059194a00c40028d8d00d20c9c022800f01ea03ec03686d30da211744d489c11b561824260840f1eda025c04981cb19e90cee03480d182ae03d415a82bb1a9e09ec66d8261133d01a6019800f003e00146c68c4f06d60d7c0188d9d1afa14f436e8d0d19b601a467a817d1a5e18447f48d4f1b5e098406840698a7a00146c68d2f009f144c30881950ae100ce0348d9d006635a419d804f19063e5c65280f5189e031446f433b86d6313a061c0c5189d00ce0278c8301f603e436d8cf5006601a46ce8c4f197a3e5c65280c5008e062c6a780670e1600da027c0691b3a00146c680f501ee03746b484fd067635f43d78dab009e00a401e8c4f19ea0dac0c58353065a0e4404e80c30982103c10f812286a714940028d8d01ba35a427e9018809f01a46ce80051b1a0cec6be87af1b56149419080dd1ad213f407c80f501f6049404b86dd004e096c0d88d0d0256329467a804f03c600ec0bf84ce867701a46ce80051b1a03746b484fd01ea03ec697833b06a60e441b980970362072c67a803b1fe21d6c0f7897f0316313a1b9c33b000a363406e8d6909fa00a401e832d189e33d43ad804d03163f721a9c005202a363206ec03f01b90cee1b28c4e81bb0ebc51240c3857e0ab407a80fb0132027401e81d480d300146c68069080635f47cb8ca507a21c3c6d540ab86be27ca049c50b1fca32f2034c2ad01ea0aec0348d2f032a33d46a78cbd04a209144cb40699a5e00146c68611189e100c6be80f901f63e5c204840d00d240446b4835f113a227c0138093024208aa034c61108ee0afc07c82ad056a11a407d83bf0db6144480281db0a7214fc1068224800b353c19d831f000a320c01f80690dba3434627837306a6329402380c9018633d40178cdb197a037403340699a9e313c6be836306a632941e28d2f0192030c67a802f01ee061c4de85290a5e14dc6ce8dab1a1a064c0fb89f714ce02ac03446dd81f203ec096805d004d0dce06186dd19e90cee1ec8d6906a632940618cf5000a320c19d81b1189e03241b4804706e61b760c38d4e86e7142c01d89cb12fd0d4e0618cf5000a320c1ec80fb01ee34bc19d81b106e6016c1a980b91ad2077c0fd81f50076142c6d58d0d0a62313c0be804b099f217c4bf4373818633d47cb8c4f00b234340be8d2f01ee0dcc0fd80be86e735f429b8057189e0d8c07b8dab0786259405f4353800a320c01f831f07b234bc19d80c319ea03e407d80f700b602e4013812503f607d4109820f1b5634340738d9d02fe17cc420433b88ee03d423480fb013a025c01f83b681870014641803d016303d407d8d2f0396025a043c25502a500060c68000800b02040438ca5016200140618d0c816302c462783d908ee11a404083bd06b20da425d8d68800b313c26780b1189e032c0438ca507b211dc2348081077a03e407d833b1b3a0d4c00286db032a23dc6b443538096055c02d8a828677313c065802b009601ac3698fab01620f6423b846901020ef45548d690976056e22583388163313c01580cb010e30840788cf5016236741b6818b09fe056c686804b06a61cfc035415b810e329404080c381f603dc02c800503ea02e2059c1f5018502c667a80b11ad202cc288831f189e0f6423b846901020ef423782bb08e60d641b18719067605bc6be8797001e005429e87b3084e27f2059cc4f019603d41bf88de8163313c01580cb010e32941b48e4f1a5e1d6c3e686d91a1a012c0be806a810f313c063808101ea056c04380ed00ba3ff46be408782b600ac02380c700ea0f6423b846901020ef46a780b11b560f1c37080b30dba1b8c4ba818d1b3a0dcc6b48397010d0dce25d835906e63f9c6be497587b211dc2348081077a03e407d8a95072e35a425d86db06b201748058d7c8dc703d467a818712e91b860c7819319ea327c6ce40b19a9e056c01580c700ea020438c806902f2063c0c9843919ea3674369845d006e32f2034c1f7008e34446be8cdb063a0f1403486d30da226a437080b081671d7c3718047078e02cc0ef8d111afa0d8c4e0415b9a1a056c267c1811a9d056e6868047018e01d4040815b1b561c6421c89cd099d1c661ec847708d20ef41b1836d06d235f46ce8d690a223ffc00780050c0e3ed2267c075008e343466d8127005610e436987190dae133c35f80d319791c661308d4e82b7078c29883c70e3102be1ac8068801b049c370872f02ba056c05784cf01be0032804c44d0886391a7fec3c511c13fee25581069ff334340c28d9c90a30d8c4284ff389f2)) (q (ReplayFast.packedGroup 6 0x14ac0768045001e248c023800500d61b44141872f0f560f040718d23137a36f42e281b5174a347a071c0ed008a14ac4918cdf0f42354a043c05f1a2e00040b480050af603b402c805f008a248c023808701c631dc6818cd3005601ac368872f07823ab40ef80331b09038e023892301da011402f800100b200142bd816906a6021c007852901c6318c19d8c6681c714a4051804701ee00ac03589bd0da61b4439789a901c6331c4b983c081c714a41a584a1063a0f64002857b0b7e011c0788789085a33e41e0896d03be038c0198c25071206d46b840879af231fc6848cd7005614dc3c6806b1b4e1b44043803286a705a4002857b01da000402c805f008e0dcc1b783531af2342466b878d0066369a1a9c05f00020dcc4918047136a011c02f800102d20dcc1b780050af603b402c803306a6340c6698ead1b090d4e076800100b20114491804706a600ac1bcc06b0da226a466587891a750dbe0768059008a077c1b78d791a060de41e0436f81da0114491836f18fe342401585371fd50dbe076804506de0de649189b486e721446c483651ae90dbe1e08cf886a731fc6318c6719160d943c64169800a18042f480ed0002016402f80451246011c1a98169005631fc6318c6706ca14a419dc7a118dd05a6023892301da011402f800100b217a4002860106a6003c19d81691a12335c29b87a11a950cee2f480ed008a248c023836506750d4e6bc8c771aea00ac1b6833b80d60a0c3d5855c8003017c691805f01da01140078923008e34ac1b28529148a0004015806b137a1b4414189a90f56325407683c507a2332c022801d0f120cec1a981570e1a011c0028d611b2236642bd878f0cb236521a9c00f000a06d468f433b808e13f45a840018a520d9400280f1183a316c00086d30da23eac4d489f306960f2c1e783c518f606d44548ff718e500060008c6e864f13f419642258d8216ca0b4c16906c636220b4c36506be06d46b240df9a560dac68f40dd8a62057406dc1e31929017e076805d033a017a044c36f0111030e2bd85430c021782044c3ad0975017e5608047800a011c02f8c390ec634aa02fc1791dce34cc0bc8089016630e407680db00ba348c02f80dd00b232541e880c281bb14ec28683590ae5030e2978179011202cc61c8c6b005603b402289231371017e69d8179011202cc07682bf056a03dc061853d0a7e14e47d9805e81b733e40c08d1a818705e4286846f056a3b9c2b9850505ea34cc1bc86991b7a2ff2059c03d0185022661c808919d5011e0238004815f010400640758c0601d2023c17908ee11a402380db0a3200340e6803d00820ee405780df01660372057c60d1f7a02ba06fc0df189630d40c18c3c81bb011c06d8179001a010401e800f02661f6c06e8169064e08946a3818d1b110c9e6a9818d1b41089619383c704490c9e650818d1931089662080f511c105a66208029188e21246158c2718a60e5c1e38c4b0be6212c2af40dd8a32183444d40db82f2039c06d8c3d01ba089462540db82f2039c06d822502d1036e0bc80e701b60896286860d0a7e15ba073c327186630d40bd8c3c81a317cc5db40758a8a07dc7e740478c1e05e402380750496312a03ac04701ea30f4307817901ba060c0068c35001e1f6c62985f113d1011e307817901a200340e6803d001e01040bc822503be08ac12580df097e1f6c0738d4b1a7e31bc6a98c9906d6031403a80470dca350c2f883751209039e0c68c7f1942368426080c500ea011c206835906ea1b946bc40df81be039a125c3810ae903460bc824b07020344193c327030e0604673432799fa05f4676424b81b605a66a5818b19d9036e0c680da81cf352c0c28cfc81bf06340c08d0881bb06240c68c3281b7312c0c38cf281a3183429f8984818714640e8815081630ec451240af8c1a14342db4093855a11a42dc85b70a2a1a42034c0f901f613b42778026806715042f0400d839a3b2a002cc4f012635f402680331ad201a467a803b001a0d640028d8d070236740c5806d00d233d400680051b1a0e046ce818b012635f40198d690a160d6414187ab16a1024e0028d8d06ea0032034c00d000a36340498069197a313c01480331ad200341ac80051b1a0ab4234804d0702367427e80d10e860cbc6d7841d0a3a02bc36889a919b61e246da8623016102be00680c300d2313c0268029015d034600680c300d2313c026802906b23f6a061c069189e003c01e8c83018a3fd2034c00d000a363403483811b3902c67d6864480d3313c00680051b1a01a4049c3751af901a60498529006635a427e800d06b201a4058843905061eac2ad40b18a52329402680331ad200c400683591efa013407b872f1f2e02fc02c81df02ba3432043c1df067501a60588c82806700146c6837b001b00146c68033001e01a46b480d101be34340068ca500b635f46278cdb06ca367480885111f3a320c19e8cbd1b5e021c015841d01a633d40be85090496036a006c00d19b5021e2889011055a0aec04382bf055a0aec0ca81d904aa25aa006c0691ad200cc00780051b1a0034627802f005633d4641851f0df100360348d69000a363400680dd0186320a006c0051b1a01a46b480dd190601d4073817901be34340198045189e34bc0b486d1001a078c6d58609200505a6019804500cd039e62780691ad2) (ReplayFast.packedGroup 6 0x3c2055c04d01550f36184866a87970f6c7db43c985ba09521e0c04b204103a602c80e8876700ec7f8412980ae04a21d8c0390e850b46168868a875f144c268438d80aa1e221c4c0411f510df62498f6686f301743e94373808225aa1b8c2df0c8209521b7c16315990d5e25683090d3d0d4e164831285370cdc248829a868f0d1c27a8683046a3dfa1a3c1670baa3e5219dc5d701410c1e39c810483db041c0f680ce852708647c4831884bf0e1c241845e844b0c1c13d420185720aa409e81d480ef081410480770f9107be06686e70dd23dd43b58459020d05a60b484b6836716c437e416988f603fa0afc30d0bae1a720aec4a90d3e1a6c17385bf0daa041a0a7c30f1cad04fe15182e9024a0c4a09cc2e903460c4c152812584be0792084c3a7076611e207cc04b078103c627c878a81c714ec2b940df9ca6396c0be8dc6810b03e407d808481bb150c2ee40db80ae0a4a068c73502b9030e19084cc818309840af40b1875a16ca043c03b0a1625fa034c5ab013100060008c3880bf01645064005803e280a000c001000a01a402f81391a65017e002805f00d2030469380b10186348c06d804d008e03d407d852f1b7a402c4de89f318d603243af84c9012e32547d5845d1a3e07448098cea80bf00ac02f8c6a80d3030469380050162030c69180db0002011c1bf8d1f006201a429d80df024901a606e800106fe347c01880050162030c69180db057e0ad407b80d100d2021c64a80591f66007400f80050a1a011c15684690af617fc27a86c10c4616cc2da8d37072206c40e8850719d60cb47d1897e810f007400f80310182349c00280b10186348c06d804d0002143402382ad08d203241e2806b137a1b4c261852f1f560cb469983910af617fc11240698002034406e837f1a3e00c40608d27000a02c40618d2301b6013402382bf01f20ad407d837700d2038c03586d10e5e26a43e38cf9025a009c0438c9513820f146998839068e17fc2f0842b06ae19ca071c0f11a4d0346000837f1a3e00c40608d27000a02c40618d2301b6011c69d853301be038c6998dbd01a226f2071c0470186348c00280b101b60304693800106fe347c01880df01c634ec29980dd0af617fc08489bd078a17841008c94821303dc0648c95040228ea071c0e31a75037e69d80df0192325402c80e399f21e3466540df809a0de206ec00106fe347c01880c11a4e001405880c31a46036c026850d008e11dc15f82ad08d203b44918c6b0772007c00e806b027e0e5c36986d11a663eac397857b0a722cbc19684f50bea074c28381911a6e346c67c862300e234ea060c0010702001400080b101ba347c018860b0186348c06d804d008e0afc15a80f701be0e441d8892300d61b4c3688fab135204e47f88d3319d627040608fb31929037e00280010c16024a06ec37d029d036e1ac835f06c606ca061c0db06b2030c02d832101621b7467c804b0002011c00281391a66037438e828301be248c8078c6a81bf0d6419086dd01ea03ec7e88d1f06d2349c30583b10aea027c0e8819681b7030c02d8c95056a0c8405886dd057e080c67c804b000214f4023800501be31ac7e180da81bf030c15a832101621b7415f805b040633e402580010a7a0014023805f00da1b4439780dd01b7198469940c3864202c436e8cf90096000429e8047000a03e407a80fb01da009c034805f1fa204ac68f8ceb0a16030c03686d31f5611747f8897f0722038a061c50d06b20da4693860b0762187c2d940b18002001400780ed007e347c058835f06d2348c693853d0a0902c600780ed195e00f4675803f1a3e00a40238d1b200e002e0058e9d0e21024e260840e8017142c7f24001800a000400583590992037a005c00b1a550216095803d004d002e0058001000a021400780b11a4d0216042800b0126036c00282bf056a349c7f080c281b7021400580930002011c15f82b5040a33e46938d33021200f40cc8375098a036c532410981620012042c0930002017400580850212349a042c05d06421b7401e82bf056a3e5c104819f1a21002e000800b001e00fc078803d008e33ac68f87b5195e021468d40f181ee03245068c9481a303243b8400b80020344078800501ea03ec04b800b1f4605a2078ca25000103460498001000a00c40168cb306e21322049c001000a03442bd8047000a03d407d8d23009a14a4078805f00d61b4c1418fab08ba1eac0058169013e1ed42ac85e9012505a61c883b1076a349c4bd8d1e8017011c00281b103a2002c675405f81ea03ec02f40f1809a001407a80fb00be011c00280f501f603c404c80b1012e0e441da8d270362074468f897b19d61d6c0f7800a81e314a460f8081008e03c407a803f007a1ed468f8ceb02d202740d8800b0e121c444d4838d13e60d2c196838709420f7c7fb4169807e347c3da8529008e00141c883b1065a349c3a88e4913522e941f589f281a300040028d231a660134068802902d1034669980f501f602640588097076a36f469383830b5603420b4c529183e0204023800501e203d401f803d0f6a347c67582931a4e0ec404e81b100161c2438889a9071a27cc1a583cd07923fda071c1b1013d017e014805e810f01647cb405f806200bc68f8ceb076a074404f400181da000402c8cf9010e017c68b8d2b01c600ac0168c5e81c7))) (q (q (ReplayFast.packedGroup 6 0x16a474141399eea029409c845b020d0e767c186c08287050c1284347861e12cc3c4433587d60332137c6810cfe3052133c0e1182105d62d386fc81c303842ea41659eea051617685f481c31aa40ba816501c21a1c11e814504ce043c16e833517862bac52c8bf707ca0bb405385f50dfe1c0c3b586eb04de179407f43358462175c1b7823107920b74128851d0a12005c0a8426781c205940ba8687047a0514087826684df12442468be31806164c04183ed06520e72133c70d05ba099c5e18aeb14b22fdc1f280a70bea1bfc381876b0dd6121406683d317c5099e16e85d7124a118407f8bf30102295c05385f50e061bac06683e5177d05d607086a902460cec60941658baa1a1c11e86a9028a03840d282db0426099c4608175027a3e140b28251011a023c098877682eb1aa413786a915560b6c25f821302ea2f0c5f18b6707da0a2c2038f1282eb084c0d2817484cf0384354826f04ce048c10981a505b604f40ea8587000216942cd830b0676231c464834684df133c6094267842606944f38175861a175c0af81750a923e520dcc28b10e906be2308db8834f1a140d482c4827303cc7ba872904ce1cf2099c4ab0c85038607086a9182503862ea813301c204e43cf82310612173c340812301ea0b741e482c51f1a094477681af0a3a03fc01285b90c9904e6070879f0271038634382db01c208c40d3833481c304cc343823d0d2e05140708b1b017e19ac16d85bf0596295c36d8bbf17e61d0c39c83e50342087409e8e690c020752070c1330d0e08f434b81450f422c6c187868101ee12cc08780e10dca174c2e785bf059609bc25881b906261ce410e813d032d06e616d8f8d0e8e1d2c39486eb03d2068416282350dc606e404080cd13760f944eb426f85b6174c3e584730ce504ce137870f061208c405089e505ba094409980f50d020b140d089e505960bd4574868b08c21bfc07f87231dd11c3e1378687066a0b6c11881a684df09bc38747359f0e1c0a387c0a102710f4e040873e854b0f941a183d284df1a1c11e8697028a028416d86e5059619ec5df8b1b16c6295c33580f30e6a1a2c3818f750e0a1bac3958747027e0c4c15287390342087409e81d30102025406683ed17c1078615181e104dd02de17b8106816b02dc05a4509846203d416e83c904a2147438c81510d8a00f43cb440f83ca055c13d42d1814a0bdc28441a786121a0407b8225058a053c0d380590179051659b8c130baa0b440a2879f081e04e633582cb0cf62ba458d8b6314ae1a2c07987031eea1c14395874702711be67ba870e881f103c39c86f88f43028c0a7479f821e279239ccaab05162d8a24ac147145511ce11a862304a910e651d800f146d06e616d85a50292076a0a2c14508e6048c18482310d0203d416e82c504a20684099866b06120b2c58d8bf314ae1a2c57487430dfe16fc39182f503f210e40dc846108d619a433284010e7202041de4473828a0cd609182db061208c434080f507920b141288149038a03fc24686450cca09fa0a2c231044a0c2413f8669029e01640b986650966043c07b83cd017a1ae4010802500fe02842b586810b9e278c23981450c06182419a838308360ccc24a84788f33191412a42d185a217546098b3713ca0cec16e87988e1f287c5aa84a90e1d1e6638685d7059624945b18a5717e6118424b80a701fe041c04087031eea1bac3a380cd06260f641458aab0ad6085c30d470f943e1c3c083479788c203fa207c56b081d0b462ea8c1305a22cda2d8c2171fbd133e11885d7061a1a0410981a51efe1b845578f9685a3175c3408925014211bc24b878305a21f543ec8f750eda1e5c3cc85b1147e133c5e84799890a2fca3cbca05099e2b8a168c6810bae2494237878304622ba41688be10b6310040af86650cd2175c1868681117e230439c86130aca1c4426885b885a30b4431783c913c9121624285930b611e2e17582ed141d1e263cc8059029d1bd626c86f481c30384086471185720aac15f8710816b02d4013462d846a18b23bbc233004d1dc616d84bf892212fa3b7c50f04ad1d8e16d8f7f1f1a08d427a47438f9e0bdc750426783ca099c08146e98ed61ba239fc49101fd1ce645f88c10b4516e633485b88e6b02840914175840a05d41044719861a1a0433486650e233e3477782c48e1f2d540538a1e8e1b0bb41748a1e88732c6c5748be1034610e2385c03d1f891be616586da8dcb0bac37244cf85da133a0bac05902e91b961748af88dc7001427a802501791b86186876e8dbb08d41624643814a041a290c0e502050cd619a86430a41117e26e84d90ce5096622f82588db72c6c34582eb0cc11afe24680fe8cd719ac58780a7141d1a2e58d8bf30f9e295a335c0a501522922330cf77062518c601f833e8c5318a427a461f80fa06ba2fac0a70952041a2eac6b3181d17462ed84f48b73199427a45b18106157e1ef8e4c8873164c21c4509894a041a282c2e1012a0762268c5d90715133e05381068403087409e820104a1133601e8fa4898b03942528104897f025407f4473828a067a22fc2b903b51166318879e8873020c0df442d83d21ca43a3440f843a04f40cf44098ba2175427a427985ee09e2201c35b0eed059610b816485270bfc14940db86c2036a1e8c52b1fe50f3e1b38de88537146c14d40f18a4a) (ReplayFast.packedGroup 6 0x27dc0bf818b0e7927f6462818d03061cf24fbcde5030a3b3a462c9f7118a05ec0c3873c93ef3b8c76a81811bd527ce311851b0c89279e29285588a6314c44f38dff030637da4f3c18503023c524ebc4e509b219124e6ce8704ad257e178895e9397120423f847d17b11e6612a86230f661e62278c4f109ce19ca3e3c30f0f8d26f617782ed14b126ee1be8e391d0523a623488e9008d26e624589670d2126de2e28e6e92eb19842fa4973850e0dbc36e479f851a25d2389c0f50f3d08ee389823a8f3f124c1ce45e58f3e17944f289b705ca124c07f8081181e2e8452b897317e5191e28e8646936f279408d826680170d7c018800a800b0a8c00284f4936b13d400b81548a130c3c07a868105ca14224d8cfd902a6146434748c9802223224cfc011001e02ea314cf830c5211e233ac6750d3d26161468ba0918b3c140be8e06800b001401280b888e711cc0c688c492ff395473a818b08e525d609a8ed6816b02d4019497385da0faa3e3c0f70d023e343e3496b86060b64228850f0a1a1a3a138c2f3051208bc138423b8c5608ea491c22f05e609c2253c4a70152248a17cc0a503d904ce17c813292cb151c4db44bf85c212fa492c1a3059a1aea282c5ab0a09248e2e489128eff1394768422d8dfe1c0c35d872b045a1dfc0f2440f850e19821ebc51b0c950e3e28c85b28547008c00e80b880ff01fc1c74021854608b4207401b8042006c05e411986060462108c21107ad23d65d088f516c5231e11c827c849b08bc12640ef841e058c1828f9481d7189c463400781de001c07541b385c606ca372c6e50b29244e1c383df07a9241605e810c91f3169c346436f9eea0dba47bc28703d523d61438b3682071c8c08148e98b0e3ca2472c2210ec5238616c869091bf14f427a48c9801e02f2463c48b0c950dbe3a38352853f08dc1b741ff85d60d4a0f5c2e906a501f60ff807c83cf07ac14f81e6918b061c72c44c585e61312252c0411f7109c607284a504e236cc08246f184321bc2454c023002a026244ec03d04a1226e71a8e05018a39ca2e8c5d90ba11216529848517bd21d600c800f0135217e17f8fa690a3009400b80968c830b7c320848b0d290bee17d8ffa90970ba41894849813603fa3b7c5130edd13ae27584e30ce5200e2a486728fc304bc09682048fb312bc08547d585ba072435f426d9b6609b202fc20900be08123e9c2510f6605423e4c5190b691b7617985f487471a0c36e426784ce2e8203ec07d07451e9e3d38c108a133e3437144ab8956142406280c91c651b8e24980f51d061b8c2bd80a08f8f123c37e859d0dc5070624882dd03811e9e3d38c128f770b740a142538a32094a3dac2550f6625e432241c98f66072412847b384a2147412a47a78d522e823bbc1a30eed1e5e041859303791e2673681b71ca51e0e2df8ea08eff055c13e47278e4e2e823bbc5c50e850f3611883cc824b1bfc38186bb0e5604923b1c30306311cfe6e38e63030e394a39ecdef1bc206246fa473988962efa0f4c5cf03d11c9e0f78c128e4b0f7c05480cc8e431044183c4a5060d1c3e0d2820f03a91be62f1854c8db71b6c76d8a411bfd1b6e36d818503163b32372c7b10f4d1b8e33f87cb014212cc2a0839c81c3179407046db9bc605fc6f64339867e0ce401f81d28d170bfc108831889db139c27685dc8cd715142ef464385b618fc2d7868e8bcb046c4f2459b9cba09947204599895e24922bfc35d1c2915be0ac8dec80d301a40e945319df23bf40c68dec8a13371c71480cb1cd1133e61d8d1d031a34b2255cdc71b86031c6fe44979a3a33ec0c08c3a891b1ec42ca44739b8a37240c48dcc80b3152402c817288a315bc4d8853b0d390dc620d847881c303845d042759b6609d2070c31101c106fe18681be84cf175460840e193ca099c16f849301fe020408780e103de0df4741863b0c7e161c2d4859715d2230445f8a5709ea11441b84457891a0c4a228cae905de12341a984510e7202cc77a4451842e059c2b1819c86e30bbc58d83711d161086393870286e32c6c0998a5684df0b7c0ba41ef8d5a303a0f4c5990715074609e821d03ad06fe2ed85d90ec504e616f82548207161c0df40e181c209bc4f280f505ba04e411883c904a21474081878303a2124c07f803d06de05420e8c23101ea0b741378305058a1e0c12883c90a3a3054462871904fa058c0fe8508820704e411889e5079218bc16e825101ea03841378c1109260dc407f810f01021e2c741858703a202cc0bc857f058a0c2458e8a5918062bac74580a503461c8439287231eea1ca43bf8749020e040c16881e903ca0d4c22884570a620184210413984ce279408782dd092603fc070813903de1c340408a57181e2fcc1f5c3eb08e512363a38f750bea2fca242c3df17e111ce2fa845b814e1cd20f7c2dd1822124c1be81751d0603fc087863b0b52304c04085d702be249424b84af0ce614ec3868a5717e6029c08387031eea1bac3a380cd07b2186c10b873906a62b7c1ef8ae28273279416e86e508b6099c24980ff021e02043508e830b0e2d8c6078b1b14ae19ac60081ef17c212fc09c8ae883df0fcc24181ee88b7279416e80e11822124c07f810f08b63a0c2c380810dca11cc58d8ae914ae04e616481a31d1604e439044738dca2be45648e8b0df21c8222dcc1107a7)) (q (ReplayFast.packedGroup 6 0x1a014c34d026e0af415b827b005201c432f84c71992343c13285eb16d1131e038865f0a4e014c0bc804b14161c7439782830f46170c377823d098e19dc6b544c78cbe05e41b981cb190a00241ac836d2006363a038c52700a605e42f4821d00e215742ab836d06d60d9426384f90116098c505871b0f0a1a6432d408b9a0e340468280891a1d01c63d187a90f561cbc0458283141633240248265052219dc11e83731a0100a609b8527069a014c15e82b704f605e40388029043a18cc6648d13009218243018d071a1e0db427c85590f560a0c439463380e2149c0258a0b0f7a1cbc1ac836b06ca1e8c2ab84f70c661c5611e86ee8c671a14341812b0c660dcc4da85431ad900a6038865f0e2a13e466e80291a1d1c5629385570f461cbc38a8a0b0eae344a38ac7150f87012c37d4715999209945b440718a4e17a432f80711a1e332468984f90eae156c3d189a9071a1c523abc3650e2b037468240718bd2197c293804b00e21cbc3d1802919c23374793836501ba335232fc6850cfe1d5a014c04b00e21cbc3d1871d0506149c377823d0cbe1bec03680091e4e13dc0148155039a072c642465f8dde08f402580710e3a0a0c33b835906ca18cc06e8d6d0756109c66087151b750376342868101b918ce327846d08e210f46af83ab083a109c3194053832a313461b8c310a56197c029875d18aa150c622842f0f85014e0bc8ead0e5e1e8c029852b0f7a155c1ac84fd09f6310c62b842707551d76342867f0bd217ac6288757839a1f2232fc1791d5a1cbc3d1852b0d0a1a0c340812b181e310c27e8be30aae31142f4832109ea146462885eb0bba315209bc34d032a0af415b827b02f21a0c34081370cbe153462c465f8d061a0432f8d190a9b151c2a6465f809603042a38da919ca3a9438e82830cee35cc3ab83590756109c32f467786d61d72060c04b06421a1434186810256303c27a84f70cee2d6c2a680c119c92d6e341868116b519de34186810cee2d6e2a68da88cef1a0c340836b1ae6153621d8676826f0d340ca82bd056e09ec0bc86830d021534607813716ba2c9c5fb8677180610ac3e1874f86ca0dac6af4137826e1a0c340874f0cde31623a7cc150e9e2d6a60ac6830d0219bc672474f84c230543a78ea51af5305634186810e361c745cb82831d5e01b421580310cee35ca5adc6830d0219bc68c454d826e0d340ca82bd056e09ec0bc86810a4615346858c371a0a34641b28b5b0da226a41a5842b0ce12d6e1b2887380da00b4656454d826e0d340ca81790a9a15046d48c5919ca361c1b28ea50e3a0a0c3abc06d005a33122a6c137069a065415e82b704f605e4340854d0eae09846188cd90ce233541b284d90a461a0c33f842b06961d7c3b28fab0f563a646718645084e107466884fd1f811d5e291819502f21b5c38e87650eae10ac4398cd500c232da439c17906961f0c1b28cd900c232ea3e1c1791862018461747578d0219c22e1c4f90ead0d3615e82b704f605e42368471033a1f0c43985230ac614e429e843d1a7a04dc15b82bd04f6347469282c1056e0814340834d1992344c132842f15f62d7c2e18b5a869b01c438e8765199a098c340842f069a2d7c5ad80610b823302450c2630cfe1a045a5887b96de1aa45b8487382560af415b827b033a144c3e186850d06303c27a8321057a0adc13d88a110e62c9c43d8b5d98b2361c1af8d7290f721ec131826b199d2c9e61b8d0506be3402450c321057a0adc13d817906b21e3467d8d3d04c621ea3c6ccff199e35143c68d5c90e711b42388321087a0af415b827b0d0221cc45088a70cae357468c826119c91f0e34186810a7619ba32fccc50e2a3702319cc030c6633246828cad1a2a09942178249164d18ce131863319c632ac66a84fb049218843e1896c8c673a9438d87850c6610bc6c18715196d18ce131867f00c22d74593865f0c66330a607c6850d0604ac18f851f09e9300e294852b1a092fde6bd8d6706be31325f8c4fd09f635ba5f1c4fd06ba2d425efc52b0ab50d3602a842f0699034629580d08eef02b43bb41bf8d0206fa0d3c2db1efe069c2f041b9907a06e44454bd9832a2f460e5870a93e314dc4f849438bca250a5e1c37904f5096616d813d04b12e5616c817496fb0c3434e4b678a7a391a1c5c59d071525fe05686d48eb312d43ac447388e625fa585cb0b06d60d9478e46e385ca1b8a0f7c6af03dd1486179852089a306b426847e1805e000a03bc7e100ed2d56153827e969f37f40be8efa95bf144456f4b2f884e095205bc0a5016d2c7600c800f012d18c62a584f4876b0ed43184b0f86d63c42585cf2106be3c9257ccdff1bf20d746fd4aeb85be1a52566c12b1599125616d81d5092a0762571c4930d2919062d4864095bf00fc19e4acd825e0752560c47f08fa2df254ac47f08fa2c2a541c5190b75299e2c3800094b3146c7434a5388fe11f44944a4989760cdc28d8256948b37f40c08efa9483144419e4a3b890211f45ca49c78cae2e623dac47f08fa271a1b8c2df1ee61a5211ac7b504660af411a8370944b12441db4a1f825604b40cd4a038256280a507c4e109de16ea4e8c48108fe274205cc011001e02e24eec48108fa2772501c12d032d27f628b83368c63145c31849f78612199446341058d920412462c68104623b1239ec8c513fa) (ReplayFast.packedGroup 6 0x3402044c12b0a3e149c67f406786420d04003868508ea0b0c23684670256019c1c4851f094a303c25d83ab0362149c4b2823d0a46150c1c8841d011602246df84271b76188431b87bf0e5e3ab46704089981e148c37b84bb0722001c1c481b10f4a1e8c38b872f011215e42f585948113001c0448d8f015e34a2044c46d064204ac233868508ea0b0c28f8965011201cc7568cdc8117022c68985790bd61b942e14067800e358c0338d6f09aa34043b0805d06f209743d7842b087635b46b9852509a6188477944d582ae14ac02581911ada134c3d1872f0dae09740368cd104d635ca269c5c306a1019e19083410d0a1a0c095851d0a4e13d40338d411a02064429180610be235b2142c16106820d6427c82851ac60d466b580db1a410a161d5842709d9063e0b0813d06b2001c6268c43071212ec0c7855309f2154462885ab1561063e0b08c43181e150c62a83590756107425d8391000e129411e8389036204f4626835109a613540c78c490be6109c62b86370f821ec42ca8284831f05846218c0f0a863154095851f0a4e30dc1ac8523000e0e2409e8c4d05820abc044900d031e076438b875d0f4a130c2ab435182560584621851f0a4e30dc607854318aa11b419084670d0a11d4161896518b2049c1ac83ab083a303c2918007094a08f42138c570c4218dc3df8f790af20a1662880af1875063e607854318aa12ec1c88007071206c428f813d189a0b041578089201a0764628875d0a5905860c7836b025605842938c370d061a1419084f50a863154236846708ea0b0c4b28c59000e0adc15e8c31050a09ac1a884c3830630fa1a8c6810d3229da0b0c18f06ce0dac1ac8c49008b147428c84d909fa0c6c15b82bd04b63f34022805d186230dc6288c57185a14ac0c88c550af2078c0b08c5904f601b20b0c1270c4209ac26b871f02c1063e09e818f189904f609585130279064634286810a860d4430485dc831f0d6406ecd4d000e0adc15e8cd90082342c13d82610302001c53a406d8d061a042a640418ec220a41bc4007800e01041ac877d0e35010603687150082196c003818f032205e4095854b0a4e146469684c301b913de024867681bb333402480dd0ab9130e69886850d0217a42f585dd1a6901060208007031e3482020c4c300da001c095851f0a4e01046bb44c38cb6001c0c7819102f204ac26186310e36152c2938c0f09ee34b42fc85590f4a3eac37c8d208e3701b438ac007031e349237cc0311dc118c6003818f0c62197e28c8d308c6301b4003818f02563494293c6850d060c8431844c38cb601b4003818f03221a14341812b0a46303c26185271af6367c190851909e9149e0038191031e196c2918c0f0986149c0368007031e1a1423a82c308da119c0958d251a7a34c4190851912c9130e26185f91a59130e0bc8d21098600c41ca832d1f561e942ae8d2c8cb7196c003406d800e01b432dc18f187519663d28fab076230ba1bdc7a313520e346184041800e063c15782bd06f60eac21382550081160e6d480b1871a3362036c007031e06446968007031e05e434286830a520d94036831f0a3e278c2c18f270aba17a432c86850cfe34c40588d288cb317cc69a4583800e01b4607854906ca063c3d189a91a7a0e34666406d8cb2001c0c7806d1a7201340bc86830cfe147433b86d31f56191420e81b480db0d94294804d02f201b42c186a280db1d9c36c806d005a32d22c1c00706ca334421586830d020e342c18d728cb3001c0c78d2102f20d9402680dd0cb118ce34186810b071524336453586ba0ec20dac4fd06d63f02020c37300820b0415781b489db13e427d8db11b2e02246c144c79f322f7a1a8c68505820adc34085430b06080c2f341b58f5a06d40ec434d8c06197a107c319114104f634286830642237a09bc03d039628da06dc60f0cbd019e3428475058611b42338d731abe0c844b240619d52282a029c68109d9001e0bc82b7057a09ec1a68195000e30fc67f8d4d009614ac0308d5d00ce036c6a080dd0d061a045d285e90cbe3e440298d5081bb1eac141867681b730fc0ca8d4d00ce012c0bc868508ea0b0c236846702560c7c28f8c0f12ca15046a28d5501b61e8c3d589a905062ea41e180091a921eb463840db981e15046aa846d02560c7c233868508ea0b0c28f89651a8a010461f81951a9a019c0bc86830cfe036c6ad80dd027a191a06dc52b09f6036c2ac8d490bd606d46a840dd86e60abc33f82bd084e1e62033c36b06ca35046a28547181d01860038c3f19fe012c667834d032a35340bc82af057a3ab438e828300c2019c1ac836b1a820dcc038cb2f0755019e3c38cb080c30d340ca80071a9a33fc0bc8ccf1d5a1cbc3d1852b187e08740e68d5100c20d946a280dd0b863552030c4f919fe333c756872f0f46193c295878d0ab20374029c5eb1aa900ae01584f910a500a61cd832c800f0d340ca81790d0a1a0c09581370c9e014c0148d0b19b2012c131853514161c6c38e8b970506019c6b3803100da0d645fb83210dde08f403080710282001c27a40719ec205546d284d90ea610ac7234061801e32ec1a8806080cf05e40ca8d0b14161c74141871b172e098c3278c0f000e1c541b94007832a342c02581790d0208740e5820f190200ac004806706b2031465186f9017e016c08082970856))))) (q (q (q (ReplayFast.packedGroup 6 0x34c2074c67f0d122a42014c035005100360038c85001a31b2044cd5b000e20d43428683056e0af4095851309ea14fc29d827d1a2a37041318a6e80b300ac65c805900e3063c0038a9a80b3001c1ca8397197e02cc63040578b8e170441f8459154900ae003867f0d02015c0158ab9156e013635386a515561014558402b80ae01340a984fb0a520224027867f099e036c0b086890bee155460b87a50f4610047d589a917ce00ac61f8c43030630dc027800707220e6c61481cb01d221d461687db13823152015c04d02a613ec0278007031a06146a08cff006200ac1968c710722072c074887519361f6c4e08d5480af013c003867f0d02130402b8a9115261a9c54540578982054c0268057011201646a084fb0a52013c26780db1aa217dc2aa87a51f5614d4658405989f614a402780070cfe1a040c68183099e30dc0388c590d1217dc5e68bc51782155430486af0f4631545bb89a91382086402c8c2c82a7015c0448da91ace013434182b70d020af40a984d90a3219b43378d9f0856336413d8c4d1a5a06d46d18609049506d601880550a0e18bc0278007057a14bc1a5875f1f560cb41c8839b1902072c32483c90139054e02b80891b5201346a68d670c5e001c3428683055e119c15e8471025609542148cbb02a6092420f801714d613d462685490302342a026c057011201346a68da51b5206d41a48d0b030231321a4c67f0a3a1a0c1c441b5809a02246d2851d01f2367c0038d6708ea119c69684cd19020efc1cd8a9a81f3036c696404d81f2015c027867906f61e943d187ab1f5626a4141804d1ab6308c6b7834918ae14a40188fc109ee1a8c055832d082212841c3848308650136027838d036a32d4621804d0f0d0ede4d4872f0d0a1a0c3408831152613d42a485411a0235b445185c9025106d628e804f0d0619fc322841d065e06d401c8c2e86f714a4027837b0ab60e3628e852900ae013c341867f071a35746a08cb10072191420e832f0ea226a41db8633199e10ac02a834a876f33fc0c28c3e871b06340c18c370a3a1a0c33f8c5907131914220863286f7013c6ad855b0693063462b428597e214a413fc7650f561552057ca91151218d45344057811202bc02b827f1a5a001c34086091b461a6455c427f8112133c3048da301121a646a6864f068211b415b8681057a11c466c843d04fe10bc1328b5e815f02bc02b85e90a66013c27e8285069215543d189a9071a333a1a4c5e90a66013c0c6837b0aa90a1600386811572013c29985e9174a1e8c4d4838d0d32013c003867f050a2a4435384c115150a1600382af056e19fc3408405155a0a1418c860919c10a1653e86a7150102be02b8089015e1a646b686091a4102be6b38d410162001c05740b1831a310a057c6811571015e0578089000e015c6b38da30162367c696824b1a160a1462683491a16193c15b82bd1a9a09f40c0826314e50d2662680310a06013c1a4858d065a1d44397808b1a990d2662680070cfe1a041a48abb06a306046a643498d5611344a142859b3e013c33f8681050a0d245e686ab09822f021a4c04f08ea119c34086a50b1e163456e8bb503960efa142c04f0cfe1a045e38bc50d4e13045de40b1809e001c342867f016614642d98c81072200d414280b106590a160278d4d06923362058c04f0ea226a40584057815e015c6b682851b5a036c69a428589fa14cc02785f70aaa1e8c4d4838d19c1092e342868103ee19aa02bc533009e1a1434085e30bba077c2a280570f46092c68084fd0aaa17dc68780db19f5092e299804f01f215545a885f7041f0614038c07118a103e627e84f906a1015e02789a9071a015c27e8cd080af013c4d4838d0e5e332402b86fb01f230fa057c0af0be21a042e641619aa2063462840af81121a643408d2d01b6367c2f68c1881270af412a408987020222045c181141502260448007009e2a3c045853f092d022e289804f0d0a1a0c15782b70cfe1a0409584f5114a229c18c86a9110102263088285012501c606d8c3a809f001c15782b7057a0d6404480710a2602bc25d80e316ba022c1c4804f0a7e2c9c0b0824b0c2209f41078c3e82c30d6405784bb011601c41c48007049618440b0438987120d8c1af8d62871331241ad8c42809f0d6405784bb011601c402781611875022e1ac80af0976022403880070a26038c5ae86850d0619fc340812b188a357c1b48d7706ba360434c83890a7e13d474b808b11ba360c3448d7e87130d6405784bb011201c4003851301c62d746228d5f06d235dc1ae8d810d321a045938d2501b618446bf8d450bda060455a435d8a721ee2142c18f000e11d423380db17a20efa0c7c00708ea119c1dc80b3076d05861af8d20815f01c42898359000e15d42b98539015e02cc38581cb02c2404430c416180e2001c1ac8575015e1c2c0e582af0a2615cc29d853f01120adc15e8b2716ba09f418c88a11a3902be003847508ce02bc1c483b90c160efa057c2c108ea0abc23385ab077a18440ec4071815e02241ac8007055e0af45fb8071094902be0448359000e02bc25283ab015e0abc15e8b2e815f1d3c622835d1885022e30585708113063c0b0813d0642001c3428475058611b4233812b0112359c28f84a50a4e25946858da9047a1bbc6a6408982c20d641b6828500ce06340c280890efa) (q (ReplayFast.packedGroup 6 0x352402cc18d189100e601a802b031e00e4029c0b11a5100e6289803500a600ac0c7804f000e1a14341812b1b1e00e46c9852f0af2016427a853b0a7e366c683808918fa1c2c057c1cb1a5102260938503063a1a041cd80290ea226a47bc89f10ca22fa202cc0350056363c01c8d930af2014c2818513031e013c0038681002e3f140d88059099a31f41cd8029116e22ac3aa85c10919016601a834c807300d401580390c0e34a201cc6850a721a042ee403580a600ac0c786850d061a0409580350072144c29c84f500a2177402c8395116101663038d3080a31a1433f85ff0b6500e601c805300a20e5c0038059016631b202cc03900a601441ca8d30807300d40298051072a0e5c02c85e90056063c02780070162367c64284cd026e1474653828500710166015818f000e1a040a98d9f190a01647c984cc80a300d4029802b031e01440448d2d02a6367c34080af03f6178a057c24b1a16140c02780070d02328c7c989f9099a1d7c6408fab00510226028802b031e0d0402785fb07062ec202cc0af0d0a0b0415b86810bba178c2a2820280a300d4029802b031e013c00385e900a2016405980b11902022462e80af800e10dc67d800d030a30ea02cc0510bd200d4029800d0056063c02786850d02187405780590112031c09b8c69030a30a2063cc93030a30b2044c4fd0a5209fc01c4059800e19fc6cf8c81007a072c2668a370a3a328c6d283c50d122f5a028c5e9006a014c015804f0d0a1a0402880890c3a01646cf8ca30a0600a40fd87511352179c2a0858280b3014c0278058815f07dc2a285e68113014c2f4802b031e013c0588d2d00b314a427e8fec80a301441e280c7080500d6015818f00b200d46d680b11a6900d601a85e900b200ac029800d031e013c342868302560e5462a80890a2605241e28ca91a6a1f3468981811aa9022662a8da3031a355201ac0590056014c0c780891b4634d428981531b5a140c0278007099a321c01a80290eb61b648008c548113014c02c802b031e054c6d68395009e17e45e98bb1125a0fa4226848480b300ac0c78053068201641e180af009e02240a98d9f0be60e0c5db41538d0a19fc1c740af8056063c0298059015e014c00380b30056063c0588153036b0e5c6364153878600ac0c78341009e0e0c5d740af8056063c029861300b30f0c34286830256144c02c88bb09e9016628983c3009e001c34286830cfe14fc02c85b30112343c451875f1a623eac2668c85006a0e5c195832d083a141c3228db081130e542f78bd280b3013c2b08bb880a700ac0c7804f0d0a1a0c33f86810256358c0578d670a2601646b585b30bfe35b41e188bb09ea14ec2b080531ae501660578d670056358c342868100b217a42f7884f1ad901660158d6300b235b41e1808880b3161c0578d670a2600ac6b1818f000e1a141608683055e04ac29c84f5002e054402c8c7503b20e6430388ae80b3001c0578d670a260162044c0af1ace144c0158d63031e013c00386850d0604ac044814997a62ebc455856109e903a61cc80c707f902c6342867f0a3207342dd40af801a02c46a040538d322eea01cc051078a2ea2006c02b001a063c342867f007235ac28c85bb039a348201cc02b001a358c0c7804f000e1a14341867f0d0204ac2c380391ace14a427c85f90ab21e8c074883115222a1454685930732298463a81cb0c2e02bc1db89e31ae6014c68040af809e001c233867f08e214740a48429015e35ba074c03900560d041c1405393521cbc18e812712da27c432a86571ef22aec2c58a9e80730034015804f000e04ac28980391ac61a14341883109ea14e46b683c3150d00e6289802b001a358c02780070d0a1a0c0958153007217bc6b6853900a613d2044c39918ea01662668d2080730224558400d8056063c003800d069206d4289800d0a06016401c802b031e013c003812b01d209f420e832f0eb61b647ea8c4884fb1a0c33f864481d31a1434184670cfe11c42148d9701d2107c54d8aa71076163427a8561154906d60068059007200ac0c7804f000e119c33f847104fa1474214837b0a5206d46cb841f154e2a5c2c68cf0836b3b847cc81b486f7362c6d28395083e2a5a13ec00d0a06016401c802b031e0c7402780070d0a1a0c33f8681025609f41bd8d8b072a2a7441a8833153e0cb454c858909ea1d442f785230e5e368c7bc89e30a82342c6d4865312d90dee13e800d0056063c003837b072a17e454c437b801a140c015804f000e0d342668c7d00523eac3d28be2869b00ac694427d8bd200342c38059007200ac0c7804f000e1874266827d1b160d261ca8a9a84fb140c29485590f4a3eac770802918f90036015818f0d0a19fc0068d8f0a3216ec0e68d2882a71a143418a8f0113158442184f4801b0164015818f009e001c13e8349069a02240a9841f151220ec1bd8d9f190a00f4006437b800e1a14341867f025602cc28c8c8109ea15842d94089800e0e5c54b841f011236921a6c02b031e09f41a48059000e14a41bd8397079e2a5c2f9841f1a7236ec1a68db086f70164015818f04fa0d24294804f000e054c20f8a9719e20fcc47d43498d0619fc28e864484fb00ac0c780071536001c027827d07b62a8a13eca8f088e2aaa0dac5290bf22e920a9c0071b6202cc644400d8a26001c00680b3099a) (ReplayFast.packedGroup 6 0xdac2bf405184263f2a027c2d30de1013605382fa809715043018fce808b136427185b6808313fc2ac403996162be201ac03b065d00ae3538ab680532f2c3538bc8801b0fc45f24007801a00ac0148007094a11d416182af08da119c33f8035066208d201ac00d02b600ae157800d0756109c0038093094900a6006844508820eaa006c00d005201742a587b70ef900a601c8d21005200d4027802b001a04f401c8d2d0bf21be47d587a507a233ea01cc035001a04f40158029009e00e46b38d0b0062140c1ca804b065a1d6c36c804106a201aa020c00d027a00ac01483d9031e03240658ca3026e320201cc035005600a41ec818f009e001c34286810bf213e401c8d01030a0f4402087a303be1cbc022839918ea133409b84d9193a0f042f38d6c808b00a41ec8070807300a401a85f90056013c37c8fab0f4a0f4401c818d19fd00e6027802b006a00a42fc86f91f561e942ae4035801a04f4190802b00520f640c7804f0d0a1a0c0958039008a35ac6cf8031072e321401a8dad0a8613d428e8db100a2343c0c2804b1a6204dc65380c900990146022800d006a36b4003805d0fb634c2026c06b0da63eac1d88cbe806b01146b5800d027a367c27e831b00520f6402780070cfe1a0409585bf0be614940268d0f0a4e14746d88051006a185c5d28a8d156a2acc3d28393154210fc02b4051808a35ac014800d009a343c02e80070ec2152c6888039072e321401e81cb029a1ae421d8fd6809b011401480391ad60e5c642800d027a367c015803107b2063c02781851fde329c09b8d30808b00e401483d9031e001c05980b1036a00a41ec818f008900e601483d9031e00e46b580458162348201cc00d027a00a41ec818f007200ac018800d00520f640c7804f09fa25ec3ad8fab0db21e94026805102a601142f489e680a30134029802a809b00ac01483d9031e00d40c680b11aa100d6006813d005604ac6968d31030a14642938cfa801b00a41ec818f001a00d46bf80b11a4900d60068d5f006a35ec01483d900560e0c0c7804f000e0e54542818d1a8900d6015800d1abe00c401483d9031e013c0958513009a35fc2818395065a1d543d88035036201640288d8080b317bc2964035801a357c014804d1afe0e540158031009e140c19687510e5e144c00386850d0604ac7e2801709ea14ec29f8d871a0a022c6a2402b801a00d401540518d0a1a0c29c88b109e90136006813d1abe144c01483d9031e013c00386850d061a0409580b302a6014463c8d81072e22c427a853b0ac20ffc6c3402b801a311401483d9031e00ac62880b118750116190802907b2063c34286830256146405884f50a8634d201ccd9f016234b2015c02b0b0e0c8401483d9031e013c00386850d0604ac6268c55188617e42a1839509ea147462b80390cb23a9a01ccc4d0a5630dc02e87db099e187454c402b8052013c00385ef189a310c2928c3b007230a41e78aa90eaa1dec0158c2d098630dc0fa8d10805717bc01540398052310c1ca83d9031e04dc61683c717a900ae1e380e880530034014802b189a00d609e8c44805700a4015800d006a35ec289800d009e001c340838101c60d746c38d810d322f2a01ac029005604f41ba80dc805300a40158035001a31140308c54806b00a40158039006a00346a2818d1b0201143048d24808b013c003867f0d022a3455a804d156500d62fb80348083061402580d0807300a4015803509f20dd402c83750a9e013c00382b7057a35540c68039008209ec6708d1314da099406040398a96151c68987c31b7d00a6015803509f2153c02785eb0a4a00a46908c3b099e15643d5828309ee3332014c02b00da149401a85eb09f2013c003867f0d02011401c8fab06ea00a40c68a9115262a340338031064e164c530821f0d5229e2014c03509f2013c00382af057a3504014806318e100e629285eb09f2013c3d2855907a2063401c8cfe808b00d427c804f008a1e942aa4045988600d427c804f000e3eac0148c29008a1332036c035001a357c6928c450a4a17ac27c804f000e0abc15e8d45031a2e943d28fab005231e4031c1cb03921922022c375008900d600680351afe036c6924035827a00d407c8d9e806b00d4030c37500b31df40c84035809e001c15b82bd006a036c6d6805906ea0184039843b178601b2030c68100c5016606d8160806b04ac01a80590cbe149a02cc20f19f5014e27b8cdc806b0c8402780070d0a11d4161846d08ce1a040958d351a6214644b280351a7900e61ba877c806b1a641ba8a928057063c01580531b1d00ae0158d63001a35dc09e8d8b09fa013c01a8d9301e21e947d58029015e31f201acd49001a35dc09e8d8b0056358c27e804f0d0a1a042a18059006a17a42ef8d29039607dc63e8d07098e00a201ac00d1aee04f46c58d4900b200d46cb8d63009e15743d28fab076232e201ac00d1aee04f46c583211ac61a1423a8683058611b4233812b0a3a149c4b284f50a46150c6c985eb1b36341c27e8d4903060184624402b9ac600346bb813d1b1613f40c7804f000e19fc095802b18fa00d46c7839b00523eac3d280391b2e14740448527153a298c683858f07a2312201ccd6307363524344867f00b22a7201ac6850cfe2a0a015c007007a054432482af057a1eca006c02b001a00d401c8d8b0113))) (q (q (ReplayFast.packedGroup 6 0xbb41748818869b1adc35788d08603234c17ec6b311950b0e340830f1f190afe1a688be80bb0fa402e41b78d622232076c0ed036e0afc75541b784d60b0c77c40ed9e360b0c759409381da024c153813102560942076c093060203b408d87ea81db024c17f82fd060603b4437885910fe21b40db8a03108d06de096812b02b204d476640ed812603cc17e82e701da046c3fc8879036e04cc3f241b7845e19f437f892510ad03b604982ff10d102be0908864813f211c353883c8127024c00a812f003a04c401180af05b20dd4162800101da161c37e809e815f02bc1c98a03072e215c16b8015004606dc04b8398836f04b409581b707290e66096812b1c5e370c0be8e2c872f0b5c3f74393825e04c41c982c4815f02bc3f243959bc63b5c0c08ecc815f00047c684ef09d2138400e83950b6a283c057860b075a100436f812d0256066436d8039105d02be16b80150046025c096812b140602bc7168e2f1c6205ec3f740af940604b409587ef015e032c6fb8de302f637b21cac2d7025a04ac76e8eff1e2e05ec50187ee8727005400e802301ea025c0764391825e04c416a8acd14ce0b121c7c30105b23e32034c2d5002a04bc0958023043e01a4566438d901e202435288108717223442d84ef09d2007401180bd0bc2221405489b6866b029c19a4389803a008c19d80bc87031fcc041880086f700540118097036622a21b7c36f0be90dd607a867f05ca3e3201bc2450d8600da1b8c847107a0d762568f5284f70a9c13d4351911e0d3635a88d286930a1c49143418b2e0d0417a846108d63eb4155858486830a9c1598fad08ca161219fc20f03f10cc633382fa865f0f743eb432d858e0a34189410b8bae042a070c3f707ea0f8449b409981c2250200cc019001e0262193c1ad07150c76193811d16c2046c18e8b48864f04745b0811b169202041938a2105da24545ab832b8bea0fa422d4327823a2d8408d8b4910ee1abc35a8b6d0dc62daa192c6ed019d0c8e15b869e8643199c3318172863f127c05b431d8d6a2dac18dc2e5092603fa17dc4af0d350be64bf87ce858709941308f00857f3acc1318e9a857b17943f142b78a823eb42bd8182806b142c017865d00690abe1dd83730005041624f8105096d0a1633988c50cd909fe01f83b5067e146c34a400b80160dc205ac00b016909f600589b88497002c2e841bf801606fa11ac00b0e21083e00585b88413002c6f8420380161c6203bc00b00ed07ee00585ca83eb002c6eb41ed801610220e4c00b1f3506f600585a2836b002c7b941918016259a0c7c00b0d25060e00586c082e7002c27a40278016009a017c02f1f910376003817301ba33ba0b9c0070312060c67440418a5201020b0c4d90cd9056e18187d882a70ae41558250829b04d40de408580160214076414997d21abc5c14127801627dc2e8400b80160474406400b9182049c0054055895a1a6a005c00b00a904f618482f4826f161c1e541278236203206fc3030d3903760bf818b186d03461b0836d1c1502be5a7800281270abc18c400b8016224435788d880d70b64378405d893612da02cc14f0245015e39a810680ab224435b88cc804b0d94706401f8eda1e52005c01f015e015c005401f80160c4425a81490245005e07487ce801703743f38093029204dc02e8127004a007c05d84e709be005c005821f043205440b9805502361fc202ac219043e0154053806b03da0bdc02c406b80d6397c308873c80d705f40c280030c22396202ac86310aa029417b81a304f203440f688ab0e060194395889f03ca10040be80028017009400f80bb00d6002c4318839014a01543b1400b803e009405d80a7001501ae181806b05561d8a02ac4e7003e05cc26f801705aa054406f400b89be005c3b182d502a20c8418f8e651cce394c7318e3d1c86371c39f8055001504de0a48127004a007c05d80930fce037434084e709be005c443882d103a029c09b885d061a175c09e8209040e0afc7dd873e827b20b425a84df002e084c0a8884d027a220c0a6888100ca372c3088472829b0c84191831f0802048c1c1860d144904f623f80830f3612da09bc0a70f9e0bdc7ba81ed0f220194440844b096e11f444440938fce037400f8025026e088410b821d110e02f442e884d0126053c40e40938152126c191831f0f9e09e438188830dd603343ff80810922024a09bc7e701ba007c0128137110e126c0a4881d017604f47ba8791096e120423f88950ffe03244414149803e0094259830f0676241209ec7cf0dba217443885d71ed104de3b182d305b2137c25a82d7002e0b540aa81370292009400f813d017a21440cf8605095505263e2830309be0c7c192895d0d3a118456a819f0ad610a4227413d8bae058c14941378ec60b54169801709be0554273801f026e175c2fe8196826f0c0c4ae869d095e13c2093c49b093e208207cc0a9122503c616c876281d31b2425b40dd8fce0fa445d40db85ee0be2068c1070bea029443140c98b4e3a0a063c6110819030617185a90d1d02ce171877481630bac18940af85ca3a0c0ba85a905ca124c00b80251091024e1df860f0771022e3a483528113068c039c0ad0e8501c6245806d8b523ca2035c5d70411019e17280fe80c708c417e827a80c31824050405d82361fb202cc11b0fed015e35a88d480a7) (ReplayFast.packedGroup 6 0x419f412f80020c82096c001056d049e00081268017000400540b5800202d2095c0010c51047e000827c8223000414c410d8002092a07ec001041d039e000820881bb000414e40bd800207d2057c00103d9027e00081c8812f00040de4095800206d2049c0010f1d01a6000819080b300040c740478002060a013c00102e500560008026800b1404348400186a20afc002809305aa00045668587008e04c4090811b00d20252000c0051406000402c87de8003000406e882a80032114002812f0256024c16a81d50b0e000409883fd00d20052033c60d1d05008e16f864a803b0b1c07e4005800a019c04b812f025a175c186820d003a008c19d80ba812f0014033835104320e22033c35100ce027c0338351015e025c16b880e815f019c1a8809705fa019c3588005025a04ac4468317042a04c4073884080cf0af40908066802b211442386a51081001600280af002a048415e4015800a00541a88096802b02bc00a800509de13a42f083a0815f0014033c35100cd005600a800506a20af404fc09f0d6a06da04fc8930d6e233a00ac005002a0d44096812b062e086c09882bd01ce21143588840812b025c15e40678602223a002c015013e1a040028309015e202a002c09f06a202f41e2810d000a0fd43f44005817a0e4c1e28015043a087c00286b50596208c0dc8975117100160338015043e0f140918095017a0e4c27984e109de13a40028351043a0374096886b1166209c43e88bd11860fc40ac832b1cbe020430783f281bb211435a83c5107902f600a821f111d02be07a82e11f19027e00a821f06a20e2204ac0950b560fca00ac35109de13a4270812d09e61f941cd8315062e0b0c00a80f50222047c7c68005013e08841b8806719260e440bd8c9a813f179404bc09711b61aac467401586a20b0c00a838c812f1ac435388d0802b0e6c18b8315025a04ac110809f07ba0e6c110809f002a008c04b8315062e0ffc1a882c3015e1f9427784e9025a007423a80bd0bce03743068611077a0e0463482c102f631c204fc2c306a221141e2809e81bb03741cb8d0b03c6328a1ffc46708d23e32057c86b10da1a9c05742c387360b5c3fa839b062e04c4237895d09e6138427784e90586001416b87e5025a04ac1ff8815014a32446468c9902f61fbc11085e087ff16fc0d187eb00e620121cdc351057f0f1415f43898736223a086c30f09660e24086437186a221141b883fd823e0b5c04f437186a22114415822304561ad4354837085af03d416b8130872f0e5c6aa817b1a250fd635a87e287e704bc09582e103b50f760738f8c86a301643f242bf86a20afc445414182821c3a1e8cadb1e5a1a6a1e7c61b0af618721e4c41109420e1c39d404186ca01021e3c2131f150ee61728ae280a70d9c02943b7800e3e02085c30d02150e762878ad4846b0acc11a4399863a26921cbc00719ed0e460038c8e8583001c632412585e2049214ec67f07390a6633f871280430a74010413f853204fa152c4a10549078617881e0846b0b0411a438f895e1b141938320871712bc190869e86f72ac43558ab886eb12bc1a6c2d906060c8e191895c85470a8c1a6897d05ca046c0ba8a7f0d6e2ac21a6c47f15350c2e0d285048547120455b4131825e04c434083030589089618682c481fb0bb420784c481db193c1a4406780ce02a4053881680cf2184052881e80b30f1433f805905c6019c1ba8f8d158a0e4410d88e90fdd019e03383150772046c1bd406780ce016417183c5025e04ac1a685a903b63a0c1bd406780b20b8c1e282c3036603b4181830d02463a0c2d482bd076e03f404080670d6e20941d8886681fb016417182c3078a03b418183ce81db016417182c3078a19fc1ba8f8d024623a43ee87ee80cf216c1d8881a80b30f1409680150256008c02c8081012e03f404d837505ce019c1858a03071e0b0c15186db06ea0c341e284e1025a05d4769838b057a03b4112438f802a008c02c809706ea019c04d80fd078a05d41a6430b802a008c02c809706ea019c04d80fd061605d4113430b802a008c02c809706ea019c1e2830d06160d361a685e4861700540118059012e026c07e8174854720f4409832b106d019e18a809280b30f1445f838f054601641858375072e0a8c1858375071e0cec35b880880b30e3c151806700b2007401180bd073205d4172814f072d0e6627784e90bc202841a6438f80ce1ff41e2806711160a8c02c82e50a1205d41a642a3878a019c1e74225869a1adc184831c80cf0ee418a83751015016633f84ef09c2019c02c82d9071e0c547c684691e5216dc30782190546310202cc3c507a20f1c16182e507020b7c1e48399143e08941ee80cd014601621eec3b707e20fdc2b5889887a30f141e7c31b02450f1e08783c707310d361a688970d5622321e4c39900ce0f1411582230636048c19d83c7872e1ff21ccc3c50636201a112c8010ff21bac3a583c50fe608941cc8806844b04b409881230ffa089447b87fa87330b641c7885f0fd61fd413cc49f04f1019e501806709260e62033ca0300ce0e661c083990fdd0f1608e880a87873e5c62043c181063a2a1dcc12f02560b640e98092871f03dc33f838e876f0fc41fd88ac87630c7c0528734875b0b6c128439b91ae1aa446942c381ee0b0a1cbc6af10210e5624788f88727)) (q (ReplayFast.packedGroup 6 0x16c07c81d10b52030405986431d0618ec234847b0516052402883f1175a2c1c5c6849d0d9e129a0e8c0f9136603e425a813b095e006c7a987c507ba2e340878a3308063dd43c8849b170611fc25b40f980b6006c35780f903a20304321863b13da0a2e125812f004e174c17d41d181f204fe35a89ea81f30f4c35a84b502762f9c2578f530f8a0fc45908b6f05d62fec0548387021e29740a2832b02ba1c0c3808f750102193c33186670e561ccc3a380bd027e074455b828b12bd016e02d80f9003616a474189b280b703e400d85a91d061abc02d82ef13d9016e1e386af003603e406080b3091607cc7b785a91d060b8c25a89ed00b6048a114c0a9014a293202dc7c50f960d1c0f1812f0126232428e850f146228d410e806100b61cf40128445151d03e600d84b5027612bc7a987c501f226cc22084b502761f1400d84af1ea603e40878a3308063dd43c8849f07ba272c25b40f98d6a2dbc5f38b3d16420ba414382c704120c4c52e874701423e7c5fd85bf093603e20a0c5a509b6136410e814107e9082617682288037006c0dbc92101bb1adc4a2401b803606cc057c4210d6e1ad460b401b888212d4057841f0842037432181b702461a0400d41b78842190c20f84af001a03d42848e830b3e106c09783f3171a2e0c2148a3281bb02bc20f842113660fbc2578e83077216bc104812f087902be00686b70d5e1ad45fc8be51832305c1c380dd015e27a200dc0f7014206fc00d40af982e190c60c84af17f202bc74181b714b6167c097815c81bb0b8c2578bf9070e0fbc4f4868117f203d4284849306fa06dc52d84791ede03740ae4429870e0572210cba70d622eaa20fcbad0d562e9a114c661063d02be60b8509183101460578050803703dc16d80a10f96078c187801b0cce232451581a7035215ec11481da883b0fa41fd8b8a87e710741f98a28883b029c0548a0885df12bc7a940518426069416d805103aa125430a8019028e0bba20dc4af0b3e16bc0df812f0d89105e180893884030b6c1004229849e08a205ac01903b1006e0f187cb0142006c46480b48017123c005441587e22712134c10d02e5037613480dc882711f44d743f3814a2c021f7c2e308c6105c34883f31f5903861f480e107f62eda1f3c3ef07ce0f6c49643ef926e0fbc493440f893e126c475440992061f3c48d42258d02069411243b98b3e07cc1dc407f8b0201fa202c2b10f31100e18f8b010dba2bda1ffcb2b175618d45c943fd92520f6c49943f58bce1852006c3fb001900967a58053004a3d0a047c3f707d20fc45d7408d811a023a1f9c5af0c95074e0d2821303a50f761f483f116f50f2623e847f14790f1e1f483f117a90f1656d8f2d02b50ede4a586b112890ed652e86b114b50ece4a686a712950e8652f86a714b90e6e1cd894f0d6225221cdc6a70d56251a1cbc9e10727046c02643818c9e057a1a8c0fd02bd049e3008e6880eb04c403a81268647058c463404d93c204740268c0682671084099404d87020dbc02680c913c101361c0804d13c10bbe1db8206809b0dbc49e84931d0602cc2d08597009a1abc1c9835115ce0c8c5ee82ef14aa0e5c5f7432382be03f41918bdb17da29441cbc08306550d4624980b306a10e4e1b78509181901361b78e830b2e16842c38493016624f45bf8acf0106043c516849f170e0f2c05387691eea3e7c02686dd12262e745a283918b7e04c2047c08f00290e061c0838f97321adc604438d841e0ec21c5c5af0b3e009a13bc2770c56200a1b7cc0b06de04744f0437586ea2cd21c4c5670b610dbe1b78c068703179449e436f8d6a0dba1bac63517fd0d4e24f835286e3126c5c3436f9732046c4f043538936291a1a8cb1915ce294413c8bda869b127c074831e86831a0c36542ef85de0bb452a432385da0c8a12cc0fd0f9508a616d82590452076217ec2fd06790cfe2c3855e85870b54161430b84260c2a198c2eb034610b41a9432f87460a12191c2e9143902ae05e80aa8643124c03643178952171405687cf086a0cba180c49d07b60e1c3e780ad0b921b5217ec01308350b5e0d2830d0bae084c0af8f9500be18ac2a480bd078d0b0e10f87788233087c08c429b8a8e0a6a160c4af0826122c33f868d1f5a18f415382ad03063efc17a42bf85c606cc19b89fd0a361a3a15ec51b066d0ade24580690d190a7628c825685371ae402d814e8533122c348868d055216b42ce80fd02621054086427f882e18b213ec68105ea3dec15380dd08f209a62be8fac8497173c1a042158b8a0bdc787420f81020c6a106c2ed06dd0826097818305f60c342a185e083eb0b9414d831b076a0ee20f6c5d30661078e18784b08323122c0c840ef8bae03ba0eec2e5092609fc18d403f807e3ac20e4c33713fa146c34641c5838a02a40528a4a838b2c440538a10837b126c3a3874d1f3e1d1437983d482771e9c09d86b50d5e306a09dc7a702762eaa0dcc1c5013504ee3538bac81570694154823703aa0f1c01e8014810f0bc474f4035860a0772018cb37180218d4608402f8a6e142c0188035005e1b4c3688fab08ba1cbc4d483b3010e04ec4b681290d4602ac24182cd034608bc13483c8836f296c5fc80a71289000618182d9091e00020dac2b11f1d00060008322832300041a6418f80020dd20c1c001071505ce000838e8263) (ReplayFast.packedGroup 6 0x9b6072826d0a410ace30180a0853311a4237837b1ef507660eb81d90a3a0acc33a420782be175c1998549040d09fe2d3824b02ea0adc15385d30d3a14ec309427b855209ea13acf6f054e09a60d783bb01261a7a0b9c24b0f9602842a082b680d3092c19180688273039413a84c4826305cc14c859d0b5a18e4086813081fb08c409c82df061a18fc07e417389a20a6415b863d0bb604c2005c00b0b3a16b4134812f0c7609fa005c48f15d61344005863f0bb605ca07ec63b01fa0434363832702da0252096c311074103f6247812d064e03f21d0c38b166d0e6e2ce85ad01f90e5e2d6800a86f704b434f401b85ca124c74a801a86af3dbc7d843338496057c7a98461008d07fe1c3835680d3092c15b80690b420dec04f41ed83fe1f3a0d3c1ed034d0ca612583330c9a19a4194438b930a2aaa1bdc0fd1de10d5e2508740829b03f41ab408b829a0a34391808a86a30e1c05483df0942109203dc07b12f10ce607a82e1044906760ce8b828667092c0c7832389b20c8a194c66501fa027c04243238ba604c218cc3e9179d07fe7bb81fe843f087c4f6431587e20d3200bc3db002d0c4e4f586a713d90c0612583510b423eb216bc2d70449070e2628ac682a7070c0a942e78182092c3e580a10a820252036c0c100da092c04a84610ba6257216ac5db00bd0a562a0832e847306ac11c428b938e2d2a0e2c1c51705099e57886af15a5093e0b1819a84730c144f7402989263a0c022818e800f001c01441ef896a107c0f786b71831087e35589e884370f6c58940e187e2126c07041fb95de1ac4576419183222e320c5c305064501060c58040815f02bc13341d1801a0e5a088c2e5022107363208994838b1adc5f241a985d60bb450941a784960b7c0c7809508c61a3c2d0809f025e18b20cec6b517cd064635a8bfa80670f74019418f85be0254348417b862e2e320b8c49b093e28a20aac6b7163d052e1948e7881c312dc37680ab81061c92042c2df0c7e1a3a01ecabd01062bfa019c91907b6246a00dc155007a0c6a006c01b05aa1a2c0064029834a0212006c01b001a00a408a80330366012e4a6890b11e2105c4974033801a0ecc014c01b023200a2015c90b015a24e2014c00d005600a4055804a8053006c08a800d005200ac006801b05aa12d4257830305ea00cc26d845106320edc47e81b311d2102c1f3808f02f502ae25787c507a1012e4a686ab128900ae00d800d022a1f741818029805206cc1cd4029809600ac01486ab126e0c04496404b91de1aac479402b92121aac4864029929224ec47983171261003600d82110019001633f8e8309260012006c44501c2012c006801b015616ac16a8779029606cc3b18029005502ae070804b001a06cc25a80ab01d61034199414b82e22b6c29f861481c3111407041479136060472f40eb87d20fec5fc40e18036087c025800d036612d42ba840d01c202ac11c8115017e0ed424f80a50762036c73e8081031a226a025c44500360b5410d800d0366046c18c8303022a0f3c17383a1093e016c0838f750f2211044ee84b6801b03ac00d804b1dee0b5408a8779028e111400684b5080e186c30c85a50b5215cc015853f0051051e222804b00363bdc07581150236003425a87dd05ce0f1c20386190b5227441d0849f00b603a40834029805201940a5814680b702940538b12801b02fc25a840b001a016c734414b8d4e2c842b78b6e828f2c8c2b78b70805700ac55c40eb803604540258315023610c405f821f001a12d4205821b04160dec474808f0006016c6e581871ce5023e33f821b05aa07340e1808f1e521a3c162814b028e03aa0a0c2291626029c509405b838a1aac02d408f8cfe07340e1808f13610016002838a8097012c00d8115017d02d62b38026811f0c4c347404b80360b540258115016a14e445a818f0bc6179c30284db0352075408d808f088a15ca047c56b011e12ec78f84410f6a05020c7c01b05aa012c3b14141828225a41a68b1706522c320a0cb09069a28e205ac01b05aa012c3bc80b515b612d40a083190a621d8c159818f088a101a0c7c61d051612ac2d285a90a86063c0c8414185aa1d8c2f140b585aa1de418c811b05660c0c2f1877f028206742a281fb016a17f20c8c08f099200940e8417f9ca639ac0bf8e5a831f0e0c21f83388097006c16a84b50436087c1f781150bc60a54205800d0d0212bc18187c50d3e0f1401986670096136c76c811b041606440c7868f0c9611a40d3824f03b605ec0408019088a003436f8337004a0fd21f7c01b043e0acc0d48032841727a435889ea8067178c019820a84732c843588b1e82d73eb4347848b1edd02ae55886b1156d02160b580ab010a0b12055c23902da02aa199cf1306660fbc795853f0ae6144c00181871bf90fd653283b113e90fbe0c68dfc879f0fa41fb8bb887730fa41f88b3080b70ee4052805a8773293c0548a1486672914789417b80060ccc0c4817b1e190cce79e817f1e050c4e12782c485d30ccc1c1428b8c360f3c2f341d195261a9c548405b814e2c5200dc01b00b603e41e988e281f3248435a894a80b7016c07c89b280b712fc02d40f980b606cc35a89eb096a016c0d9813b095e006c7a986b516421f145b780f90ee22cf207cc2eb058e0a1c104831314ba02845fd85bf07d202a40de405b8036)))) (q (q (q (ReplayFast.packedGroup 6 0x2d6458983810691075e00484b503ae0816064812283af075c0ef820507ce288a102c009050e0ff400e874b14861bac055896907a6281a0ebca4d003a2d620dec7a103790496175812507d202a40de898103460d444d041bd850e06f41fe412593460a1c0a780a30662262206dc20f06550026004810f027d01962b2840105d1002616480f9032200240af82ef0c9e036c032821701ce02c619180b081cf0dbc07c82c907d22d2c179829f065d019607c82c90322002406d80a707d2127c07383e11756120453f84b700ca0c92073c0f90592064400480db05de0dbc0af864f014e0fa424f823d024a120453f82711696039c5698135096e1e4c3ca87230dd61e5c066819d01021004157412581f20b240c8800901b62eaa073c5d702be0c3410981a50dc2039c074805f133e18541d781d681d3084c7ca40db85de0dbc0af864f0d6a0bb40a283491eea2dbc3a38323065a2adc10b80b182c60e24102400983220b2424f80f9064e02fc05b8f750f2202c400480db07c20dec5c9844107c203e424f80b70e062e1405380e906dd036e1648191064e02fc05882a1001303e424f80b70e062e1437580a707d21ad416383b10412036c1438b6f0f8a0dbc00483e1054a11541a6400982f203e41f485e906b215ac00482830f56157473e8e6b080208740ce80ab15dd02c607c82c9093e0c9c05b8f750e8e1c0c5c280bf0322029c07980b1024a0dbc15083e101d303a422a82a4824b0c9c00687c515a6088c5a582cd0346398c64b812485430c9c07c819107d20b242258a3b069902c635a80b1156d0a7e2298481053e0c1a146c03307e907fe24c84b70f223dd4079840907e60d340838b0316022bfc15081fe81630b1c14680b087fb0b1c42543f793d21ddc4c642a985522d52129c23105be021431f825282b3269c4ec897d12d2264c056815887ab0f545d642e785ce2caa14dc29b0f9503a607483e087eb126425b87911eea13145a08af7002e2d0a1f7c7911eea13144ce43e789322d4c57d801716b10f865ba86b51791005e23f801687470e8c4f6428985e60bb45a5426d85c616a40b58332839b11fc4e881cd0f6905660ac822f05120bcc136437b88fa0dea1e2c49b078908d611a80ae87170c441c543d588560a2a18cc31907f90be625482f8800b0b8400242778c6609da178c2f107a907be0f7872685330ab414c432389c60c8a000c23d000100be1af802e800b03d40024277857209da13ec27d0d350f7623f898687a3126424f8a2c849b0b3409a8289049906ee0dd88e2879b169c0b9431987e20c6209bc76b026d0dc624c8370876f1a840d3844e8747195c4d3429f973603945a640fb85ba08c414f80fb1c4e1eec00a420786360e8c10343a985be1bc20e1c1c3159d0e96240898e85ff108c084423985fe037c34f85db0bb211840c740fb81f608e20a8c7d302a227321d1c99f146d0d4e24c835283e30c3408681f10745056e2ed866702b50e5e26c84db072d07ee1d283a90c25037652d86b7146500060e881fb000203740aa806f06de046c5ca893d14a2262c13c89c883f707440378155000207ec1c989df13161ddc4ea41fb8726258a000c0dd000205541ee811b001a238c13c898c80030f7406e815500de00041db81fb02362e5418943b78002003416984af079a25743b1831d02360f4405f85bf0c12238c4d389d9014a0fa40448e5f02b225ba000c00103f7046c4e740018236000410f40e9893e1f3c1f080e8800312bc000800d05ee127c1db81fb1dee02dc05281a30f050f7606e83db80de0e3e08d8968863b0b4c47240dd809a0c7406e8155071e0fbc1ed86b503a20f741f38aee87bb069c1ee43ef871e0c7406e815507b600341ee81a715a60f9e13c80f887bb099c13c8fc687b706740d38148871f0374037838f0d5e0b240d38a5e871f01bc519431d809a0c7406e8155071e09bc09fc13f13650f560d18e9e871f0b7413784b5027612bc0e8844103220e3c35a8aef011216fc17a84050d350e3e1378a3b0f9e3dd43c8826f00ba03e218ec0dd00de09bc164ca330d6a297206ec15500de0e3c25a812307aa003457681a3044e296c24f80f303de1f1418e83db01ba0b2405b80a50412049405f8c9687b712d405786a1123e2e4423e841d06990f5625a80af0d6e28cc0bdc3d502f607121eac1b315a61ddc5c6415582aa2bd2197c2f304370394082415582aa046c4c9415582aa01bc1978a13064e1a841378a95160e2c6458682ed0d5e2c8c1948afb01ca086c082432f82aa0c9c0d381b9865e2c1a03cc23105be03d418d88c504a2227403c81b8879f1b2402e415582aa2c1a193c327160d010e12b8043084e29621e2c3e901520f52037c06f022a043c4d943bb8cae245a1bdc3f7096d0cbe3578b22864f1ad4590406f80de0c9c3578b3f0a12266a193c06f05cf1ad459e406f862212d4193806f1fc605de28488e280df0c9c03786af021e05dc17389ec82ef1adc4f4406f864e0b7c18884b5021e1abc1bd809d078e27b40378227081607140bb8e3280df1f2c050830f013a0b7c07b83290496069c22f85d3065e025430f868f056601bc25543b587d210521cec47f139d0dee3e3817503dd0c9e087813e8527175c1494235867604ea102c3050bae27dc11a8204856f0e7456a85150c290a3e751828f0c290abe0018ea3055d) (ReplayFast.packedGroup 6 0x1d405780dd003a01ce35b817b160d007603a8009096a02bc06e81b7174e00740398b68811f01d43c0407f93d21adc4d94075822a046c03a821112d201fc00484b5060601d43ee896b0532025c05083fb12fa06cc20580bf00b639a404780031cfa062473940a1801227a204bc07500fe06cc04b892f12160c5c49c409783a212640d98009121224b400b893680eb0e3c08d807f00ca01d404b80a105b226344d389d905e61b741f586ff03761cc424788e10c5e093442f897c81430b640048aed16d227a45fc837d0dba18bc37f8731049a217c5584075871e025c032807f0142046c4ec8075131a273c1ce81bb0b22028e2af86e906690286004811b13d1025e1c780090236024e4ec83f7132501ce5fc8aed163e27a40d1827906fa3a0c5f280730a2a16741c8407585b21bf42d6859d00ea1de2044c30708a6041203fc0090067046c105400980660454004403d92c2254c01e895480c31ed41a6403380c2002408d803300fe0224004806b13250226004811b001204640048b95010f0ed40dd83b0806700cc03fc00900cb046c4714033801208f40198065058601fc0af85d704320adc1498163051e26344be81351dbe3b5c1248e8880ff00240198065047a0b0c4b480bf0f8a0d4c19189d9132626341f480a7016e0bdc0d1827907621c0c7ba8089139e020439587910b7e07944ae80df02ae11842358665012e06bc1df83730f12017411086110e7a0a8a032c06100660024032815f05de193c1b7829302ae269c11782f302710196030849f01e600cc0048303017e019411087dd132602dc17b80a50dfe269c4c6822f192e2492032c00900c2127c019806502b20dbc77b85bf132602dc17b80a50e063dd4395879115fa2b94034c3a500b9019608c800880c300cc4b4403d834602a402e87910e52256404389508067046c004c0cd1242033401e833b160e08f400480cd007a00cc02680a10f961504331809f058214240f181d10676232456b87c5068e092c09785bf061e01a41ca82690126143c28e80611f420e1403287911f3e065c29883c514f501a60708065882601745c640338a1202843e5842b006601a424583cd08be02cc04e807e80670cec583850908560a6c05087cb0a82092c25a80a300660e543118065004d00ce21580330205028e284841308560cec14d8499014216fc3e58541049606cc17180c10b5200cc0938093096e09640a787910f2a143c28e80a311921ca43758a3100c208740f380cf004a000c1c1817d14f1040e2098371096e03863ca86eb135a260c05589aa807b0334490803d019a002419180e106660b944d940e1807a0334004806901c2104c5198b07069a0fa44d640e1807a1f14066800900d2013406483d300662b040ff8103141100f6066892101c203340048123009a07441778a0915ee2c0436e86ff0ed6264474180c90b0e00f41e58afe824703340b88009096a2e341028009047a03340708b0704da04445c1847f02460fbc02e4123819a002411e80e1160e09b40888b8308563a0c2c383e908fe0e1c25b87910f263dd43b5839f038504461f48a27140211fc04184b712b61e4c09b8e82820712645138a0107e211fc16681a3010612dc4ad879302063a0a070c1df019a0fcc0b8800901c201340e88111019205d41538431146616fc05b82f70e061cac57e89828223038402680cd00661104560834d1465038600484b5040a03345c681df001212d4019811101c20e3409140e1944e280423f80e08223033400480b308f60a3451940f7958203dc1fa8ac1144e038450040f795820fd451440cd801203340bb80cd001223c407b8917064624e4088890b06660b944714111893e005c49780c911c503de14380cd11e224e407b804d03a20bbc48081ed121503de066801d11e103360048111067614244c98111096a002428480f7029e028c125825900d21f1414d804d014216fc1758125019a0196032844e824b0cec46485a1014216fc3e585410a1212cc125823d03660b8c06083c71456024c287851d03b2076c4ec8061034200941a88383176503de08880090a120cec4c980090222142407b804d01421f2c2a08663013e078c0e8833b11922b5c051824b025e0d1c2df830f05d603341ca82690126143c28e80610802096c36d819700722a3a066c3c703760334373872915fa263207bc111014216fc3e585410012142419d842b0ce6188c1ca80c1078e049457d81bd162501fe2a084b301ee092c340848b02e604ac159860100fe12aa093c0c10b52188c0b586728223075c02681d105de1f140d4811115f62afc5098973162504460eb804d05de02fc3e28009047a08a40fc83e9096a110409184af04960df47418f6f0222049c17d41f9858e29345ac81eb850e08220ebc009096a075c191806903d607e4107879d0665083e50981a9162e17d423e83ce83f30c8c589833305ca27620f5c00903ae01a425a81df045202fc0f583e902460c8c125849305ca3a0c02381f9024f180c09341eb949a2fac23e834d078e03244ec41d7801208f40eb820f07d207ac5118afb05da17d4053826d0e062b2c37580cd134e020c0648b5283d700240f580c90506057c327834912d107ae1438009047a09c4141815f0c9e0d245218a0708fe020c0f589690e923a0c3b5833e85070074509427184da0f4c4c9420f949a)) (q (ReplayFast.packedGroup 6 0x9e401489bb008a05540d68599050a2df2004c00d006606dc25a80af00121adc176807f063602041958bf8801312d40068033015e001400b82df091e1a4431d8397036e01fc18d80810762055400580fd021a01345be864f00122d2a01ec03315a5005e59d86b716550036006803d002e0fc40198005096a04ec025826f029100f601e806104de005c0068033000a052423f806304ce03042d480b30c8618ec7418469069a01440aa4063807a013c741858700c209bc00b800d00660524041808680c30014006803300972cac3578b3e807b003401980a0802f00340198fc6801b001401e824b002e02cc06085a90366118423d8f5302aa003402580950ba61a6c29d861307b20d32025c31500c50036002803d002e02cc2308f5302aa0bdc23d8033001a01342d480c1049601d41948095122e174c072869b020a14ec1ec8612802f00f4025806104de0f1c00b8f5308c200f403082df1f5a057c125818f0a8e14ec17783290d4209bc3278101096a01940ee82070c1e0e0c1db4065806601ac0264061809600cc00b82ef009a3d4c230815f0c9e00f400280a300c2018c1dc8083009e0b9474183010b0e002400f8b2480c300f406480a8809700cc00b82ef009a057c327803d00ea09bc3508329122e0bcc072804b0e420c62025c91701ca0bcc0254017807a00cc0028155002e0c7c37f872300ca09bc35080611d060c6c2c3808107620fc45c18e8b15c101960028155002e00f4051827900c603244cd4063800a2cca00bc03d000a055403a826f0202005a025c0750d42294c082403d820200cc00282e7007a0b6c02585d71ef60b5a025c03d006603e40028155009600cc07c800505ce04fc3b8808f033900f6002803305ce1a04080803d02be175c7a982ef061a3dec230804f05ba03fc0318875141a019416281ab113a026a032c2770369018e01e82ef006600141738191009e3d4c23082dd01fe057c327830d0bae1a040e0806305ba1e6415c8231046601dc22f821702a1018e01980f907d2013c00282e7009a0404004806501f6018a032c03301ce1ad45b740638102001401982e701f20fa4053804f093e04043ea823101ce0bb402b404f80661d6201ec03301f200f4025c3e9032100f601980f9000a055418f8f750f220b9c24f813f05ba00f40408168807b00cc1d880f8806700cc01e811b043d00ce08a811b12d200cc034811b06060a64169806500c608e4327804b00da2784078830305320b4c027406d807a03ac08d806b8012269a031c065006601a408d86a1007a00140aa806303661ed47b8834c80c7046c01e8092809f3bdc0ad85d903e2025414e80848097094c1188202806700cc01ec03d0096001402783da809700f40028115143500f60318b9500d21a84027811b0f6a00140aa803d078e0d3201ec069009e018c0808b95007a012a034c11b0151018e044803d823601bc0348b9500c6001403586a1063a0ca403683a902aa1ed401e8061876a0182035c06f000a01cc035811913fd01ae0398069000a02dc0358154816f01a45ca8063000a0ee41a681cd07b901ce037800512ae01a45ca8063000a0b6405b8155066605ac2c3899700e6265205bc279132901a6031806f000a02a4169831d009e1d8c08c815512d202fc18f80a505ee1c0c7ba86eb0f2227641f4832b019e01a4040831f0e061cac17b80a5096a068c13c897d03ca273c0ab8181030a051c73a8401018d02a6002899a814700145614017881e24e400b892e80df001419d806e80c7001403a804f022a0554478840f05ee00ac08387050e5a01d4027811511e200ac002815505ee046448081a3063a23f417881e5122e055c0314075800a2442038c53f050100160028071096a07bc08d8071000a087a039c083003d01c60388073000a01d413385a91d0601f203ac00500e201d40a48fc7010601cc0518e830b0e00140388fc7010f007c043405d9d06165c1728217023e059c2b18198803f11fc1e5801f00b9028e002807100f901d6038800500e6032403e407180e201ac039c4b5000a01d409d407180e601c405185a91d06001403e40a380e20014050c4b5027501ce0388005037200140388267096a04ec03980a10192052413c80a30d5e043c51940a3800a043c52f40a1800a01c403e408797fa1abc5c6407d93661abc4f640718236264c03a807d00e6021c03883210f6a273c08a83f1069a25a2043c11b00e601f4043811512d1025e1d189e0811f11fc1a64075823601d2044c11b062501f608d8b9500eb00141894073800a01cc08a8fc680e701cc002804a80e7001403984b5172a3f8a039c005076500767408e4b085e39ea004c2f301ca0222002c009096a01d405780050a1201fa002c01d061a12d40048075015e023c741823d00fa02840408073034a073c16a800480e71adc5c681b7096a02bc741858701ba2b4c04b83eb038a01cc14440a1896a0c6c057409788fe020c0514073896a02bc00d81b701ba2e34053830d06fa3a0c28a82e501ea04c41cd864b16fa062c1a08a7f04561144039407d801201d40db80dd174e0bb45fc84b5015e036c047407380fa07f40bf401d896a002403a80af01ba06dc00e804d0f8a01cc5d38b1f07320b1c0f5401d801201d406e81b7096a02bc00e81b3038a0fc423f80970d6e0d345834097869a2c7a00ec4b50012) (ReplayFast.packedGroup 6 0x145c30e4001800200c200fc0011331006e00089e4802f0c343b9400d823a0034005839308821114010801b0052005c0b7851109220cf404880ff054e0aac09d81e90305005e000803d0002110401885bd1ab2355c75b8e091e6a04ec177801f1e32181c0ca819305f63b94783843b002e3cea014c001003600840058393088a1104087800d09260b9418d81f506fa3a0c064806703e63dbc2ff860b008e3a5c17d8029006a23d40198df71e220da478940298002161c04084390051006e00080210bd2002c1c984450882003400d85bd006200e41b9804105de04ea020c001006216f4006800b0726007c0cd803d1e7e3adc7048ee5027601243e282731e760d94294834b1d8e010201cc001007200f647a87c5027500e60008f3f1c123cd41b58bbe803f013c028401b800200840058393088a1104087800d01ea19fc24982e50636006c0fa837d1d0603240f98f6f013e21d40238627007a007c01c80d90e7a2aaa01cc04b0dbe00e200fc04f0446007c6fb8b0f009500f600085870102067c10b86030c1e10e417d8029805200f45748a571636304c0998e8a80a3088c78c404f80020e82025c00116e62b64596879f151500f60008b8f160a28bc5b98b81014a0fb40a5403380022efa010c0010bca250200fc0011e2a3b6c746812d048a2ca2006c11b023a007c09d801f001a043c170800b072603d411284af0f8a02bc10985d7021608ec370401f801a002c1c984931d0602cc2d7859f03de0c340c1400d897e0004014803d021e002c1c9813b0f8a23d400f878b001a008416584568043000459c8b6517ea013c1fe401f80021f1447a84af160a2ca45d18b81145e2d1c052867b059e03cc17b822f17120e1c1ef85f502ba0be437f87010c9e1aec39981e0801b000452b400b800e04740174007823a001a004c00900161acc3548c1880172e9c3528bac8013305c60d86ad1755001e0008b37023600cc00f800d0016001c0008687027608d40af8b6301da295a003c001001600cc00f8687001a001c087830b027600244a08a5715d22fcc1c5820c800f0004014800b0066007c343800d027608d4003800917c22aac52b8ae90b26020c176808a8017007c34380ae8013085c0584007801a175c07a82e1034a043c19c80ef0426001c0048237155e002c008897103a5007e087801f0042000417284a30d2e19f401989bd0052179452b804b0d7e02045f980a700ae0f9439c404b800203cc600841117e60514383825f01922f8201ec001092600a405985e480430004608401f821e000401480211826000401e8c11000223d400682e5003600cc386804b140a007c0648333147e0df474184e509b2020c325858700ba022c4fd404b8002006c172801f0666057c1be8e8309ca1364327864b0b0e248c35f805d159202040458a70807b00046088001001a124c17283010bc90086000802918260b8400680f500420b5c05740218002003413685e4801b04740068021005f000404c402180022cda006c10f0019005e0be802e801b047400b800d0d0e00f4188813a802f04740008a570002003401e878b00960c4416786870cf608f40798021005202fc58d8bf300b6005c16888f50dfe1c0c18486eb00a22ba40d18925045a090c11f82410cca38ec3238e3e80a3000417084bf0d7e2f840408724809f05943a3402180021a1c11e80310b7a00a400080f30f160c44167867b047a2c6c052801705a20e2c47a86ff0e060c2439580bf1ce2087457480211249012e00085d4807b047401e40458776253201ec11b006700045d0400d823a000458d811d0019005e175866105a100360008c11002e0034014800114ae0b9424982d10dfe05d474180b30e46161c0008be107822ba2014c0011281005e00b811d0002250a00bc017023a00042f28906802f047400080170bca23b200bc017003f00042f24017800224fc49a83170eee24ac0d988fe801b046c000801f001a0004064811d145e24745828b9f05a21c0c3958b89042a12fc568400d801a046c0008017003f04745d14017800204745178b81123a2c1418b87cf173e1c0c1e986eb01562b42006c001023a046c5c4400784260694182834101d205b400380bd03a9002e170808d1f1500260d2830d0bae084c02f4005815a02944874001896a00cc00081ef000a00040048033096a02bc28480dc800b0004019807e80030014000803300f900160878001001200143578a5e800b00240198a3280030024002806f001623c40008f5308c2286c52680b304de0b7c5038a431f5a020c2c3801e80030034002800900de002c4788155002e09bc350800114860f2424c83f1096e1e4c391896907a63a0c50385870781005e002800900de286a006c06f001200cc0028a1711ce002c13781a705be0f44006815f0bae0c341998549145203a4088400d800a0554019806f0012285c00581a7009a1a84473826f14860fc4194800d07a603da006c0090066256a005c06f001200cc1644009806612d400681ef001a00cc0db80eb096a003401980af000a005c00481c508fe00a435b82ed00fe01e40058b6915da086c0e840298066003400481c508fe12d40578005002e06dc080804f01ea0df4741863f0636002c01e81cf038e0d340aa830d037e017a005c4b5001a00cc0578005002e0df431d8e8301ea071416f81b70362))) (q (q (ReplayFast.packedGroup 6 0x13412e801901820054032809b001a0eac01f8011008a01e401c8f55003b00dc001401180220ef42d3805c802311dc037861300ba01cc13d81748003028c0058019018200540108671016a007c05880b3009a009c1d5803f008e29042888011001e0144000804304ae09440498645055a25e408984ab042e00ac050801c8003028c0268019018216f4000803280a30e5413780bb1ede3a5c2558193042e00ac00e805100f22d62023c671012e023201fc1c900ae0af45248068804f19c404b808a804302d405980a3001600640608015007e003401d80210c0e015422f84eb083214ec013403f80b2014c01f80bf0056007403c89d8807f0eac029845f067a0cdc05c80950056274c065803184ae0002010c0b7001a00ec303805505ea14ec761867305620a9c13e862304aa027200cc0a30156002c00c8021006a19c404b80ac8043028c1bc807e8033028c5b340158146008400a8019163a16ac01880ab01a2270c5b381fa8063008400a8019163a16ac00780a30182011c01f80310002095c1d581cb007500fe7ce85bd13ae00341008e96806302245208060802b028c0608021003e01340238015006213241d5803f0c26095c5bc806980020186041806100da01a470f40619c3201847ac4031801a001c04f837906aa151c01a80ad0502099443d80d8802b028c0608021003e011c05980b115be1f4404e876f00762f6404982570c5e01ac01480c10112274c3228e870116189406a826500620ddc03d80148063050c15382a9019a21ec018409d8b7a000404440478186027458e839502ea09bc01f81f31ede0a5c153800d1d2e011c311808b0552033404b40338066017403c80451eb1026605e80a301562d9c36680ac811f023c06f8dda811f031c76080611d7d01ce0fb85450bce1dfc26d808e80d701ac75d80991bb901ae053806b00e63ae2032c06501c23cdc0308f3881c301b40358f3c81bf377c0348ddc814300cc03c805c8137028404d8e9100d63a4a04dc0a101be0184747408d811a3d94712806b1ebd01be1d389fc800f01bc04d800700c23aea053c0a71bb1031e035806d1d9101f605b807c80cb381470180691c0d00ee01d80c700ca01cc6fd40c79bf201ac78e40ab81460304042c0c7052e136404240a18142374a02ec05d171902360558e1b00c23d6a045c08b011a01cc0358f4881bf01b40348dd281bb0eac289800c81b714e405440d98ce20f54056406f9bba37640378dde81032d2c3568b7080ef01dc04040cb9c5639fc0658dce80373ebc00d4087810e006a02bc05700350346243801a80b3016400d4035806a006a02ac0550035033e75a801a819b1dcc00d40c99e82006a063d0090035030e244801a8183112400d40bd889a006a05bc4ad003502d608b801a816712f400d40b18972006a057c2ff1b6d02b605680af1c4201bc71240af800e01cc7b240ad9ea2384c0308f4e815701a40368e20815315d400b856c814f01946ed40718aea005c05280710ad902962ba80170aed028e221801a80a70d7400d402f8982006e017801a804304740178052802f028c05485110ace15a4010801703261df401dc0a51e3d005e286850f0ace3ad405585690ace028c0548511002e029c2b380170ad2030c2b38017095a143428780a90146144c288856902f200ec384872f015a1bd409e844308bd029e0618067814e37ca01dc003007602241a78f311e6e019c70240ad83be3ad400181790252030c79b8f571eb21a241238257167902ae09080088153159c2b49002814f3c240338f0a814b37f40338f22802f015400b86f4814715a4051807700ea24e2051c5670ad202045fc40a19baa01a46e8409f8142027c039806f1c0d02867988e05000e3cf204fce0100c23cca04dcec900e63af204cc0671d7d0256137827f02ea0e542d3824b04e902260448f591c3e019c7a6404b8502012c07140938ede095c4eb85728077000c3f0803b1c1902260448f4700d63842044c073011101f603e869e8123188c1eb408f85fa3f4a005c00b0725023670980651c35022e7a78f5b00ce3882044ce1900ca387a043c14d0b9e04f2042c00f0679020e7118f6300d63d72040c0791289007e090801f047a006e029801a803f046c017801e80ff1b34140407d852a0bd2003c36b000d01e61f2800680ef0f8c003407587f2001a039c369000d01be1b3800680db0d94003406b86c6001a034c361000d019e1af800680cb0d6c0034063868a001a030c36d000d015e1bf805680bf0ad414c405d97fa1aa45fd4059809a01641b7405180ba014472882611ced0146131805080bb166c73040239f5a008c3464057889205ba015c141005623c2014c029000d01161a180068083011449e4033929625343548920805301047b58e0106c63cba012c029067900361c18025000f26fc08e80328003015c02d80010c6a00344f54001980a001c0008374800f001c4ed40018886000202dc99b0002016c09083fe80b70c44006405782420002029c11b001901461358e44809f30642658b68809713740b0403d8cfe00f2024c94512421ab44a640478ac602d2020cf311e6e0d7c702403d8d02002201cc0391bce063477540398312061c70b40258072009402980d08073009401c836906b6385a01cce0f06c63d1201ace470d9a150c02a403185160f545ce40298a22) (ReplayFast.packedGroup 4 0x2b7c084800f0785001601780ad010a0232001c0a3017a030400180850002028c05e801f005e001400183790502001c04f826516d200d40404003800a007c051804d005e02f400080c100ca0034047809b075610bc13280d30072000c00c8e171dd600b412282910e6e1af406b401980ee17ec5fc4003818202f400683ab003a000a002c02f016202cc05a80bd0002007c01e80c1014615d403880a9002e004401084e50a7e01040278075000a015c5208adf05fa267c62080090212008a002c02900d6019c13080808007007c051804d1eaa000c7b2842f1d91000e79580c1017a00341d580a3003e0004001867100120afc115824f044d000e79e8e1d018202f400683ab0006061c04d82451d9202d47aa801f0146013403180450002009405f82271cfa006457980051431009679e81df019207dc4bb8f0c8043029406d805480330eb40a982db05620aec03e401586ae1a42008c53d0151002e124805a800302f401780a30002002c47140018032030400a80b5000212ac01d899f0049000605980b10002006406080150022021c09e80dd0c0e003401f851b012a00c403040118166028c000801f009a02d400c801500221834010805d1f5a033c74282a88043011403c8e371c2a031473d80bf0f9a085c0254011816602c40518001003e)) (q (ReplayFast.packedGroup 2 0x1e00683ab0136001c4f98256800f001c0324005818202f401780010006029400683ab0136019415d82ad04a2001402f80078b7a002c0304005800602cc06080a3003e000400a8008800700bc05880b3017a000400f803d0182028c00180050aea02a400b801100421394045804900120bf401180571482) (ReplayFast.packedGroup 1 0x2f0006193c04c80bd0002000c052802f016202cc00f803d0182028c0068005000e002c00481c88017033c00d8090801302bc08480131d85))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28235 : (runProg 6 (evenMask 217) (s28235,get4 s28235 0) p28235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h72 h76 h80 h103 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4154 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨Z2068,(R (R Z5844 u60 60) u124 124),Z2068,Z2068⟩,⟨Z2869,(R (R Z6829 u68 68) u92 92),Z2869,Z2869⟩⟩,⟨⟨Z247,Z4516,Z247,Z247⟩,⟨(R (R Z1410 u75 75) u92 92),Z5371,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2332 45),Z6080,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7150,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z724,(R (R (R Z4810 u60 60) u72 72) u124 124),Z724,Z724⟩,⟨(R u93 Z1582 93),(R Z5534 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6412,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,(R Z7576 u24 24),Z3463,Z3463⟩⟩,⟨⟨Z997,(R Z5090 u14 14),Z997,Z997⟩,⟨(R u108 Z1861 108),Z5720,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4224 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1245,Z5254,Z1245,Z1245⟩,⟨(R Z2159 u44 44),Z5935,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6861 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4568,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1476 29),(R Z5393 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2393 45),Z6146,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3261 u128 128),(R Z7324 u75 75),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5584 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,(R Z6456 u24 24),Z2574,Z2574⟩,⟨Z3527,(R Z7646 u24 24),Z3527,Z3527⟩⟩,⟨⟨Z1042,(R Z5129 u14 14),Z1042,Z1042⟩,⟨Z1950,(R (R Z5744 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2771,Z6658,Z2771,Z2771⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1310,Z5281,Z1310,Z1310⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5990 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2991,(R Z7055 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4700 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1497 93),Z5434,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6220 u74 74),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3320,(R Z7364 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z922,(R (R (R Z4895 u60 60) u72 72) u124 124),Z922,Z922⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6496 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3594,(R Z7725 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5155 u14 14),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1976,Z5781,Z1976,Z1976⟩,⟨Z2795,Z6704,Z2795,Z2795⟩,Z3845⟩⟩,⟨⟨⟨Z147,(R Z4390 u103 103),Z147,Z147⟩,⟨Z1368,Z5317,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R Z6036 u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3024 u60 60),Z7105,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z525,(R (R (R Z4760 u14 14) u72 72) u103 103),Z525,Z525⟩,⟨(R u93 Z1534 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R Z6280 u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,(R Z7514 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z962,(R (R Z5065 u14 14) u103 103),Z962,Z962⟩,⟨Z1824,Z5698,Z1824,Z1824⟩,⟨Z2660,Z6538,Z2660,Z2660⟩,⟨Z3645,Z7789,Z3645,Z3645⟩⟩,⟨⟨Z1161,(R (R (R Z5180 u14 14) u60 60) u124 124),Z1161,Z1161⟩,⟨Z2035,(R (R Z5808 u60 60) u124 124),Z2035,Z2035⟩,⟨(R Z2836 u103 103),(R Z6793 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4009 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4174 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1198,Z5224,Z1198,Z1198⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5857 u60 60) u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2876,(R (R Z6836 u68 68) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z270,Z4528,Z270,Z270⟩,⟨Z1415,Z5375,Z1415,Z1415⟩,⟨(R u109 Z2358 109),Z6092,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3169 64),(R (R Z7203 u24 24) u74 74),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4822 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1592 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩,⟨⟨Z1004,(R (R Z5094 u14 14) u103 103),Z1004,Z1004⟩,⟨(R u45 Z1886 45),(R Z5727 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2736,Z6606,Z2736,Z2736⟩,Z3738⟩⟩,⟨⟨⟨Z35,Z4254,Z35,Z35⟩,⟨(R Z1252 u72 72),(R Z5260 u103 103),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2187 u74 74),(R Z5956 u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2933 113),(R Z6889 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z310,(R Z4590 u103 103),Z310,Z310⟩,⟨(R u93 Z1485 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6156,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3268 64),(R Z7330 u75 75),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4869 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨(R u49 Z2578 49),(R Z6464 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3536,(R Z7656 u24 24),Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5138 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z5749,Z1960,Z1960⟩,⟨Z2775,Z6668,Z2775,Z2775⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1323,(R Z5287 u103 103),Z1323,Z1323⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6000 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z2995 u124 124),(R Z7059 u75 75),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z360,Z4708,Z360,Z360⟩,⟨(R u29 Z1502 29),Z5449,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R Z6244 u75 75),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3333,(R Z7371 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z927,(R Z4900 u72 72),Z927,Z927⟩,⟨Z1788,Z5659,Z1788,Z1788⟩,⟨(R u113 Z2616 113),(R Z6504 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,Z7739,Z3615,Z3615⟩⟩,⟨⟨Z1132,(R Z5159 u14 14),Z1132,Z1132⟩,⟨Z1989,(R (R Z5786 u60 60) u124 124),Z1989,Z1989⟩,⟨Z2807,(R (R Z6737 u68 68) u92 92),Z2807,Z2807⟩,Z3855⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4410 u60 60) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1377,Z5342,Z1377,Z1377⟩,⟨(R u109 Z2317 109),Z6052,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,(R Z7110 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R Z534 u12 12),(R Z4774 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3393,Z7531,Z3393,Z3393⟩⟩,⟨⟨Z970,(R (R (R Z5070 u14 14) u60 60) u124 124),Z970,Z970⟩,⟨Z1831,(R (R Z5702 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2670,Z6550,Z2670,Z2670⟩,⟨Z3671,Z7835,Z3671,Z3671⟩⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z5187 u14 14) u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2039,(R (R Z5815 u60 60) u124 124),Z2039,Z2039⟩,⟨Z2840,(R Z6798 u68 68),Z2840,Z2840⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4186 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1229,Z5231,Z1229,Z1229⟩,⟨(R u45 Z2084 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2885,(R Z6845 u68 68),Z2885,Z2885⟩⟩,⟨⟨Z291,(R (R Z4544 u60 60) u124 124),Z291,Z291⟩,⟨(R (R Z1437 u12 12) u60 60),Z5380,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2364 109),Z6118,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3207 u128 128),(R Z7259 u74 74),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,(R Z5562 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,(R (R Z7633 u24 24) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z1019,(R Z5104 u14 14),Z1019,Z1019⟩,⟨Z1924,Z5734,Z1924,Z1924⟩,⟨Z2750,Z6614,Z2750,Z2750⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4276,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),Z5264,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2211 u44 44),(R (R Z5968 u68 68) u75 75),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2952,(R (R Z6971 u24 24) u92 92),Z2952,Z2952⟩⟩,⟨⟨Z322,(R (R Z4612 u60 60) u124 124),Z322,Z322⟩,⟨(R u93 Z1489 93),(R (R Z5412 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),(R (R Z6192 u74 74) u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3278 64),(R (R Z7335 u24 24) u75 75),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4875 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,(R Z5617 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R Z6476 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3564,(R Z7689 u92 92),Z3564,Z3564⟩⟩,⟨⟨Z1095,(R Z5143 u14 14),Z1095,Z1095⟩,⟨Z1966,Z5757,Z1966,Z1966⟩,⟨Z2780,Z6680,Z2780,Z2780⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4336,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z5300 u60 60) u124 124),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2297 45),(R Z6012 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3011,(R Z7066 u75 75),Z3011,Z3011⟩⟩,⟨⟨Z406,Z4718,Z406,Z406⟩,⟨(R u29 Z1509 29),Z5459,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),(R Z6256 u75 75),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3351,Z7492,Z3351,Z3351⟩⟩,⟨⟨Z932,(R Z5057 u14 14),Z932,Z932⟩,⟨(R Z1813 u103 103),(R (R Z5669 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2640,(R Z6516 u92 92),Z2640,Z2640⟩,⟨Z3632,Z7757,Z3632,Z3632⟩⟩,⟨⟨Z1140,(R Z5163 u14 14),Z1140,Z1140⟩,⟨Z1996,(R Z5791 u103 103),Z1996,Z1996⟩,⟨Z2817,(R (R Z6755 u68 68) u74 74),Z2817,Z2817⟩,Z3866⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4472,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1383,Z5358,Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R Z6060 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3048 u124 124),(R Z7115 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z618,(R (R (R Z4781 u60 60) u72 72) u124 124),Z618,Z618⟩,⟨(R u29 Z1564 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),Z6372,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3415,Z7542,Z3415,Z3415⟩⟩,⟨⟨Z984,(R Z5078 u14 14),Z984,Z984⟩,⟨(R u108 Z1846 108),(R (R Z5706 u60 60) u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2677,Z6562,Z2677,Z2677⟩,Z3683⟩,⟨⟨Z1178,Z5194,Z1178,Z1178⟩,⟨Z2045,(R Z5828 u103 103),Z2045,Z2045⟩,⟨(R u64 Z2845 64),(R Z6809 u68 68),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R Z4128 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4206,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1236,(R Z5239 u103 103),Z1236,Z1236⟩,⟨(R u109 Z2128 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2890 u128 128),(R Z6853 u68 68),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z295 u72 72),Z4554,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1469 29),Z5386,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z6126 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3216 64),(R Z7312 u75 75),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4850 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5574 u60 60) u124 124),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),Z6444,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,(R (R Z7640 u24 24) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z1038 u68 68),(R Z5122 u14 14),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1940,(R (R Z5740 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2763,Z6622,Z2763,Z2763⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4284 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2220 108),(R (R Z5982 u24 24) u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2978,Z7029,Z2978,Z2978⟩⟩,⟨⟨(R Z347 u72 72),(R Z4630 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1493 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6204 u74 74),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u64 (R Z3287 u60 60) 64),(R Z7353 u75 75),(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨Z906,(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),Z906,Z906⟩,⟨Z1760,Z5645,Z1760,Z1760⟩,⟨(R u113 Z2602 113),(R Z6484 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3585,(R Z7699 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R Z1116 u24 24),(R Z5151 u14 14),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1972,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1972,Z1972⟩,⟨Z2784,Z6684,Z2784,Z2784⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4366,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1358 u74 74),Z5306,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2303 45),(R Z6024 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3020 u60 60),Z7089,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4728 u60 60) u124 124),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1530 93),Z5468,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z6272 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7504 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z941,(R Z5061 u14 14),Z941,Z941⟩,⟨Z1818,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1818,Z1818⟩,⟨Z2651,(R Z6523 u92 92),Z2651,Z2651⟩,⟨Z3639,Z7773,Z3639,Z3639⟩⟩,⟨⟨Z1145,(R (R (R (R Z5169 u14 14) u60 60) u103 103) u124 124),Z1145,Z1145⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨Z2828,(R (R Z6769 u68 68) u75 75),Z2828,Z2828⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4502 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1404,Z5363,Z1404,Z1404⟩,⟨(R u109 Z2328 109),Z6068,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,Z7129,Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4791 u72 72) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),(R Z6402 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3428,(R (R Z7567 u24 24) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z989,(R Z5083 u14 14),Z989,Z989⟩,⟨(R u108 Z1852 108),Z5716,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2682 49),Z6578,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3690⟩,⟨⟨Z1182,Z5202,Z1182,Z1182⟩,⟨Z2049,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2049,Z2049⟩,⟨Z2852,(R (R Z6819 u24 24) u68 68),Z2852,Z2852⟩,(R Z4138 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4156 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1195,Z5212,Z1195,Z1195⟩,⟨Z2070,Z5846,Z2070,Z2070⟩,⟨Z2870,(R (R Z6830 u68 68) u92 92),Z2870,Z2870⟩⟩,⟨⟨Z263,Z4520,Z263,Z263⟩,⟨(R (R Z1411 u75 75) u92 92),Z5372,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2334 45),Z6082,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7165,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4815 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1583 93),Z5535,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z6414,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,(R Z7580 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z998,(R Z5091 u14 14),Z998,Z998⟩,⟨(R Z1867 u68 68),(R (R Z5722 u60 60) u124 124),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4234,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1248 u72 72),(R (R Z5255 u60 60) u124 124),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2164 108),Z5942,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2921 113),(R Z6871 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,(R (R Z4577 u60 60) u124 124),Z300,Z300⟩,⟨(R u29 Z1477 29),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z6148,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,(R Z7326 u75 75),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4859 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5585 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6458 u24 24),Z2575,Z2575⟩,⟨Z3528,(R Z7652 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5130 u14 14) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1951,Z5745,Z1951,Z1951⟩,⟨Z2772,Z6660,Z2772,Z2772⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4304 u60 60) u124 124),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1311,(R (R Z5282 u60 60) u124 124),Z1311,Z1311⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5992 u68 68),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2992,(R (R Z7056 u24 24) u75 75),Z2992,Z2992⟩⟩,⟨⟨(R Z352 u103 103),Z4702,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1498 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),(R Z6224 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,(R Z7365 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z923,(R Z4896 u72 72),Z923,Z923⟩,⟨Z1770,(R Z5655 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2613 113),(R Z6498 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3595,Z7733,Z3595,Z3595⟩⟩,⟨⟨Z1122,(R Z5156 u14 14),Z1122,Z1122⟩,⟨Z1983,Z5782,Z1983,Z1983⟩,⟨Z2796,(R (R Z6719 u24 24) u68 68),Z2796,Z2796⟩,Z3849⟩⟩,⟨⟨⟨Z148,(R Z4392 u103 103),Z148,Z148⟩,⟨Z1369,Z5318,Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R Z6038 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3037,(R (R Z7107 u24 24) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z528,(R (R (R (R Z4765 u14 14) u60 60) u72 72) u124 124),Z528,Z528⟩,⟨(R u93 Z1535 93),(R Z5483 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R Z6284 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,(R Z7516 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z967,(R Z5067 u14 14),Z967,Z967⟩,⟨Z1825,(R (R Z5699 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2661,Z6540,Z2661,Z2661⟩,⟨Z3647,Z7805,Z3647,Z3647⟩⟩,⟨⟨Z1167,(R Z5183 u14 14),Z1167,Z1167⟩,⟨Z2036,Z5810,Z2036,Z2036⟩,⟨(R Z2837 u103 103),(R (R Z6794 u24 24) u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4178 u14 14) u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1199,Z5226,Z1199,Z1199⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5860 u60 60) u124 124),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2878,(R Z6839 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R Z272 u14 14),Z4534,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1418,Z5377,Z1418,Z1418⟩,⟨(R u109 Z2361 109),Z6094,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,(R Z7207 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1593 93),Z5552,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6428,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,Z7597,Z3489,Z3489⟩⟩,⟨⟨Z1005,(R Z5096 u14 14),Z1005,Z1005⟩,⟨(R u109 Z1905 109),(R Z5728 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,Z6608,Z2742,Z2742⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4270,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1253 u72 72),Z5261,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2189,(R Z5958 u68 68),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6898,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,(R Z4592 u103 103),Z314,Z314⟩,⟨(R u93 Z1486 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R (R Z6172 u74 74) u75 75),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3272 64),(R (R (R Z7332 u24 24) u75 75) u92 92),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4871 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,(R (R Z5605 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R Z6470 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3540,(R Z7661 u24 24),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5139 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1961,(R (R Z5750 u60 60) u124 124),Z1961,Z1961⟩,⟨Z2776,Z6674,Z2776,Z2776⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4316,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,(R Z5288 u103 103),Z1327,Z1327⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6006 u68 68),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z2996 u124 124),(R Z7060 u75 75),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z366,(R (R Z4710 u60 60) u124 124),Z366,Z366⟩,⟨(R u29 Z1504 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R (R Z6246 u24 24) u75 75),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3335,(R Z7390 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z928,(R (R (R Z4901 u60 60) u72 72) u124 124),Z928,Z928⟩,⟨Z1789,(R (R Z5660 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z6510 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3617,Z7742,Z3617,Z3617⟩⟩,⟨⟨Z1133,(R Z5160 u14 14),Z1133,Z1133⟩,⟨Z1990,(R (R Z5787 u60 60) u124 124),Z1990,Z1990⟩,⟨Z2809,(R Z6740 u68 68),Z2809,Z2809⟩,Z3856⟩⟩,⟨⟨⟨Z164,Z4414,Z164,Z164⟩,⟨Z1380,Z5345,Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R Z6054 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,(R Z7112 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4776 u72 72) u103 103),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1555 29),Z5502,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R Z6354 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,Z7533,Z3395,Z3395⟩⟩,⟨⟨Z979,(R Z5071 u14 14),Z979,Z979⟩,⟨Z1834,Z5703,Z1834,Z1834⟩,⟨Z2673,Z6552,Z2673,Z2673⟩,⟨Z3672,Z7844,Z3672,Z3672⟩⟩,⟨⟨(R Z1173 u24 24),(R (R (R Z5190 u14 14) u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2040,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2040,Z2040⟩,⟨Z2841,(R Z6800 u68 68),Z2841,Z2841⟩,(R Z4122 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4190,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1231,(R (R Z5232 u60 60) u124 124),Z1231,Z1231⟩,⟨(R u109 Z2110 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2887 u128 128),(R Z6846 u68 68),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z292,Z4546,Z292,Z292⟩,⟨(R (R Z1438 u12 12) u60 60),Z5381,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2365 109),Z6120,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3208 u128 128),(R Z7266 u74 74),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4839 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5563 u60 60) u103 103) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,(R (R Z7635 u24 24) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z1022,(R (R (R Z5112 u14 14) u60 60) u124 124),Z1022,Z1022⟩,⟨Z1931,(R (R Z5735 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2754,Z6616,Z2754,Z2754⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4277,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2212 u44 44),(R Z5974 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2953,(R Z6974 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z323,Z4614,Z323,Z323⟩,⟨(R u93 Z1490 93),Z5413,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),(R Z6194 u74 74),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3279 64),(R (R Z7341 u24 24) u75 75),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z883,(R (R Z4876 u72 72) u103 103),Z883,Z883⟩,⟨Z1750,(R (R Z5622 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u49 Z2589 49),(R Z6478 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,(R Z7691 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z1101,(R (R (R Z5145 u14 14) u60 60) u124 124),Z1101,Z1101⟩,⟨Z1967,(R (R Z5758 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2781,Z6681,Z2781,Z2781⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4338 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1355 u92 92),Z5301,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2298 45),(R Z6014 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3012,(R Z7083 u24 24),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4722 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1527 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2500 49),(R Z6258 u75 75),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3352,Z7493,Z3352,Z3352⟩⟩,⟨⟨Z933,(R Z5058 u14 14),Z933,Z933⟩,⟨(R Z1814 u103 103),(R (R Z5677 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2644,(R Z6518 u92 92),Z2644,Z2644⟩,⟨Z3633,Z7761,Z3633,Z3633⟩⟩,⟨⟨Z1142,(R Z5164 u14 14),Z1142,Z1142⟩,⟨Z1999,(R Z5792 u103 103),Z1999,Z1999⟩,⟨Z2818,(R (R Z6756 u68 68) u74 74),Z2818,Z2818⟩,Z3868⟩⟩,⟨⟨⟨Z194,Z4476,Z194,Z194⟩,⟨Z1384,Z5359,Z1384,Z1384⟩,⟨(R u109 Z2324 109),Z6062,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3049 u124 124),(R Z7120 u92 92),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4783 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5513 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3417,Z7543,Z3417,Z3417⟩⟩,⟨⟨Z985,(R Z5079 u14 14),Z985,Z985⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨(R Z2678 u124 124),Z6564,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3684⟩,⟨⟨Z1179,Z5197,Z1179,Z1179⟩,⟨Z2046,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2046,Z2046⟩,⟨Z2846,(R Z6810 u68 68),Z2846,Z2846⟩,(R Z4130 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4210,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1238,(R (R Z5244 u60 60) u124 124),Z1238,Z1238⟩,⟨Z2133,(R (R Z5872 u60 60) u124 124),Z2133,Z2133⟩,⟨(R Z2891 u128 128),(R Z6854 u68 68),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z4556,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1470 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2384 45),(R Z6128 u92 92),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3258 u128 128),(R (R Z7320 u24 24) u75 75),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4851 u72 72) u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5578 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6450 u24 24) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,(R (R Z7641 u24 24) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R (R Z5124 u14 14) u60 60) u124 124),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1943,Z5741,Z1943,Z1943⟩,⟨Z2764,Z6624,Z2764,Z2764⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4288,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,Z5276,Z1304,Z1304⟩,⟨(R u108 Z2223 108),(R (R Z5984 u24 24) u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2979,(R Z7039 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4640 u60 60) u103 103) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1494 93),Z5417,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2470 80),(R Z6212 u74 74),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3317,(R Z7354 u75 75),Z3317,Z3317⟩⟩,⟨⟨Z907,(R (R Z4882 u72 72) u103 103),Z907,Z907⟩,⟨Z1761,(R (R Z5647 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2603 113),(R Z6486 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3586,(R Z7702 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R Z1117 u24 24),(R Z5152 u14 14),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1973,(R Z5767 u103 103),Z1973,Z1973⟩,⟨Z2785,Z6692,Z2785,Z2785⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4378,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z5307 u60 60) u124 124),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2304 45),Z6030,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3021 u60 60),(R Z7095 u24 24),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4730,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),Z5471,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z6274 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,(R Z7506 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z957,(R Z5062 u14 14),Z957,Z957⟩,⟨Z1819,Z5694,Z1819,Z1819⟩,⟨(R Z2652 u60 60),(R Z6524 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3641,Z7774,Z3641,Z3641⟩⟩,⟨⟨Z1146,(R (R (R Z5175 u14 14) u60 60) u124 124),Z1146,Z1146⟩,⟨Z2032,(R (R Z5804 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2831,(R (R Z6770 u68 68) u75 75),Z2831,Z2831⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4504 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5365 u103 103),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2329,Z6070,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7137,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4792 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),(R Z6404 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3430,(R Z7570 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z991,(R Z5084 u14 14),Z991,Z991⟩,⟨(R u108 Z1855 108),(R Z5717 u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3691⟩,⟨⟨Z1184,Z5203,Z1184,Z1184⟩,⟨Z2050,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2050,Z2050⟩,⟨(R u64 Z2857 64),(R (R Z6820 u24 24) u68 68),(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R Z4142 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4158 u14 14) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1196,Z5217,Z1196,Z1196⟩,⟨Z2073,(R (R Z5850 u60 60) u124 124),Z2073,Z2073⟩,⟨Z2872,(R (R Z6831 u68 68) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R Z268 u14 14),(R Z4522 u103 103),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1412 u75 75),Z5373,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2337 45),Z6084,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7175 u74 74) u75 75),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4816 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5537,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z6416,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R Z7582 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z999,(R Z5092 u14 14),Z999,Z999⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨Z2731,Z6594,Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4238,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1250 u72 72),Z5258,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2173 108),Z5947,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2927 113),(R Z6872 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z308,Z4584,Z308,Z308⟩,⟨(R u29 Z1483 29),Z5399,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6150,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3266 64),(R Z7327 u75 75),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4864 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5590 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6460 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3530,(R Z7654 u24 24),Z3530,Z3530⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5134 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1954,Z5746,Z1954,Z1954⟩,⟨Z2773,Z6664,Z2773,Z2773⟩,Z3794⟩⟩,⟨⟨⟨Z88,Z4306,Z88,Z88⟩,⟨Z1321,Z5284,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5996 u68 68),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z2993 u124 124),(R (R Z7057 u75 75) u92 92),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z354,Z4704,Z354,Z354⟩,⟨(R u93 Z1499 93),Z5441,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2491 49),(R Z6228 u74 74),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,(R Z7366 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z924,(R (R (R Z4898 u60 60) u72 72) u124 124),Z924,Z924⟩,⟨Z1773,Z5657,Z1773,Z1773⟩,⟨(R u113 Z2614 113),(R Z6500 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z7735,Z3613,Z3613⟩⟩,⟨⟨Z1127,(R (R Z5157 u14 14) u103 103),Z1127,Z1127⟩,⟨Z1984,Z5784,Z1984,Z1984⟩,⟨Z2797,(R Z6734 u68 68),Z2797,Z2797⟩,Z3852⟩⟩,⟨⟨⟨Z160,Z4402,Z160,Z160⟩,⟨Z1370,Z5330,Z1370,Z1370⟩,⟨(R u109 Z2315 109),Z6048,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,(R Z7108 u24 24),Z3038,Z3038⟩⟩,⟨⟨Z531,(R Z4768 u72 72),Z531,Z531⟩,⟨(R u93 Z1536 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R Z6288 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R Z7519 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z968,(R Z5068 u14 14),Z968,Z968⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨Z2666,Z6546,Z2666,Z2666⟩,⟨Z3649,Z7806,Z3649,Z3649⟩⟩,⟨⟨(R Z1169 u24 24),(R (R (R Z5184 u14 14) u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2037,(R (R Z5811 u60 60) u124 124),Z2037,Z2037⟩,⟨(R Z2838 u103 103),(R (R Z6795 u68 68) u92 92),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4180 u14 14) u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1200,Z5229,Z1200,Z1200⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5861 u60 60) u124 124),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2879,(R Z6840 u68 68),Z2879,Z2879⟩⟩,⟨⟨Z281,Z4538,Z281,Z281⟩,⟨Z1424,Z5378,Z1424,Z1424⟩,⟨(R u109 Z2362 109),Z6114,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3205 u128 128),(R (R Z7232 u24 24) u74 74),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z776 u75 75),(R Z4825 u72 72),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1594 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6430,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,Z7606,Z3491,Z3491⟩⟩,⟨⟨Z1009,(R (R (R Z5099 u14 14) u60 60) u124 124),Z1009,Z1009⟩,⟨(R u109 Z1906 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6610,Z2748,Z2748⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4272,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨Z2204,(R Z5960 u68 68),Z2204,Z2204⟩,⟨Z2942,(R Z6947 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z320,Z4606,Z320,Z320⟩,⟨(R u93 Z1487 93),Z5410,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),(R Z6184 u74 74),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3273 64),(R (R Z7333 u24 24) u75 75),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4872 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5612,Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6472 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3542,(R Z7680 u24 24),Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5140 u14 14) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,(R (R Z5751 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2777,Z6676,Z2777,Z2777⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4328,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1329,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1329,Z1329⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6008 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R Z2998 u124 124),(R Z7062 u75 75),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4712 u60 60) u124 124),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),Z5454,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R (R Z6248 u24 24) u75 75),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,(R Z7489 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z930,(R (R (R Z4902 u60 60) u72 72) u124 124),Z930,Z930⟩,⟨Z1791,Z5661,Z1791,Z1791⟩,⟨Z2626,(R Z6512 u92 92),Z2626,Z2626⟩,⟨Z3618,Z7745,Z3618,Z3618⟩⟩,⟨⟨Z1134,(R Z5161 u14 14),Z1134,Z1134⟩,⟨Z1994,Z5788,Z1994,Z1994⟩,⟨Z2810,(R Z6742 u68 68),Z2810,Z2810⟩,Z3857⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4418,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1381,Z5353,Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R Z6056 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3046 u124 124),(R Z7113 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4779 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),(R Z6358 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3399,Z7540,Z3399,Z3399⟩⟩,⟨⟨Z980,(R Z5072 u14 14),Z980,Z980⟩,⟨Z1837,Z5704,Z1837,Z1837⟩,⟨(R Z2675 u124 124),Z6556,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3675,Z7846,Z3675,Z3675⟩⟩,⟨⟨Z1174,(R (R (R Z5191 u14 14) u60 60) u124 124),Z1174,Z1174⟩,⟨Z2043,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2043,Z2043⟩,⟨(R u64 Z2842 64),(R (R Z6806 u24 24) u68 68),(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R Z4124 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4194,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1232,Z5234,Z1232,Z1232⟩,⟨(R u109 Z2115 109),Z5868,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2888 u128 128),(R Z6848 u68 68),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z293,Z4548,Z293,Z293⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5382 u103 103),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2381,(R Z6122 u24 24),Z2381,Z2381⟩,⟨Z3209,(R Z7285 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4845 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5565 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R (R Z7637 u24 24) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1028,(R Z5118 u14 14),Z1028,Z1028⟩,⟨Z1936,Z5736,Z1936,Z1936⟩,⟨Z2757,Z6618,Z2757,Z2757⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4280,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z5266,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,(R Z5978 u68 68),Z2215,Z2215⟩,⟨Z2965,(R Z6984 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z340,Z4618,Z340,Z340⟩,⟨(R u93 Z1491 93),Z5414,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R Z6196 u74 74),Z2435,Z2435⟩,⟨(R u64 Z3280 64),(R (R Z7344 u75 75) u92 92),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z894,(R (R Z4878 u72 72) u103 103),Z894,Z894⟩,⟨Z1752,(R (R Z5640 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u49 Z2590 49),(R Z6480 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3581,(R Z7694 u92 92),Z3581,Z3581⟩⟩,⟨⟨Z1112,(R Z5147 u14 14),Z1112,Z1112⟩,⟨Z1969,Z5760,Z1969,Z1969⟩,⟨Z2782,Z6682,Z2782,Z2782⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4340 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5302,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2299 45),(R Z6016 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3015,(R Z7084 u92 92),Z3015,Z3015⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4724 u60 60) u124 124),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1528 93),Z5463,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),(R Z6260 u75 75),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3355,Z7495,Z3355,Z3355⟩⟩,⟨⟨Z934,(R Z5059 u14 14),Z934,Z934⟩,⟨Z1815,(R Z5682 u103 103),Z1815,Z1815⟩,⟨(R Z2649 u60 60),(R Z6520 u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3635,Z7770,Z3635,Z3635⟩⟩,⟨⟨Z1143,(R (R Z5166 u14 14) u103 103),Z1143,Z1143⟩,⟨Z2001,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2001,Z2001⟩,⟨Z2820,(R (R Z6758 u68 68) u74 74),Z2820,Z2820⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4494,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1386,(R (R Z5360 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u109 Z2325 109),Z6064,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3050 u124 124),(R Z7122 u92 92),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4789 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3422,Z7544,Z3422,Z3422⟩⟩,⟨⟨Z986,(R (R Z5080 u14 14) u103 103),Z986,Z986⟩,⟨(R u108 Z1849 108),(R (R Z5714 u60 60) u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2679 u124 124),Z6570,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3688⟩,⟨⟨Z1180,Z5198,Z1180,Z1180⟩,⟨Z2047,(R Z5830 u103 103),Z2047,Z2047⟩,⟨(R u64 Z2848 64),(R Z6812 u68 68),(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R Z4134 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1240,Z5252,Z1240,Z1240⟩,⟨Z2136,Z5879,Z2136,Z2136⟩,⟨(R Z2892 u128 128),(R Z6857 u68 68),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4558 u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1473 29),Z5388,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z6132,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3259 u128 128),(R Z7322 u75 75),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4854 u72 72),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,(R Z7643 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z5127 u14 14),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1947,Z5742,Z1947,Z1947⟩,⟨Z2768,Z6654,Z2768,Z2768⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4294,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z5278,Z1307,Z1307⟩,⟨(R Z2241 u75 75),(R (R Z5986 u68 68) u92 92),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2989,(R (R Z7041 u24 24) u74 74),Z2989,Z2989⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4642 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),Z5420,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6214 u74 74),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3318,(R Z7356 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z920,(R (R (R Z4891 u60 60) u72 72) u124 124),Z920,Z920⟩,⟨Z1762,(R (R Z5650 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2604 113),(R Z6488 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R Z7706 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R Z1118 u24 24),(R Z5153 u14 14),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1974,Z5779,Z1974,Z1974⟩,⟨Z2786,Z6694,Z2786,Z2786⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4380,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z5310 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z6032,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3022 u60 60),(R Z7096 u92 92),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4732,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1532 93),Z5472,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z6276 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R Z7507 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z959,(R Z5063 u14 14),Z959,Z959⟩,⟨Z1821,Z5696,Z1821,Z1821⟩,⟨(R Z2653 u60 60),(R Z6528 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3642,Z7784,Z3642,Z3642⟩⟩,⟨⟨Z1147,(R Z5176 u14 14),Z1147,Z1147⟩,⟨Z2033,Z5806,Z2033,Z2033⟩,⟨(R Z2834 u103 103),(R (R Z6771 u68 68) u75 75),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1408 u92 92),Z5368,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2330 45),Z6072,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7146,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1580 93),Z5532,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z6406 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R Z7572 u24 24),Z3460,Z3460⟩⟩,⟨⟨Z992,(R (R (R Z5085 u14 14) u60 60) u124 124),Z992,Z992⟩,⟨Z1856,Z5718,Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3707⟩,⟨⟨Z1187,Z5208,Z1187,Z1187⟩,⟨Z2053,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2053,Z2053⟩,⟨(R Z2863 u24 24),(R (R Z6821 u24 24) u68 68),(R Z2863 u24 24),(R Z2863 u24 24)⟩,(R Z4146 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4170 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1197,(R (R Z5219 u60 60) u124 124),Z1197,Z1197⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5854 u60 60) u124 124),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2873,(R (R Z6833 u68 68) u92 92),Z2873,Z2873⟩⟩,⟨⟨(R Z269 u14 14),(R Z4524 u103 103),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1414,(R Z5374 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2357 109),Z6088,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,(R (R (R Z7176 u24 24) u74 74) u75 75),Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),(R Z4821 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6420,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,(R Z7585 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z1003,(R Z5093 u14 14),Z1003,Z1003⟩,⟨(R u45 Z1873 45),(R Z5726 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z6596,Z2734,Z2734⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4246,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1251 u72 72),Z5259,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2176 108),(R Z5954 u68 68),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2928 113),(R Z6876 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z309,Z4588,Z309,Z309⟩,⟨(R u93 Z1484 93),Z5401,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z6152,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3267 64),(R Z7328 u75 75),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4868 u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R Z6462 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3531,(R Z7655 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5135 u14 14) u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R (R Z5747 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2774,Z6666,Z2774,Z2774⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4310,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1322,(R Z5286 u103 103),Z1322,Z1322⟩,⟨(R u108 Z2279 108),(R Z5998 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z2994 u124 124),(R Z7058 u75 75),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z357,Z4706,Z357,Z357⟩,⟨(R u29 Z1501 29),Z5443,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),(R Z6242 u75 75),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,(R Z7368 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z926,(R Z4899 u72 72),Z926,Z926⟩,⟨Z1787,Z5658,Z1787,Z1787⟩,⟨(R u113 Z2615 113),(R Z6502 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3614,Z7738,Z3614,Z3614⟩⟩,⟨⟨Z1131,(R Z5158 u14 14),Z1131,Z1131⟩,⟨Z1987,Z5785,Z1987,Z1987⟩,⟨Z2801,(R (R Z6736 u24 24) u68 68),Z2801,Z2801⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4406,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1374,(R Z5332 u103 103),Z1374,Z1374⟩,⟨(R u109 Z2316 109),Z6050,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3042,(R Z7109 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R Z533 u12 12),(R Z4773 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1553,(R (R Z5496 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,Z7523,Z3392,Z3392⟩⟩,⟨⟨Z969,(R Z5069 u14 14),Z969,Z969⟩,⟨Z1830,Z5701,Z1830,Z1830⟩,⟨Z2667,Z6548,Z2667,Z2667⟩,⟨Z3651,Z7810,Z3651,Z3651⟩⟩,⟨⟨(R Z1171 u24 24),(R Z5186 u14 14),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2038,(R (R Z5814 u60 60) u124 124),Z2038,Z2038⟩,⟨(R Z2839 u103 103),(R Z6797 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4182 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1228,Z5230,Z1228,Z1228⟩,⟨(R Z2082 u72 72),(R (R Z5863 u60 60) u124 124),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2882,(R Z6842 u68 68),Z2882,Z2882⟩⟩,⟨⟨Z290,(R (R Z4542 u60 60) u124 124),Z290,Z290⟩,⟨(R Z1434 u12 12),(R (R Z5379 u60 60) u124 124),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2363 109),Z6116,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),(R Z7257 u74 74),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4830 u72 72) u103 103),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1595 93),(R Z5561 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z6432,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,Z7625,Z3493,Z3493⟩⟩,⟨⟨Z1016,(R Z5100 u14 14),Z1016,Z1016⟩,⟨(R Z1920 u103 103),Z5733,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z6612,Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4274,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R (R Z5964 u68 68) u74 74),Z2209,Z2209⟩,⟨Z2946,(R Z6959 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z321,Z4608,Z321,Z321⟩,⟨(R u93 Z1488 93),Z5411,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R Z6186 u24 24) u74 74),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3274 64),(R (R Z7334 u24 24) u75 75),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z5614 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6474 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3543,(R Z7688 u92 92),Z3543,Z3543⟩⟩,⟨⟨Z1091,(R Z5141 u14 14),Z1091,Z1091⟩,⟨Z1963,(R Z5753 u103 103),Z1963,Z1963⟩,⟨Z2778,Z6678,Z2778,Z2778⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4334,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,(R Z5291 u103 103),Z1342,Z1342⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z6010 u68 68),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z2999,(R Z7064 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4714,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),Z5458,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3341,(R Z7490 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z931,(R Z4903 u72 72),Z931,Z931⟩,⟨(R Z1812 u103 103),Z5666,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,(R Z6514 u92 92),Z2628,Z2628⟩,⟨Z3620,Z7746,Z3620,Z3620⟩⟩,⟨⟨Z1137,(R (R (R Z5162 u14 14) u60 60) u124 124),Z1137,Z1137⟩,⟨Z1995,(R Z5789 u103 103),Z1995,Z1995⟩,⟨Z2815,(R Z6745 u68 68),Z2815,Z2815⟩,Z3861⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4466,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1382,Z5354,Z1382,Z1382⟩,⟨(R u109 Z2321 109),(R Z6058 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u124 124),(R Z7114 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4780 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1557 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),(R Z6360 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3413,Z7541,Z3413,Z3413⟩⟩,⟨⟨Z983,(R Z5073 u14 14),Z983,Z983⟩,⟨Z1845,(R (R Z5705 u60 60) u124 124),Z1845,Z1845⟩,⟨(R Z2676 u124 124),Z6560,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3680⟩,⟨⟨Z1175,Z5193,Z1175,Z1175⟩,⟨Z2044,(R Z5827 u103 103),Z2044,Z2044⟩,⟨Z2843,(R (R Z6807 u68 68) u92 92),Z2843,Z2843⟩,(R Z4126 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1234,Z5236,Z1234,Z1234⟩,⟨(R u109 Z2121 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,(R Z6850 u68 68),Z2889,Z2889⟩⟩,⟨⟨(R Z294 u72 72),Z4550,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1468 29),Z5383,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z6123 u24 24),Z2382,Z2382⟩,⟨Z3211,(R Z7311 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1646 80),(R (R Z5569 u60 60) u124 124),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2554 113),Z6442,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R (R Z7638 u24 24) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R (R Z5119 u14 14) u103 103),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1937,Z5737,Z1937,Z1937⟩,⟨Z2762,Z6620,Z2762,Z2762⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4282 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),Z5267,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2217 108),(R Z5980 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2970 u60 60),Z7001,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z343,Z4620,Z343,Z343⟩,⟨(R u93 Z1492 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6200 u74 74),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u64 Z3284 64),(R (R Z7350 u75 75) u92 92),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z904,(R (R Z4879 u72 72) u103 103),Z904,Z904⟩,⟨Z1759,(R (R Z5644 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2591 49),(R Z6482 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3582,(R Z7697 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z1114,(R (R Z5149 u14 14) u103 103),Z1114,Z1114⟩,⟨Z1971,(R Z5764 u103 103),Z1971,Z1971⟩,⟨Z2783,Z6683,Z2783,Z2783⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4358 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z5304 u60 60) u124 124),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2302 45),(R Z6020 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,Z7087,Z3018,Z3018⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4726 u60 60) u124 124),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1529 93),(R Z5465 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R Z6270 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R (R Z7501 u24 24) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z936,(R Z5060 u14 14),Z936,Z936⟩,⟨(R Z1817 u103 103),(R Z5683 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2650 u60 60),(R Z6521 u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3637,Z7771,Z3637,Z3637⟩⟩,⟨⟨Z1144,(R (R Z5167 u14 14) u103 103),Z1144,Z1144⟩,⟨Z2002,(R Z5794 u103 103),Z2002,Z2002⟩,⟨Z2822,(R (R Z6766 u68 68) u75 75),Z2822,Z2822⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4498,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,Z5362,Z1401,Z1401⟩,⟨(R u109 Z2326 109),Z6066,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3051,(R Z7126 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4790 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5521,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6388,Z2522,Z2522⟩,⟨Z3427,Z7559,Z3427,Z3427⟩⟩,⟨⟨Z988,(R Z5082 u14 14),Z988,Z988⟩,⟨Z1850,Z5715,Z1850,Z1850⟩,⟨(R Z2680 u124 124),Z6572,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3689⟩,⟨⟨Z1181,(R Z5200 u103 103),Z1181,Z1181⟩,⟨Z2048,(R Z5831 u103 103),Z2048,Z2048⟩,⟨(R u64 Z2851 64),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R Z4136 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4222 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1242,Z5253,Z1242,Z1242⟩,⟨Z2156,(R Z5907 u24 24),Z2156,Z2156⟩,⟨Z2893,(R Z6860 u68 68),Z2893,Z2893⟩⟩,⟨⟨Z298,(R Z4560 u103 103),Z298,Z298⟩,⟨(R u29 Z1474 29),Z5389,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z6138,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3260 u128 128),(R Z7323 u75 75),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4855 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5581 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6454 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,(R Z7644 u24 24),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z5128 u14 14),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1948,Z5743,Z1948,Z1948⟩,⟨Z2769,Z6656,Z2769,Z2769⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4297,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1309,Z5280,Z1309,Z1309⟩,⟨(R u108 Z2270 108),(R (R Z5988 u68 68) u92 92),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2990,(R Z7050 u74 74),Z2990,Z2990⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4698 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1496 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2476 80),(R Z6216 u74 74),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3319,(R Z7362 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z921,(R Z4894 u72 72),Z921,Z921⟩,⟨Z1763,(R (R Z5651 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2605 113),(R Z6494 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R Z7720 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z5154 u14 14) u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1975,(R (R Z5780 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2787,Z6696,Z2787,Z2787⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4386,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1362,(R (R Z5311 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u45 Z2312 45),(R Z6034 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3023 u60 60),Z7099,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z524,(R (R Z4758 u14 14) u72 72),Z524,Z524⟩,⟨(R u93 Z1533 93),Z5476,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6278 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R Z7509 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z960,(R Z5064 u14 14),Z960,Z960⟩,⟨Z1822,Z5697,Z1822,Z1822⟩,⟨(R Z2654 u60 60),Z6536,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3644,Z7785,Z3644,Z3644⟩⟩,⟨⟨Z1148,(R Z5179 u14 14),Z1148,Z1148⟩,⟨Z2034,Z5807,Z2034,Z2034⟩,⟨Z2835,(R (R Z6773 u68 68) u75 75),Z2835,Z2835⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4510,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z5370 u60 60) u124 124),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2331 45),Z6078,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7149,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4808 u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1581 93),Z5533,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R Z6408 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,(R Z7573 u24 24),Z3462,Z3462⟩⟩,⟨⟨Z993,(R Z5087 u14 14),Z993,Z993⟩,⟨(R u108 Z1858 108),Z5719,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3710⟩,⟨⟨Z1190,Z5209,Z1190,Z1190⟩,⟨Z2067,(R (R Z5840 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2867,(R (R Z6823 u24 24) u68 68),Z2867,Z2867⟩,(R Z4148 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28235 ok28235)
