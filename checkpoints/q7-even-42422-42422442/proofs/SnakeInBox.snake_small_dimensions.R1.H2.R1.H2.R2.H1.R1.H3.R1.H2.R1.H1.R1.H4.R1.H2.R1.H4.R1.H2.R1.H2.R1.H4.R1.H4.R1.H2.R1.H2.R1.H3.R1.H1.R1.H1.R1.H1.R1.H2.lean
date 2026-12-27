import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712130791) (lf 57349) (lf 57349)) (node (lf 10773132750418941878276) (lf 7527172381168909221904) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12819292319) (lf 139649520484396) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 114359142055956) (lf 16980353237) (lf 16980353237))) (node (node (lf 9740205152083120300038) (lf 3227907) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1044936279962452104) (lf 123156845821996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502125765) (lf 9150539923744552026166) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 107764488110136) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 3391797) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864357) (lf 2031736) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 81372987424776) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 8707800059272789360708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 109961766567966) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967054487) (lf 90169349013516) (lf 14967054487) (lf 14967054487)) (lf 1085498367919587536))) (node (node (node (lf 1409392645) (lf 66528440295481) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 95667980976156) (lf 1368103) (lf 1368103)) (node (lf 55531042021381) (lf 112161863598126) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 6789149506826970382372) (lf 1843297) (lf 1843297))) (node (node (lf 5033287691) (lf 3195149) (lf 5033287691) (lf 5033287691)) (node (lf 11068316684945203691532) (lf 139649654702126) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 131954281152576) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 114362497499206) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 3522881) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859493557) (lf 6346391615862070296604) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178579089) (lf 91268592222216) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104396091565) (lf 9002947965552190685254) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615985488007) (lf 3539321) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 7379517376979811090472) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 8560226075896518934540) (lf 1777753) (lf 1777753)) (lf 68727329415253))) (node (node (node (lf 7231862348606289805445) (lf 136905641238713) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 98966650126366) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276964839556) (lf 7822284277342989189172) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892581) (lf 107763145932836) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932933) (lf 3440925) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 116561923440716) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 134154915053656) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731940489) (lf 3178833) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 7379562406379015110684) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990867) (lf 7305793433487435923464) (lf 1990867) (lf 1990867)) (node (lf 69826438324271) (lf 9003056057440805912656) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 990895282651824268) (lf 85771570872336) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094074925) (lf 136350717116456) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930389) (lf 118756785979406) (lf 136904298930389) (lf 136904298930389)) (lf 139104664576213))) (node (node (node (lf 10134610055) (lf 139104060407996) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 109962437656616) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 8855446060660679245876) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 129753513033766) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479126669) (lf 3227943) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664227982) (lf 1638472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 138555109113976) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 8707800052675719594040) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9372062967922403770396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 8560262102494514708488) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144045712696983726) (lf 130857722298476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15101075615) (lf 139647641436176) (lf 15101075615) (lf 15101075615)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 118756785979406) (lf 1810525) (lf 1810525)) (lf 9150688575524852891828)))) (node (node (node (node (lf 1106053) (lf 140204310421687) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 8855355968876922372112) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 8855446056262632734764) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 90170020102166) (lf 16980353181) (lf 16980353181))) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 7181017131) (lf 139649520484396) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 9298276005921082507318) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 127555697705016) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 3178809) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 136353669906516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418129) (lf 6125057697579801018376) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623630630988) (lf 8707836088069808390212) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954862087519248530) (lf 3482023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184567) (lf 131951999451166) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577618119) (lf 114358605185036) (lf 16577618119) (lf 16577618119)) (lf 1990771))) (node (node (node (lf 4630683653) (lf 66528305946681) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 109961632350236) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953940565911115702276) (lf 136351119769646) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1585320401457348688) (lf 101166076067876) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476787339) (lf 3375377) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 112162266251316) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7969930299079227113608) (lf 9298113881832055013440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 130855172161606) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 44531361898509) (lf 3260741) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996881045) (lf 9297870667660967264284) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353681) (lf 114358336749576) (lf 132506252353681) (lf 132506252353681)) (node (lf 130307497500845) (lf 8707908146763358076998) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 819742003734659206) (lf 3391869) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564861) (lf 105564391079976) (lf 1564861) (lf 1564861)) (node (lf 66526963769417) (lf 127552744914956) (lf 66526963769417) (lf 66526963769417)) (lf 66528306044981))) (node (node (node (lf 2617319431) (lf 1121531563521933496) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981128999046) (lf 112160789856286) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179227241013254) (lf 7527172400960118521908) (lf 179227241013254) (lf 179227241013254)) (node (lf 1990887) (lf 118758262374436) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3359007) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142112669538808283150) (lf 138550679928886) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59929625468997) (lf 139651667968076) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789388457) (lf 1900648) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 936828446616682632) (lf 3211609) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 8855337961075482624028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 8707745983091911983112) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735787) (lf 130855843250256) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1288081172555022350) (lf 95667175669776) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389107757) (lf 8855446054063609479208) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 135249460641806) (lf 778333) (lf 778333)) (lf 139104933028053))) (node (node (node (lf 13355901063) (lf 1720444884563640382) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 131952670539816) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 105565330604086) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 101166210285606) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3424553) (lf 112711552835717) (lf 112711552835717)) (node (lf 11289920813158069854226) (lf 138551887888456) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130306155323533) (lf 9372062998708729348180) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 118759604551736) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465157) (lf 3228003) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 92369580261406) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 127552476479496) (lf 121510330671253) (lf 121510330671253)) (lf 62129856913489)) (node (node (lf 15101075601) (lf 9371648630159615164432) (lf 15101075601) (lf 15101075601)) (node (lf 8523358271) (lf 8265006130714777223212) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 90169885884436) (lf 6510321693) (lf 6510321693)) (lf 69827109511283)))) (node (node (node (node (lf 1204359) (lf 17114783927) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 138548129792016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 100067235512366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 1228822) (lf 6510338079) (lf 6510338079))) (node (node (lf 756683911430455428) (lf 3547567) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772000427) (lf 109962840309806) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 8855337980866691924032) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 114362363281476) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 3506491) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 138553498501216) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192721) (lf 8560027915313891016712) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057873069) (lf 9003056050843736145988) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3309941) (lf 1237015) (lf 1237015)) (node (lf 136901614280873) (lf 7379472340983537303592) (lf 136901614280873) (lf 136901614280873)) (node (lf 14966907031) (lf 1146892) (lf 14966907031) (lf 14966907031)) (lf 16443662547))) (node (node (node (lf 11074084997) (lf 13872496542763149099064) (lf 11074084997) (lf 11074084997)) (node (lf 96218610196615) (lf 123155772080156) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377215173) (lf 7084369478396991160372) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321425) (lf 1343524) (lf 15101321425) (lf 15101321425))) (node (node (lf 24740152582155) (lf 3195157) (lf 24740152582155) (lf 24740152582155)) (node (lf 130304812884133) (lf 131953475846196) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 131954818023496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 127557308317776) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389073414974177288) (lf 3227975) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857885867424759956) (lf 94568469331996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080987069898653840) (lf 130851011411976) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8855504637150434525356) (lf 130855172161606) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1279072875734867980) (lf 3506557) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564843) (lf 7822320299542938452008) (lf 1564843) (lf 1564843)) (node (lf 12691900407449987481672) (lf 90169483231246) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 112434676557187077582389332))) (node (node (node (lf 4764852231) (lf 1121530463204868280) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 136350046027806) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 9298059832039456702516) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 130852890460196) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3490079) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 1572928) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 131955623329876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 1998964) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3422740499) (lf 3490139) (lf 3422740499) (lf 3422740499)) (node (lf 135802505339063) (lf 116558702215196) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 8560181037701221892104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 127557845188696) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12819095703) (lf 109960827043856) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 9372062974519473537064) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154291384394) (lf 101164599672846) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 136905641074869))) (node (node (node (lf 22541129293831) (lf 140204243271870) (lf 22541129293831) (lf 22541129293831)) (node (lf 128105521160357) (lf 95669054717996) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 112162400469046) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 8707800042780114944038) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 3391789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 8707493781512778776584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 135252279214136) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981059645553156114) (lf 3178857) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737953558569) (lf 7379472335485979164702) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 134149546344456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1657386792662138960)) (node (node (lf 123158188507280) (lf 94567664025616) (lf 123158188507280) (lf 123158188507280)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 114359142055956) (lf 8389369933) (lf 8389369933)) (lf 69826975162423)))) (node (node (node (node (lf 872488965) (lf 66528440393833) (lf 872488965) (lf 872488965)) (node (lf 1026919682631073957) (lf 9298275985030361579536) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 175926223011896) (lf 9150449847353957941294) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321375) (lf 114359276273686) (lf 15101321375) (lf 15101321375))) (node (node (lf 900812294115631238) (lf 3260681) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1053937981860438154) (lf 123156980039726) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906181) (lf 7822338327135587500096) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 130855037943876) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 3408193) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573477) (lf 139654083887216) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 91268592222216) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091621) (lf 135253084520516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1252030384766599174) (lf 3342711) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1116994424628740264) (lf 95668786282536) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1108007568621060246) (lf 7969876222341210996748) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1108019665060905138))) (node (node (node (lf 13221601413) (lf 136905775456473) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774343) (lf 139648446742556) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276964864197) (lf 9297978767246163886132) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1013431976714764496) (lf 9002839860469435924516) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 24740957921293) (lf 3211543) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 105565330604086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 8855392028460266979400) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 135253889826896) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79724190736521) (lf 3162443) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 9150368772665060474908) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 7674674271766769500168) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 8707836094666878156880) (lf 1957999) (lf 1957999))) (node (node (lf 14832345229) (lf 3408255) (lf 14832345229) (lf 14832345229)) (node (lf 4362575925) (lf 7822338313941447966760) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 101164599672846) (lf 15101272265) (lf 15101272265)) (lf 112434676557187076642734132))) (node (node (node (lf 9597689991) (lf 1711436585126035516) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 95668786282536) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 131953475846196) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 108862791794726) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321394720901) (lf 3260709) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 136352327729216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 136354475212896) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 107764488110136) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 139648446742556) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 8560226073697495678984) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 129757942218856) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12953313437) (lf 123154966773776) (lf 12953313437) (lf 12953313437)) (node (lf 16980091061) (lf 7527082324569524437036) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 8560226076996030562318) (lf 1827027) (lf 1827027)) (lf 134705544077493))) (node (node (node (lf 9740061023700435124228) (lf 3162371) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468516) (lf 109962706092076) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852041) (lf 131953610063926) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 8707908129171172032550) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3457327) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 139651667968076) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 8781289765007005958152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 9002902928456405270596) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670547) (lf 3178861) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023605) (lf 98966650126366) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564352199) (lf 82472767504396) (lf 14564352199) (lf 14564352199)) (lf 132507192074449)) (node (node (lf 24741763391493) (lf 9150395787665754980368) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575599) (lf 123156845821996) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 7969876226739257507860) (lf 15101305037) (lf 15101305037)) (lf 136905775538359))))) (node (node (node (node (node (lf 155653) (lf 136905775440055) (lf 155653) (lf 155653)) (node (lf 10773348923201055662084) (lf 109960827043856) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 17114325175) (lf 8855392013067104190508) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 8707836061681529323540) (lf 14832803997) (lf 14832803997))) (node (node (lf 9740205152083120300036) (lf 3260675) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 9298113876334496874550) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 108863999754296) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750407) (lf 3424565) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864341) (lf 2064508) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 82472499068936) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792429645) (lf 9002947964452679057476) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136283269) (lf 3375473) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974313) (lf 112160789856286) (lf 101717107974313) (lf 101717107974313)) (node (lf 16577667271) (lf 91268860657676) (lf 16577667271) (lf 16577667271)) (lf 132507124990160))) (node (node (node (lf 2483134469) (lf 66528440164409) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 98966515908636) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953868503918762827780) (lf 9150503890549486485550) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 12986944728738600517712) (lf 8560036937906308562980) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3244301) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 100067638165556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 136352327729216) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 118760544075846) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 3547567) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 7379409283991684235292) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 101164197019656) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057627309) (lf 114362497499206) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 516139) (lf 100066832859176) (lf 516139) (lf 516139)) (node (lf 53332287332425) (lf 114358605185036) (lf 53332287332425) (lf 53332287332425)) (lf 68727329415221))) (node (node (node (lf 1105927) (lf 136905641107641) (lf 1105927) (lf 1105927)) (node (lf 819750800968704134) (lf 100066161770526) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 108862657576996) (lf 1925349) (lf 1925349))) (node (node (lf 42334217674757) (lf 3473693) (lf 42334217674757) (lf 42334217674757)) (node (lf 25841409253391) (lf 123157516910646) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 131955086458956) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 1769560) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697043081) (lf 3391829) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258007) (lf 7822284264148849655836) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728659) (lf 7674728314962298044424) (lf 1728659) (lf 1728659)) (node (lf 69826438291503) (lf 9076843033735778336848) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 86871082516496) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 138549740404776) (lf 4094074909) (lf 4094074909)) (node (lf 136903762026697) (lf 127552879132686) (lf 136903762026697) (lf 136903762026697)) (lf 139104664576181))) (node (node (node (lf 11208351879) (lf 1139544861982818492) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 112161460944936) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453641) (lf 9372062981116543303732) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304034852) (lf 135251071254566) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112711552868493) (lf 3260711) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 116561655005256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 139654620758136) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 8781587028970692018232) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 29139004465171) (lf 3539297) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 9372080982320913285148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 8707836055084459556872) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 134156257230956) (lf 1974385) (lf 1974385))) (node (node (lf 12953297041) (lf 6715317483540607893520) (lf 12953297041) (lf 12953297041)) (node (lf 4362592311) (lf 7527136367765052981292) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 127552879132686) (lf 6510321749) (lf 6510321749)) (lf 9298262528114529304756)))) (node (node (node (node (lf 1138821) (lf 16577880247) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 116557896908816) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588483047582) (lf 6715425586424339398702) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9298167940976408625308) (lf 107762206408726) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994736874783114616842) (lf 98967723868206) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 114912455614601) (lf 7527172407557188288576) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 129754720993336) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 3211577) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337380) (lf 138552693194836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 90169080578056) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016382146554406048989228) (lf 9002983993249698086980) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087049461892) (lf 3539313) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297257) (lf 136350046027806) (lf 136901614297257) (lf 136901614297257)) (node (lf 14161600663) (lf 118756651761676) (lf 14161600663) (lf 14161600663)) (lf 7986913395))) (node (node (node (lf 4630814725) (lf 66527500640313) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192706764806) (lf 112160655638556) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 117111747322053) (lf 139649654702126) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 118758262374436) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624270987) (lf 3408145) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 1474612) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 8855446067257749012544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129454243913) (lf 134153707094086) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 44531361898505) (lf 3293509) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 7379454319987958022172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 118756383326216) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127393965) (lf 9003056051943247773766) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 8855301938875533361192) (lf 1548467) (lf 1548467)) (node (lf 1549304248956297300) (lf 129751768203276) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 66528305913909))) (node (node (node (lf 4764803079) (lf 1121531563521802424) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652230) (lf 1294366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503794375) (lf 7822320306140008218676) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 8707908128071660404772) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3408159) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11142328850567594852390) (lf 139650191573046) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 8855392030659290234956) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 130857722298476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1204243) (lf 3277145) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 9150485866255372320796) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 107761266884616) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 134154378182736) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1288081174635470870) (lf 98965710602256) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389107741) (lf 9150666016837537234984) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 1163278) (lf 761931) (lf 761931)) (lf 139104933028021))) (node (node (node (lf 13356032135) (lf 1720444884563509310) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 136350717116456) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852101) (lf 109963377180726) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 107763280150566) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552966797) (lf 3457321) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 139651399532616) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629957) (lf 9372081013107238862932) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 127555697705016) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 3309923) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 8855193846986918133790) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 9003074032256896827400) (lf 134704470204565) (lf 134704470204565)) (lf 62129722695761)) (node (node (lf 105563720745104) (lf 86871082516496) (lf 105563720745104) (lf 105563720745104)) (node (lf 4228309039) (lf 8855301941074556616748) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 6789140490831622602772) (lf 6241820749) (lf 6241820749)) (lf 69827109511271)))) (node (node (node (node (lf 1204363) (lf 16577781943) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 139647641436176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 9371765740242601426990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523603999) (lf 107762206408726) (lf 8523603999) (lf 8523603999))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013061) (lf 9150485886046581620800) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 118760409858116) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 3522875) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740181) (lf 139653010145376) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632368042000) (lf 8707601867903835865096) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104127639757) (lf 127556503011396) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650327059) (lf 3211639) (lf 30238650327059) (lf 30238650327059)) (node (lf 136902151184553) (lf 94569274638376) (lf 136902151184553) (lf 136902151184553)) (node (lf 16577519767) (lf 7674674273965792755724) (lf 16577519767) (lf 16577519767)) (lf 16443662515))) (node (node (node (lf 13221568645) (lf 136905775554793) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 131951865233436) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 7379517383576880857140) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305049) (lf 7231952429390097743908) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957888523) (lf 3277077) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 136351522422836) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 129756331606096) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1225023080250851340) (lf 3260743) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002839869819446395028) (lf 9297933718055750565916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898621072) (lf 134149546344456) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9298240007368015970476) (lf 134153707094086) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10478164998020038557708) (lf 3539325) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1466539) (lf 8855337967672552390696) (lf 1466539) (lf 1466539)) (node (lf 15101272277) (lf 90169483231246) (lf 15101272277) (lf 15101272277)) (lf 112434676557187077582389300))) (node (node (node (lf 2617434119) (lf 2072701) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 138549069316126) (lf 57727112241189) (lf 57727112241189)) (node (lf 126457260597382) (lf 7822338320538517733428) (lf 126457260597382) (lf 126457260597382)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3178789) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971407) (lf 116561118134336) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 136353669906516) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 2015350) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10134659219) (lf 3539291) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 8707754990291166740488) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773485231) (lf 129756868477016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12819095695) (lf 112159850332176) (lf 12819095695) (lf 12819095695)) (node (lf 16980123837) (lf 9372080988917983051816) (lf 16980123837) (lf 16980123837)) (node (lf 1827037) (lf 8781532962685419290638) (lf 1827037) (lf 1827037)) (lf 139104664461525))) (node (node (node (lf 40133315338247) (lf 140204243140798) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104447385737) (lf 98967589650476) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 9150503894947532996662) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 114360350015526) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980976582794) (lf 3457325) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 131955086458956) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 76974940848136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986469458493610) (lf 7674737355146901635140) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981059645083369476) (lf 3211625) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 94568603549726) (lf 66524816023607) (lf 66524816023607)) (node (lf 9002984002601856041108) (lf 135249057988616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1657386792527921232)) (node (node (lf 123158188490896) (lf 9371720687753653223440) (lf 123158188490896) (lf 123158188490896)) (node (lf 8523341871) (lf 8265060173910305767468) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 129752305074196) (lf 6241755165) (lf 6241755165)) (lf 13798705064518622167094)))) (node (node (node (node (lf 1409359877) (lf 66528440393817) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284316102788) (lf 86871887822876) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12953575609) (lf 9298023799943902789678) (lf 12953575609) (lf 12953575609)) (node (lf 2089183) (lf 8707836062781040951318) (lf 2089183) (lf 2089183))) (node (node (lf 900812294115631236) (lf 3293449) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 8265060184905422045248) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 134153572876356) (lf 16040911047) (lf 16040911047))) (node (node (lf 711647915559436422) (lf 3440961) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573461) (lf 138555109113976) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 6789149491433807593480) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057823949) (lf 7969930297422576746566) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488019) (lf 3408249) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120780456) (lf 7379508369780556333096) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1108004269683425430) (lf 107761535320076) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2007157))) (node (node (node (lf 11074183301) (lf 136905775456441) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 92369580261406) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284611965060) (lf 7379562419573154644020) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 942181) (lf 101166076067876) (lf 942181) (lf 942181))) (node (node (lf 42333143965709) (lf 3277079) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 109963377180726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 9150593976835685220424) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1704016) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3195211) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 9297942725255005323292) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745107) (lf 7969822176946659196936) (lf 1745107) (lf 1745107)) (node (lf 69826572574827) (lf 9076770976141740277840) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14832607389) (lf 3441023) (lf 14832607389) (lf 14832607389)) (node (lf 4362575917) (lf 8855355982071061905448) (lf 4362575917) (lf 4362575917)) (node (lf 16711950553) (lf 107761669537806) (lf 16711950553) (lf 16711950553)) (lf 139104933028083))) (node (node (node (lf 10134560903) (lf 139104597410012) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 98967321215016) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 136351522422836) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 114360350015526) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3309861) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 138551351017536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 108863999754296) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 8855392004271011168284) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319253) (lf 8707800026287440527368) (lf 134704470319253) (lf 134704470319253)) (node (lf 1080995317913796782) (lf 130857453863016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15100797085) (lf 131951059927056) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 98967589650476) (lf 12684992669) (lf 12684992669)) (node (lf 1827019) (lf 114358739402766) (lf 1827019) (lf 1827019)) (lf 9298276040563618513108))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044928033423917192) (lf 112161729380396) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 136351656640566) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 127554489745446) (lf 1892455) (lf 1892455))) (node (node (lf 17043571204107) (lf 3506479) (lf 17043571204107) (lf 17043571204107)) (node (lf 29140480991253) (lf 1736788) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 78074452492296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722662957) (lf 108864805060676) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136283283) (lf 3244397) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 9297978755151535980574) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577667283) (lf 90169349013516) (lf 16577667283) (lf 16577667283)) (lf 132507057856721)) (node (node (lf 29140078338053) (lf 9297969740255699828752) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 131952938975276) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 107762072190996) (lf 16980386013) (lf 16980386013)) (lf 140204444672231))))) (node (node (node (node (node (lf 155655) (lf 16712130743) (lf 155655) (lf 155655)) (node (lf 10773348927599102173188) (lf 8855337954478412857360) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819226783) (lf 9150539918246993887276) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 118757188632596) (lf 16980353229) (lf 16980353229))) (node (node (lf 110510650499207) (lf 3293443) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 136350985551916) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 8855446061760190873654) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 114361557975096) (lf 7986864231) (lf 7986864231))) (node (node (lf 81604190059559036492267526) (lf 3359031) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661720085) (lf 2080894) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192781) (lf 8707538817509052563464) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792429613) (lf 114362363281476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810733704834072708) (lf 3408241) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 8855355976573503766558) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564253847) (lf 101164465455116) (lf 14564253847) (lf 14564253847)) (lf 132507124957392))) (node (node (node (lf 4630618117) (lf 66528306077785) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199943) (lf 100066027552796) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940561512800755716) (lf 123156980039726) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 12986944728738600517712) (lf 8707610890496253411364) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3211535) (lf 11476770955) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 105565196386356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906121) (lf 138551351017536) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 127556637229126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 86871887822876) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085524113) (lf 107761266884616) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104127590605) (lf 8560262136579375169606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (node (lf 417835) (lf 8855256902879259574312) (lf 417835) (lf 417835)) (node (lf 66526963769429) (lf 8707836057283482812428) (lf 66526963769429) (lf 66526963769429)) (lf 68727597867093))) (node (node (node (lf 1006706695) (lf 136904835801273) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531660455) (lf 105563719991326) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468229558448218118) (lf 8855301945472603127860) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1990885) (lf 114360215797796) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3490077) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049810447) (lf 131953610063926) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 136353133035596) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 129757942218856) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026940557) (lf 3539285) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 9298023790048298139676) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 7969876220142187741192) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 127557308317776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 34636696838159) (lf 92368640737296) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107765) (lf 139649252048936) (lf 8389107765) (lf 8389107765)) (node (lf 136904298930377) (lf 129751902421006) (lf 136904298930377) (lf 136904298930377)) (lf 134706483601589))) (node (node (node (lf 13355835527) (lf 2089087) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 1376296) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 9372080995515052818484) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 1359910) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3309863) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 130306960662733) (lf 139654889193596) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 9076734934150581715000) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 3162467) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 6346436652957855711262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 118756383326216) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 135255768875116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15100780689) (lf 85771570872336) (lf 15100780689) (lf 15100780689)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 130851414065166) (lf 6510321741) (lf 6510321741)) (lf 9298276040562678857908)))) (node (node (node (node (lf 1204357) (lf 17114783975) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 131951059927056) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 7084360467899201519662) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 114359276273686) (lf 1826911) (lf 1826911))) (node (node (lf 110512261111941) (lf 3482023) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 109964048269376) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798631) (lf 1507384) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 3359035) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 139652204838996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 6789140484234552836104) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091627) (lf 118760409858116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957683957892) (lf 3195253) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703145) (lf 138549069316126) (lf 106115288703145) (lf 106115288703145)) (node (lf 16577618071) (lf 134149814779916) (lf 16577618071) (lf 16577618071)) (lf 7986896947))) (node (node (node (lf 9463472261) (lf 13872496543863466033208) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1277980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 9150539919346505515054) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401323098192) (lf 127554355527716) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 909820592747806859) (lf 3457297) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130303739125925) (lf 116560312827956) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 112163608428616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 1622086) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361882121) (lf 3162439) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 92369446043676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008921229187940496) (lf 127552476479496) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9298240007368016167116) (lf 127556637229126) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1279072873654419468) (lf 3441021) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1548459) (lf 7527172394363048755240) (lf 1548459) (lf 1548459)) (node (lf 1549304248486494280) (lf 81373390077966) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 68727329300533))) (node (node (node (lf 1543626759) (lf 9187586568371679461560) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 116558836432926) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 8855337974269622157364) (lf 13490512007) (lf 13490512007)) (node (lf 133056612319460) (lf 127554355527716) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 86321394720907) (lf 3440927) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 109964048269376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827885064449117683724) (lf 9298113888429124780108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835899561) (lf 1933420) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1543675923) (lf 3342681) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 7822338307344378200092) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 7674737322161552801800) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735783) (lf 135253889826896) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1288081174635470862) (lf 100065222246416) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559221) (lf 9372026945722454507560) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 7674674275065304383502) (lf 778323) (lf 778323)) (lf 136905641205973))) (node (node (node (lf 7305658333200028598407) (lf 1720444884026638398) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 138549740404776) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 8855337975369133785142) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 108862791794726) (lf 16443613413) (lf 16443613413))) (node (node (lf 6346382602072256233604) (lf 3244331) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 1671244) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 76974940848136) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 129754720993336) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182836931262867980292) (lf 3342691) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 9297915704756752678942) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 129751499767816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13577312605488510992464)) (node (node (lf 123155906789520) (lf 92368640737296) (lf 123155906789520) (lf 123155906789520)) (node (lf 4228309023) (lf 109962706092076) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 8707601874500905631764) (lf 8389369941) (lf 8389369941)) (lf 69827109511223)))) (node (node (node (node (lf 80273610948740) (lf 9372063017957968363702) (lf 80273610948740) (lf 80273610948740)) (node (lf 125906229436549) (lf 9150539902853831098384) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028284) (lf 7379562416274619760686) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843423) (lf 7969930271034297679894) (lf 1843423) (lf 1843423))) (node (node (lf 7379454313395251101828) (lf 3178761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772016811) (lf 1425454) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 9298059838636526469184) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 127556503011396) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3350935) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 136355548954736) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716465226405969936) (lf 9002749773083725561864) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104127639725) (lf 129755526299716) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327047) (lf 3252619) (lf 30238650327047) (lf 30238650327047)) (node (lf 864792845495992488) (lf 8855211866882985787432) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108007568621060294) (lf 7969822179145682452492) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 16577880243))) (node (node (node (lf 10000375941) (lf 136905775554777) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 136349911810076) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 100067638165556) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305041) (lf 7969822192339821985828) (lf 15101305041) (lf 15101305041))) (node (node (lf 42333143932939) (lf 3293461) (lf 42333143932939) (lf 42333143932939)) (node (lf 846771849111306380) (lf 138550545711156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996939) (lf 138551887888456) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 130855843250256) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023080250851336) (lf 3293511) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857884217955877012) (lf 9371720694350722990108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609772716176) (lf 135249057988616) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9298226494919463764140) (lf 135253218738246) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312397) (lf 3359103) (lf 10537312397) (lf 10537312397)) (node (lf 104466222563498) (lf 9298059825442386935848) (lf 104466222563498) (lf 104466222563498)) (node (lf 14564368585) (lf 91268994875406) (lf 14564368585) (lf 14564368585)) (lf 112434676557187077582258228))) (node (node (node (lf 4764917767) (lf 1711436585663037500) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 139648580960286) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 8265060178308352278580) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 101166210285606) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3195173) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105872015) (lf 123158187999296) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 138552693194836) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789159081) (lf 7674728341350577111096) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 136349911810076) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 108860778528776) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773452463) (lf 134154915053656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552427150) (lf 1179664) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 107761669537806) (lf 1810643) (lf 1810643)) (lf 139104664461493))) (node (node (node (lf 40133315338245) (lf 140203706269886) (lf 40133315338245) (lf 40133315338245)) (node (lf 128105521160329) (lf 100067101294636) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 116560447045686) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 8707836071577133973542) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3522861) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 136353133035596) (lf 16308920467) (lf 16308920467)) (node (lf 8707800064226900869260) (lf 78074452492296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 7969885260326791331908) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645553156100) (lf 3309929) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524279136297) (lf 6715398556030482104350) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 78074720927756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192107241)) (node (node (lf 1351717) (lf 95667175669776) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 8855355984270085161004) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1212436) (lf 8389369885) (lf 8389369885)) (lf 140204444672243)))) (node (node (node (node (lf 2483101701) (lf 66528440393785) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682362613892) (lf 92369446043676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 106115624304824) (lf 109962840309806) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826975) (lf 118757322850326) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3326217) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 136351119769646) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 8855355995265201438784) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 135253084520516) (lf 16040911015) (lf 16040911015))) (node (node (lf 783705509597364358) (lf 3473729) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 139654620758136) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353741) (lf 8560036922513145774088) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823917) (lf 8560226107782356140102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 1116998273120764072) (lf 98967321215016) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1108007568620961942) (lf 108861046964236) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 68727597867123))) (node (node (node (lf 13221666949) (lf 136905775325369) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649892996) (lf 7527136372163099492404) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 942183) (lf 7969876235535350530084) (lf 942183) (lf 942183))) (node (node (lf 42334217707533) (lf 3375389) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 9298276015816687157320) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404841) (lf 127557845188696) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956873) (lf 3391821) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508519) (lf 100066027552796) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309199059) (lf 8560117987306438590472) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574823) (lf 118761215164496) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 103914386137229) (lf 3506559) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 123156577386536) (lf 4362575901) (lf 4362575901)) (node (lf 16711885001) (lf 108861181181966) (lf 16711885001) (lf 16711885001)) (lf 136905641320661))) (node (node (node (lf 11208302727) (lf 139104597409980) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 100066832859176) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 138550545711156) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 118758396592166) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3162407) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071952929991475342) (lf 139650862661696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 138554572243056) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855486620552901755048) (lf 7969930289725995352120) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161436819) (lf 3473761) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 9298113862040845713436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007239381) (lf 8781587002582412951560) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144046262788374702) (lf 134155988795496) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12953313425) (lf 136349106503696) (lf 12953313425) (lf 12953313425)) (node (lf 16980091053) (lf 7822230229749414133804) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 8707836058382994440206) (lf 1728715) (lf 1728715)) (lf 9298276040563618513076))) (node (node (node (lf 79791760605864921497911300) (lf 3195139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 1409068) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 138550679928886) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 129753513033766) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204103) (lf 3309875) (lf 17043571204103) (lf 17043571204103)) (node (lf 64324987412501) (lf 1835104) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 81372987424776) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 7969930296323065118788) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626117) (lf 3162479) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023593) (lf 9371765731446508404766) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564352151) (lf 6789140486433576091660) (lf 14564352151) (lf 14564352151)) (lf 1085498367919587536)) (node (node (lf 55528894341157) (lf 100065222246416) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 136350985551916) (lf 17114341567) (lf 17114341567)) (node (lf 15101304989) (lf 108861583835156) (lf 15101304989) (lf 15101304989)) (lf 17114800375))))) (node (node (node (node (node (lf 1161938600137375748) (lf 17114783987) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773348927599370608644) (lf 112159850332176) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17114325167) (lf 9371900847131911159852) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 127553281785876) (lf 14832738461) (lf 14832738461))) (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (node (lf 3020251147) (lf 138550008840236) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013063) (lf 9150666024534118629430) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 118759604551736) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961376916589078724614) (lf 3424567) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987297813) (lf 131955623329876) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 82472499068936) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792233005) (lf 8560262135479863541828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954848892909928580) (lf 3457393) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 9371864810638310735902) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577667223) (lf 107761535320076) (lf 16577667223) (lf 16577667223)) (lf 132506990739664))) (node (node (node (lf 2483200005) (lf 66528306077753) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012546469894) (lf 105563585773596) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 11953940565910847266820) (lf 131953073193006) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1585320401457348696) (lf 91270471270436) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624254603) (lf 3244303) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 109963242962996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443769540) (lf 8855392024062220468288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 129755660517446) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3195205) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 8855148809891132719132) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178546321) (lf 108860778528776) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104127590573) (lf 118760544075846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282159239) (lf 3375485) (lf 12282159239) (lf 12282159239)) (node (lf 1414164371881738282) (lf 7379562412976084877352) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 66526426865737) (lf 118756651761676) (lf 66526426865737) (lf 66526426865737)) (lf 68727597867061))) (node (node (node (lf 1543577607) (lf 1121531563521933528) (lf 1543577607) (lf 1543577607)) (node (lf 1035923583082487942) (lf 109961766567966) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468229558448218118) (lf 9150449850652492824628) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1925351) (lf 8707836070477622345764) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3522845) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049777679) (lf 136351656640566) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 138552156323916) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 130857453863016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940553) (lf 3178841) (lf 14026940553) (lf 14026940553)) (node (lf 93694038668630720082395158) (lf 109961632350236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610195) (lf 8560172030501967134728) (lf 64327403610195) (lf 64327403610195)) (node (lf 13503584176538450182190) (lf 129756331606096) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1288063580368977934) (lf 94567664025616) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094009373) (lf 8855392010868080934952) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454554312) (lf 134149948997646) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 139104933028069))) (node (node (node (lf 11208417415) (lf 1720444884563640414) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 7379562420672666271798) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 8560118003799113007142) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3326247) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 136352864600136) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301325) (lf 9298276022413756923988) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 114361557975096) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801122323) (lf 3195235) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 6420223629252828135454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 8707908112678497615880) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946257) (lf 135256305746036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15101075613) (lf 9150287701274697891856) (lf 15101075613) (lf 15101075613)) (node (lf 4362592287) (lf 7822284272944942678060) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 134149948997646) (lf 8389402717) (lf 8389402717)) (lf 2023543)))) (node (node (node (node (lf 1138823) (lf 140204310323383) (lf 1138823) (lf 1138823)) (node (lf 99517145063557) (lf 136349106503696) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 7084369475098456277038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 129752439291926) (lf 8523620447) (lf 8523620447))) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234443) (lf 105564793733166) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 7822320312737077985344) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 108864805060676) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 3391803) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 131956428636256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843385361) (lf 7969732104954111623176) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057873101) (lf 8707908145663846449220) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087519248516) (lf 3277173) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184565) (lf 139648580960286) (lf 136902151184565) (lf 136902151184565)) (node (lf 16577716423) (lf 135249326424076) (lf 16577716423) (lf 16577716423)) (lf 16577896691))) (node (node (node (lf 10000343173) (lf 13872496543862660726840) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 116558702215196) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713432342661) (lf 9150593962542034059310) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321433) (lf 130852890460196) (lf 15101321433) (lf 15101321433))) (node (node (lf 1155085) (lf 3522833) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 123157382692916) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 8855355999663247949896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 118761215164496) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1224988445433233416) (lf 3211591) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759972) (lf 8855193845887406506012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080978823225868432) (lf 129751499767816) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9298240007368016167084) (lf 129755660517446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1279072875734867988) (lf 3473789) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564851) (lf 109962437656616) (lf 1564851) (lf 1564851)) (node (lf 1549304248956297288) (lf 82472901722126) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 68727329169461))) (node (node (node (lf 2617368583) (lf 1121531562716496056) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 131951999451166) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007083520135) (lf 9150485879449511854132) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3473695) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943849737030778894) (lf 112163071557696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 9298276018015710412876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 1949806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 9298077833243826683932) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 7969885227341442498568) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 8707908156658962727000) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546511) (lf 105562780467216) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 9298275998224501112872) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 7969822180245194080270) (lf 778315) (lf 778315)) (lf 136905641205941))) (node (node (node (lf 1122313) (lf 140204243271902) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 139649252048936) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 9150485880549023481910) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 7969930279830390702118) (lf 15906676933) (lf 15906676933))) (node (node (lf 7526974222789667537028) (lf 3375405) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 116561923440716) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 7674476113383164837896) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 134152767569976) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981046450943836164) (lf 3539301) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 9371702681051725103134) (lf 66524279136309) (lf 66524279136309)) (node (lf 8117540287063797563540) (lf 130851011411976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1657386792662171728)) (node (node (lf 123158188507292) (lf 8855193839290336739344) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341879) (lf 8855337969871575646252) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 91269397528596) (lf 6241820701) (lf 6241820701)) (lf 69826975260727)))) (node (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 810742502202318980) (lf 9298113855443775946768) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 175926223028280) (lf 105564793733166) (lf 175926223028280) (lf 175926223028280)) (node (lf 17114603743) (lf 8707800033984021921814) (lf 17114603743) (lf 17114603743))) (node (node (lf 900812293645844612) (lf 3211529) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15771984011) (lf 116559910174766) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 112163071557696) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 129755526299716) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3375425) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 138554572243056) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 90169080578056) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307900154029) (lf 134153572876356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1252017190627065862) (lf 3277175) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1116998273120780468) (lf 9371720700947792756776) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999917878626533526) (lf 101164465455116) (lf 999917878626533526) (lf 999917878626533526)) (lf 16309182643))) (node (node (node (lf 11074117765) (lf 136905775554745) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 138548935098396) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311429) (lf 9150404814656219037748) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101272273) (lf 8560118002699601379364) (lf 15101272273) (lf 15101272273))) (node (node (lf 24740152582149) (lf 3162391) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062952877763674276) (lf 139650057355316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1486246156249423882) (lf 139651399532616) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 108807751456828358694338600) (lf 134154378182736) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1225023080250834952) (lf 3342663) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002857885867424645268) (lf 6641611578635998052380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1114120) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 8560262142076933308496) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (node (lf 1548349) (lf 112161460944936) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 91268994875406) (lf 16711885013) (lf 16711885013)) (lf 112434528969722038816768052))) (node (node (node (lf 4765048839) (lf 1711436585662906428) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 94569274638376) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 8855355988668131672116) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3227941) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 131954281152576) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 139652204838996) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 7969876246530466807864) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 138548935098396) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 7969930263337716285448) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144046262788374758) (lf 135254426697816) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671595665) (lf 116557896908816) (lf 10671595665) (lf 10671595665)) (node (lf 12685058205) (lf 7379508371979579588652) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 7969930266636251168782) (lf 1810635) (lf 1810635)) (lf 139104664330421))) (node (node (node (lf 40134926016521) (lf 1148553160883421374) (lf 40134926016521) (lf 40134926016521)) (node (lf 828755251310133384) (lf 105564659515436) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333810761) (lf 123157516910646) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 118758396592166) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582788) (lf 3359023) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1089971177462849682) (lf 138552156323916) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898132620) (lf 7674485120582419595272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 8560181070686570725444) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626131) (lf 3342697) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 7379481342685233922078) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834291348) (lf 81373255860236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 132507192107217)) (node (node (lf 29140078370853) (lf 7822230214356251344912) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 116559775957036) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 7674674278363839266836) (lf 15101305045) (lf 15101305045)) (lf 16712130803)))) (node (node (node (node (lf 4630585349) (lf 66528440295513) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049348) (lf 94568469331996) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 9298059828740921819182) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 91270471270436) (lf 17114587295) (lf 17114587295))) (node (node (lf 2885804043) (lf 3178765) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 138550143057966) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 116561118134336) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781959) (lf 1605700) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 3506497) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916265447573) (lf 139654889193596) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556881) (lf 8707610875103090622472) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104396091597) (lf 8707800060372300988486) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159251) (lf 3449251) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 8855247895680004816936) (lf 516157) (lf 516157)) (node (lf 1108007568218308758) (lf 7969930265536739541004) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 66528306159669))) (node (node (node (lf 13221798021) (lf 136905641238745) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427527) (lf 95668115193886) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026937276696404100) (lf 105565196386356) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1594336947366314084) (lf 8707745998485074772004) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 24740957888517) (lf 3391773) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763625100) (lf 1490998) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128656552321162) (lf 9372062992111659581512) (lf 128656552321162) (lf 128656552321162)) (node (lf 136904835915977) (lf 129756868477016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940559) (lf 3539277) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508503) (lf 9297978754052024352796) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916691) (lf 101164197019656) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 8707908152260916215888) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 121506572181645) (lf 3539327) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 131952670539816) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493385) (lf 114358739402766) (lf 123709622493385) (lf 123709622493385)) (lf 136905641320629))) (node (node (node (lf 13355786375) (lf 139104597278908) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 105564391079976) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852103) (lf 8855392017465150701620) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 127554489745446) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293082253) (lf 3211559) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 112163608428616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 139654083887216) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 8560226100085774745656) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 945853788350218387) (lf 3490145) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925158) (lf 9371900838335818137628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237781) (lf 114358336749576) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788341934) (lf 135255500439656) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 15100797073) (lf 138548129792016) (lf 15100797073) (lf 15100797073)) (node (lf 16980091037) (lf 8264952087519248678956) (lf 16980091037) (lf 16980091037)) (node (lf 122060556353738) (lf 8781623034677966864398) (lf 122060556353738) (lf 122060556353738)) (lf 9298276040563618382004))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044936279962468488) (lf 116559775957036) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455614661) (lf 8855392018564662329398) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 134151559610406) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 3326259) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 1966192) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 8707529810309797806088) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 8560226106682844512324) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670533) (lf 3211631) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511308765289750364200) (lf 105563719991326) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14967054535) (lf 8707601870102859120652) (lf 14967054535) (lf 14967054535)) (lf 132507124990184)) (node (node (lf 55528357404677) (lf 105562780467216) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819292335) (lf 138550008840236) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 8707800032884510294036) (lf 14832804045) (lf 14832804045)) (lf 140204444672183))))))
set_option maxRecDepth 524288 in
private def p34828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a84125507f87f23fe283ec11d051e028c15e4913937e0e9c4918912920f267c483507b856e0afc14780eea0f3028c077453d8a7a1e624c6c9a5131941de051811aa0eb0a3c00a5073867a08aa838c68f088941be46c898f9302263a836c2eb076941ae34e864c93f71d7444a49f7a0d627ec3d289f6a0d71e9c3d58a1680fb080c03e88d591aa269444b49718eba25c2496c92d128141a64d188948b2300442c85067851a0b624f6c51113d94196019843ea0c7126436c50618d221b6a82fc3a7122e41764db890ca0b73f6410349a987ca1042444c9a911122564313499d877a104a445c88b133941661df8854a0af234c496c9a31259415602d8092a0a71a4436c50518eb60a341da49098f22177a46ec37f11ba268c484504f8fae217a826c153030d03de30f840910e903ce079800b01ed412e81e8626a09317fc21584f2a08f186c4088872a08b1b4428c878692170f9448550438fa61f04326504187921c1c42c503f8c5240f620a903b92be258448f503987fa185c439869907a617ec2e5c8610dd2063a268c6172069133626685cb09a140de30087c910c53e1e2f886fd1f0d40d61fe8874a067189c2a681aea0631814430418f90be21843c7866d0c9906260c4800d031d026e0188675064a09bc10e40998136002404c502f807a10ea815c0130022187408d487f912e21f6003887f10f9406e37784be9cc71fd443985d90f3139663148def90da22d67bc8956910f101c43b46358cd210e22b3c35304d609222abc887116901c603880471c2101ce2ab85670bbd01c6024804b00e63964039804b008a01c46de44df8d2e0922038c043024a01c480d84df0b5906ee1e881ec80e704b402481bb00e6396a2c8c0130235108e0f885fd03d501ce0dd8049008a36d40dd81250092010c0e790170b0a404c2c885930b16177c72e8e5f1cc6207c02181cf024a06ec0398049008a18d40f681b71bde108c815502985e60ed27a1c5ff09ed3b963e8884c9b5b00f40c5490b877e1052415c82b1dba3b7c40f8ee4905720ac79b88231e8520ae41588211e750d5e80e890a837704b402281bb1b7e049480d807106ae137e1178a6486af06ec0968045008640a20ddc125008a010c0dd835709be36ea1abc04503761a8c03880730086114c2c98dad1b9106ee0928043039e406c80982d105aa16442c585df0c6a16b41ab81bb03d940b629d85de89bf11fc22986410c8e16442c584df0bbe134c25f800b0879137e31a84df0a5940ae72b8db508fe073c08d901308a6002c32085910b1610f421f85ff0bbd40a609285ad1b7d409e14682b4916326944584991910e26424b9d01d12e5409633b803f0879408e4aa892aa043073c0d480130231108e2a580050002108a80fc949203b269446a501b839e047a0ddc1bb076940661b58a5aa02f122480ac69508a53f462a58ae29b8f05541da4dad8002121c2448dc11b86195433f8fd1103e02f435b897310fe23544938203084e36c42a2854b0a9236b46e38153201b00ec195818a8b5b073c80644238b5a108c4a489a5017622c40b7494b9302252a809c0ab0235404610580149fff0eb416f48c99ffe2322807c73905bd224e44988c8a01b046c00981a8a0171ba43ab4fd1903e19fc7e8500984961a743508876a00f1a8c22950058d420922801c1530351400652281db144d3ffe4db89569ffb05fc0bc80149ff7192c3ee4ff9851a0b7a7fbc5ff0add3fd60f081e714353fce7ee86289fe31a8c1254fef851a1c8415d4fed8a7615d2451c995114522ce4c088b292f726544bd4feb8f1e1f6a7f4c5f909e53f9e2fd8fe587b221827f1c9a5124d3f8635182489fbf22fc4ac48f1935623c2449c89312ae18a27eecf8512b13f6e1e9841c9fb324ac4aa88da9faf0f3c7d744238002108c2d68927134a2522460c903133e23027eac28d1f3d3f4e1c986d7109d3f460008655084a1adc7e7c927134a25ca60ac3e907e630527e6c7a7078a215a7e5c6af1f9307dc7164fc78dd21cba4c3c9870edd3f16481899f13593f0e34c87569f830a3416d4fbf8d261b627dec28d0e52083415b46e38c822052370c6e10c821b8a7ddc6490c961d5a7dcc6410c861d5a7dbc88f13613ed605786f51f5d26d634c8814930f26d44db8982911b22344c34f97878e3e5a7d9cf79134d3e9e1e18fa69f630d9c1d982e29f5b3eb42094faf851a0aea7d6cf7110d9249646e89a312493eae25d85de9f530f7439588629f4f17d43d388569f4b223445681329f47246445fc9ab117d3e867c784109f3f08241ea82b4920326ac4804f9d89ae177a4c2c9850ee53e6e0b0879b0ae13e6603484529f2f17d437f88589f2b0bac7c9c28d07aa0ed27c8c5f5035d3e3e7c289189f1b17d442b49658ce610fa3afc8d30ebb268c46e41218eba191c3af411f823e003c090492188222246448892090f721ec4b2863e91f3262447c4f8b859a260c47bc9b711ed3e2629d85709f0f1dbc42c8985930a3e164d589a89f070f9c20a81cd1f03245c7bfc9b711913df60e68f7b937a23464b088d09ef326dc4da4f77815e0aea7bac3d5056d3dce20a8f71936a26dc48b4f6f8c222e2a7b6c3bd082a02e448f81b1111f223c4624419817206c409988bf135622aa20bc419073e105a7b5c5e9077a06ba7b4c61107ce072a316c4b909e118ae31685c90c55) (ReplayFast.packedGroup 6 0x45a602e8096a2cf00c44995165805a024a8b1c0310571109e33082031fb2109a8b0c249048e08747ca821aa2bf19dc10e515d8cee086a87fc05f21fd456e80e8204a2b3017c2488094a2af00c4048515580b2024a8a9c8b311b14546009818a89f71a0c12c82288037012412c801a89eb13d42eb84faa29f0b5c8a6c69d0495265616b8994a2971eec3265149855e1bb489e514787ee10728a2c2f30a79450e4dc886ca2830a54326513f8ad6110289ec0a5053144ee3e8856ca27318840f751378d2219943ba86daa26b199436d513388060ed285dc62103d916be2d790ba9267016c04849238bf6216a2d7c933129616ba2d8c5b11245441e2fb856ea1fb05ec0af50c18ac610fa85ec881021142e601990b18cd210f2849c69310761b7a831c2ed02bd414e45888b8a07309b402e8094932f265c7144881a1622202819d0cd088d40862b785dd09e5401604e887ca00315ac4b24ff58c3e07527d8c4bb01592abe1ff8fb0936f131421249ab90a21e3c42749a583be2aba4d1c43d0ae903360668014933f3ee482949979c5a095c70f49958d3a091a4c4c8b3000d26062f490328b3b1a642ce496f80aa42f24b6c469217110661e3841892d71a0c80249698092441a4b0c3c92125257e03090208b5b01842d64955867a43f23f2c40d0fc9254e81c84d092a319a4831494f9fea4002491c4712181231e49188c6915f248c457490f92c2243a48ac96112bd220e48a8882910b255444248eb931223aa456c9891159240e4cf890291d3267c47448ff935623fa476c9ab11d924f64d5893c920b26dc482493b9302265a145c995051512de4d284b69143269445048fd934623f243cc9a310f1198e4b786628c7f25b431f493992d618fa488c9690c7d17464a985d0921f25442e848ff929e174225bc93b096d23f649c84b6874f24441d348ed921e0e9a174c8fd05d1220e47f82e8851723b414540079106001a440c881000d21e643c8006910b2214003513180b643d286ac05721a9420e32d9082a0e3015c8384f8d87963e321adc06706b5159e0338566a08f100c8234ff180d63fc27d4c6051f5144be271843ca25b0ecc1d8835e857f14ec2ca42b985720eb415f50ad890a114a853c0532196429c856512b8066121404b512980be114a860c0292181449e02f91258d36114a891c6e90e5944860e181f0924f19bc4934f9587fe3e52462c8c5074e258448848e7922a239a88fc34b07694476048911b8016047288cc7ed157d445e30d8886a00b095c410808112e21ada1adc35b200944562ee859e86ab0d54889c6a10489250e4d58942a18319548605111803e01fa2b4cfa3081d15662b48558a1c70b1c114508180ce0d6c840401b803601fa4bfc6a121c525de15783b4913b25dc44e45898b1e16224b3c6e70e8b1d1431f897f134a259a3d8c6f70f6142ae02990aaa21f17fc2b850fd84aa0124346881d21f939663078e58a21b168c584510b8d0a1b9c884c7f31322264a883c25511bb0cf446e8080a153012c0a6834521524352882c02f012d434e334856321a524364db890d074d22ee45d8981113141a634a9068a20705342a5802902e544060178092a1ff1a542488452a1fb02043c589998fe6266447350fb900a0d8a2bbc02f012115ce2b985d50aed24c6402859a914f24c44ca88a7020943e6321875aa1ef17742ed8594a1eb00b40a08090a1e7199c36f50f1875a0b62877c02d0282024a45bc9a3116d43ae19d822a924f00e4875431f863e0c4c1da45b1924e152c4d289490b6143b6373870aa19705340cc4633836a07aa2afc6330abe171a49ad0cb126943ae277843ca1cb011c03f44ed89da136c2ef50698cd243922c4c5890bbd25f6834897ca1d31fd432650e78f260ed2839c4830db9266648a8998932326944b3863e9257264449540f58d2a120c33486de8107004c07a40818d1a41ca000c0810002020a872c4830db1438e1aa8248a1c31ba43ad50df8eea1a443ad50dd8eea402a863d0c70e59436e14a83b4a1b306f40c650d78d1a0d1411550d3807a434a86ac68f0455159e34b8566a1a7126421f50d1801219cc2b0843ea19f00240088563030d43367f1892ea197255447250c98bb613c22c0c64b0ec115f62c0857d0bbd431e32587da8b3b20543a9864c8b37166c2ec859ca00f01ac80350c58a761662861c78f0ce61932860c54b084d42fe01a81b520f142f62238197214a24ca85dc68b088d42e6340804b12ea01fc44dc95511350d9602d809686c70d8c1d78364a16f199c41f86dea16b199c42086dea16721cc3b048e1820a2384858c995114d06a60068009035142be4fd807ea15b1a0c029822aa157053419d822b21530664853c8e3214b260445d433780ca114a199c33707560cca851c60f07ea4286435909f9ef6072a7f0c06b1fc1427624a86690db1426e20188728fcb0ddc3f25099806e085a84bc3e70c22412a3f2cab306fa2a923efc15303091cde3f286450fbd1cce39b86430e65425628b85f909f5424e2f880bd20821c1c15389af11e7262447948f5924623d2340c6810d6d424614282cca11f0bfc55b508d8cee087a2acc5590bbd422e3c787dca1131e3c33987dc86a30d441a683b4a10f2914520836b148542161ff835c9dc73b7c77187651dc125de48a8976a107008c14f8202a0bb0e9c82e89a6a103)) (q (ReplayFast.packedGroup 6 0xe4410491db23dd4c1e1df91d4a60b17d40d8530387620ea439182baa60300f42ac9210a5ff1cac81852fd8c4207c297dc0bb03614be6203875110e143a63fd90e8a5ef102430f80f710e61d348744ff588123fd286cc0370566087a275c4d909d6177a85fc13b217d25b60e98407023d06f600e865712d9020e01a81bd0106436297ac155234513ee02484faa5b3122c96c513f807a44fa6e1ccf51b8609646da52f38dd21a6c3ab50c78cda431a978c00908a54bbe8688452a5d7198401592eaa5db00ac3308202a5d710947ec8202a5d304ec83b52e78e5a03a439752e5939605ac4e052e3858208a27f9cff310b14b8601b86710566086a96fc04d21954b7634c875aa5b700bc0c351538cbe0c1c8a9475f8ebe080a96cc143005a025203ec661005601f296bc61303994b562fa83cb10b14b4e7c08412a2ef01ac8bb52d18bea2162967c36707354b3646389b310b126264c48172a597199436e52b98cde00cc24b92b8a1bf1ba486f52c98f761e62963c7bb10bd3fee7fd872ea58b0e1419852c38d221d5a038c01900e14b060258446a57f1ba483552bd828e024a95dc21105694ae6270843ca56f1f2442f47358c8e1cd295ac499108a1b7a959d05b084949d63089274a563011c86552af87ce104a827c60107b2413a956c0c503614aae387871b0c9948362f3920ca553187440281a50b314a9e1ef860924ca21843dd9292a54b0f8c1a384132547241c48d52a18dde177a94fc1830fa215ca94ec19d0346005294dc5190e3e181429d85b5085649fc2b6862d20854a662cd859f0a76171a94bc53b0b6a15ba94ac29305bd4a4e38c870d0c994a463e187d50c994a3e30791c9116a189a946c6490c821f82945c5e924e547261f791c8a51317a49398fdf0c4d4a1e2f492731fbe18a2942c62b250704cc940c8af12c549fe35d927d8896129a93dc673231610fc93cc0e7038149de2ee85db0b3149d60e682a99192189a152c2a907420a92939c3c7017206c2938ceff1ab2117478e526f9d023a1c2398d22a4db11bc2368d68a4d73c146a5847b1e2549a630187c924c9499e11782dca4cb0f7c42f5263a332177a914c6092451392e1dd922a9c4b344c72582591c494986203925f8ffa0b8630d887285bb0b841d882dca4bb08bc1b14c6f8ea2495a627cc6f189e0dcc6194c6f86f20dac637525ba25a0b6a92cc61724af101c43a52558bf62182929c1f5054149462f38fcca49f0a144b0524d8a86057a925c3d310c149260318242a48f1cfc922c3f50c2621b2921c6af1d91490630d9034861f0f040fb837b061d47a60b091e8a47f17c442c49138fda0b9c489886aa47b08c411d8398a4771e548d7500f81f2403a91cc8fb059948de3388218a46b1ffc43948fb91a223ea164c223059148ce1d2830aa4630864917c6750ce2218a8e4c60f239148b62d28550a4570a14153522987be2182820c5f120813f163d78fc4a44f1b4c14049398f96217a442c8851271489638e87110c99488e1f4886aa4430f143d78856a43f17ec1ee86170806218443988750e2a47f2901c3dd2405486606d9218a43b0a3420382dea4371cfc4365219819e005290bc2eb066148562ed84f6a42713cc908c66f087d08d611a835ca41f184c8e5520d8822482e7c78858a41315c4903c5dd09ed481611083489f8b0f147e28856a40717ec8f152018ce610f28ffc69d048947f634c818ea3f7094472f51f9918e25124d0c891134147de15a91f58ce208728f9c6af0ee547c61e585f50dea21628f7c209065d47b629d8596a3d716943d5882ca3d31e6c19851e780c600524c3c73f130d47962848f86a3c71c8443051e18e46038c15d4987930e21b25bbc3f307ea2dda7bec3f51efa21aa7e2cfc50619477e4dc8f851f99477619a91db87660ada8ecc53b0ad9475e1d882b6836702bc0d951d58bda1e9442b51d38b9e133a8e8c7a51f19473e7d98856a39b0fe416f45558aaa177a8e5c3ef23931fb443551c785ce24328e2c11305bd470e34b8244a383222c4d651bf8d3e44a28dec675043146ee25f85de842f00ec10b51b983221f9c1b051b7845e0b628dac8ad119d46ce018821aa0e719a48394357a3020c041ab51b18d1e08a28d7c15505ed453e031914e80e3236c44d807100fd46b6204861f10e546ae30b8872a353019489251a78cd61b6a4cac0631329227644e86b6a19b00dc10d5071a19a41c28cac677232942763bc909ca31300ec8c451a5876a468e3c982f6a1b300d486c51a180ce0d4c124519f807619d4195821ca33b00e421d50c1890243028cdc677007e11028ccc0a72035465e32586430fc101c60388000a32b00fc21f51938afe15e42ef519189a6177a8a9d15304093e762738f9ca31f0c8c0c25001892640028c6c669092a44ba8c5c03d200144be01c912ea2f319a48bc518984e219ac8c3c323043946061809180a30b01a480a51838cc210928bdc69522f5460632f8204936f19844db517f89721bca1bfc2eb06c10d5e1ab837ea2a7454c0b9517d908a127c370517b89120cda8bcc483087945de3518246913f050404c48798942051c04c40c990f2227c0644fcf827a026235ac4251f9e1ad2875c05321d525ce33a821c8d0300ac22d820512e61a028bac2eb07fe0d828b9c5d30b3145c63208452a2df00c404b516d87aa3eba8b5c0e309e9) (ReplayFast.packedGroup 6 0xcac15981c0a3af475c20e54519a6e39941288e3086230f5418894509a17342c1298d18a8e711048cd8039056951c61fc841ca8df0f541089420a86f0f541089436a8db0ff420e546b87aa1f54393885ca8d31a5c36d5467801e090a850c7e703224282a32c7210efd518e1e592faa8c31ce4922545f87963e42a2ec5410fee1efc177509f87ea184c84f9244a8b71ba49b4545988b635327bdc3f51ef5515e175835ca6eb016c9ba480f8796203aa2acd3700b2372aa1dc0af28754fb61e585f527d9514e1118d18a8a30ab41da5407a80e34daa27c1271b21513601680909aeb33d46ba812d1b7d04a667a8ced025234a2a25c6bd0c9951263498876a88f1e947aa534d8c064d32a22c73f161d091e3508063048d510e67d8de304c23742a20c6db20c21a4c438543f80160462a16c3f1285950f618b83b49cd339a4690825b1c4d50ee4479304a8730f54108817d0659447602c911ca86f00b415a4f7b851a0b647e080f90e723dec96b5435847a0b6aa19c2df05b21a74a18c05d049150be00780eea29b01748a6542d8e7e4df47bdcf7b248908d60d08234a8571ffc8d65353a6a626caa14c5491db1509e09281f0a84b06a44995423880a3e4a99cc71d2671508607282b4a83f2014a0ec1a506c14d8e3019362a83717c42638858a83300241215417a2263fc412180670b3550561ff828d07aa08241c1822f056e3f043ba8278901f3e447c68161101d48262ff92088f6f41bc3db53ad8c3e10249d6541387660cd2a08c3bf10ad503e4088876a81b1f2c93252398e7e48e2a05c7e726455026390930aa80f36440938dca8e1f1c3c8bf531189fa4c42a02c1271a7d500e10482b8a8031c8c15c53ff9c960eec47893dea7fb4ef497d53fb841e0cb29d7c0af03614eb69d793ad26c94fe638f9030a7ef1c8c15b4175877a4bea0b8cfe10b35000e0ba800302e146e699191b903954fd68ca93f38baa177427c53f18da61dfa9f1c3e927c5403e922900f25ad4fbe2658ed4a7db21647db9304a42b174c90a53eb875e0cb29f4c29107694f9e1ea82130f9e0cba9bec61326f94f9639c8780a7c7269c4d993e1867e24829c9c0eb27254f7e48c8414a7bb1ddc15b4fa59f4a233a9edc6d3041209e29ecc283056d4f5e1f881cca7ab0bb47c953d38bea0f2c9e581aea74b045c9d253d190220d829e7c17d24f14f36031811ca7973edc7c653c99c964f1e47988c2a78b15c43cd8856a7871c749bc53c187aa1c7410982bca5ef03dc3a492f6a4c706e40759262a77f05dc0be8014a77b3e8c20a53bb9f0210529dcc42b09e94ede37482b6a76b0f541d9831705694ece08f8dcaa76306040f953afa10240240318ff4a1f3190487c53ada29e402403381d4a757088c72a4c778e524d1a5decc7706e22ef29d4c22306e239529d3c3b3075a0cba9d2c11500290bbe1778798a7470cbc19893a18076086a9cfc2ef0f7e398a9cec4f9092613da9cdc7fd222d4e661768014a6331d4c3aa840726314e5e3e78848a72b17fc215934f0ad94b361e485f5259a4d229c9c60703814e460c09296a71f4b8419a480f8f360cd2404c80f10114e361498014a7170b6c9c282de853312e425d8298a7130a4c1715387a2820ed24bfc06312fd4e160318248a707082413d53818da21e129bfc2ef07694df607f81cc886310c43ec8678a67f4cfc19a537b876a0a44326537984260ae29bbc03908814dd602c8ff4a6e701741215371825236429b7c42b09e102a60548298a6db46b496e80f6a6d7084415c536987aa0adc9b3c31107694d9630f840910ed4d8e0c081c0a6c30f5430380eb03820c8c15c535f8eaa19329aec31105792026404864ca6b70a448bf53458b864d129acc3e31f414d5e1ed80eb05754d563a9917e92c30efc820896113660e8c9a9c89108294d4620083b4a69f1774278534d87aa060407581c0a47f1bf491f534b846609e29a4c5f524e54d1e2168678a68b10ac2b953439f2e17d47db9272a6831934401823d06bd4cfe1d982bca67b0c5c15e48038ff2200c326533b84120a0299cc3d504264cde14682b6a66b1d2c3a7864c930f0fcc4c353338c0a46427e8c4731fa148361df920ca45b178c91646818cc21a022d8c4710b614b163e892c4a4f719cc93d521b87e6486a95ac66925693df63098f7ca3df0f548f7401b88fa006a4dbc023136d109e0158426a6630f1c95653238c264c8a985c3d926154c161e59304a5b3017c96c51838056460a8d8c057236148862f69220a0e71a548395001807a4002860c03d2181436633890d8a5eb0c6c97a513f8ce644fa8aec03f22b949561e99254a4cb182493250b9893a42e2846c03f21194cbe1fa8f7f1ef2184c99181cb0fce06442cc532d8bca14143145233a4660a82956c5f325594cae2f984131f464ab2994d025124e0ad2993c17f03814b16175818125894c964d9889112154c8e1fa886aa3d30f2c2fa88bf1f0a06bc8f48f8ca10b08bc842509b8c2e426a990c5f90a3a18e298fc3bb081d49ee21c860724f54c762f79272867f184c7bf8f7903960cfc43552fb8be64bea98dc60f0c4d4c6632682ef1f254c5e119874f1f814c563a880f6a6270dc420b5311839a46d409a4989813a00844c4530f8c4e4c3645a886aa36f0ffc8db530b8f9621728f3c2db05be028c8f351db87aa476c197530987aa))) (q (q (ReplayFast.packedGroup 6 0x565630d8874ab27004c0088118ab231c9c3e3885cab1f4e9496e558d8c36495aac5c1592b131e5417b55878d7e12b29c9c3db2725561612c8e64a64f180c1ed80e5264d560e1e790a0ab0307048cf82b4a6fb0fcc9be557f8c3a4312a85c3ff2a1530265e481f718110c2e18583a5054555f60fb8e30a37b46f491b885c8aef15dc0178011031555ee1e990a0aaf30b9c460557787a6336a42ac6ff10a955d61638e64aae70e5c74640b1850e02c4153557180760ad2ab7c3bf10b155a63fb9568aadb1fdc2a08594aad71fdc4009224aad3200495548558f4e2152ab3c72326ad55962509100a56f19242c0430d82c20c32483c3c1120d45460059150a1430fdc95b491381f2244a1afc3ff045e0fd4309908521420d7a891cfb922454bfe1ee92fea547099415a434985ce0f8ca7e92a30691554e1059552a58f0f74963556387ba0ed2aadc5ff09f2556c27b5561841a09e2a25c6c9289523061e188c12a01557e05584bea3fb47f4430555d8026004408e507d80ca41f2a9ac7fd2a69556e2158532a3fb1c548fe55598bfe177c26d8574aaaf1bd415c51c787d6471aaaac7930fb953ee1e594faaaa703a415a47978f2e150c17b55518f722172a84c3f9079e5422aa7c2f306bd553611783ff1ef5552e173830aaa9308bc1ff8fc09f5b0fa47d652a585ce4a92aa3cd371b2204b475d52a586d64a9217ac2f507695516009800d01dd550e7bf8f79201d54ce1dc9532a7fb0ef49fe55419bea42fc6c8551f8daa1dfa7c8cf911f1a0584a8f553f878a48faa9ed5011f6e4882a9dc6d7202926fe1e589b9137e2486a7a8920aa730aec1488760aa6f0fec1cc841ca56f0e2420e4cdb8c024ada612cc2519b523060b588c0a88b082c07482b8984b511461255358b6e4312a87d50f122d54ce1f4953186f2104aa97c71f10b5241e3f68906aa5b13ac2b655258c0a5492902c51913771b543c3491383221f9c39c8aae920f0fbc1b782e70c264c8c7be8913137603e41418907240a0b62a95c78f102954a61fc952787261072a92c7250f8e216aa07c403281d452e302903110be1c4c392914aa4730fdc1c3841c8f530fc491c479f8f3e1ea431f55238f92216aa44c00902394ab62009488a45748ac9e392acaa4308bc557525b87fe08bc1c3952111a226f499192450fce1ce492d5521870e0fd430992d7039603e40c8951daa3a46daa8fc79b292954761d99084a9eb0f2ca7a4ffb8cda3feaa86c6712a19546e17883b4aa330a347d79517856e545601b95138cd60872a88c7bd0a79543e7bf92d6aa1b00c410e550b9efe3de48dc83b3201d54261468fb51372232c80755078cd60ae29dcc519277154163cd884a8f9b1f343de935eaa071f344285501878617bc0b581ae9f8b17d40b58fc4a9ff2464a7ec3e308253ed61e585f5117e3e147da500f87ea403aa7dd4631f6e48fa7dad3051f6a2162a7cc5f523be483aa7bc8bf035d457e01f915ea9eb22fc7c28f9129e70c0c7c648cd92062332a4dc1f71c752306460830ca80b1f3432647b985760adc01b89728f6b526c48b463b8f7218ec3da42a387760a8a6c2cd85280a36e29afc75326bd53c61dd82a6a9df02e46c854ed8012061a6ebcdd71b3e049c6ab54eb866200ec19740f1801e002407854e9834222f219fc3ef067e22f2a73c61307ea072aa72c3d90fae180443154e387ea0cfa96bc3f525ad538621a81831fed537e01984f4a98f531c018832c977b2ef456a53898d324e2400a54dd84ae3482a6dc29301aa3ec2a6bc0af29ad536639c82dca9af05840e054d58e7203e416e54d38b6a14eca68c42b1fed533e336872ea99b05f410a8332a9973a2c714829f1b09529e1eb93630302529aa64c2df05b6018c83b54c7865a528410d54c584660b72433c73910cd530e17587cf0f7e4d02a60c3f9291952fe29d85b50bfe10ac2b654bd8cca1b6ca5dc6470e5d06867bc946107da3dfc7bc92d7068603e4486828305bd066e0d0819b002952e6816806705b152de2ff949486870fbc30993230686072a816c2df05b21a741244d8987b224e26bac5ff205904a60948d75024e04ac6c454a38c12528c91454b58c0a40c438991fca9674dd404953cf8c0e0f5c9e754b18aee51340e054af917e49caa56c78f0dc61f6a9e8c409034a4f42a55c5430bbd4fee1eb817d27f552a61dd8414a83f1004a0f53a38fa2180c9d154a7a942433419654a5853213da8dcc61307ea3dfc7bc91b8a94703dc37491fca46b100c91a54a1865a19d41984235880208d29a8c2eb26a148e607f9238a7470604a4a5239a4724df2988c32f0ce24e8a8dac06f2621371614c83b49b63371414f8db0825f46d4097549f883a0fec0f6549d8c0a1c7c431549b9ef24c8aa4cd3c7054d525e1f48414a92b16dc7c4549380b20242a48c61d03a9523e7c78f8ca83b0baca0e548d879a10728c1c4c32305522e3568772a91318740d281d4a90f1a8440a5485911e26f243fc87f00fd4f2e9e593489a3b1b4c3c34d1b84ba397a684cd1b1a12097468e54838e9a21c2387c7490e1d52062e9856ea8ff230c47982a4a8fb22f41f98f7f26f951263489448a85f1c8491451fba89a00b4a174e2da81a07ca685cd0b1c5a47ec696547b86460702685cd0b04b2097c70f547980b2017416c547787660c6415b51fda35a47f407b547587aa) (ReplayFast.packedGroup 6 0x3d8eb348f62a0b70f34b06841c9cfb59c436686690cca19ac365883b1cfa416cb3b8d6d0132051cb3fc14109e959ae0b5959e9cff00ac127966b1cfe236c2a4967da04610a282dc839107639f4419864f0d9619ac33286690d9a59c482d9672acd7081c12783011cfd4766b308e6d049e3b6a8ebc60f2619416e37f905b2cd6475c53c8a810b46476453f56638bfe15b28ebc51f2cc5416e37f84c10132475cb3e89c70dfe01dc6a58d171a7e35c401585490602416ab3ec6ff14f159ee720825b1db139f6332866b107639f437f86fd23ae29eab3cce451e0a3d2cb3c802b0a92416e82d84289403142c2888a00acf339147a583011dcd39f63328ecc9c9f3bb4727824f1cf959de727825b1dd959d64028fe0ace720e476156718d9a2992a76c01129d959be1e7946ca3af0f3c8eb566d87621072b35c0e305713f667ec8428acd33d4c2a48f14accf168c786506fa0de18eab32cfdf0c49598e2fc90c90c7147662ff91d8acc3390c22c8e40acbf0f4c42e565d8bfa07027c4c5f70b663e229aec3d507664d72b2dc5f50c463f747c6550faa1e105ab2cc60f077e0fa4314895712b2258c7bc8f851122488c42b84130fce1e6c1b4884cacaf1abc1ba8830acab0efc98d930f12b2258c7c288912ca7504440e8412aca30efc37f920b2951593e3e59610ac9b1dbc446895cac971c7ca91564987a64fe2b23c5e91381591620695c0ac871c4c8bf56418e4a1f4c4315531877254c2b1fc5bb03d958f61e181aeac770fcc9875617ac2e11d42348e8ea7b70e449ed41bd84be06f2ac8c3dd2b214d5614a9354a58b0f5c9625639803a3912919c3c124653fce2f38ff2ac6f2b342d18ad2981f0fbc6075635982615a61de8568ac6729549478a429bdf183c6f7862698270fa41f283e3182558c653385a314c158beaf991dd2c5b35142368d60a21b16a4886562b8792215ab14c3c70361589e45f95f4ac4b183c3088b6e8ad315a40d856239a52094472d55f78cd257dab10c673088156a607f95a8ac3f019c352561d9f6e41027bbd1e9260a0ecc7bb499d87ce26729ebc0ff27ad586e007800901d938867108628abd315c42b787d9007210f271bcb1d0b522baa277c4ef1c6d2746af489d0ac330d6c2ca4bb98bca178c5dc56179d2a1174752533fa67e10eab0ac3bd207d584e6968d2508b6349ab08c3d910c556eeadd89bca61b4c34314560f8c1e488ab06c3af07520cbab05c60f07d240fab04c62b2076105ab03c157030d58163048862ac07170c2575601895610b432655ff87d239629b1c3d726c5573eae789d085db14fc17655fd88ea3bf2afdc72129c957e685f832cabef00e421f55f5877a06c2af9d5f31e0e117479255f388d211d477a55f19d0e34ac12d8e2aabdf0efca4b55eda32a13d2af5c03909ed57a62d189d6abcf06442cd55a787ae4efc9cc95a6917722ec0cb55e5a04a10e481786730665578e031827eabc3141c56fc50d15bd577e2f1928eabbb19a421f4ca98bce178c65455db9f0252a2aecc3e926a5575e7ee8856969b17a42f285e316994cfe01f933ea8ef0f54a3b532b878e4caa4f1d28f13c557561ec929110c54c3e307930eaba738ac72e82511a5513c630384f0aba30fc415455cf8b52277287ec0dd00290bb617690fca36719c48d947358c821cd2ae6c3e70829572e1d983ad298d57261928574ab7b0c8cade55c7864615d25a7c5e70bd217945a7455da2ba15bc195856c8233002c00481188aab15742aa55c587aa0cc29f7c3d526f52d762f385e90bc62d729bbc3a910ed3b869f78ee0a6cf22fc99851dd9e363cdc2348d56a2670f548ee4e678cde10e271bc66f26ed388e017833496670ef41dd83bf1665388646481ca8553184415481ca863b0c749b34d3d85d644ca688ca5d14d60dcc52f4d099a22388469e825304be3422710cd1104c2095c6844d3d9a1a09647104d119a2234f4127825b1a1134f673382511a79344671b8e2304aa3442ae1ca610b5229aa99fc3d5007200f499f541387660eb419a4e5fa826395472f82611a31504ea098d2d04ae348aa09c25904aa3a2201ac66b0cce41ec15c82b7006a504aae0c62103e556fe3359092a8af01840319456999f179c2f28cceab7b40941928572ab77245431455b99f1e105aadbc6490c821f6aadaca512b6716945265353877e4d4ca0855b1a60e0efc7d04d8b9b160a7c71555af8b4a299aad6c61107ce56ae31488c9039956a61f89274999b179c2f285e31999569e0e080150baa057aa13cad30b4a2b62a02c621284d414e48a862a9b9f065c829816c9b2b1c1c9064d3b9b9e34ec0938d94a01f3de47bf828d07fe403a161c3f105851ef63de9404a9171404a4555a5a6623e8ca5455238c02548aa3fc0c50e0251fc998522b818a1c04915558bab160752ad1c66d0e6156860338596ab3f07dc6f4559da2ba48dc84c84f4aaaf1804821885ea5a30f2c45f8f85260a4b440579556920b1eac4604347a4363ecc91f42c39efe241448681c705860d1a186c79b0619310e0fb8c429f8f0ed41a582d89f0719947e344fb877e3e0a00dc4fb13f6006a6f3cde11ba220a46f3559b870e0e3417b543f80b250fc0495599871608bc89691b6ab2f1b04427558b86b20ed2a10c20b2841528e1ef94a286b30d64ac554898016522208dc00b0012046aa20c66b2881)) (q (ReplayFast.packedGroup 6 0xe3ca384bbb8d221a7413d4bb1862e46ba02ac05508910b0e1f383b905ce103c1618916975b0fa42f39654974f16942f1931a97431cfc72c4b9b8a422e56391878296930f9c308903e96870f2437f8ff292730f642fd89389683246448f8981917e3e1448a89811f192cbe1b994fc931f0ff44394207804e197c10347b387aa3e4c9f4875a8d0f1a1c3d98d549257401c690492980b64af2492c92512523c9c2318f3c9253119c23c8f22924b35946af845f1aa920e67348255049e345a041c0831e463bec2358f268f673bec2398f268d0f1a1c6b2845d1e191a1e22c84671a95020e0418f0d08ae3cf2041c44308be020a31ec0e109e90d5e41d8e8c81073c1422c8f22804b59cc04186690cca0d5c0128f1508b23cba012c3572ce600940418b2f0cd219ac327883b1066205cb308e9f08b200ac76d8f33230224942a488db0dfa59f21abc693003e1b2c894401f8cd220e431e8f0d107218f46b288391076020c31e8ee9004a1b343358833003e117440b8e491eaa0d5c19c8b948c7b00940418b2f0d9a19a4332866b0c9e20ec41988170d0e18f43d98d711a2e34fc492c02b0a920c0483791808f6720cc41d864f0cd619a43668b2f0106009433286871a9618f623384731c823c5c76c8817003a0c04102835711a6236419c875d131e1ecc31e8efb0b263f8473590eb1c251a1e3438d6d08e63c52343c8170d0e119c2398ed91df63c5c7208593003a384c1ab833906763f8473546878dfe1bf468b8d711a961524976802b1fb1009604186cd0cd219ac41d8693107224a401296772be211cc22c8d17100a093c7348d5500d60922012c839004a3b0a0fcc68710f500963348e9f03f22cbc49586ff0dfa24a404186cd0cd219ac365864f107620cc349883908d61164b3c88052862476473f8e270b26017c96c917b224a2e6c6c08db31c12014c728802506760b1c3448429124a08b2495c6cd0cca19ac41d86931c9e0174402824892532d2404141f983f22d0473e8ada83f32d040fc8a8701061b3433486650cd620ec41c82b9125224ac9378e811d0e4b6422c8e8292571994419866b1076476c5a0837706e2201461c49299d3e3b0c2358eba8c7700ac10341f98cd62d0c7188083165e1b3433486650d96193c41d88331072205c0fc8ebf1d2e3a2c22c824f1d4e59d473041f983f207dc380829f125624a431d8e9f08d63b0a31dceb70c763a42495d26f04b63494699863b885224ac31d4929974e10a45d089291d82263c31d4ba79d02361c1278143005a40e472b4ba188b210a4494898f0c763aac96c8d8c9737390472985491c912d0e334883310723b0c76885491d3d2d060418b2f1cfa19a433286c50cd61b2c41d8833107248a498595232b22549442d85fb16822d0c5cd8ba1174e0ddc5e34ba798aa107c3808e969743168c7614b9b9736314c3808ecc97370ddca4d4b4396862f245ee4b4396862fcc5ec85a306ee3ba25a1c41f16860ddcb338bde9687107c280852b1da92d065a08bd517ce2fa45f185a3083e3c2c76b83011c792d065a08c4119322d0c0fb947e96832d043808c3d193607dc285852b1c892d065a0841f187a326c0fb85a31c8d2d067848e3f0b46310a041cb2f1cfa1b34332866b0d9620cc5cd8ba1192a2e9c914930b2a46564442e9525168230ec6478be1191605ac0fb80c50e0237b40418d7e97432e6c59786cd0cd21994365883310722e845da95232b2254945d88b9117762eb25d0c839106620ec36586650cd22cbc5cd8bc917412f1e0fb8e391c66152471a4ba197423144a9195912a4a312c5eb8c4917771c047b14ba1a6162ba25cdcb2f1cfa1b3433486650cd61b2c327883b178e32344028ba117362eec1b88c329743201441d86cb0cd6199433486cd1cfa2cbc6468beb17420dac76c8eed1c761bf437f92ea97d720ec3658e7d191a2f261bb8e8c978f2b3417c864f17762f1c4028aba978f0dc45304bbb9db23bb471d86fd0dfe00ac9594baba77a3daa5cacf270b263f8470e833b1ced2cbe36686c514d21b1473e8b2f15ae0dc44028ac496b70dc45344b2f969220cc41d866910721b2c3628e7d1dd232445978cb928523bba5a4c83b0d9619a441c8b5a965f20e43348b95253e20cc41d866b0666060433286cb0d8a1b3473e8b2f2d023ba476c83bf066605845d58b49177653f47d1945e977720146364bab88b211cc76d8d3f00be025a5cac6c515621b2c3628b9515c92e7e30795bb24452e563628e7d15ae20e441d86cb0cd22e541bb8b5b9dd21a4c5ad8ed8972b1b343628a6896b711642398d3f22523b6a597d2292616548cac8885d2a4a216c2fd8b2f195632746228beb19222eac653841f03ee168c71e4b2f965e2ecc5a48c4d19722fbc657837702d607dc0628deb010635f2597cb5b165e2e7c5e38b9517762f242d1816b018a107c6fc80831b312d6e5ad837718c2317c62b966696b731fc1f18bf516b65a0c60485a318bd2d6e71c8e330a922d6c601932b19952fd676b8e3518ae07dc601841f17e9315e62f841f18ad31fe63f8ee8981330246304c7f900a31fc2d18c84ad0707dc60485a318055a063628b169cfb20cc3328e7d2cbe2c0ab3dc6110c5222d49914e7d9cfa1b1457f5677acf6352ab38c5dd0bae15b2b34c61523d928262ec8638940b59a450284ff141159a62868507195d) (q (ReplayFast.packedGroup 6 0x1f24a4a55358c3654d2b58c61718dd5abe38696af10ea174c2ed8861075a1bcab57c3a9076221842eb86f2ad5b2034b3a56ab86d655e2b54c0d301ca0052b53c75110ed5a9650196a38a1a142c50656a18a222fea59ac0bd01762cd2b4fcaff0a222752b4ecaff0a0a2bb2b17c0eb03d932b616f92bf05b1329e7f0922a992732b4b178c93194e3502b4dc64d2caa1a442535699a74a0b7a077c00f001203ba969d2d303955a5e2f980bb0ad15a56395935691ff17b447f569387ca56929ddc3e727764f5ab21c2952c855a46383920aad1f199c7f5568da50204d2b45c5cb10e55a2618f8398ad0f150c0ce8598ad0b2034403864cad0717a498d56818c224f5ab3ec0b929324a2a905c3bf2416105293cc3df0c1205fc93c48898c1e178c4449220989f0a346275679851a3fe4627c2d91f5e313c15a498f8c2e263a704c3bd1c124acab3bc8bf1f0a3e42b3ac61b10dd568e304922924ca5984ad14f9b917e3e14a2f8f9b10ad1d7e30b85fb10e6172c43a45518bde05ac2a8422b803a0944024875f04550ac615682b1076959ce30b8120accf217c2e990e910e55996323838505d619243209340a36745748d984f4acc30f74963959110c2596638a864c8b971a642e547ff8ffe426ab2ac6e90d36193262fc0450032317ab26c3bf2b9956fe2f186269313517c4c4930498071b4c3c2433d9dd23d5c19e8e76857f185415f46b58cca300a33ec6550cfa1d9426586b4a15f00e427784410ce6218a4bac6eb014e12fa35bc2712b7d1a0e341804904b60074857822b00fe195c44b889b203a25d4102836f0d6d42be024825b003a42ba760c3cd1d81588e2298647097d22ee023814d11764392b0ed017001245e2b0bc61b0ffa21ba856c05f2159158e2b18dacabaf179c307930f0c4e0e7caeb516f8bce183c8b752bd806610ea872c01d21c9417e01792bc983b1a5c13694308823417c2084c09981230720a1c14322c9584e0198928abe700bc82a55f1a77a06c2addc53b0b6615b2abac1c10ade15c401c867309b610f27c0c90b1f024df2808c2bb056e028c80850fd87660eb4196401f8dc21a4c00f86dc995f07dc15240d981a243f2066c0d90199297e52f8a6b06f2296a627c671257d31366268c4f195d52be26084ff189e32c26ccd4af2aea367c2618d98aaeb131c2658efca95f3ce46d284c51e11526e1b4950aa9030df420b547f8cc200ac4425459877a2cbaa26c917255d50a628896089fb30fa430785e71fb140ee2f4931b20764aca9f5c5110c554c7e08984051ff1471620291c4a5d70efc84b52d98c2e21ba959c3bd19190dfe1fb837ea53f183c90d526f815e4a12936c51117430fcc5d04fdb87fa3f6a925cdcb2aea3b3a915c3f91f81489e2d2928ea3f3037c15a51e38a4e4e026bfc60f1afd188e31191c886ff0e041bf51d98f4a58aa744c393244d346ea578958932f265c744824f1a3546be368884ea30f0f4ca93518387fa21c28b7c88910b1451eb118e449f673ecc8204e899caa094c744511f82264ab2778c18b0381389e1e68e269ddf0fbc72c48279ee257ba410c3e72951207641088271ebe207477548279032209c77848219dde3d9c4108f5ca223566c81650eb87ca1052838d369083941beb26862aa0cf0fd46f75053a4da49aa81cc3c724553e967d281cc9fb30efc8254fa38716497245ac3cd11692d262f483bd16913e862f383bf16913a9eb329500940b0f6c7534a01940a14145004f9388d2350a7b1d03b08253c2e9b389589ddb102492f48c991921892772c56503813b5e20d83b49d834fac20e4ea781be3eba745c71f24513a161ee872110b939fe1ee91e29cfb1a9c4184551aa0247e42a84e6992324c7a729c0e126c539463008e4f8e42492a71fcfb3248938f639093369c773e3c9574e398c0e03840e04e358c120514719c3df0381389e1c091469b1318146c44e218c0215ba704cfa3035d0d76175838107ee0d726fcc6d10f0d37b61c88209066537ae7ef862a839303e40e44db387e637ba6c6c3e9261d3606283903e9aff141c3144d7d8fce583a45ac38f0839188e45a8622999717ec65fc6170c7132f630a859499770fe48334cb98c2a18e265bd053136101563458054995b57cc233847d08e63bda655c61b0bbd329e22c84651a8d327619582b8993718441f68e20993318c42ef4c9588ea5162649c46b08b23532648d61d2661323e1e68bc6991b0fa42094c8b879622fc7c2941b260932163cd816127a531fe37a8c6d815e4fb2633c54f085131860a38eae869f0d3c88f46ed8dd21bb416f4c5f824e01e262bc53b290247b262ad6172c25314e1e486ff0bce2162628c56f240215c2627c5051959313627f850b19850976758825d1d09312e22b90712305312630b853297b317ec5ec4c45900216525a5cb4b197632fc65e860f2cb5310e2258594987b0f2c7d092d498770e147724c398b6a466a09cc13928990c0e1818aac92d7015c4b54c338076461a604ccb70e7e32c2601c77b0db91c2e37387650e1518fe3c583450c7e239c1164bf580be45ba5f9c5e72cb106b646381ac97df04fc2d64beb95ce2fa655d837315992f9e6278c6718760dbc6494be388ea44425f0c6990ec12f7e8ca851723352f661e9885e97af003c25f409580ba00c4133809497ab14a428e80f31b212f263398f88978f) (ReplayFast.packedGroup 6 0x4faa2b5c72b1f5215ac8b5570d8c025c32bcbc61f2d155e561ef8609215e38cc01e913f088219bcb0257939086217abc8c03320a9429e1a290a6af1f12e43265449a8921b62b62cf85117e517cb628f8cae771854b9d578d8fae3ea2bc5c7830f764cd201cc03912c95df62fa977caf131a7c19b5171887610e40049170a2a317f430a9265245219b4386968525b21d349499291121225d425f91511c655e1e019978580be024abc1c4070ebd5e062fd8638aeff0694408957eae535ca431c45518f561542a0fc2eb283d31b6215943b0f364e54b3886f518da4122bbec3e9077e3824b62948eaef718b4326577983023e22bbbc3bf255d5dd637e920aaee73dfc4688917137a4abc4119222ad6b17e4b5a57718dfa4b52b29c3bf07ce594abb7c61d23d95db61e6906c984f309c07f8b8884570d141155571836a55c40c5576b85560c729fdc79b2c554e3e9d281d4814b0294962c1d915a1494e9298334814b0294532938f26c60f5c0ed8181258a0df420b891911e23e141df80af08020bac57e96cf0f36485c19a81f5063a0a0c15582a114f94b169628b00a71f4d8c0c080a505d60f5c9c78b02814b4d8c17583d707064fec9a880a52ed2066c176538fa9ca1f5c9c7576985d60e0c9fd8235002943361759217066a0e0c8665703a72612fa208c3e9050a0eec2084eeb9dd635a412a8e7a94bf0a341d582f1056e3ebc01b80148fcb1f9452f56d98b765b629a2c7c92c0a4d14b8153f1aeba3f7c97d43eb851a4cd49f887b885930fac16457678be235fabb2c3cf2a4d50ee2ff93d31f1a05844d8943b20415d8e389864caec30dcc1b78aa4a79b17ec421883d10be0ea48d542d795660dac56c40a385ae028c9e6525d89c2399a8efc5e723be4722842c3f7210a497411783b30fce219c16d51cf87d20efc5d685e70826208c41491cf2c1d57c61d1829d2be15d7e3918fd6aebb17946bf575b8776582abacc6b710e55a2e1fe83d30c0a5a2ababcd3704aa3992ae2c2eb2b895d561b88acc9cab247c48a89171ef20fa430785e71caa5ba2ba9c11305b95d2637e97488f6f2a9c514816b15c50c1e18387b6aea31e2c40d87f28f6f1edc102453d8f3214f42ea85dd09ee466ab92c2672e495d3e158821aa1af014c86b50e7a1ce217a9f2c6f527c9319e63385dd29a15d362a6972b804e5caa9e4c3b92c1539e63fe93649c4b38949e48e7904a2359a9e4c25f04a6347a935c0c527924cc2829d26b20a63d1423a8d5e9c531bf461e4839907238a2ba5c7072e9317c49054cf399e60a7c6b657478c2a16ec99057458a0e582aba1c61127755d063d39352ae7f14445a1573d87aa34f2b9dc53b0b661662b9cc20d266d5cde3de97358c063ff4a4a56199fc25862b99c3d32295218e3028862ae6347fc889886eae5f1e143748786adb31854b6c44838906462a4dbc457136d42f6026809d21794936178924cae5b19dc619572b829a454a84ec69121391fe63fc82f306c1540e30087c92a461c64386885f108e0eac35c853d0c99406e0129502814f029c26b901aae5318640f5560587be5812b93c6670cca216a4b9c32512e55c960189168ab730f24adc8858acf3457c27a425d84ba3912a8dc3ff051a0b6411d83dd2cf2546c90c567987ba0ffc14690292cf15c8e1de904aae43101c439571f82d63822b8ed4111036583ab8dc91708295c661ff83b305e632b2b83c72b2e0e3ea2a61c71f0c7b148431e434987720d229b7c3852985319e2ff936e989b52bc62640298052319a385c6510e1532562368c94ad9317dcb644f838eea3e0ab59c6012d655c5e0178932857f16cc15f56878c3a5a1ab8ac3cf28e15a9e20396a6ab7717dcadd56418c0a590231dc6610c75081e183820692eb13744ba535b8e2e4d6a893c48b224d3e461e58f909f8f0ffc7e353898d424e229a0c3ff26810d261b58348ab030f6cac054c387fe530a9ffc3e527fd4cfe733933e90ab0f0442a52a587724a928fec3dd23f95c4e2858baeae23186c44396432d095c2e30d970aae1f186cb86c3d307fa5a2eb459034ae175a1443957099f521cac07593932e0f467c15c57058a222efab81c573124e38cab80c5e714d9497e1fe925eadff0a34ab34f639ec6189ab7ec0e328015beeb5f8e58adf3101c1da51f987b647e2b6bd6d7255d5bde2f98568adeb1e6cb5556f3877a582a71ec3dd1c795bc6307898697570ef45d556ef8bde05ac1bc8e08addb0eec2f1960aa5f70f0c97d56eb864e0e5ab74c5e724155b9e1de85f3035d5b960d2957ead8b1e6cb6256e3866a210c19656e1865e5b7e642832cadbb224495956db8c2e4c82b6cc6390a5207aab6bc9171efe3de4a6a56d586d64d661df935910ad5b4e2f38e3b877e0de471d8fccada338441a28ed2ad9f179ca08548fa91e104aa6ad2d729aa4912a97c6052a5d5b362d295bead973e1492856c98c2a16cc31c56c78bce189ab62c1611f115b0e1638e5a9be7183c4364de98bce4d4a6bbcde91aee0a7c6f94e338c1238ca4d0c413134220bab60c7b525653fce1e486ff0a163fca6d7cdb51b920d146d756bf8e72492a82ec28520b95af639c8782a6df14649b74e5590da1d9c3144d7b9b0633b41288d7a9c5338a469182511ca95aee1b58416a9ff4b44a7f53818a464e02b5cc2e71f895ade2fb85c10c715ad628b8638ad67))))) (q (q (q (ReplayFast.packedGroup 6 0xabc08e85df2ac6018c02c854105ee0e2c13b57a983a6182430e83db051a5fbca108e33274a150cbd44c9f987e604464f574595a2605cc0f4d7fae8a35fa3ccc5410f31607ec028d7eb02f1884c0b81f0b03b16843f38d8cb02f49948cb86090c3a605cc0dc0133033150c8dd5817a4ca182430e92290e4e1c543f08909097e25d4005818b1c6560567bc8891302950861ed94209947328c8e48c68b02b605462d96bb18f560561f49531239230d2c09c7270fc160469108ca4b01f2c742d28b0cb01b2c042d28afaaca70bc4ab15227aca6489ac05cc691f2a305a913cf7926465b3cab797770f161964a71910a9b03141c5764c47999a2c2c5649227163531061df85e707d2183c6c08aec9863311c62095df186135fe5548d7f156960261df960ab003600454b580792c62244c0095ef153d60064858b02ae8b3334c03974515ee600455e5805999a6012c03d74519816016576974587725d12c01d221153d325e2838c96998b141c6624d7f877e5d125dbd60f137a24546bf8bb6b0030dac3d79358afff47fc8899182a7371d449cd57fd892e15b2bfdc44d09515fe683a83b4afef1e9c3d78b089f4b0e34a4f48a98a623aea433c7e710ce0b722e4cfa50b9222a2bfad265254e21043a78784a34b106c1c691a4afe70044004818a825f5a0407f812eafe31a4416e57ef851a55c40aa9562afdb135429857d3851a5602b93d3bf276a0a3cab15117a66a1e0a5f1d7270f0d25f68d692f7106a1c64491488584762aba3a3c3dd0e423a14ac887bb07d51bee874911686f70dec13146a98d521d1c4be8be283fb1bec0fe82a483f707ec0fe8884800f06648528006927f17a47b647f58fea4d7a47ac53f2fa5173e1dd85110bca02f438097ef265a173c267893f112223d4bf657ef877625644b188f111225fb615383a329510a9e05e8701054d59663939658aecf528c0f8423587060824175823526a150e61dc8f729a7b0e0c10482eb1a7a08d687e823528720a3c0bb80148f6b1ed4a2c57659f760bda80dd01b21d13f7632c8fdcadbb25644b194f52db95376a318fdf2ecd51f61e181b0a76703bc83b50ed885e13d27eed3b321d93dde2f386291fba41026e8c8bf1eed36de286928690631abc1bd88309223457c27c428b8516244212acdb71ba2095c12a84a319f5098613094dc84af37446db82571bc5224ea3e94628e07184444996808def184c1f397490be20efc9059353082a1c0c37b89171ef2488c92286850f161d125d8c3db01d64e4c1da8bb10579586e1048f74a76725ec48850ef877e17c437e91e524161ce41f088749f1703fc9d943a1879e1c8cb8a828d07421e0c3c382b70e9e09c433586de9f0f586c87743a1991e0fe41e78723051a5d7cbb295170f0d0e7e37e85091f0e1dbc1d0839f1f1512ce25984f6ad33101439183d5051a4ce48b6937f01d25a62bf5c5f90a2e171465f57e984ea02628e9c6371ac922ae31b8f0c915303fc09988a911563dfc49e91d327ad170e2e19394afcf0bc49d257e5851a0f6c202933926fe51bcb4cd33527aa5a62bf1d33b27060e0c9d6540181d650029ffc0bd27fd5f861fd88b4ac570f241fa85e70c5239644ab89591ef23e14991962b10b21e2c34286590df21d12ba1c3bf2e855f7e17591e8a08b1c8c822565784123e7c0da8ec0a8173de4a0551c1a382595abeed22514bd5f6e3048e4eafb31fec96c57d7ab4a1c04062933107464f1ca7856e19232516290dc3d504120bacb704f7387d23dcc90d57d58e4e4d7a9f2c5e722de4f946f74e559caa242ab4ad1d51fba5b3281fc3e5207d032645f8f85019120a648b8957134e104cb6388292d9d03261e585f528be06c491f814d004203221a1c3f51efe3de41a1890c935746bc368878713561e1434c922486bf0bac1c1835ea9af4cd4a6451cb877e472c7b88b2ea4670a34b4a51218c424482131c1f704c6206418794d72465259e30983f50772105448b8f7910da21ac3428de92dd239543d187ad12cd5f4e0bc94d0afa33954af74f0b9e164cb29e9c38d29810cfe2f983f52dee0cfcafa50058f4e01347d393d3136205340b4888f03324c1480288b8af9f232c4dc932329ce1f9c0c8837ea04317fc06c843520415f36b4297a4af9702bc2b4541b917a255c4d39305283618a2be4c5cb2caa1652be3c67308715f163e894beaf870f4caab57c18d8e1e1abdfc6012086216aa81d5030e321c34bdec8010fee1932bddc38129815ee62a082ee920b0b9c1b78904ad5f1d24b5757a3a6ca14ec30f8ff52f461662b53c8112d4d5ede1f293fcaf57206c42b55a387b6037c0e055698c3a4a740ea527b8da2213cab4904489df585c914869b07be585c8a592a70dd2568a073c3df2f5649ec2778e3281ab03540738014af6b199c3329604af6759c427957b19fea5dbc03280ab274a0472adcc6ff2b715ebe226976eaf3f180c29d979eaf5b59240f857ab807a462c9089604af53177c4ba9228af4314ec30197a10fae53940c09363124e15d2277c4ef2c095e9e91492650e1a410cb56c74d2d595e9630d853b08124a749b281d52afe5e8e2cf85b523515e86304853b0fae0604bcfc5b50ae1507620488112839418e2a1819d02ee418aa96c53b0f9240dc2db952caf3b1d34b0b579ba35a161c2c98f268217043c0858014af3338e40f853eb922a) (ReplayFast.packedGroup 6 0x430635f86cb0c9933262838cc8a0fb10149c74dad8a8216621cac395160930fe2888cde86b30f6c0ce81a303a20d64bfc4c1b8c564a0409b4be785ee4fa22b2c60907b6558c15e82f70e2a15048dd4481ac46177a1f5ced91a7e117476d439587d64e4c31081f107b64bfc2b28be7072a12040e98c15051a371c1468c1a89031cdc075861d0c4207541d783b107c2306464087e70f3236b42d085c71bde1ce49ad8c1b0a86167c243844b090230fc27a4dadad0e306a640d80d261d306e9c983db2ae10e565f383eb2726159431092ff01d6181c0f8861d07b60e542de8c811836074c60a828d076a0554c024c1b8b7a168430e862103aa0f842028c19261e37bc3f38c1b0b3d32062ee85431b5a4fcc2798c378e4614ca60dd7f32202114c80a864121824c0c299905318110e565f383eb2726159431092ff01d607c430e839503a63054146980527260f6c6e34c15afe6557488d4395a7265fcc30e92ad03aa0ec49ab87290e2e5ef42cc859b0a821f8c1ca4be78aca18841f592ff272603ac0f8861d034a06740e7818b1b5a00bc5f385a10b0e306c39b83970b8e361460a84fd093e18ac40e895905ae3e1461b8c812442322260acc152725306e31081f10c3a0fac97f8565034a073c9c9819d031636b401d8be70b7a306c618d4010a65306e9c9818b182b00bc075812897cf4e4c01d802f2fe603ac60a8737072e361460d87e5193e30c43438be7095a1b0c125827698633fc413b4c1ba84e30c47aa83011c9130569c997f301d6181c1ed8c1b0fce164c2c687f710021a1cbd4864d0e52009415e84ad0cf20a3441b824b182a3064ab088392c624c3a60dc0eb0c0e188460d859521ee55b49f984f30e461ca438b85332b0e193260dd3932fe6181c2c597a9072a306c22986490c821f8a60dc0eb0c0e112c60d84f9121230fe394864c983703ac60682b89833179c2f18cd4981b135409443959096211ca9d83948acb18841f592ff272603ac30381f10c3a14ec99381791dca41f42d085b70b6a15942ef84bb1ffa54ac3f38583187e0f841f483f303aa4e9460c8c1b181a1e9caeb4c3f8c1e30fc43585e7137a2454315850d196954ae30e86072f52167c228806503aa0ebc1d887990c9a1ca49ab507d8c4207c430e86070a765ea40759327272605e477292ff07b655fcbb7869f23466064845952b0e5219d495693a520f9606634f853b0c3a52fcb318453237e15642698065255a0e5c6c28be70a1a60566af8ddb024e368abd4d2a126b5468e29d87bd2f7a42b621996629dcb068c0e7929d189b41d47d84adf9f524e4c303861d0a764c9c2b285df097612e494e8ffd20861144bb743eb87d617942f38af70c4207c4c0a83eb0bca179c57b8c4d0a7618840f8861d07b65ea431081f10c3a609c0ea92ad189a180c29d85df07d617941ed926515be54ac323869f097e5dbc0698ee495bf0f84abf85a10b6a2b7c315896311222b3c580953115510fae62693270c0618840f8861d07b60fac0d2819d034607440e7929d20ea034cac583b505ee468c32486210a7660642ca856d08a642b423f8128b03316d482a852d025160560ce81a5189a4c9c0d1907503a20f6c1da91a324c930fe29d861d2ede167c2d087e7261d0fae31081f10c3a0fac0ea83e1189a14ec3078c3f0b6e16643f38ca3b02a21aa61fcc4d0c4207c430e83eb255a183c651853b187e16643f3960f302b26f448a9822af5316dc81b85990e4e1c54bde4ca3992e18a44ab8f79194530fe30785a10c4e255cc0a896287d718840f881d3189a14ec307861d304e0facb9a976f0b3e5ea42d087e7187e189cb1d895918363e147e685b718315cd6301853b00ca047405585de87d74c9c301853b0c3a0f6c1468117022a4e947fe82f50382057c17885df303225d43218647305216dcb9a976f0b3215bcaba879b0fce11fc1f5982b192e3d1c5678ad70dfa2b6ac15d60f137226f47c2891528225d7466358298c0614ec2ef8ffd102a55542cf979f2c45609e31081f1189a180c29d861d0bbe02ac25f87152451313662685e30bca2bbac12c1a3033a41d462e574581ca4a7262ec19d07b64a740c580d30382175c0564c4dae8a205c6268c5cb00b0a341ed95711f5e0ad40e082b10baa35fc40295889aff167cc128598993f0a34a104c5db04625647c289571ef2183c64f980507d2583c6bf8c5d10da1a1419c83bf10b25b3c32c91098dce1e2c88458258b7a6072c11d75d15d9607680391a91f815ea62cf981d0b2d3136a17862103e214c4c11982524ca5d14a1797a90c4207c430e982303aa10141d885312f2a18241ed87bb0f8e1ee4ac0871501ca25d4bde864d0bbe150cc0884510b3616f441f8099189a2b42c11c6212e8a07c493281cf03a60f6cc11800b0012039408e97ef1c65608ea1786092452598438a880130320484aae981100ca018c2cd883f0d49606630e811530324e92bd4c62103e25d1456897a9285e18842989823304b06740d1981101ca608409458238c4250bc29897950c1218740ea84050242598440086c1302e3134c109811012616f4b43582181ca607e0178e32989b0fa4829981f0896313460495feb03f166c25585a1181237bac0bc45104721a92c08c18b002a034c71957a983a65ea4aae922930225fcc88dd11b0315604638a86090c3a38cc069970321b2)) (q (ReplayFast.packedGroup 6 0x24c640a8693015e09ec4984ba385d6204c9f74931902a4a141cd86931a1212b4b1844958c4207c430e81d102620e54831817d01a6039400a80650b2e15042cd81d301f208d483e80af2a760f6c6408c1f0a6214b4498906301a6039400a806507b64d444098291055e4f043b084950efd24c66408c41301e4a12098c2350c4207c41ca906302fa034c07280150c3a07440da953b07b6171c2268131255a07541d783b1036e49943e1823904124b8491448bb98e2577c66046f397722f049478ba2897b01b48e184aa84730cb41cd808700da08e4156d6591ee904c60be83950c4207c40e984bd24ca04c415583192ac504c625e83950c4208d4932953b2f2a07c4831817d01a6039400a806300b2074c07c85c7089a16840da81b9015e07440e181311cfe14c2098c7d50f8612ac09885110a0e330c39086f282631154315895d115a0ab409846f38d7651dc9f744bd82fa03e4a9d82350b4202bc6409284855b38647008e45228e22ea11ac621046a16f47c94235872a07440be862103e2418c06980e5002a187483e823500ca166c49886f2846b54ec1ed839503a205f40dc81b50c4207c483180d301ca005411a861d20fa4ab40ea83af055a082410992e1097a11342cd86f38fce569a25ec62103e2187483e92ad282e07541f083b1199a517400a95e1013201b4228864d160a303c72c87e70e7249dc37942ad8c420cd41968841106e0e442cd9417089a017c685852d2bc258c479e4235a8ba1f2cb2787270e2a596415997bd08a20cccbc9859a82fb0744a9d862103e20e54831861d097a05f415682348d075a3431542ad9c665f9483e8c9f1f2a084486382b8846b54ec25e817d1c6632041ed81c10baa18840e881f1072a418c30e86830b42171c315895b111606dc6e78531090e128424f859f046a2edc14882ad17c21dfa5dbd351188d08d63f3948907b638cc66682b5076643f483a833506d2018c3cd94ad1a1620b411a8ba9176e2f426e7ce3319023aea341c61d0b2e16643f381b700ca569c08e828f26a106de9568c4682fb54ec31084bd0d0607c430e81d1072a418c0be81b707b6373c0e9954122460ecc148828f20ea12fc03185df0af60d9c623554183e2074c0b092652b0e4034aa085310e420ae2aa0c0f91d7651540969540998f144464bc50719851a0e31081f10c3a07441ca906302fa12f4a9d83db1b9e074c3418c81183e14c42968c97198e165c2a0912327830ecc83a8059095a1aec36393ee998f05f41ed8065089641d49bf943d244a0af264bc6210a5a14c46668441227e466c24a847f092e4f0438e93a70b36500c4bf87e71a1657a2640c507192e3314664980d175a331a60fcccd1e7a509cc0783e9183e32049a887e720ea01942cd46838c425e549329587063640343e187d5064e019402c806327de166c34984ad04fa3424ae1852d2bc2355c79b8c931dba39143418e6e9b9f18840f884bd2a764ab4623862103e218740e881d507620e54831953b07b6499480682b4897b575c25e4ca3824230247a444bd87b612f40e085d50c4207c41ca81d120c6187495485970b321f9c17c81c303561884ad382c12fca41f464f8531002e3f846518cc91ce6380470c8053029a373a651cca307d20fbcc0555a7960a303e6078ca2a2370c7415a44bd897a16842de839503a218840f8940d0c3a418c0be907d160a2b44af098070c5512f631081f103a20e54a9d940d199a517425e81d32236019402c80630b361f9c40095a707664fbc10993e7004a342c1c895e997522edc58255a78c420e540f884bd03a60f6c891511b8c4207c41ca906302fa12f40e983db28dd12f61ca817d03a218840f8861d03aa0ec41ed82e3097a569c1f0945d2bd22c1430798231946255c3f38f790b3621b4228844d00be1ce4326911b244a1bcaaf4c61d03aa0f8493b87e7160a328e3078ca2897b02b493b84bd2f790b8e1d8821305690746a9d862103e20e5483181a503460744ab882e32b0e311a171c2e32baf16f4938c6211f2714b4af08eba992b49c464a8f931de5431e863839b06650b8e31081f12ae20e5483181a303a2561c17181a52a76311aa37d07522474ed41da4c47960a31065688c1f9882311a607c3e9181d0b8e31083db072a07c4ab89063034607440e795872bae07042eb95e9034a54ec30e82e3183e2c12171d0632ae2175caf482110baa069430e83db051a5f9464f82bd2c32448c1714c1fb046255c7bc860f0c42307c64b8c0f10d61f9ca37852d2c6e3cf2607c3f3181d51be1ed81c10baa51bc2ca4c1fb046258c44889571ef2183c1ed81c10baa18841f49801244621b43f385951fe251bc29695e1230a376c7398f3d17e60b1c2d18c1ea8df517422597450f9e1934148946eae8b08441ed8335076651baaf4c1a3253a41d405655d7a8ba418c0d19571034a0f6c0be93bf20ea02b425e831f076a4bd4aeb97bd004a2142aebd0f7109a430480a55879c6605f493290750636558aab8c0d32e8954ee31081f1072a418c30e853b0c064c9c05293b127464d8c069929d002a41f4a9585b52a76177aab0c5e70bca2bdaa9dc621233214b4af084bf1e9238643258647102a4a647a68065200e376c73982c7068a2a32a95c53b2f5e57a29c7cacb06d62ada940c49f04f546ee9108b0c9de317542a18ef0a237188429a8a013029) (q (ReplayFast.packedGroup 6 0x306e30d8bb7208e306c60f4bb180d6411c5d840a3a7a20d8c1d980a305752ec656887b3188201ac1cb91ad17623604b044bb1901a201c20480eb27265bfc5d88c15051e3fd4ab48587005e34ea620c06b0c42411c1cb8bb70a6236047734bb7a35a2034403904708122edc1468bb08f671ecc0358c0f186f2b445808c3186e62afa60fcc73190e43bc6444c1b86e62b2456290ef1579303e204861b07b6503c40892ad1a7a06945e7c99510391ece56894290f6601ac5e897e520c6186c07b91ad208e1d24b428bcf26f246640dc96a90bbe4dd42bd8ee907361b24bf14bcf80d646b407b87492d0a084ca0047b380d6102407b91ad208e201c40687b307662ec464b8bce976312545d84bd188121c4438e970a979f01ac204861b07b6188429880f7235a411c79e8ee7101a15ec1cd87b324c608249ae902721c12f062cf859b253217749ce4bb7881203dc8d69047100e203496e849505222ec25d4c609100259825d1d82112652866b548e32942f0fa44ab93e112c527f61c2941e85170b1404f828a93f30f6c1da93e9051a1d824aac60320c64ec49b195712a565aa2498c5d522e5244650c87af13f122ee30e8065039e4c9c30185b52e6a431408a907d1ffa418c94b90892f3d20d622084ac872b0e544eb406b80d6275216bd76105ad20ae1d9933c903b0bac1b34815a4ee212c8c584f3186e13e224ac7290e2e1932223cc4d00290e562d289dc862f283c94789fc84c3179c2f18a16847347d448841d3adfe047a0e8c7610efd06de409880b0c9904c6a89915f095904b69c98177279e0f6c0e8406b87b618840f8861d072a418c09880eb27264d349e78ee5036e04b40ea83b11f624efc12b81d300be1144035844d0b8e0ad4195820904260c8c36f8d8504c258c411c8d651cee25547aa426184c23baa11cd6310471095e3958fa9201a0af20e9c13127260e54075812d0c4207c430e9063279e3b940ea83b11f624efc95681b720fa4d341ed81d30412095c2e38099282e01b212bc13127260e5431083db01d64d340f89063279e3b9430e907d036e04b40ea83b11f624efc0e983230426082419592ad062e559c9ab8121301a1bd438b864d088e017424a87e70d2608e412b82e309423b0a24ac59b094a1a92223c06d0252444ca3484fd103a18ac4ac8f85088e510ca278d36888f5c045d4956f179d0c5e32485412f7209142cb87e700da168425084a50472095c171d3711d75074e0f8861d03aa0ec415a412d872a04c49e7862103e2418c30e83db03a604b40e8c06503a241d49bf412d8c4207c41ca906302624f3c0e980eb27260f6ca37813125fe018c02c862103e20e548318131279e074c0db861d01d63b949a693930c0e0f6c096832b0412084c18b832305624fa417185c7232a4fcc2cb42e385c61934223859b0fce1a4c72f980d0471111e2d0939d0bba167c3f386931cbe08e2171c5412f72165c3f385a10472397c24c882a84735c045d48d8d14dd04b631081f1026203e430e80eb0c0e08e42a085df05721c8cbf68ebb28aa04b46c842398c4207c430e8131072a4d349e780eb20c63b940db804300b2018c11c8455001e074c83e860705f20a6c171824d2ed212542cd88150cf660347938e491b4e111c01190570401125624a88150d264e0a24ac59f0bba4e7439187290e2e048432686c30d490b8e07582e30b36165c24a8ba30e5210b49f942e380c64d349c980eb0c0e0f6c171857b2f52125440994570c9a0c9c394842d268e20ae24f84f4892b4d341ed94ad07361252171c59f0bba4e7439487db276a4b3c1974239a72603ac30386210b8e08e42cb41b78c4207c430e813101d60e5483193cf1dca4d349c9860707b651740db81d507620b8c7d893bf10561134228843f0c9a1c5c25c84f8905704c49c9839501d606dc31081f10c3a418c9e78ee503aa0ec47d893bf07b641f417192ad0c0e0ad41958209064620ac2de859b0b2e505cbde85dd00da1c5c27b849709f120ae04c806d2226091434b8848836f0e54098945d0c4207c4831861d03a607440db42358f963ea20e8d3cf272603ac30383db00ca4efc83a84bb287a0af439187290e2e1934225853303a106de31081f1072a418c09893cf03a618740758ee5046a06da156d075056908d69a6939301d60f6c109831705624fa4bde859b0b3e16f49fa41b78c4207c41ca906302624f3c0e9945d0c3a03ac77282ad0b36165c40085dd046a06dc1ed93e927de43043e78c76846b4e4c07586070c4208d2156c5bd072a04c41ed82ad106a20f424ac1b7065d0ab631081f10c3a04c4075839520c64f3c77293930c0e167c11cc5dd046b30c40e8c4f3260213da0dbd39301d64ed20bec5410b3d04c6a9d862103e208d424a92ad0262141c6628cc9301a22ea098c62103e254ec11a81310c3a07441ca906302fa039483e8495036e49943ea87c3255a034c00a81b5015e08e41048973055a1134228852d0dbe20544158b00855b505c036806f301a306a11cd2650f865e540f8861d03aa0ec41ed823908a20ab211cc1f10c3a07541d787c307624ab411c852d1eea1c840418ca2892b04c411a862103e20e54831817d01a6039400a861d03a254ec07c81d300ca0164031859b0b2e150424a979524ca1f545d188150d2612b429695e1102a1a4c64984ad12625dac1048e5f14c1) (ReplayFast.packedGroup 6 0x120c9938179182a111c352841d1096213c1d887bd0d825602352d25f02424d6c60a8cc10bb6556c39483cf0726106ca0b82391b9e0ad409483b30a665444226864d21821a92241c01b079e428492f812126b61884bf99003102a0e4c20e848307623b7cbde4815823e15dca034483902a49dc425884f0b36122424184f2a0a3564c08c818a9e77188466388a89dd751e487a4ee38c4214d45008eba9dbf0aec33882b49dbb20e4a8a8e5e9d4f16f488085330251364ebf99003023e188493b859b1fe23a9c2998489091609fc72f97011b262962753c4f309ee04a401e8485242139fe11d81a721f539be3078a549c2b1e5c1da4b89823e2a546638e1517123ad439f8b8e9c2b03fc6df4df78a821e5c9bd4dcf8022016c02f859b1b9b5ef4ac493e89b33039408c81289b2729a45d08a6e9b0b03fc5c54b45878a0f0c5a24d5d8bd2168c7534d3d8e3a190c320973903a1305e23e84711a8526061e589b9130226f25bfcc1716fd34ee01984ae98df186c6374d398e464d6c3bf86b90c9934263c287830d7248924f3c44b0d49278e4f189e68e4f186c38a872726325a144434ceb8baa4d3a218c2130d8e10c2674c80d100e48941ea82090daa0adc21882912d09339e016907a99930a443874cc5887219cc99f4cc38fb242b2660c53b0b2a01a48624cb1889631125bec3e907c62df22e6c5cd2d992ec65d8862a993f0fa41f28c2a9907339c67591c91905325e34a859a99271444b784b3fa51e2cfa644c6052ba9321e3d2935299032d442d28b5498ef0584a694c73aa022bea638d35f2e21319655f890515f5318e8e885a5196d3176a5f8c8529a5313630d9234988f186cb534bb1976218a260bc0ff182d31060748446983716dcabf8c158b6e20048d14b6398ca33aca808b6296c3318c674950116c1303e1ee85d50a82217cc09886097cf19ac36c4925ad4614446584083924a00cc0414bc18c92190440087e3108d2ede75d8dcb025634da56fc8892a7a2d824fbc03720f124464fb891094332be455b92fb147128567a287651e8d24464888a1486b318841ac401b80365702223c44701ae0052503d2e513ad268e5068505140d255696e90e100d5096e12d807c91770a34b7c47b387ce54c225ec06d097a091432084408c9751dc9f44565900e159417b93e92d09006e00d89d48acb1904322864305ee41421acc53514023cf21a4c6112b5504b60968be7216501ae14882ba803718840f8801b1dda01aa096c6490c9642ca051cd591aba1d946ad401b8c4207c403580a3081204b456f861b0c1214ec2ef97a1264e50bc1ed86210a62331c3d985a12efe0fac1cb835901a655c40da926312ea5e94ab497b12ede15bcaba8df70fce55742429179058234e47718edf15ae2b14558801b06910d66bbf840915be186c304853b0bbe5e8499383db1c66364c0bc85652f6255a46e68359051e049c2ca95631a724bd4a5984850ad91ece03580a3285e04b456f8cc70c4214c4204932712aa2b7c30d86090a76177cbd0932707b638cc2b292ad07d60e5c6c98edd1b9a16d409394b31a711596204861b039e02ac3d997a3097e503c91d93e8825b18840f8980d00d61024051812d178250bc304861b1176331cc0d89a3051a28647fa92ad18ba55c40058e330076159250cc117176e28625e0c715232e58125dbc40907b65fba4d1c62b12c6224403580a3025a2b4420b836907d64f4440892ad034a0d8c178948900c6604245dd42f01d64e4c9198fa9182a4a348cb8ff5255a1d6cc1283eb072e4d94c1085871a7504b6310812d03e1095e98c91e6825b01ac0518257301a04b212bd0630c36095c072957120f9095e1ed8409051a4dfca1186091c66095c41597d526c904b6310806b014604b420488bb015e034c072956901f2268c2889284934750bc64b80e508122556069956901f249ba45dc06b0c42028ca17812d0a62102471988bb03465c9a45dc3db0c121024719825726ca1ce4bca8c0f1fea268c288906f1176255437a8d991579268e607942f158a325c4aacff507b618242048e3304ae303c9d688bb1cde3cec1a28e1491775e5431085c707b618242048e3304ae4d9430d87b32326177c2a088bb09565ed486f869110564fba45dce3308124dd4b9347b38dde557a12bc807101a5964aea882b27d104b683184090c12186c1ed80eb27261cac7d493cf1dca095c3ea8ff5052204b4b428bc08147188405181f087d71ecc60d40a38146255403583eb0b42186c29d86030bbe4c9c5db8c410156073cbd2976f101a019445d845287d70f6c035861b014610244aa853b0c06177c9938bb707d6310405597a5097e204432193e9211648ecbcf89a298832f4420483db1fea55a4ab8828f05750fae0358bd10812028c4aa861b0a76180c2ef932701d64e4c25d93b902f23ff494e97a52ad252ccbd8856300ca204427a84fd0c56258c44883eb183f1ecc20b43eb872e0fac60dc2d715710fae1f58acc976f186c5db80f7235a4a841ac981b2b1e3fd24aac06b0c3614ec30185df264e0f6c310934d27624d8c0f880d308122554b8185b512ea190c9f4843d28ee15d25d8c6112b663dba051d80d01451ece16b8c1a814718840f88ad10f66028c5d84c1b958e0de455140a380d60b5c1b4861b07b6306c5e88c1f158e503c40892ad034a028a60fc3791555)))) (q (q (ReplayFast.packedGroup 6 0x1884a4f812d0b7a16dc2d081190036497c1c4838f07261e4c9248243001e0024b1f841b2ad11e4e04c9056825b046400d83cf0c42527c096959100360f3c1c783930f2620dc72787211d0a17542e987b90f7621042ca82910c9a1a6c3bf4837825a4bfc79d47bd9c5639741298ebc8f271fdc41b412d8232006c1e78621025a527a365cb8f01fe30aa096c6cb00360464310838f17521e4c0f6853b0da20f3c850925f0c3a0fec5e08cb10f7a04b25e0c013001a5574ab447938d962ea400d90450da20e4c1c783cf2142046492f862117823f44305861d07f61e4c3bf812d0ec21bbca5547938e221c74ab592251bee211c3c985df076a0a3c25f412d8efe1d8409686431b992ea600d838f0d960f3c85081190c422ea436286b9107607b41e7861d07f637dc60acbb90b312ea61c9838f079e497c5d486490c822f0429d8c450a5a305469c4c458f0a305634d8c450c3a07b25d4cdc30a5a1c8c3bf87610c860a4415d82b701d208724f3d51705751ef6388956b0f7a211a365c01b079e0464310949f00360f3c850811924be18841c9941717520484298853313ce1b2c0f649e7a6b652fc6538c151082279a365c01b079e0fec3108ba90a62497c090935b0a660e4c1c790a10d965574a44911d0b5a31e441d84890b3531e630e8bc11dca12b42269075076a3854ac485988d97006c1fd861d0c422ea42998531071e0f3c85081d5033a068c22380e918f220ec36586bf202e37dc2ca4c798c422ea4299853100360e4c1c78bc1280e122c8ab956d092a0ae260dce651d92094c7184ba9823218840f6801b24be048486c935b17520e4c63c853b29a2431cb8b8c1a98f3006c1e790a1071e0da408c8ebb18b3144466e8c7916a63164b5c8cd09dcb1874216842f1bee5ef427696871dca166286cccc71d752ea600d925f02420e4c08c862117520264771935b03da431e60a861d18365a1c66081cf088e03a40944d998baa174c6224835a84a06a441a4837900220dc6cc506b894e3f4c257502b9002009436e4fd3806658826ccd65910b9329ea5f935b0f79328e5838b17156254f45194bb9a30a16525d4c9250c4214cc04c8d5f1e7a328c03b963097474ab42414b99851a0f3c8fb8fd696cf455c15a4a018a76110227cc5d30bb613e212ed70504b926ae95681ec919346a465345358c8a192436e4359839e07b212ed70116ce1c0c5cc417784124e9c7cf415983da073cabf411980360464abb92ff24ca1824bca922917521eecb30871502b216f48608fd3089612b45d1859a82b3006c08c86092cc249945d4922925fe5034abb942f03b2497c1e786210a6a28040ac85a1108620fcb8a841d076205dcac082b304ba2ee45b388c914b105dea1081772b2650fcaf1981082ef0484c0b8093050243640944159803604641e790a10c12598493287bb175248a4ac892ff281a55dca1781d9026205dc14683f9195a558c70a82f7205605642cc4177813228043108535282e36648fa91472c620d62098c3932b2d046600d83cf02ee0764ac181190b7a1b444d58c8f2a5241ac2d681312ad6211c2cd89312fa6113483b413187f20a341e78fd7056e0394775907700ca04c2835c3f9051a0f3c816907f001251e422684af02624f724d5c01b02ee046482286d10b7a076492f906b27460e3c45a8ccd135646bc1f084fd2ad61dfc39c9088a0d7006c0bb81d90232411436885bd24be0f3c835841d135646bc1f084fd2ad61dfc39c956121133964837ca550e062a82835c01b02ee076408f8119208a1b442de958324be0e4ca0b8fd10c064c9c835906f186713f4619506f8da2580c2258dc298675584619506b8a761b442de89330122017c2cd956b106e5ff43c34fd18b7a505c08f86d11782370c27e8ccd160a608c4ac8f851f262a5cc018a8a9f270fccb7d4dc38f0a5cbc3b04c9587660abc4fc877e986720546e18a5b952a091607f8a4a8473342c15594068233006c0bb8621023222d41d895671f25046600d8177079e046420e83b12ace49c208cc01b02ee560c0ec86210726026408c85b7264e08e42968245023e0fe42d6981d0b3655ac41d878684734c9c30180eb2726500411c919f2e5a59c2122c6030b6e14ec2968129036a15bc90094948233006c0bb83932b06076492f81192dfe49c20e8c52d1d75046608c87232726559ca008c330522462432081d082330264310852d2bc2366421d809914b6046482b8fd11fe2091434b8c948233093404c8118919318444649680a0af296c7e8807720a2514c5518ac9159622245605051952e2a2c5508889153d3f465538aeb15d222245714a5b94b6299c5378a6d2c62222208ccfd1280e0464828843b17113f460da919d171334dc74f8fd11be92dbe54b85a31521120e1fc83cf20fe32ec2418fbb1f72436c835448387f20a34816907f00225d920bbc01b24be18842418c8f28ba0e3c0908b6f03b203ac9c993cf26b6047c0bb93b5088e4f9cbde864d17123a9e29989251d752e2622885bd2182587c2cd4b6f8c4214c4241801b191e497c09081d917112d9e5b78b6717422daa6e7d7bd109d205652c87031475120e00d83cf1e7603ac9c98483051a5c54a9486a5856a3b7c61944839e764e4c075801b03b2188408f84830b6e5fcc753448380360f3c8508f3b24be04849ad81d9023e4e4c30380eb0c42) (ReplayFast.packedGroup 6 0x41d4032859f0b3614ec2d0862b12ae23dc3cb8a9505922afa3cbc6f31789112609087871b861c7434d859f140212aa1a6c1d907f618741e7904710e6201c406883d2a6e48943a4907b042643ea156c11f0c3a14b48d492990d3201ac6e18bd10f0d08e600d8035023e0feca44955d079e076420e90790472016413782ac847300d4a44801b023e076483c8621079e3e941fd92390b5a453c20e861d2aba046411c91ad256e566c9f487610d221a6c94c859f0b3604bc29d8c0f0b4213f456f4239879e48e434c858112aa201c84487490d921932097c4af095630e413d40a78d1e112201ac01b079e029c86f8691006a389c82392390ec20a444f34035814e1a4486f811900360f3c310812f0ef200d42c087610c860a4415b82bb006e08e436f951504960fec5db84a5284a45642cd424b879e41c211cc01b079e0adc1398bb6806b0f3c1fe946d0e925c2c3648ee30cd6199c1cc9133036a00d2097c3cf024220f43ad83fd1dde0a4420e879726d22dd2053c01b079e1884053904707ee48e44d58121083a08e404c9147025e1ddc2508d390b36204c1a689f8825f029c82381210472006c037862113565f6c95b92ad1c4e04643c38dc30e3a1a643ee82e3015e25dc283812e8473029c8238121003618841e789ab07ee107495b82390a5a501c5f38c35089a01b434e834b13f108e63c381290e3a4afcb2a8be7186a01b2053c11900360f3c310824b107a029c2c092b7047202648a38c33293e47ec1cc90d90eee128415c91670b3543661e7949f01321e1c38e872103da106c30e81d5062224ccb8b82b500660ecc25390d9066930ce04c811900360764bed94250b3612842da8dc32b6e36044bbcccf1e8a3d3440c8f4a847318844bb81ed0232092c00d883d047226d63bb8bb68473006c1fd8119049618841e78977293e0e648ff9369047229924bbc1190036092c41e91ff03b25f6c6198bb6814f006c08c824b107a0f3c310861b07fa51b4439874d0e925c2c1cc8807244a51ac1098787057213f429680a7086233344bb81d924c615ec87749778c3607b430581d50b1a32aa41ec3cf02420ff420e82e107320a44a2d424b80360f3c31089b5293e092c777883d0eee1ba438e90fb256e07b400d83cf0c42527c41e83fb1782566c4bb82e2a1f70ff4b85424b803618841e789b51f4a527c5ba9089256e07b41e7861d07f62f040ea959b0346092c10597f8a1130ff43a481ed21f65c2a5bac3cf024214c430d83fd10e604a4aa28564936b006c31081d9136a3bbcbed908916e9451e893869b1b852dd639c8b74a1130f3c30d83fd28da21cc3a6874904de201c9128787057214b40dc906f810e606cb544eef879e04841fe841d05c209bc88949b58036076439c86210f2e5f6c8a38b748b0326d434c858096eb36045ba4ccf9716333c7e84b75aac2422483783f31dde0fd45ba5163957e2c048e48b04a28f006c31087972fb6076408c861b07fa21cc3a68749100e5a14912820d0f0e0ae427e92630a7615ec8a1cccd21dd1e5e1e781210a62186c1fe8129083a0b84931838d0f2e4fa2891c41b2ed5444e14893b6a1f74eb441b50efa0123b0a171c2e31b9543662da87da974b4a3c5d242e182424b741704ef18b3616540d4853b1de10bce11d82f307694326bf383b4a18f0fe41e7907f1976313c11d8be69f770fe414683cf07320bdc7dd922b29924a8a4fbc28d079e27da845ccbb247a111a179c2f3047a5f72822c23b19752d863158959117e2d847778ac6a01341148045061869a4dea82bca1d14c629a4a7d8a6ca08b1694ada8703152d4026ada8fd18e062a727dcca1d14da47445334e218a763882772d5af14d53b8e33295069cbb112c349859a9843174c864412f984204bc5c1406ba1c201aa6e6c61b281d35fe25784a90cd2418269cd13122c624ca371c50d15c1091e8bb82472531191632286e297c30aec3c0829117c130ae615928f1821339e95694192ad1334e2868bae996329b45378a1d29ba298a641c73922852056b808814988b16d4622495f92be38546414ca794722c7c55b8fa71639074e0e981ec990756242cf4b398a76329c6418092966f2cdc59c4ca7806600bc2b7406b80d61d6a641c05b00be47b263cd08b0b35316eb408b8b16f249445c64b6396c6179c54f4c45a086112c36184ac986b069c5f34b638c52255c7bc8a3f26462a825a6d63317152cee2a087da966f2cec7e68b36967f187459f4929835224a259fc19d20ea311256fcccd0c56255c4ac8f79117e3e1456f8b4d24a2320c5b19501167d2b7e6698c5b15be33825a6cb4d156e4a3c61a4c45ab1638542ca4be7a55a07b4b5481b51753067c9264ba384fe2f9c13b4b8fa0ea4042125c27b1776092a41ec26f19ce0ae241bc20d04f51e4e27285de8907183c1f9930c825b186c8048ff12b41046600d83cf0c42497c08c812d051a323c1fc97152a5242840f6861d1c2a1e4c41e883720fe32ec24188c983aa1d3c8d048378b5a35fa3c9c3cf051a428464783f91c2a1874a948793119216b441b8d7f208a55ac4fbcfd713ee0ada464c61d07f232ecb0c81d4906f16b446485968f270f3c1468c8f07f2385430e925f174616b46bf859710024e2c7dc92f31b9a0adc006821c825b046400d83cf0c42527c09685bd0f264bfc4218e851dc51e4e08c801b079e)) (q (ReplayFast.packedGroup 6 0xab425192ff055e0e642bb9047297e09744b98c1a855f389c191883d1836490412e42ad8c420aaeb1782e2848f018c0dc809882b3447404c83cf07f6187497f92ad03aa54dc0d1893322625c5c69c943722ae0b8ca69872909aa13941d985df16760cd2036c06d1fa22e2a031c063023e018c01a86212c5e501a031c1b9006a046400d83cf07f6076420e80630e462f04155948902b20abc28c87830f0e265475d980d1d86123424c84f5055a5daca8a415980360f3c1fd80350c4204640dc806317820aac0e794890e4610740ec861d048e0d2c1a9853b02b235d425d811d00ca4a641a687830f0e3aec34c86b7256a0ab21a6c5ff06990d4e31081870b8e3b0c5c4919528a10d2e00d83cf07f600d408c81b900c62f0415594890e4610740ec861d25fe570c669862b12b23e141a5853b0bfe35d475d834d89a6135c15c8973231e15d21a5cfb914d50ab67328ead1d9a3a7c6258e3080c7006c1e783fb083a00d40ec81b925fe04645e082ab2912073c156969f04820d34924806306965fe21a6cebb059334dc732945104b23b248be8e5d234d0abea5f94d3064e0612155c61d03aa501c0d18c40848328745368a6b18c6317453341b9806a09041058621037207b401a801b0482082c15783fd02420f3c07583b1056a06e408f8fb10836595c9ab95532726181c91c92ff280e0b8c04384a104ce13f426a84471ffa364ca5587e705550abe01a801b0482082c0dc811f079e1074075939304160f3c91c92ff280e0b8c777808d010e122c250826909fa490422390030b36150c3f38597055718349258b6284171c8c90241b9806a4bfc00d83cf07f610741b492390c3a2f0431081d91f4a09041059489030a534c62c85ad023206e470a82ab1d7613543c942ab971e0ed4032895e83734bfc157818529a631640908737037203e41d9907500b20194031980d16020aac1588ebb25023b0a155c24d1d760b2415584d709ce09ec2ef86c31bed0b26315895b11161154761849327e6167c3f3882f0d06364400c8ecf1d9a19f474f420b8c3a07540d18447288a03a4105808d085e30340208d7503110abe439856510e9090601a82af0482047c00d862103da0f3cab380eb28020ec420e826f280d0abe12080350c4207b43108533023e03ac171424180360f3c91c80350232188430e83fb03b210747d28241055a1c8c3bf87830d921af41388df71f3a0ae2156c6211d4d09061e781d91f4a0fec5e0861d247209040908581256e1c8c17b944527d20ed43b0828f0d364a7494c4241879e0fec5e0861d247221cc403880d275a56242b2849527d2511487d94b30d9220da0dcc42d0e520834367867880db1b2c3078f930c52255c7bc91c9182100d600d806d055e188416481ed0232360401a80991e765f6c75d8879092e450c3019390806b046400d806d1c4e00d492082c91b02047c157862103da2edca0385310a5a06d40dc97db102a333c1568241282e16842da8ccd169a1c0c61542ada80e2edc8c6849f252e450a120ce5f2246342a036c34d055e188416481ed003600d408c83cf023e3cecbed806d048213f42518879091620543bf871d2a1a0d541fb841d055a166c0d38353126652c43de93270bc240221aac39926e6265a120d7db24820b8c3c29131036a129485c849118ae36041ac406d8c420b240f6801b006a0abc1a68f3b2fb6047c9208119079e2edca0384fd08920fdc5f38c35083a11340368355069e09042cd849f1929112640a839906b23b742da9416869b0abc04c82c90c4214b408f8bb6855f188416481ed00360f3c157838d2cda595a157c01b079e188416481ed006a490408c92711e765f6c36a951f0f0a34f408f84fd079e48e41a683590a76180c2da82af010e125c94b856d200631e2157c3cf280e06d415782b32f3e0a04aaa8ed686b333348048bb120a2255c4ac8f7f1f0a316a1a6cff1091609ec159940685930d3416481cf1e76006c1e783fb083a076401a811924e2120c224834d0592006c08c803503b23cec0e784831c4e49249208a6506b239941118abe89070f3c1fd841d2a6e2f04a44907909061dfca89907a89071c748fa82ad056a0ecc83a806306cd0d3600d81d91e76006c31083cf1f4a48e401a9241023249c436a878528ca13f4241834d22322c02241cb4f06b2120c1a6ca191f6e329a164cf3b00360f3c1fd841d03b2187401a924102324ab40ea81a3059254dc121834d21ea455c04c844905c6128c60d8cb0869b006c08c834c88933a14a32946b0f860c5435d93ee869b0f3c1fd841d255a54dc30e81d50346090ca03976b06990d665508a931442537454f434da8a22992164c01b07f618740ea81a3255a3cec1e781d9006a490408c86211f4a49c436a951f0f0a5194164848b0942023459f42c989fa1b541fd861d03aa4ab40ec83cf280e0acc157827b1c2a3fc484085950b4216d456f4159aede5e240ac42ad9016204c83042399b0a30a210ece5d0db500d608c801b079e00d408f94890472076483c834d043a1a4489b9538843b006c08c8035023e522411c834d024218841e781d906b241e488e861d055a0b2471384490eee0aec83d8291043a19043b044498242370c34c84488593188400d83cf023200d408f948903b241e41ac82ad04720d34090911d0c3a557407c8581089213f43bb82bb0506) (q (ReplayFast.packedGroup 6 0x141c30e8ad12d3a2a544ea8b0107ca075c516844705ea0f743908b050c1a603429d860129ca177c555858106f25f2c15d460da0764a3c1be8379157e299455581a50c191a9636892a72f2a49f233ec3d92522217a33cc959117e2bec55595011459189637e956e8497092c54a401b8036037c9328721193a38ca2cecba90199092e2ce824b15a218942f28aec8c4b292c7d08b03149618443148963112212f42248a7d0c42120a306c72105d6586c104838307620a448ed836110264a422cec60d15a216747d08b028c1b18345764623829a42f2306cad10b3a18442f2862912c622443068c4d157e2d24b5d8a2d281a2aaa306c5e50c2218a44b188911602105c1b99047157d0d561f283548c17258c44884bc8b3b092c5254581851e0a4425f42bd87aa4b4415e8158890750bc0f742bd84120e6a125caed152a092c56882bd07ca29f458183558e0e5ba2125cad1057a0d5412584828aef0f540ac44838bca120a125c24b088e29c45108c91153d0e865fe8ce119222d52125ca9500360f945168b0304963bb4580424b819e17946318afb04962afc1b98c3d26b21bf43d38aff07422aaa2b2d7711535122e1b48158857b2bb42b285e509160d5415e8ad115425d6c53845658bca122c1aa82bd15a22c14307862909cb258c4488a7d097b0f94a54448b89162bb2249c959117e124653893311441122e2f282bd15a2120e51696f31609112657f8ba116090af622482bd15d91126a5195c0857b528c56882bd152a111e516969314f9106e1f59572857b46b4403880d01ee102477683dd019e0bd48fe965910ba0b8430086f1232e4fa418c82bc85eb033c20496af05ea3a1433a970a819f102406d80cf027655a21d0c3d517a20bd415d821104260a3c14897cc86b30f643ea885c86ab075c00d43538b6e540ca91434d8e325ef21a5c5271bf10c461b991c91ee20eec4d442f597a20ae2179c60f0c450b2655c87ed15b10ac654291c914e90abe2f39808855b5d9c0f942ab941a27d439f8a1284df0eec4e34269953a0dcc5464265a8ba1f3c326421f805a5e1201dd3bf1c6500de10f803b006e38ca016c02d303d097614682f284ab16d4862424b834a2044bd141599f0a0562123c6950b2900d601a89d4825f49240974243aeae3a32118d177282e49249b982430b8e002403384bc8457097c71841d3ad3e3aea0acd1f11ba104be956946719cd046639f8db280db202caa740618d1a08aa01ac01b0c42046401a806d025e018415581d30e465d7c06b83f9051a0f3cb4c8117076a297ca9b406182b2006c01a83cf07f25c54097806d051a0464118824b07320d3c08c801b006a5c54097806d079e0fe40ac828d046218841258399048e03e4915874f266a489476f9519015e41dc1a8878700ca018427e859b0b424a12125d71507f20a341e7933904960c4499a94c9204d091eb8a907f0e9e0fe414683cf0462431c91293690731056600d8035025e01b4b8a83f9051a04641e7861d03b2056407c81cf13ee1c749388231244a4cd435d844b24561e1411e897f09fa0e642cd83110b4249bc8134231a0524dfc1cc415987f241fc4648cba825f01b400d80352e2a0a3408c83cf0c4204bcb7f975f2aa6082c12381ed07424e9430e84d709ce52aa097c01b079e00d4b8a838d24720a341fc86211c2a01b40ac81ed2fb608c465d922b01f216442d692710daa0ed48d2958904ba04bc27e87771fae404405790bf24c60194bcf860d0b3633342d092830c4904be12a812e84bb0a34a3c826f25d2409a12ac06525d2409c137954684634c5c14682650462409c99b96a905ea48920acc01b079e00d4b8a838d24720a341fc86211c2a01b408c861d03b2095408a81cf13ee1c8438884bf076a177c0ac860b1262167c2da981c84ab0f3cb8a907f197609a413289b5266d01b600d80352e2a0a341e786211e76097403681ed04834e4c07586a480db188400d8119006a3cec12e82ab079e0fe4b8a806d04aa0ab415782b1048248aa158c28d069d090627e81cf03b24bfcb8a899505920902157c6210036046401a8f3b04ba0aac12a83cf07f201b4146954701d24322156c6210036046401a8f3b04ba0aac12a81cf0c3a5c541fc828d079e60741a8929884ab073c30e92ff2e2a0fe414683cf0732092c188937f0e2e1ca415a849525ce09549d296870a860bb42cf844b0b8d0aaeb8a83f9079e41fc65d869d2342524414681ed1f8e5a249c9425d9e76006c01a971507f20a3408c83cf0c423ef491c9553071a091c12e81ed272603ac9ab90270e2e0ac487d8dc71f7509761e7828d07f2385497f971506d218740ec81cf274a0bd43ee8255235a167c2cc981d089612342d085b5090e19345ae8c5926b61ce47a58f4d1e8a20645b042558b3a48acac69486848f0e341e7828d2aa63ef41fc907f1976422c34e826505ea444c32641b98c4222a2036c28d28f201b20acc38d051a0f3c3ca95892a8a409c76f82650b3a48aa036c28d1dd62d9a031c74921f500d60dc80350232006c0318159023e188400d8119006a06e40318159048e01b428c82aa80db00d4310801b023206e40318159048e0ab427e92ff079e07b430380eb29620174157841d07620ff41fb958104ba52fc12a8c1900d90abe031801b079e06e43108119006a05640f68607296201749c9802f048e) (ReplayFast.packedGroup 6 0x55dc3258b6f07e617948eb87e711321e6401a83d321760feca939631013204ba44cc7cb071e212a097c3d3237a0fec850812f28a11e662f28187015200040e895770922192c307862912b222fc5b783f31cb21ce48eb87e70b42149c3cc81e30d8d1e6672794650baa174c5dc8930892300040e885270152061c2f2849109fa13fc2838a0315d6078c0ee957707a62ddc9878def0fce1ce43c287830d724a4ca2e87bb03121edc3cc8e05075e211420e449183a2000429380a9030e17944998491113207644aa8001281a00d49148719006e4a9c35c95772f2a18841f98def0e7225bc04c852d1abe414c7a28e4504be2eba4b7d2a710021ae47449817005a024a44cc001030e02a429381d1126600d4079862b12b222fc3108898892300040c380a90a4e074449980350c56256445f849103b24a9c51f8aa10d7218ac4ab8f790c42491439c852d0f0924ce0f18933160a078c3158959117e17941f98def0e721b1c7429465107e3b0a499caa12aee183c249940915222a5c5458d5d1441124e249862a83a302a40e886f389fe2b820e8c0a903a21b540c38e3700020e9c2938e510bca188449995cf0e061bcc4afc1d914951bce079852d0de524ce1d38e5103c6179435dc60f0d7618a236aca910b522a720e8c0010a4e02a40c381d109fa13fc2838a911406078c57581dd0bca188430783f30c4e37bc4ac8739117e1e0c3c287210e1a3b0c2e397c30d2e5afc07c927516e24cc459141d180021b54054862103c6074236ac0a900021b5429348998a5a24cc379c9251b451b563108ec30b8e394431586bb92b222fc363464b95d6168c58645278152061ca5786f084631aec3c240a9830e000444c8507015216f4b4e852713a902a644c850713aa00040f18001030e22644af969d160a13f41e980a90c0216d4430870d2f86112c35d87850e72172c2cd8191213e292a054c0010bca061c44c84fd2d3a2c14325860f07a660343138959117e12441f9963b1bde1f9c39c87850f061b5435d870d2526150476184a512de08c41fb9029015244f40a44231b01a188437982310732090a4b7d29105dd1b1e516933114f9192e1e98e511d0a1c84c0687830f0e1ce495b86bb0d8e37bc3b087e107c2192a4afc50711d707744ea4527aaee1b44293834b23c61c6495b860d2caa34ec22048998002226447581d9152a17944ea87031495255608f86711b9523ae44c8035030e03cc47585e50c1e18a44ac88bf006a24cc53e9273145924ce4f2933113e123ae4758d90924b02ec05e8b3091d72cd44f480c513e52326152947f099922a65a9933117f522660c386f1105b149c75d46f18bca112454a43a7a21a2b9c2d28ae2830f000492f861b2e1a061c18cc6210b8e60347614187830e0004b8786090c4207b41d3861b07fa21cc40390350d325c3492f83d30a4e0c621d3c61b07fa21cc40390350d320e9c03192932f810e9e30d83fd10e6201c81a86992e1a497c1e9831985c2438432186f12cbe1f841da831906360c54760418788aa061a1a0c341074d1b2e282850713b5061e000970f0c12186c1fe8873206a1a64b86904724be061c2828aff145a2c040a8868f98ca2aaa0c3c0010c365c3492f980d0002411c9d6861b07fa21cc3f3970f0c1240d4b86925f07a61884315895b1116061c0ee85310eee597ca36879b06d220b458041878386186c1fe88731ce63cf40ee85870b062f047fa8e191e465224347818712de053470046718d96284a120c3db0481120e338974e80a7014c2414879a0561b82218c71d0861217649296a4906f331c4d14329865250f2415c3d510551f9620687e490470fdcbb6481587722d12405c3e716f91f761ee8fee8e8f50243a347bd890a5e1a09cc05902711e5e419968e8cbb0ffcb3240298cba00a235ec3bd29fd1a961e5967685870dac161463f877a523a306c6e92d35165e1f392d289071a3431f435587962d0217ac02722a5098e1e3967c84973dc48e4400195da092c27f8ae100022bb200dc5e700350546b57879680370efc7b1400195a20bd412580010bca141c27e969d152a292c58189d506aa18441df8a7d003616f43688151160a4c94ab794110dea1e6c3c08739248a3eb44dc83691916213451680df07b62f820a8c7fd108e213c823879b06d24d6455f401b877e184454a83e5160220a4b6996951efe3de45558afb1ed2064400d8b05264a5c745d6401b8b6a14ec5808a950c3616642cb881119d23fc455f8a6507360dcc9d5400185ea18840f8800104962b442de84fd2d3a1a94306400195a2092c17a8483193e179428384552d3a2a545258b01160a184489c860907be006c53e83bb050a12f41889097122e246448e980d2ee63de448688f1120223acbd08f6925ae4914b0781511556040c1638823103e066413190a514ca226436a808f000234b200dc3df0e42037c932801b1c660ae415d8aab233e44fc14883b9011e311435e479787b219f494885d510ba1c64949968505dd120e2f2824b15a21884b4e8a951496120c2238a7d2f4e0eec35ed80d212d1a961a986a485eb2bb417a824b0a0e2b4435e803513ea28441aa89f08d7b0bd41258ad103ae1af23c9c3bf27c91af654a8b03145a0f941df8c8b27bd1ade645891885eb092c28389d505ea092c56881d70c1b5a7454a84470e420d2a17ac5e50496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c1e5867903420d8453a412d825a2c141e9947104e20fe40f186110bca1b1c45e88bf1efe3de4aa1895922c60ecc14a862703926032096cb05025a24ba1a0cb0300aa410438383c9134e45bc1a0859d301924de2f286291eee25649b38a36925f22645438a85125e078c50f492f87f218441e5867903423dfc53a94e725ae542c80288a1870229ca44cc1e3145a54245814493aaee0f4c24941bb8376549a41ec74f298920d6a0681ec892707b4a38860924524a9cbfa97930e321dec40084930a5920b60dd90a08fbb0e840f647b987d252a23dbcbd316862e5a0b8cf791efe539ca6a819102e11dde1ff906c83930fe4be187770e9e204c1b382dd032207223bbd04f2f8608f4119839884631d3c118472d87b6037c7d7872d07b60a3406f8ede8e6b0a348fc417f82fe05e408681110029030e06190bc891f0ffc1ed848f1ef6043412e472787be0ffc17583b50526436c304823d04765754948803b277e1c6486646039f5a174e37a96bc891f0ffc1ed828d01be28148148edf1959121e7bc93230fce491439c8f7f29ce064496b80f929aa0ffc2ce950b047608bcaa19295073a0eb49df8ba9019a07042ea85d31262167c2e3848f090e05222cec3ff0c063dfc7bc954329aa0eb4149823b1ffa16740e046f1870a45d217ed54307523ed212bc4070c36495c3a9970b10e6201c3aa828d07ba095cb2c97392aa1095e20393d5080e0a34393916d1eea036c109825684e30f4ca3883f9051a3a1471e87dd0e421bc43dc827105f91bc639093688dab0e248dc467987961794a0d456595fe2c0c51683cb068d0d0653e8b031f66458a167c341059d149e99880c5293113fe46292728927112c41a859a87431824b87434b8a2232dc629401987925a52000caed00020064054c50713a90006000834b015204b614d81e302590d2e00c850707420d2c54a4431889636621a5c34b2d3a00621a5c01901520004218834b0893497c582434b800202a40ee8b0307e6000405480190862078c307800124be006427f84fd015211242d0834b09262c945c08c8b1906478a1a5cbed0da20d2c39a8dc28927497c27e8ae10da2478c1a58dc30e7255ac22595e7213d112630784ff0bca189c6f789590e72322c8f18b4688632c0c0f1812d089207740f184ff0a4e60345828ae10c3640d482380630862124a293ca4b0bca18443138959191628b2224c1e303ba2c045258a2d07e6183c4328c8b1372232c43591c929ce4b5c8b187e7032240141bf8aaa87f72a142d28a7e874300d44e34019952a006405480010742076401a89d50bca1c0c5b9924f17190e8600c8035015204b653e8055945a3244581401980321e640004019800202a400c84490032000402a925f0de1015600c80a900020e8409681e300aa0f342f286110c5225647c28b0320820fec53e40558152179402a43fb87f6056451643fb8c360e3441e903480ab184402a8628825b411c1d04019905a00040548019025a0fea224ca9f03c61794308862912b23e142b28a2087f70fec0ee8a3e87f7497c55085e50c2218a44ac89571efe0fd48eb94e70fce064422485a116de24c454f86a507f51126308862912b2497c54f8ec30b6e41441e6838f116a0ebc8f483fb83c628821b0c3f7071242841d591b8825b000400c85e506c204b21d0c5e508910d8692f87990b421edc582412d80021e640008019025a18ac4ac925f015217941b083cd071e078c4af83f1069203e431589572df63b0c75d8e8d1fe216dc0a394e31d5a579469b8c6b08ba3a7a1b0c00103c600643158ec30b6e19e2096c0190002201405481dd07120fdc31589591f0a1794ac1841d07560d840c895d10eed0066000801912de00042f283fb00321b5445083a70a76168405481c30c22149c314819112ae25647c288990c360ff481a812d10e647b40318ebb237e1de41d083cd083a0e34ade8d0b2b850e860f18b0309260e82450c5a1208e077471b88830f6f183c1f991d70c520d243f3895701f23dfcb7d94e7018f401caf34019803200041fd80a9018d05160a28eba8eef294c8208a3c89270f3c38e946d0732083436482b905fb05143c340c78c56256445f85e5018e255430d903503c6018c75d81450eee4de436340c78c5601564ac8f8516062c047e68aaa803318ac4ac8f85117e000405485e51c4e078c00c8b37153e124c96a930525a2132c8128e9e80330774713862b12b23e142f287b7208e0ce458283f10bca0d2408080f90c56255cae8861112b23e147bc81252c765bec9228ebb058a051c0a28b03200e34dc6c890411d5a006402a892f126e228417e80c692df0774441495f963e28e47c2904102b22a224aac62b1267255c44ccf7922c5220e52885a9148d1ede5bc8b8d1f9a2e2a3ccc1dd14950bf63158959117e255c1e5945f2cb624340a6878b05fa220a1d0d041074249445ed43fb87f63aea293c5270b52291c64d8aba8a4f294464d8ac689233ad4b618dbe87f718842954393811205220e8ca1f2ee22a1a0c3ca8320822c5a097c6fd0e022a1a054c0010152149c0e895770922168409784fd09fe141c4e881870726078c1a6439387a61f2c9859409116a0e3c1d79310869b1edc0c48df4830f1b4c1c987872e5e0d34427412f815200040e8957709222dbc2f2879913a21c0c4af800103a212442d081870152) (ReplayFast.packedGroup 6 0x20141ff83d7070a1974175945d0de239fc86d864d033e4dbca5094cd002a0cbc14983288497092c5974271815e00ea000c00115d9061e7d389a71efe539c80292d6819f5b2c4ac40a99a3618aa02ac5930b0a211a000c0cf01520004067818700aa27542e78afe80ab061c0678621000214c401a805513aa2b4405e81d901e6368a0c3c0cf06c100060008c6f0bca061c140818704e2033c01a85e50c42271c53a8a892eba0f8c5cf895912c61fb445f8891150a05d498996bb143e295c53986d3281a2a1c5f985a10b7a14b43c9418795a2061c02a4271819e17940008c4704e20d84140d75b160909c602a92ad01f2000462380cf006a09c44e78add14ee5d7405e928284e301540008c47030f033c01a81d904e1033e06784fd00aa000420281132922068c0ce81d703ba4ab456886f3157e28b41f181872b4a29f20c3c28d2432061c81640cf850201540eb81dd019e099e5688a7d15fe0746beb8a2c819f000402a840502264ab40ee81d7292206440ce81a304ce3bb414680cf080a044ca4881a3255a40b47cf921d0ea607741f5839703a10a0602a8001080a044ca4881a3033a075c0ee92ad262a0644133c5e515a2099c138c5e50d762c12133c28d1ff2486481682d90e723e7c11095ff156e4a94565425787c65d220e8d70b1dce3b8c1068147050106560d2819483934ab40d2882305a20d720ddc20f050106561c39084830f023c0a44145877656941d1852680ab292c0a2862100aa07c2097cad910422a1202ac1bb028a015431087dd24be179436586110c52257444688ad12b23e1449e88f1006a061c097904703920d847bb91f313be2b2405e8c9b032a064c15284cf099a04dca4584b5005621fa0e4cb1b16862a120a2c05503760514b4e81c90bca1844314896311222b444108a7c819b033401d41c980aa000412b800100aa06ec0a286212b1a1d4c39681ee828b497c000969d080e186c30885e5028a18a40e4895912ba256c823903507425c347ed88bf111a222c43987390ea604b41b488a90fce43ec0e8838d06b21bd43b686af143a3c2c52b41d183a23c2c51791eb1445074650f8a7514e6241453f41c98bca18a44ac8f8503a10516000969d079e0a34ac6875321f6051476f41bb800231bc02a412d950a4cc451a40558c4207240f881c900aa18442f28001025a2b7458c8505265a56b44ac896301f23e14448862510422c7c544951b051a2b2cb5d8ab7169228e406f8f9f262629ba096c0552d3a01540dd896311220fd40e4812d14fa52a4568412d80aa06ec4ab8f7926461f9c92287391efe4b5c07c94e70322258c44881c90bca0004310828d201e3fe41d783a9025a09c416a82c901be1cd47d782672cb214ac22585bd0b350b562a092c885932b445168abf29c64aca096c0011ef2403c991812d059244e4304873524ca48a4a3a8c1e839301540e486cb160a01540e48035000218442f286210c5225642988f8505aa0f4c1a088352a5246f47228a7d155607dc5324341800201540e480350bca1844314895712ba22347bc8aff22c629f4580925b0e0247cc53242d58e66061c0978f4683932c14b4e81bb12ae3de499187e700020fe4aa1828d075a0ecc4ae888d12b23e1445f862105aa0d04abb86d5230e078c45a841d02e207242de8845266214ac5148a33143a1ac47a2434187f2550c1468f791efe4b5ca73812503c64c8c2f282c106824cc45198a350e021fb48f98a2524b628721a0d3230fce06441588a1f06fe29cca3e963d02d2058c85e42d587f2550c146861103a3061c0f1893703a106ee30885e52d3a18a202ac05525fa01540dd8b050002188416a834109fa07bc953874f0d721e121a0c2d506a600043a383f50c22179431086291cb20d244b1873901f2224416e91e303de4a9cbca86b9046608fc35187851c6a441462a8acd295229e216acb0305aa29f482083c9134e2b441a093e3157d0b560008271160613f42f2828d090e44e406f8a050e6a1bd4ab58267134e55bc56842679efe3de4aa194d505aa052413397250b7a05c2243c48f22710d0600083f52a160da45688b031b2a29f2138c5e507ea1844314895712c622444ac8f8523ae3964581922715a106ee58282710002015430885e50c4206ec1a08f79090e458a1a0c91712ae189c5808ad1301a54ccbd08aaa84e32c14000827105360d02138ca7d00aa000430881bb091e2c0c5808ad123962afa0ddc055227104b61fa86110c52255c4b1889112b23e148eb8e590592489c58d87ed15910156000862107f201540968c8f105a06ec24980350c2209c401a86110bca000433c80a90c523ddc4ab8ab515920f040d04679938e2a1c5398a752eba0f140d08956825b2c143108055000204b40f680a924520d841fa86f507a651c430885e50c5239641a4895712b21ce407c8f7911e20b748b1822f0702275405e8a65195e2aaa1b0c03514f904b601a8611025a09c64f08b1f1512141c7bb412d806a0004308812d01523ddc581412d87ea17944e38a87150a141cbae91d712ae25643f68f8514ea3f34450950a80ab00041fc812d191e078c02a874706a60f4cabd9187237a06241388a39156e2a24586966b14dd09c61fc81e3191e07243638a2d157e22f41e381a08393287c5398a7f14ea0f0ca74950080ab2c1400081e3113201541fc8611150e)) (q (ReplayFast.packedGroup 6 0x2bea0bac3dd0bf6218438a885f0cda1d7c1d8861702ea24e466d966121d20624a39886f0d3a1a4434d88171d3e39947698df51d923ab432a85b108b625ac76193cd1d1905d62fd91fd03d60f74430885f0cda1d7c1f083b12f06487c30b81750836413c0fa947307365cc41a88141068d0d461cd8d911d3e131475d8147068f090c53241f587ba17ec43087150ebe0ec442f92911f3e082409d814117764b64350924a82eb1e6c5478a21153a2a341de945906e62464b7b8901015e0ad40fa954b15160c9474640ef95fa05d458180ef06a22bcc53d86ff03d2274c966834686a305d4077873306a22c0a109c92504250d461a88a831922079c51943518dfa079c0f480f31b56084c05e94fb143d084e4e080c5138d03be58181e9042603bc0f08a48868f079c51540ef83ce274c5798a2b01de2be4a84942d152503be0e189d301de3e2c5494213868e2bfa106c213041a0e621a3cb0303d214c41a88b0303d2079c1cf8347144250b44e04347a9f60d1a1cfc565147228844e084d101fe1ce41cf4565a9f627521a8cb0303d20d44298c40d03c2253ca7d89c286a32c0c1fc828d06a2550c4d3953f1306542437e81e92e2a079c4e08a230a120e3c1c68a3523e6415a1a8c1c303d22c0c0f380ef13c253ec51c40ef83ce5c5414683f9079e13444c788bb0ea61d541a887950c9a3b7c0779545276644421a3c6130dfa0f2cbb893ed068e269c4d880c11efe223ca7392d70c46517a295c0ff0b9105d65818afd02ea2bb212bc14d131105d62958ad102ea095c29885648d770f94b48467986f22a2a32fc7a706f218fa2b2c1df149514c62f8817507ce14c4ba49691150514c61f387ff0be20efc0f28531162a28cc71d8ab105d6159448c8f8523aa5b14583456587aa0efc209948106d229a48f782092dbd095e2958ad102ea2bfc2f883bf247e26c44d9888f1122242c12b85650c4b077c51f456583be290c1f194fd29520dc48438a3d14760f5410481e5204e4ebc50d425793662244b26417595da2bfc1df923f136226cc4478891121614c412b86250aca28fc4e4817503b62882312c3bf247e26c444786251386271c99881db138118961df923f1362223c0ba8961143e15a60ed8a3c8acb1ffc4ea828d077e48fc4d9889123ca105c39c95492e7a1f9212bc257077e48fc4d8888f0dfa17c40ed920b07c627340ba8a2484af095c521453187ce5d22296c7fd25b114ae295852d16262b7457c8b19163e5d241f381db14a914b65818ad10a6214ac5798b0f03ca276c29681db149d14b658b8ad71f021bda295c52b16262b7457c8a3916322c7cbb894fb1366278444881df2c9a2952295c52b0a5a159457b8adb146e2c441f483bd27fa277cad28a870ad2173e0ef8a528ad30fa43098f73153e403cb8d45658aca14c43128ace8a6314c457645658aca2b545678a272ee232444d38a770ad2077c52245699ef2403c9238a8e8acb0fa42988af1145617d4b288a7b0aca077c5244565877e184c7b98a93201e245cb26452d8a562bcc56b8b0f14660fa429693fd13b514b629681df149d14b63098b1714663244541852d1f2a159454d452d94662c5c19c8ab11946061cb628b1511962014a7381912e7514ae576852b15ba2b2c58c8257163d14ae295852d0ad22b6c4ef8a3707d24ff22b4c6250a631bf42f883e9241514b656b89db162e28cc56283e92f6e258405d969715362a0c9f68b5b06d60a3437a961b156114ae295852d03be2c42296c52d0a5614c40ef8a308a6314c40ef8ac28a6315a4bb889b3112214c437e93ed015e3244959890b03be2a045de8fd5153114c6298856983be2b52298d6bb134914b629581df161d14ae29585310a5a15a456e8a3913c2202c9fe456987ea15a456d89df27fa28da2b4c569158a2734a7d8a248ad3173c2b48625939e53ec51345cf95ae276c51980bb067d14b62968531949e291452a8a1b14a61bf41f485ce8a5b14b42988ac51596289455c8ac90dfa0fd42e7c5f3241514c60928531162e2c7c56d8a370c260ef419f8f73015e03140608a9f150e0a347cf8a6d06e2165ca878193217914c62f883ed0a622b74bba8b188a63173c57f452d8a5a2afc5818531161e15a456a45318a62173e56885698be20efc9f186248a632b5c5198ab119460dacbbe452d95ba28e458c8b1f10164e3c714452b95e22bcc57b8acf15f228ac55e8a490bea0d241e583e90c2629ec7b993e323962a4cab7941115ea1bd43cd852b155245b498480af14c60dc42b4452baa7a0dacbbe8aee860f197c18345278bce55ba282c3e90c1e412a267c3852fbd01f6022807c896b4efc0e04493875a10721d1c40107b60a341d141ad835a25121d2d3e91011066e1d2819a891f0f543e5930b2b221c54b3344879f0a22fc40743a584120e920cdc3d526a20a3c20182eb27d2066c19a87c50fb24fbc404874d26c9066e0c1817b0336042c7fa43a587aa4d44147840305d64fa410982111012066c9b28bcf1fe90a8e1dc81f705460e9418443a3874640a438e9225266a50d21d1c28d08020f6c7d780d304ba0ed416c811714bd0d7611788672b310d66042814886a71c9c1ce434987d20d041df93e3068657c496a4341922e52a2197c3bf07d2183c5d691cf105224647bc8f852f56583a194c50b0c550b562f3965085930fa41f38b868503) (q (ReplayFast.packedGroup 6 0x1c5486085c519b65e540ed966110be19b431880872b0202ac25691312f7a166a055c69b089e1a8c97482dc810f0a342fd92c707ba218438a90c10b8a598466d979503b624e440b81e5284202ac25680873022004c25f85df02ae08da055c233051a508434d844f05ba1644c08407d80fa026e0ba8a9480fb07941ee85fb10c2217c03e9795227e38cc046897500e618c475d407d82da16e40b6809b051a0f742fd88610e2a217c03e81b52b020ad47cf900d0026055c0de84bf0bbe0e5c1f58631044901f62fd8cb907ba17ec4308e3312ea0acc06980e5051a079442f866d0c622424b2c87e10eee02ac1cd832d075e4e64656947917de01f2055c3dd0bf62184719897510be18c4484965905661c54361823320de09ea04dc28d07ba17ec430871510be19b482795570f8216fc055807b0c7218342ec856f036a560415a954901360fac11240ab8b7e0f742fd885f0f82218438a9557051a19b43188269036a156cac085df046612fc05597c905b909a61ee88610e2a555c827854508aa0a3414d8e330ade0acc29f96a9047e3a7c20d8e3107fe109ca3c945084b73154530416d83ca05b210fce9f1d8637d4134854b043e2b8c22c8eac82db14bc0b68ae0837b0a341ff965282bb160454a408d8a122752002c0ef07ba17ec430871510be000c0028cdb258e02340ae88170cda03bc2fd825b08723f4c8cd85c521825ca40908a9508fe16047548ec71a6206f4717425b81de24e42fd82c32e52171412d42c381de24e40c488170c6e14bc86082379bea3a7c76185b11d9105760f585fb258e59841ee893910c21c5442f866d051a1014ab18405051a18646568115039e12fc2ef815d05ee200c11e85bb0b361a6c7e0408d8bf60f7466d886110be19b40ef808d046e10e47e990af0882149400582c2846f02342fd9661073e0d1c2e2823700f50d1e1ee8cdb1272096a16dca2715a605ac552425b869a05b62808eba811b17ec963966107ba336c49c88610e2a217c336828d28e602340b6866d0b8a430403d860d20d604f435182dc82db05b411bc141068d05b61ee8cdb03122184134979302d902361ee85fb10be1e6c31b8525028e04fca8d808d0d0e080634d900705b9023655d8acd15c628a4b558aa6800b03bc001800480ff2c741be8a6e80f712c434a84a880e32a3c54e837d14b1001603d807100fe05d45478aa107d2001203fc1eb080218641ee85fb10c21c5442f866d051a3e54ab190290fc25c641789659022a073c9d2823d097e0b6c2aa80730b961a4434d972906c614bc1ce808d095901c603d83dd0bf6218442f866d053601fc20d82f9209e08dc12d8e9f198a44fca398fd3233642bc220845521fa34dc7188d91002e0e6c12680710401096e2f5825b1d1a5bac6fa854b1d8618dc75d8509098a273cb1a89c084b705d412d423795a628bc4eb8c1327f905d609085ae80ff07ac30c83dd0bf6218438a885f0cda0a34202956321ce596465681150b5a12fc2ef815d20fa0bdca1b904f062a51cc03e97290b723a3475d850117d501f631b852f1cba112c256407b87ba17ec430885f00fe05d403d807d046e0d441b483dd0bf6217c1a796c925190d3e1ee88610e2a1d64aab8ecf0b020d3a1a8c3dd0bf6218438a85fb10be44fc7468df506a214c494685610c7259cc2d7cecf0b031cfc58245318eb2555c767919b0e7e423c71842378cda18c4292932908721604039407d80fe05d403d83dd0bf62184298839d049a08dc03e434f951e28845508a8b152e17ccb8f407d824a0a6c74f8ebb068e140409d81410566372c69b807d1c6108de0ba807b073a17ec31b86310a4a051c09f8121069e08dc2b2d24b15290d3e1ee88610e2a217cb2c89090b0212fc1a7800f2496114c3438a9086a32a3c33c8a9c80f7077c1ee85fb10c2217c336829b05f2413c2b28327064a37d4718802706a2049474f863b11b6226c1cf8ebb068e140409d81411b9634dc022807a8acb19b42989473227e466c87e4531873e05b6092829b1d3e3a3475d83470a0205b21cfc6370a4a051c0908e9f1a6e3b3c7618473181105d61ee85fb10c2217c336828d07fe3e54a8d90e7027e5b243f0407f883605d40ef83dd0bf6218442f866d209e01fc1a8ccc528e63f4c85784410a4a0a3c161c1490012048a03fc3dd0bf6217c430904f03be05d4205807f2dd60c54ab1914905860d1e74f8d91098a3aea161c6370a4a051c134cb891d8501fe1ee85fb00fe218212dc269151d05d620d828d07ba17ec430871510be19b4827929128e605d403f42259db2365c2628ee680ff3a7c03f8e8c82eb0a341cd83251f3e08cc09d814117760b7203fc125053601fc75d8501098a36440b6c13b02820acc6e58d371c62011412d407f8c6e14940a38ec317d611cc69b4005951e27249fe8a20800703bc1ee85fb10c21c5442f866d23fa1d7cbc1921f0c2e05d40f280031272336cb3090e92f2a25b4437869d0d362a54555807f000a2b4203fc817138629345219087048a36e46dd8dc91b6a36f4bc9841f044a16bc6e0400593aa2afc1228daf03220b0a001c3dd0bf61d7c1d883af243e106c1ee886110be0be482794752f2a0ad40da832d073609340d5829b1d3e38c46fa802b25da236446d88b3113605b4001814b000a053420f96a900fe384402d8d3683eb2b445168abf2d56) (ReplayFast.packedGroup 6 0x30f431f96f72eee1bd43ce80c112320aec45f82832dce040e476814f05d2155c0b940fda80603c437a8369187903c61048f9f02ee321487e40c587d24ef205ac5f307d25bdc06080b52566382448b8f7f1ef2040a05ec0b101e2077c2948a3f07ca031405e40f181620f9c07880bd8be214a475d920b1b221bd426180db017a1e1c74f86c9087903c61f380b10a5203162f88ebb098e482a058d203160502ae57e8003015602c457640bd8a4626ea058cad1018a02c405e8a872d622a241f480f1138d02f609580b194fa031405882b301fa24e40ed922924ca4a9c37a87190f3600dc10f86b907d2063c10980bd148204b451d421f8e9e1ae4119883d270209ec08dc11b22a9084e35c818f017a0fa4309821314ca04b455542138e9e1ae4119883d180609ec07c91b4831f0fa41dd89cb1386063c207836906ee4d2c4e2418f8776245c48c8f7f11e2240496b80f9107a27141bb81f7061502c606296b10162063c54489c7150e0fa4078c0f105821bdc2b4418f816204ae06296b102560fa4a5489191f0a4104581412b93c2258458f40b1816229f2078d3fd143d02c606280fd0bf603140ed92290e3202c44e180bd1b2206d407885230c6e44bc710821e81e3185431c8ebb0b72140c52340b1818a0acc914870d0dea063c1098b01017a0eec4108d91122e246407881b521ea3dfc7bc88f1127a37d469b94e725ae4c8c05894f1029a04ac02287e90fd60a2446442139042245c7bf8f7929aa08bc11982f70835063e1dd89dd031e27141be8e8d2dae0d4c1cd418f831e245ca998b2f13960d7c4e6418f9efe3de499194d50fda08bc4e6412d995e0ddc4788e68818b5ac429481df018a2b3c53d8af914920b2409686150b7618e42ea8212825b5ac457c81df1492184c56782c915ea04b457b91cb157a18540c78aef0a7616cc109d32f0681063e98395b12936269a096cacf2d622be457a83bb03be292429485fb03ca28ac30a96c90c722bbc2dc812d117a245ca808b2f133a2aa455e837d06be298a096caf51efe3de4a7392d729aa4914991819101f21ce43f687830f0a2af438c8697031e1b7a062cad114fa079415983e9025a5d2c0ef80c4825b07940ef85fb2db217ec15983e903be14a41388a51146a04b445e8f7f29ce4b5c0c880f9054e4cac1b482130fc9063e41e83ff045e499c8db874b07660eb40c7836684e30fa40ef82712b4a286a138c5fb07d214a43098271054e03e4aed92d684e30fa41dd81df0a520b14998932b117a0de413842c5944654cc1bc891b1f5a222c30a96c90e7218e451787850b421eac73e40c587d228dc5299331018a4cac19f88bd06d2542c56442b3ad622c12153c3d910be21843ea87c3266a4a4c3c2869705b90a96a998a5084e30da41f5950b1481084ea8e83ea81572bf400182a515da2a54568821301560acc1388a89138e3e042b440ab8156076c53e821313aa292c05e8b0324521bd472588ef1efe4df4582421395da084c1538a8f14e225844e442a7854e2b42159ca7d0e0e49ac51642a7854e084e5688a95056603dc3a6874903b6084c5ea8a7d058a2c0c4be8cca858b0b1458182f78bf619f2162c3e5145a2aac995837916010b0e3a697d8856707ac58197a722a10a9e1388a7c854b2bf40ef8afd15da079415282b3151e29c41538a208567111c56842a787ce5692152ca45147a286cb498a3e84e317c435d4269858a0d0a11bc36b05ce1042077cfad091626e2001cafd01de000c57f823704d2254c09081e9046e09a44a981e1023e275454a82450b023792134cbd924aa19b41e985fb03d20fe414697152ac6439c0f081e7062a32b49d985910236566c5cc42678e7e2a5211bc1e703d203cc046812f93a629eca778a2a811b079c0f480fc800703bc0018aff011a04bc5678a8f14ee40e43808a2707be08dca51875f148a0f840f289cf0a1202f42954237959e2a3c81c8a27050a2b740ed8a450f5207944e7412f825e2bb20e8c1df143504be53e81d1011a04ba0dec1e5026f047c6e5813394b62752097c70103ca27549ff8a94811b2b440468aec81fb03cc1098d9081870dac512408d84ce03f40f283df2f062c1491492650f8e1cc437286f503b629f41f483bb2952245c48c88f1127a292c7bc8f7f12720b04a73932303221f9c0468aab13aa030c05e8abf195e3e8c53240c39ef24c8c92286851efe539c96b804d0fde064c1a18287119202f406140fd837a08dc57681e503b60b040978a89163a29544f087010776208428480bd12322474478893d115a223415384cd026604dc3b991f30ede0a2407e86a8825f076c5258a7d025e0fa438094a9122e24647bf8f7911e2539c96b92452646064407c87390fce1fb455f83ff155e548411d95432a164a54141839d04e253c2097c12f150a277448b8919123a1c0428480bd1efe3de4478893d115a22343b982a5099a04dca7393230cfe195c23a825f113a439211bc26715d908962f995f4837b2bb4bc183df04cd05d61ce87e51d19040ea7392d72646053408187ed000d05b61be81db1475055e0ef8a5081cb077c52a40d383b6292a055c9d52f6e28b2001c00315fd026e3f687b48007000c576408795b228d49fe89dc80fb10f400580092c45001677f8f3708e63562001c0ef000a000c03e816d03ca023475d809b051a17ec96383dd10c2)))) (q (q (ReplayFast.packedGroup 6 0x146c0a441518c3a54b2097c7d7297d04b614a8fc282570f64a5a410389ea13dc21a84bb002903f607e87130e4a31c4b4287c32f7103f6302961126aa32243ea87552e2103ce3e990ac800f059400340d391f6424205ad5db039502c620395250162452c1d580b526be590c32640b58f76398a058c6470eaa1bea01bc3df0c1248bc01b40abad5a0542046d40b02e1021e1e583c9143d01fe1e283cb144501c643a887325ba15ec950400380062bf4038807f03c2021c52596b103ce2c1451695090161021e57681e1240607a4043844903ce0232043c1e903c2480c0f38087011b292c5818a2d152a224c4ea408783c2292c9018b03145a275404383cb079e518c45e888f1efe23dc5828a9509a259bc3a480ff07e22afc39c81c721f60b3c38e820d27b1021e8238b0480ff01c457e81e703d203cc0978071011a2bf2038cafd000602ac0388ad115da01fc159808707d2034c4ea93fd1459021e15982c10dee02c203fc07f03be02c42f882b314960794294812d010e02d41b480bb01fa0f540ac89192bdd03f607e8371203103f652e8377154502ee5128371143902d630983bf255e3eb448b87391a1216ec3fb8170810f0efc0ab83ff010e403c1b489a72ade1bd43c18739266a427c0c887f8810f403ca26407f80fe02c415983e9016a02ec04380fd020605ca043ca5103b6021a081c0bb00fe02c415980b507d217c407e8103145a0744b4b410387d20e8c0b695b12bb25d0409540fd938627140ed837d138230f4b7b865f0dea02bc8b689ca817701fc05882b3016a0fa4146810301fa05cc5288ac703b628d405d969727da0b5c37a961a82e70fa40b981db157e0dccb4b8a2c82e7066c52140fd87d250545258aab03b628b432f8b00816b0b0437b407f851a5ac4901852903be07940b9807f07d205dc5288a1b0cbe290407e8a3b06fa02d20bbd2032d62077c0f2817300fe0efc2f885290c2605dc0fa839b031e08445358ac727c60dc419f86bd2ade132c263977d23363b52108d1cb016a0df452e41f5a01e245cbbb81d19f2a1f920bbc61307d20a34aa6818f01fa0facbbb891705fa246207ec0fd18fe586a03fcb1d14aa28e41f3865f156e0f540bb8fb5282a246403f977682e72c7c58d8a53146e05cc1f483bd2a9a403c536891706fa104a095c79b0255066e2f883e913860dcc9ac95b12d2e1e6c3d3812b1435063e51a91cb144905de58e8a3915963ed4b704173963e2c6c51b809b159101c60388aec82af1b1438e878680e301c456840c187963e6a038cafd00e22a544ea97b7018228b2096cd1d18061bd439c817282572904bbc8a4c82070efc1f489dd1386076c4e0865f13960f5410492d112322cbc95989cd06d24ab417595f901e103961b88ac68183076c08f82451b9501c657e80030156480c0f280710182039408186250a52173c09681d08207079429492030c26055c0818a9f14422964546837102ed040e9018103025605d653683711591055e30981e50a52480c0ba8a9f144229640bb836906ee2a2c1ea84cf02ae26e4a30878282ef0efc1f48603187905d6294812b0161055e17593e707aa1c4440181752a22055a0bac2eb27ce1c444018d09257e1dd41b1912d1cbe213ca1b85c506c9055e1758156825717c4992956f0dea1e0c39c88272489040e9018b030c2617c41df93250c0655ba072c0c100e20794294810301ca05d438e92f71495040e060807103ca14a40818b05025605d616187830f0e1d2436290e90c9a46ac1d783a90762544415b89e704221efc17796070baa0cc44228cbe82570b0c51680b10e3a1c4491290e925b2517409541578f7e0bbc90b94eb2c0d040e3ff8b04818301c40f285291a3a1b4c60186f50e72055c1f4810302ea17c41df956f134e26cc7bc889110d2104c3f38369018105d690185ce8207300c39c8d1d0dea040c2f881739c7e55ba081cd1d0e221c7460186d3240628dc0818ac902e62ad42dd956b2d92211cb7a8b0a82071b4c081415780e214a468e87110e3a300c36981e52406055c0ba810302e605dc07287110e3a0b0c97b90e9244a290c520908723560b9c1d78fc52a2229320bbca3925ee286a0bacb1f25ee294a0abc0710a523474388871d18061b4c0f280b1017a040c0b9812b82564e3c0ab41738da60e449ed914d2675055e1f386f5187904ae388871d0c2e0b0c87490b3244a0ebca888aab15f61ebc0fa41038716200c060c5bb109d02f60f28a2c80e307942949203017a040c03885cf02ae07940e880b506fa077c51d40b587d24acc61e96f712321bd405784c725a203041ce915f1dc101c60958b010be20fa471d8a2d016a01c454596f7015e030205ac61323960efc2f89325018a215cb73879b02c202d41b4837d0fca571452e412b953e2c6c51b8a6d06fa02d2081c12b02ae480c09585cf03ca074431281e524060f940ba8103015e0894b7b88c706fa01fc1b989b3147629740cd8fb882070f940ba93c301820df403f8373147629748d680f70e922022060c3d50cbe0efcad88c3d0c7e5bdc20986f50f3a030448c82bb117e0af414196e70672040a095c12b160104b648586b71d7504ae90181e516060f9c516812b015e5bdc1be8a6482570efc0ba812b057a2464597948114b904ae9e183d506720bac095807f2136100c1d2412b8be238ec1df83e72b62) (ReplayFast.packedGroup 6 0x443a035ca95014a03bc0eb8a2d0002041c095815f020e043c07183d5235a03dc34c806a821f041c823810702be03dc2f4861f08120f941708b03186256c4087415f85d2205c08383e500020bdc290815f157e03dc3a691ad100e4aac3f38521077a0dcc4d086a70f0d05ce1b98b032b622bea0afc5a105de6032083c10703ae2c141668a2c820f00040b981070e42069cafd81d707b2038c3028fa90a42478490a84f72806067ca3b83b10bba057a0b9c001020e14840eb871f145a041ca72860507b22c140b9860f07ca09ec40b85a507f60c445604107820e075c5168b050bd20cbc1654107820e0b9400041078002075c5168b330a420f9409281c3082a24647c282890c1e0af467281070ba6149a144c3e5082a247c48a88172d9a09ec1648b0d1c6e042e62e8b1e81df029407780010256000414b8289021646b407b869901c60bdc40393ad092a500c206839b158e4ea4535410b9606179c30f83e50ffa39e417e8aff1216482c48f86f5122a042c5708afb0b460ca214bc289052d0b866ba84b905c10a5e0eb829707ca0cfc2f3832c867f075c51b432d9466594450f430b8a3631b214bc5e907ca2c0c53e965115fd043e1858cd0821739e43fe851b0b7a5a1c0858ff50346036427a842f253a12ec7d8829709ee10c43ad410b8a36043c08580d921d90c2eb288a7e85fb35d4be285b71982449487b428980020a2458042f788124ab46e6941d1022069440e838313290bbe30f8d75097612e429d8cc32d0a5e94660968703064082144c52125ee1b140a2c71b0f0d03be05280ef028a0004302872b1fc905160a282891472503458e428985122be4b498a888513362458e414585120bbc0eb860f16a605147b942ef85120b3630783bd1ee62bfa144c2cd0512075c5aa42cd8c1e0b34177871f29ca0f94c06827a85df2a14b498af4859b362416640ef960a029407782e983ae28b2172c3d505ab1c8c29091e105220ace5cd87610d221e1a077c001014a0acc581860f077a3dcc1f280ef15fd0b3e2ff8f9081df0ef430783d517361ce40778df28597183c1de8f73162d0ace05281d7014a28b459982cb05660af46008f7315050ace1f282cf05662c62167c4bd122e3de40a7d29f15fd041e2f483e5050a12f45d58917123223dc0a788bf212257d404e8021020d0b2e16582cd94fa5a4c57642cb8a4229f425e8b05059317a448c88bf2bea02bc48f891507ca2eac0b0860f2d062c0c2d095d924160d543cd86f524122bea083c2cb020e0b320a7c14f1219029654a80a515550b162f3832e84df0f94137860f13c109be137904a814b00d405242b7a8065c1a0a2c3bb1661029615b80a5028a5914bd0969f301a29f4305862a856f02940a296452f4202ac15b82c38bc62bea15bc2b714f90af63078c00856f12f448f8915301a0ab698d8b04851f2ffc9458b56814b0514b228035014a0f5c1f2840d0c42000430e86071606179c1df890b2dd237a448b8919123e1bd43cd88f1122a0a3cc06862b09fa0adc6438cd7055a2fda15bc60707ae338c5fe82ad88120a1448682e5076a0a6427b80af036a494a147c53b276255649b140a5806a0004052980d1fb22c0a052c61d07ca1034310853b276202949b195590f3637a46708c7d06222ffa11ac28504c5051654a82b7028a1d8c14782ad139608d44e986cb0bca2e844f08409091d0ab614782b7055a10242478aaa855b0adc14783dd028a0ab455b926d1926178c37a903715590ab6582926d1926178437a8fe4851f0adc0a2840d0c420ab414789e1138e183c1dd8f72851f0af41478ab6857b1f2c1ec80011dda218c37a8c9316090ade0a282b7153e2a2c15e803514e10af6be88aa10bce5944adc83e306d2507454642b7806a29f425e89191f0a314c58142b3963e0b5454442a787762a1a147c5110c1e49b44c38f730bc61bd41db83bb206e2f72122c7d1296d0516122814515622c5c144cd8900010516581828913965034a048d89261627044e389d30dea0512144c28915160f9400092ff1d1629cc49f8a22851310343108e2c84f717a4b914245848a27f4555424595fe2afc7768245152909c630783e3077e179c90694fd26b23eb432c89170dce3de4b07878b0fe21d12122c3e3048a0da41b88b05006a37a47ec879b0b4209c452b890b0da6245c4268f791af909c61b484bd122e3de4b0787e7109509161f183bf0bce4834a7e86f5122e247c7bc8915160a183c43686290e7213f43c142258a42038c39196792df9087e14d8ecd246e55f2109c5212b39084665793c7036108361f385f52ca1082627a8f4308665e3a0e8c1d103eb07d460b800483eb11ac23b84791a8d07566ac91dd08ca35320e8d62d1aad071e01e843c82af022c04280148247074430281c72dfa0824395852122d60f748f0828f01c63ebc7d4856b2fe6462c091815683a35c240f741c7ab4607ba0afd56302be0a3c94e415f82be042c0ea419fa33e413415b82b90762067a0d3c0db26d5067e09d81d483370ec4148970a831f0ef47b9417780120612083c04f1102041a0b9d351255a04ec08994a4819b069c0cf80cc82e3181438f885b0f764fe41d495252d5e43a4a41864c82db1c7cb5793f92f7e0ea43a688710d261df20b2d28d0752485427a90c310e50566302871f0a425494bc5885a820703640814157811e)) (q (ReplayFast.packedGroup 6 0x5924091819b8bce2c0a091c61127ae232c7c280012c9200d431087032b5214342d081230a76534c8878cb527f62fb2080c06b152a275400096490336306401a861127ae040438188cf11a2517427e88f9137a067c39c826e833f03fc1f8924521222a220cdc0012c9200d4308862124be186c81a80630336067c1ca8261138e0ca41e48a0f2d2a282a0cfcc1902036034ad44071857a18840f6807102024e8c60c82ab033e2782155d69f0e050406090811f00021884080818129a621742998ddb1e9203fc15542bd8c4207b4bd080011b1201c415e85e319a2282ca168cd6857b60341f895a924ea19c41559066848b534c18d94be80e3000431081ed0c0e186c1fe82450a7635d49b1818109b601c47fb42458002186cb45925f02030af42f383f102020914c0692748203179c08089d4865356a44ef42bd87e218441a881cd1efe255c66a96cd16350a9e72f89972742531a144c2bd164d09be3c187850d724aaa132c0010b4256d4194888284af28f45298a4d051229520cdc5ff0fb210cc7f68123830207b208cc3cd068d037e2f481188157314c5b6401b80360002050c6110796179c3138257069e256201dc3d5006a478407193c30335006e19f80df0076048c9d18ad11b120d4c2608763152a006c57d8265024a306405583f10c22168c58183bf14fa2c1425e960b2bb2245c48f96e90a2a151c7bf890f0df225040e680a111f90996581974313a9048e9d1832b006902ae308862712c6224425e8c011fb22ffa00dd3a328ba36243fe979d04ca02acb0b85a10e921934362939706d2306430883f100360a9c7b1403b95a20d4c06f8a9500d600ec091826e86a303fc508426f84de0d4216ac3d505aa00d21a8c0cd160a2c041978b0284df18841eb834b04de0b541a8412380d62a5406f835315a200ec310835506a214ec2ff834b019a0d942d08a2d14fa12f458180c1123103362f385e9146d02ae066803480771884055904f04de00ec0918371301a0d921b8c5e906cf178c51743658c221394313426f806a6034308826f0bc6282c9dd83bb17ed09bead4826e86ab00d4066913886a701ac525433f80d644e2132d45d0ffa5e74b0b874904ca19343628846865703841eb8e390a421c8c8f093c3020e0ae414893610b7a1b4419597bd10990c7e28c94bf08561f1493f831e819b186c1eb8e3901c21484664872323c25bf48b593c310565a141d8832b0a7a4fbc3a6887680770f64a4e80ab0c0a1c7c29094c30246038471c918b242a13dc18d85dd097612e46e2803b1912102c2268813019a167a06fc0df15fd09166138a0c81bf037c54a806b15a200045258d89048a2c0c72a8b04848b0f94122833f006a038c57d861106a62c0c485835514590d4e30883e50c0e2c0c48583111f4237a4b74891909fa151c37a84b311fd0cfe60c8a7d2ca22c0a15ecb2118a62ca215bc34b03dd091630d87fd2a6a5f1429d85b7048a33042ca9003202a30ea080c5110e0503262f483f10c220aa493a8627009a04044ac8f851f2e032206fc06b152a0cfc89c8a4b057a037c9b182b715a20fc4308980d1832412c1df8b02856f0f5c0008e3901be0ada15eca4b057a0d4c0008e5306a30fc4308980d06a2247c48a96c72b7e335215ec3530c2200047298ca9284e0af21a9cad12f420fc4308980d06a2247c48a95bf15f50d46a548a7c856f1cac15b434f917e001a14ec3e7077e18442f396c722de36346f78959142e1c147c2910b0f425b3a12bc6110bce45bc313895712b20d0c45f829d260902ce0e68021809a095c0d74007878e58a405981af0042001a1a6c15702910d2e72981f0868f0e34a36433f80d64bf2196c3d927f10ca62ff842b0a7652fc93f8cc30f8a0c7e955977a8623179c975406b80d62a52144c3c90511069e2f481a685fb3c347a88e490d023c9a17bc5bd1b9d01ae0358aaa84c716f493d41a78a221062035c06b04c6069a177cb5316a22cc45ab8b3d16aa2cb43d291c118a50b960a394de82e30b945438a3702e22c5a172c29705ca0bbc3d28c6327965a82177ca7f26862c1a172ca1f069628ca14bcb15150a4d0c51a41a7834e0a5c01a80010c3e5a2c0ec97e101ee46b417292dd2d3e1bbc6ba8b03160228b46318afa85cb0b948d680f70e925a141e6861f08120a6420e42e5afc246b407b87492d0a1c6c1708318853317fc6ba853b0fb210cc14c831f0ae90b8628c97c0859b28cc9448a8285972d44164d28917ed0af631389591f0a0a8656d8ad314ee476456c429780d62b42147cca1194a5cfc5f242898c1e5a520d3c1a700d62b440ec8a2c834f069c035826383ba2b420d3c00100d6069c582860f04c61c7cb248d8929ca27fca139289006a2f92131cb0509820a2401a8a7d13aa0a141e385a107e6183c3b185e9251602e494384ff117a230c28682631ef223cc4358df305421f9c342878d0e82196c43d89790e124f2c40d8ad116022b841c791ae85130fcc3b185e91bde58ec3a08743006a275430785e90c4e25647c288bf03564a2414783cb10ae1e2c30785e90c4e25647c28def079645bc7ee8856834f17a4582819fad3e2e8457f41718a2237ac945415f886a10ccbe6412ba35a181429081712a5e05b438f878f17c61f82087c75b0d361652035c06b1555041e07187232bda5bf2077c4d51ae90296176817b02b6) (q (ReplayFast.packedGroup 6 0x6c089804503ba1014a5c814907660c4c62a82988627457480096e2854f0be400d82ef0226101415382f921e2006a153c0450f9e0be400d82ef02261014153884f2f7a0a5416c42a785f2006c20282ef022606740d180d9052e55a402287cf1b12168417c801b297203dc1d982e5054e052459684fd0c5625648f48a6c85df0be400d84050c4252340f942ed9aca3d5c77489691ced0b564f6970513dd0b4e68596308557142c5df429994522b34575903b14c25d5455d426f807a0cd2122c14702820914909426994522b3481d8aea848b03740a3829882e31014a4881a3033a164c0b8842f095908c6499862682f7146411892ab05c2445a0b8d38d205904be6c089d4822f01740484115878e17a40d740518a66217479e404580a20be400d8045079a18840ee861d000204bc2ff947127a6389c0b88115022e073c0bd82ed01324e940c18261086a3fb43ec87c5064a4cd402082450f0a40548499298848b135c2aa41718bfe18742029491048a068c04c902d052635d4ab48183086a3fb43ec87c5064a4cd402082dd09ae159c3c2412f80a2011400082f90036076498a8e27301a59245ae89330559011602881dd000200d402883cd05f2006c202862103b204bc0b88045022a045c13485ff02f621749e9809904de49048d6815f0ea60b4cb4283b5293e1f641898fec84df0be400d8115022e05ec37085ff0c423d140e782ed274a060c13084351fda1684829879b169629843578ae482bf14ec2ff8cab0972057a064cbb516562ecc7cb8b90808b05c430e84c100a20f3417c801b080a5244064824527a60264370885d1aea357c7a28ddb09760114ab4801704c210d42c3858518aa3c147a68f230caa109434590328193014409781d9006a0322134c1d901936034b4f80c882e304bc02881d9006a0be400d862109fa09a408a81170a6605c40bdc5b529a609840bd4269825e01441e681d905f2006c31082690a66091629d8405292206740d1861d0b6a0914a5f82611986436c3e2864d2712310a134c03509fa05c6c0680c98c5625647c2817113be03244eb808723a9072625d9568825f04bc0e9417b82f60052097c2f9003601440e497970c4213f4299812f301a2552041ca1d035e0f1c52b405180020be400d826900a2148404142018a420f6438f949d0faa1f0c99a964305ba1e0434b92908107044c2029491255a068c0ce80d9052e0524ab48089006200bc1cd90fd20590146134826f04020144041422d8226101414683d5263e038c9bf8c4e81ef1bb4a67408385f2006c0898125080a070c160861d0002524495681a3033a036414b9569057a03dc13082ab07260e6c04185931fc204141d38ee5089610bc0ab8e5f226a13d2082cde11b4e3d5c73b833d013a013c34688e10459020e1cd8083020a0e9c5f58ee88557146c18c40f785f2006c00080d9057a0a5c310858501ee0e4c15542bd851a0f5495d42ab81b204142e38d750bfe040c0c184350972533c7f64105885e055c27a94bd095503de2d080010c4213f40a3851b0b8e17fc0c184351fda01043cd8325041e1b8462a8b4b17d23a32028c2f9003609a40898ff5235a164c07b8753080a0b0400085870b1a5a140d1819d0982193c66180d9052e55a400b8437042a01441d3851b02ae12a2028d1ad1fea161c09281c32f3637846d38f0d1c92014404e8105114a3f8c21289b718c21a1a14cc03309e508061ec82f9003609a408984050002524430281a3033a413c7f280d910be1c4c94882972ad208042d083a70a36022c217807a840310140898001292206740d180d9052e55a431092ad038608041c9839b053230dc7744299800206740d180d90c42171c04581488403146c2e38de11b4e02746f0867b024a0b040a3851b09c208046b286871e4e011445392c0852f0a4c7d8426f83ae09a617c801b0c420004131c10f03e5098629d94e08247337c2888a12821f101483193cf274a536cab440dfad3e18a2064cb1b052e2772038c3d72f3100ee64082ee80372a5400d8353000201c40f180c90a4200ecb24810f0246037c5818a2d160231740cfc5a915c1048e2ff853b071e1f442db913b05aa416c42886d322b9037e3088b030bce189c4ab80df12b1043e00096490c22043cc06838f28ba098c137864b0e7249145818a2d13022bea087c37107e2184493a862712ae25645818b05145a043c6d983cb04d22afa06fcf791606043c8b1403b80020f341fe925f0c3640d4a36803b00c61c6c17082990631032654a81e30192037c0cf85a10bce0004130853b0bfe28b409180c1137109863088a2d15f62604091419f8bce18440cf410f879a0fdc1758381237247a45ac40df8002078c08780df16063624bc6980c81bf078c06f410f81be2c0c2d080011b12043cc068a2d137214ec3eb85e9117e443c0b081af078e29f206fc26119ba339406f8b5684c3413c3088371033f189c4ab8f790247053c582410f80023624c06812f029e38da064c00103c6049492f861b0246067c06485a1021e6032064caff019228b2087c53b0bfe5ea429d861b19865a140879182824729f40cf800124be186cb4581230c222bfc5168ff318ba2b82080c5e70c2204020cfc0010c365a2c5814123960629f45ae8611301a040631389591f0a314c57f407180362a54035807100d62a5408089d50002) (ReplayFast.packedGroup 6 0x11409e8141028e46cca19829500ce306c0898eba80cf0504a18805d0c82025c39782e4808b00ec29d82f90036188401780511ca607bc9e9808b0dc20fe41e6841d0bfe0114aca861b0ea621cc87d87d90866330c2ba8583064606e2022c2f90036022c01d80510c4200bc72981ef27a61b84bdd83f9079a10748278045027e019c0418eba808b0be400d808b0076014429d8621005e394c0f793d32f760fe41e6841d0bfe02940228ec2814b1b8482785ff09fa052406e80830376086c33b86752b8d020eb8097130305011629d86e1209e00bc17c801b0c56255c4ac88bf1f0a02947f080c9001201140dd821b0cee19d41918fec808b00bc17c801b16d2020c02240c99fc21b8417c801b205a09243208083037645749d095c881071b8482797010192020c62a81610ac24574a0940a58c56255c7bc82dd01b21ce4b12970116d249143db818281170be400d80510c4200bc01d8e5303de0fe41e680a5083900ee17c801b00a202b4017862100765eec045403b85f2006c02880ad0c4200bc01d808b83de0f5c71c93bf0222038418c80858a360d6201dc2f900364f4c02883f901a2565407e861b021e1d4c43990fb100e00ec2d083a71dca146c216808528823e0c27a81411afe3f84a2840858a36129c0e98fe1028246cc60d403b86320be400d83f901a2186c43987e72b2a1d4c87d805103c603f45ae810f079a10741b493d3005e146c21680851fc24e14a188149095602bc35381f3117e0724308862712b6222c4178b5d007658a45fe408581a20be400d83f92b2a1d4c87d842d00a2146c30d88730fce078c07e8b5d079a10741b493d3005e021435394410f2e3e0c0f984f5117e04ec16c941302c206bc01d408581a20be400d83f92b2a1d4c87d842d00a2146c30d8873100e078c07e8b5d021e4f4c1e680ad005e074c0a0808b010a46cc27a93991836533c51d8b2d066a18440b086271fbe06ba068d80d00a2078c0178371169a184411840ad8526043425d80d10159085628d9048835f2d74a2f81af078e2a1a0e4cf85117e072414441f392b2266c313882f1edd074eb008583096107269828a5283072f345d28bca821f1d54406918282030fb456540ab8c5a1d5a052d4bf064e534a028c621005e01440f681810c42534c0874051b01a188417c801b014a00bc0f881ed080e0f3420e80510742181c9e9861b015621cc761857b1956074c303917d0942135ca3d81ba815700bc16a862b12b23e140558b9302022f0a055cb6b01562d92052c02f0c4207c4713980d2d3e2552028c6210b8e0142022d54314dd00be00082f90036011401787d1014a17fc21a81831fd906e662a81bb14c1068e2f485e514550676a7b895882a310ac28d84a682270aac530410f8a66217475d40a58fa2101430e85b7014a4e940e48d74811318040a8404184661b0413f402f805e0002018c837037100be02282f9003601040d1802f0da60e44044402f8346075c020852105f2006c0899699008a101410a822b005e0e140f9943307660eb40ce809729da043c19a402f805e025ca7695cb28f100be06e8031005e0b9419990fd0e361efc656422b842a068c17c801b011605d210ac1a30082148417c801b0226052406e8174841f118c79241f38f9e1efc42093350f09068e17c801b008a323c310826282e317549034041808a3bb402289fd0081043e0a091b280830be400d810f0081019e0dd80d905a20c7202ac28d04810106033804500820be400d8621071e07cc1c88113080a5244a5c8567052a4b0cba9404180820be400d8621008a019c1c781f30346211c0898391102e101417c945d292205d402a880129720d6c1d983ad2282067410a843702e2036416982fc83470104310804500ce0e3c0d181f283773b241158d368347168417c801b045a044c0228391071e0da4202949102ea01542de94b907660eb40ce81a322ba09ba0d1cc5504d106760188e2281b334dcac28ec880830be400d8621008a019c1c781f3045a3624202884306420c9c192831521b6533c31081f302262d742029491034606740ba80d905ca01040a4842f09fa3b0cb1b864b1666582a033c2f90036043c17c801b00ce4f4c31081f30376011436686c10dae0be400d81131b122d749e9840528ba52440d1819d02ea450406c820f0726471427e8739052e18ac7618959107e22fc1998161053257fc7b58a3885332b6ca2f8a26852f58dcaff864a8377019c17c801b0c424f4c0f98089811205d608984052922068c0ce956901b20a5a044c0890375019e03382f9021e006a082c2dd05b21a448a0406785f2006c3108067045a53040f9406785f2006c20282ef0226019ca488113080a068c0ce80d9052e55a481683b3075a53aa07bc8510b0e2122033c2f900360bbc0898405292205d403382f900360b042028045102e0bbc0898175106620fc08282f9003601140898d89080a068c0ce80d9052e55a407b96310a360d3207bc113080a03dc1728242820b070ca48810500cf019c26f4105824a04140a082ec82eb0be400d82ef02261014a4880451b120bbc153835b109e16843cd81dd16ba0a641db82ad12b23e140ba8857146d0a660228d8905f2006c17782a700ce092432394cf033a03642028113052e55a4172835b109e16f47f0829882eb3e3456d8b1f02ea40ea14cc5a105f2))))) (q (q (q (ReplayFast.packedGroup 6 0x51403197ff0732060c38d87870cd213d405781b1117e256431381410486570a0e0d099042e0702111d2732a02301a109c8bf28f903fe5648a9f146e084c54340d3ad0203fc1f880d284371d4c3e6901b1095084e1e1928b050a471c45e420b8a22141c5c24145a482000403185210d920512100c16b15f507fe39287132d0907f6173836d118106861e785210342478407187232dfa4c0c14892150f0e1074bac819c83eb290c51d8a3f03ea0d4c51e81f7147507d61118e1e83e728b458283e9137e053c54a41d386f2105a0e4c0e30e560f747d741bba8562b120dcc3b9207d06be0038aaa810f25644b188910372021c56e8a39035e2c7a043c815145a2b440438b028373258c4488959102a2a3c5108aa1010e2a7a0d7c3e50786256449089628343082c112419d8a421c8c159419b86d20cc20c3d5311f1e4942081c5ff0205041e290810683071c6c170412b865a04aa0b3c5a103e904fe1128212825f04bc00140db81b60af209dd5610005006e17c801a822b17b46434027804e0c1a089cc772c790446a7c818681f71ac47e4407bac8210ac28d807b0db612c205bc3ad239901367bf85112cf6419c17994e725ae1fa43f5873b009a03ec0cc88b910fa264405b81fc821f0f4cb99952520621c4c35f82f6821b362c75f41098c220674313410183ee38aa07ec7ab0a72059c91640dd8c225cfc381962a814b0f040fb80a48167183c05940d186ee0a8a063c3df24521c4caab40bf8f5e5762059c3e91ec502961b6954a814318441de8f7307ce17a45d5841502d2058c48b89190062589a045c9571efe539c4ac88bf0bd20454b1480bf011500661fa801881170534018cf7f0061021ea7a8c8c810b540445f89590b4a17342a8408385ce4172038c79b2729019e7bf80b280ab0eec84b40519ef24c8c026834303261fbc1438109114a12dc43e89910ba210840ff85470cc500ee99194e729aa1f9c0634031a9ce42f496b402f8c2239ba010c4f118424452003c001005e001c17c801b00620f5414680e3015a3e7c15d8edf0e2e00843039393048256049df811128ba5ef401d84948043188401080d0805f00040108621000e0be400d8031005e44e49a680710631008600382f9003600bc3108021000100c6017862103e2001c1ea82f900360a3401783f929824dfc18e82b500624ce4a6b4031806200bc31081f1000e0be400d802f0c42008201dc849047e5fc2010c3d5051a0fe4a6093d300aa07b4071911a800f001c00040199bde4c3c93a89130551001e01d801905f2006c00384070ea24e7c97c87fb25564d5487486c50efd001e01d80191b12188401782f90036323c010834b000e1684a2e853b1986019c58280cd14962c0c0288ad080cf4cd417583850cba4d04955914122fd01465168abf069229f2010c007003200bc17c801b0c420144033864b004200ec17c801b0032323c0038621005e014403396370502029404185a315f5020e3b182c1157657bc13894e3122d019e647807103e1014617c801b01fa0062010c0191b122c0a003c0190c4200bc17c801b191e0adc01d80191b12306417c801b191e205c017939b000e0a04010805100ce0c4456e40678c22189c4ac8f85008a2b441df85272d9e285c06e405194aa3f64522402194a62a1c56d8b1f15920eec50b931a800f3064010808700a218440038add07ce412a003cc190c22189c4ab8f7f000e539c96b8a7715a6289c02680a080a3021c52a8505148900865298adb000e2c7a00cc0510032168401d82f9003614ec0418cc3004238dc3a8861b110e201c406968522821c3a010c03b0032168402880830c42413c01780210696033458085a9159a0cbc574402180760be400d8c6f160200bc01d801900ce16a417c801b07f20f34028904f0bfe168429d80831c6e2ba453c83c900422aec175835f07025f3c2ae94a7090e28a2010c5e70a8a0be400d8021034228a44d381812789020e29d8cc30bfe0c7a038c0ad00e203849df811101090146c06801880430f2c3f681a121463df445e8020803300ec17c801b18de188400c802f056e029400c904f0336020c582401980760be400d8c6f00a2306401782f90036188408086110c4e255c4ac8f7f1ef23e1400c94e725ae4c8c0c880f90fce043c150800700e2536c9df808b021a2c2458d829d1509043660c928f0219001e60c86110c4e255c7bf94e725ae01341fa8959117e2ccc7b18a1706d2542c003410f80a200bc0808611003230640414019963a2c7c5448019161904365648ac1003229d2080c25714a1020e308862712ae3de47bf94e7264606443f3837f1265001e5128ac1000e29d2028c03b05f2006cb24802f0c4201440388083005e1884bd640518076592402840fd991e014206ec6591b1a37bc342910881a300bc0f7408b87fe08ec40e4083815a080408893be80cf220c28c82648077022c04180a500760be400d8281008a2bfc0338083160629f42f3965115a103261fa8100814b00bc525408b805e18840f7808385f2006c647803a80cf00eca0682f9003600bc01d913907b22f1a028c02f227100ee01d8000808b0f9c1f68ab88077014401782f90036188401d85ff1ca607bc9e9808b0dc201142d095c304c214ec2ae81bb22d2306a022c2f90036188401780510076394c0f793d301161b84bdd83f9209e) (ReplayFast.packedGroup 6 0x183c60c808707720fa41bc832f1ec61694585408795b6509c4448ad280e3078c03f8b1f163a2b74b6981d714a901ae0d783df003601fc4ea8001015a078c71c81d7005e020c035817f1ffa031c5688b010772006c11f837929b23eb2035c08300fe075c01781e315a22c041f481832a61006e54a80830c1e006c03580c5010e034c0928a2d0bd24fc49368aed15fe5924581953d15f60d8411a9289250e36dc9e586f50b4213f40388ae081a7021c475801a819b28dca808b0a810f031404183f30c1e006c03582f9010e2b4451680f30bd24fc47b6827b2c2a2eac5768a7d0b4214340b082010e46319c5704087818a020c00d806b00fe2b4400080cd10a6179c19780872636168406989d502062c0453e853b255208dc55f4103803601ac03f85e70c1e214c043862909fa07cc07187231e8612e40ce40cd803601ac04180c515a200040698a2d0bd2033498d8b030c1e0ee47b98aff2c962c0494d819e81a7006c035808315a2034c57d83f302d62eaa069c0c5145903361dc83f32079031600d81d90106031409283f30c1e006c03582f901a62b441dc80f3019a245c48c8f791f0a21ac3f3810315f6044458185e710ae2164157832f0f361bd427e850d1602170c5704111803601fc310926922c618746ba929b255a069425d811d00ca4a62081d2210289034e04180c5024a183c00d806b15a204bc57685e5037102fe05f8afa818b006c0eb89d48037292c54a80c50106034c00d8001155654f457d85ff0222317458086a50b6e26e44659323248a539c96b87e70e72064407c859b200e492a069c083018a04dc2f388530c22006c0008a2d1556078c0708607078a2b44992909701e6215c42c922101a61684290879b0dea2beca4a863d1e8648540bc84330972040cbde8cc0818b006c0958083022603142f4800116062aacb24964b25360f0c5688b0115c216a484b40c58256020c089801b00022c0c57d8aab2c9254041e180c515a1044e0d085e90036000457f814f15562e8428589b915c222fc08941a18036053c5558afb290a5402095c12b1459057e03f8a388257020c09b812b000205167458b028257006c06f861101e72bfca1c8aaa81bf078c56840d396022aac9288b02819f01fc2f485e316bd03361dc90ea81072c1403fc1af01063bb403f40b181be27aa041c083019e075c067800100fe033405880d31496179c1f38afb0f5e4d4a058c07f016249a458140b1819e075c0798b03019e000430380e100fe0be41ef80b12296218401b8e330ff65fcc30d8c4d2c2e13bc80190df0d3a3bc42cf85bd2f2617740738245132e09f412d40f380024bfc58140cf80fe3bb406740df8a0e2e0a066c7fd0c3614ec6ba85b70b2a12e425d8cc12e6e3ff434d93771c7101fe58080df028a01fc06680d30002074c48c891f117e245409585a10c3e14ec6ba80f3097212ecb42815f26ca43dcb38869b208504ae000812b0c562bfc000850b05d22b842f4811280ff051403f80cd03ae06841bc8417123222fc63982e883432b4c0428a26819b03340a294a301bd051603f862103de034c0678a4b01be00047458aff0002068407081a709fa142c5708215097605120d3c0df000206843d9891f122a0de430883b90b2e0644070862b0b5216840008ae10c36431428d880d100e07fc10441a18c221ecc0c1c91f122a5b3457d4145a9a616d421588f502ae5fec7fe40df96022c0c92889b31122074c069c07f15a1033e03f92fc819b01fcae04083a27201fe06f800100fe020c071828d079e0aec1fe8edf0e2e5c2a041c08324be06bc06f800103c6034c0668b0315fe142c5708b01145a31740428afa819b037c0f181dd01a6292c06686110c5225647c28b03019e494458a40df835e037c30f81452d1600020a2d25f006a275406f81d9145a2c0c0a28b0081bf037c1d090ba81bf00d492f80d301be2c0c4ea8511019e184452540cf8bce2d0c31480cf1509037e58b8a4f162a179c30892511362245406f407f80fe020e000861b2d1501fe04181dd006a01fa041c07f0106078c01a4083952a020c581801b00fe497c06680350002038c5558b0124a21e9c4d389b11efe245452580010c220fc40e586290c4e07340c884fd0a16168407c8149301a186c8f68a2d15c21214a1d408381a62bfa03fc08303b2020c069818300fe2a6c5108a71268607744e4407f8106077453e808300d6060c03f8a2d2686275203fc00700fe034c5418a33034207744ed41a1850a034c9e5928b0f4e22f458a91c70375060e041806b01a62c5c5438a9f146e060c0ee89de83070a141e081a7251603e445e8ff5238e06945644083a4be020a07fca3716360214585408381a6020c0f18a2d000e2aac8238a9507862c0453e8b0315fe2afc42a8285238e269a041c083035d034e92f80ff074203fc0f1803518de001c55580ff03c60764041d04724821ce40418a9501a6060c9288b008307269c7bf96811495034e54380d314a5020e4ef89dd138627244e389cd078a49441f8808281ff497c00380ff027f592400040ff827e077409f8a2d262a00d48238b0100d6275407f81458f4e4f2c53e413f98de04fc85d80010a42411c920814500c65ffc1cc871b173a1e1c12186692cfd04fe85d81830002068482381452ffe04fc0fa4183a17628b430880010a4217a41e190472482)) (q (ReplayFast.packedGroup 6 0x17a4313895712b222fca3e963d02d2058c018879900360b0400981250106183c04385e90c4e255c4ac88bf28fa58f40b481630062258c448911f054a2912026d11f03dd004e02680550106183c00985e90c4e25647c28089006a3f3400085ff0d4a02a44ee40898c1e277c94480a480db2b6c564836b2075004e041860f009a015400c806d0bce0f148b786270dea25647c288570f3600d4000853b0bfe02242db94952cc6423401e8185002603b400c810d143d0226307806d0bce0222054d2891509029601a8a868113189c4ac8f851f9a006451a406d803228da02ac04d00da183c02a80712aee02242f4862712ae3de418b9289006a0ac2044d5770c02029401a840d0c1e00640448a25146a068c8e49649137a4fac16640a58032591c4f1405580da01c404389d527e2183c9448a7d00360064310805515d9021e00c8a2c80db014403880350bd201fc4f080011512592461f80a880ab1cac04381ec809b00640268b5d00360154307862712b2258c45f889100da0f0ca3e963d2a0202bc0668a0722de53d49a486f5256629fc7eb82da80db0064026805500da28ba043c3ff051a0f3c7eb83b501d2035c17893a5208a0052036c01916ba183c3138959117e22240664055809a014402a88c7136601fc8dd8b1e809b0064036860f009a00d404380a50772030c05880b2814b01b4307803500320294058c5e30596591a052c00100da01343078087006a1814044c60f0c4e25644808019003628945138a1f251e0f4c51a952910be28743cd80a4809b01b4307804d010f00d400c85e90c4e256445f963d2a020b24503404d80320d9c0368001010e01c4b2480350c1e00645178a1f059a0134abd8a34809b183c313895b111625644a188f112ae3de400c801b0f5603f402688311436065450e408780322702036c00100fe01b445f89590c5601c4b24812280e30064ae0406d80a2015601a8019019e01fc11189e080a300640af4037803242ea016c90129a60c34a5f4019800e2aac016876301060064028803700360b0455f836b04e1014600d802d00320004b7f8607006e020c0038ad107f20f440288b012a4e07040364051a3be2afa00cc08300a2006401b85e7065e4f242868b01100a0154525861d034a2b8412a80be80ab1034092912080332b440ec8a4b00362b441e890a10106006401b8b0124b600043038083003649444d389ad135e3dfc7bc88e9120623cc99194d514fa2994110837a8033006c1ff802d0032020c3078051024a0a34b7f83a3027604bc314895712b2550c7c2805514a64944522958314a100de00c8b02805b0144092969f005a020c00c82af160500b602881252d3e0144041860f003200b41478037162e2a0c2f380dd010d00de02880830c1e00640168a7d2e7e2c0a016c051024a00d200cc0011d160144092969f006e00640288125000210341ef8621005a02240f8402d806e00640038001005a10341cb83eb016248a4773861d01dd00b60008e8b0036014409280012466020c00c83e9000e01c4b4f802c80e352a40388414805b006c000802d07be00dc81b87132c821f2440191450c9a08f493c8051024a020c00c83e9081a183c3108917123e3de448a886d0c561ce42d0934502f207c49d282dc806f0144092969f0032006c00092330106001c01b8a732dda2ab201bc01901060b0c9e4402d800e2aac02881252d3e006404183e90772105448f8915005a183c48b8f7924461f9c20680b10c561684b72402d810601440168511162a2e9c583402d8106183c161862880330064745800080332bfc962801900020f7c003801b005a02c4a948aab0036001c919803700db29f4abe8a64805b001c555801b01620fe4919808314962afc53e8907160100660d7800115a20764003801b00a20494919803707be020c01695772a520e24b99823d021e026441c8a67147658c42f18018805b0144288802d0106006c9198a7d000e00dc1ef806d2c82292c5808a651f961b84a5f85b529a61e6c10e816103220c3c46694e680db01442888007003648cc01b8a65301a07dc72286210202171c24f8fcb160100b600d83ff000e01440929233006e020c92d8387045e09dc13c806d00de00b4bda810501f20164809868325d2024cada84a3209102c6a028050810f0764527406b8dd218b202ac3e900360a341ed812507fe01ac0588e590e7255247e08055299208ec11e800b204e3b7c8b0406b84164f2202ac3ff04ba3f02028c9d500a2075c52540518036001c0418051010e0b045818967155501464ea81d71496275400d800100d6056457f89d50002006c05680e11c6601447fe804302fe020c04383e902c2183c0038055077652a448b89191efe3de448094e7244621b40c887e70d0a1ce439d888515562afc1b582e70686064c3f78309050e07ea02ac9d50002006c0e48a7c80a30b0c00d89d5000201ac0ac8aff0106021c1f489d500020384719816100360724035860f0982001c1608a7d077652a402a960b122e24644488f7f1ef223c448094e725ae488c43680f90d0a1cec3b38769018a2bec0288abe818b183c1f4886d0ece0d7453280d11555021e06f89d480e30ee4539406b80fe01ac4ea81e3000e01c455a8ab715660b14552407183ae2c040f180710036021c06f83b907d254cc1258187122e294c2ce8ac8810f) (q (ReplayFast.packedGroup 6 0x1ab45704007800e3392067c04f019d02a624480a880f719a403d41539272004a0a8c669038d053e0088176814b004c9308eed037a004c30d85bb029e18e4776925f014a07aa0a7c0130a5a16ec30d87fd0baa24c42ca8069224a00c4009414588d62b8209fd0c50a762ee209dc7f71b5904de2fc801282634a34229412fa04a4654096c4d31ae904ae9908012824716e400940e59a22048c0728ad882470df41ba8ab8823b078400941138a3a004a05cc4af01722b82088c41f15c1043e1eb84b4821b0e244028c15109d042e1c1921a8213076c009410582123d740828f668213042440c88251ead04267af881b1ea1041640f8f5482075b4473241018c260fd47bf8f7929ce21ac0c887e72e7503fe2948c0281fb17043e880ae80cf0efc1f48413122e184c2cb8919117e56c42fa865f00cd03ee2ea8a0881e7004c28e800281df4bfc00140ed90761662074c43d179210ea070c6150025001600284b115c1037e1299083053e235c4bd870a81bb259433990c300e612e421e40c38a42000a060c1df002502fe1de941125aa1e6c37a8ded23de05840d9882a817302e406080bf0186353a06bc2d9025a0b72069c5fb002503460f48012819f1a2487140cd9ada1d946b740ad815a28543b387691eb1031e3929762818b34543cd81610666343c686854d0605030e06084611ac1030605c80bf08ee117c6a840bf88f611e410740b983aa477423e84671e3902ce19a82eb073502c624c86e0815f212c00f8850815b3d847ad876b1e9100be2fa83e9256618fc48c879b1f0a00bc428408f8bf2023a055d4f3133902a68bd8ff50b2601a48929364814b147c00140a18b8a145cbc0408f8a3e18e2045d2550e262f6433683d3229616ecbde813081131904a5d4087a01602aa042c6ff130a3e5a041c3cf27ed01fe334866f0f0d01ee24e906480e31534103901f00a901b62a682f480030004612406b8002144a02ac0010b55014600089d8809b0004617403b8002336201bd2a10ead00d68a082de805f0d5ca82941080070004001402d805a00ba018c0012fd6000a017c407235500b63fa9258803700045fc401989c64672002c1d102ce0064002846f1e0d006623d95fc8027000457e40078e7e3372000c0071556004c00c8087005a00bc04180010b420c2c2ff801b0bd214ec06089b91196246401d801b1496447c0ee8abf2d762b42017c087005e00b60168b02803300b400c80830c1e000404385e91606275401785ff18ba1a944ac86e30c5100bea9e8afa803300b400985a1010e17a4017860f00020064c0685ff0a76338462e80c12b9e2564314850d196500660438001010a16a401a8019160631743d395cf279629e200cc01901fe275c53f97f7279500be043807f301e38dc0858000805b006c01883f907a600b400081c90c0a00bcabb91872af6107442f91bd06d21e6c00c803700aa55f4533957914b900de50e957d143d00be0098031005a0004b248087301a006c0e4807f03ba00bc0418a7d006e013444180510bd2049400d82c1011618a42858ae0809b181428d842b297e023c622806b2c8500de016801b0002072401896490026603453e860507a60fe42d09231006e1b84ae1804d00a32b942d48b14809b03ec5704037ac8202b4a6994bf00f61f040ab815302aa4e1c10e844b02a100b6018813f006200b400d83d32a5255dc01b8035237a55ec00086052062217c37a879b00320134307805100aa5a7c943405594ea295c0fe8a7e80a306244e389c5140e567a026c3c30bd201fc54489e114de02e41084037803600c41e9802d2a5200640009031006a1bd450e821f143d00b6018801b07f2004c026813f005a020cc06860f0a76000430285e90b42006c01b861d0bbe5a7c25c84bb0c52256445f963d02c238842b88435208655a49d2929d2d0e1a7c8f6402d803200d40008a1f0782057c6408a25146a0b9c8e4836f0b5226e40168a28809b00c41e980130b420004302980d2c8214ec01b81a50c3a177c86284b9036d00c600985a10036020c0188071024a00043028ad100a2056404385e900aa1f24b59853b02c215b4704803d06d605d40268ac480ab0fa41008baa80a3020c56883b900620fac64689171ef201fc8b1404d8142292a018c0710032006c310804c8027006c00980550062020c30780870bd20f0c313895700a2022430785e90c4e256445f95011f0a00040368fcd29ea40ec56982cf15b1014604385e90106183c3138957078600c402a801300360144044c08907de0b9c6f7890d0e720a0c8e28a4a811307745214051810e17a4041860f0c4e256445f963d02c254044b1889100aa004c028928f2d762b64b598ad280a3006c00081c90c1e17a4313896311222ae43dc8a748063004c0928051010e184400d82c10bd20f0c084862702d2058c4ab89590062084a028c05500261844092801b058201fc02885e907860424313816902c6256406488bf24ea0aa485e947c80ab004c092801b0582020c30780870bd2189c4ab8959117e51f4b1e816902c600c402a879900360b0409285e912ae256445f947d2c7a05a40b18031223e2914b6e8a5280ab006c1608013024a020c30780870bd2189c4ab8959117e51f4b1e816902c600c44b188910002072402a957b0036447c52287b914790156009801b05820494041860f010e) (ReplayFast.packedGroup 6 0x2ae000866b0d921b3c26890f928e209dc07881e10235029e34680aa80af015c053405380a63bf46a181851de5014e02981a502ea3c6a029cd4d02d2355a000c275039219ac33486670d9e1b341268e3100023a4475b80fb1d5e036c2c28e0d031a37c42af81cd0cd209d4367800101f6072475786cd049a19ac7188e910cce3adc06d85851c1a06346f8864f0d9219941358eb30c8213d42c181b5066e114c75c814f00a653b41c6899f2b765e8c0f7418d8a9e5caa000c00104ea19ac367801b1d85000636486cd0d9e06340e890f90b0659d431b80011d9d07462bf858322f609ac16e9721133d063613a86690d9e0632085c10b1d45014e72d849100a63ad20e6c6690c86190407d8eaf1a5205d4750845317ae464a0e4c6c903922bfa0e5c1951ad907260e58665000613f433484f50d9e07220e5c6cf01c907260a08e9f032a34da0d7c1c70ab2003e32081af001e114a0b6c01f027d02ce059839c82cb0cb40b693f92a5e1c7cb578164838307040b3817f1a9507066aa81951df506fe6b68f2f02ea3c520dec1bd1e12058c78741bd834606947a741b1a51a42da0d7c643086612fa0cdc15f1e79065e07d8e931d5e0654695418d9d3e3ab40ba8d36829300740a48185030e3d42075cf0501b7357c0ba8f22812b000c2fc80950a2e32e42dc809581b62c1400192ff14962c0c309818d012a079c27d8ad0812b000c97f8b0501b603e4581818d07b603ac0f38ad12bde275448b8f7f1ef20a34a0382b5012a53520c6c1eb2a1228b206dcb0501b6048408f81331bc905be0af8d2682c3029458241499aaa3c8c796863702c63c9a096c15d1d6904460aa8f44821734ac0ba8e9281ff06c40d7816b03423a8a078c3a921e103b616e823322960ea47ff40e5833a2752071c00302a64bfca92821914ca2aac00192ff2afa29f2064c5ff2f65027e6cf8cef02c6368203ccd4b02d23552026cd69007706846a5401d9aca35a40c18d548037038c07f917b01ca1a540648e3108a6461400480430036577400e8d251a5e33d4681802b0cc200ec67e854b029a01544a489471fc622c443e88b70852440c0b7809d013e432c0cb84c905f60c14a3e83ed118900ee00e869508a60024aee8d250cc200ac8038d19230a340c697801122f600ec0268d3501da34cc4208327031a48a439b404d9a3233d441d8fbf0ef234c416e82c7009a30b428e8111184500ee00e869508a60024aee8d250cc200ac8038d19230a340c697800f0c86199c6998549007601e40768d350b1206fca7640ed8a920d14346878b2ea2264c7f1898d13221ec4214403b9a5e34947718ced09960a7c5f88c0509f24fcc076401d8d2a114c00495dd200e46148bd81a51d2e36ec72b801d04a200ec32180f11b0e420c46a8c5e81e31a54229800f00f21624273800280f3135c25f403b9076395c6dd8fbf0ef20b7474c82c71539007600e8e971c16395c74e865b04a20d1434690d711be238c80e893b040a5d443f982f91d361e2433388410fc1006e071869508a6010c803918501fe45ec07280c90a7634dc08589312e76006c8c6856d108200ea00dd73b0a8a0ae4078801b1c62007414f8db11cc23d94707812704a201e44fd90d681e335ec6c18d8f01e235e2085c0e301fe1a542c7810b000620ec29d96631aea42d4333878f0972512c7df410b825a5872078c05521ae239c4a640e581c61a5407280fb124e03c207dc0fb0312051469240fb9a52069474840f181f60cdc07840fbad9203ec30a84eb1ccd039669b81a50006138474f40c98192039413a80e281ff34dc0c48eba81e304a40a4805081cb038c04c88170dc2000c2908ead02ee3aea071cd37030a3ab2064c8170d2a032407a91291a6e069474f40c984ea032469b40cf8d12033c37388df11ce1e7c8ad40c984d609340d28189102e38c474f8ebb1cca41a48c6917b213a1dec6c88dcb18be225c44a901d0eba420c0678eca817718546ba40aba1ae0d144cc406b925a01aa046c00307ea023417c80bb017a07a456889bf248a032411280db201e22f448b89a70156517a06dc26715fd032604683f5017a07a456889bf248a1ce432f80bb2a9a099c57f80ff160102360f28a2d0192023455583cb07ea184c08580db1f5a21b41b485771371036e00180e301b61ce41338b9b15fd036e17583d5051a036c8b683ff09060ad2064c1e915a102ee43280c9157e0f14309829b017a17d40f48ad12d764f8c1b596d5122e4b547d696c10f461eb47bf83430dce1a1414581cc811b184c1df800301c607940728abf01e228d451197470b7628cc7b98a21051a3e7c05d808d122e5dda078caab077e4f8c96a86f51f1a1e6c1ea82bb05060ecc1a188bd122e517cbbb816103350396309840d102e472c5128aa300ce0da407880e483771714b5a41b9833a05543b940538dce014a0dbc5f718a106ce0bc816b1e0506c674a8ea502d23af20d7ce9303063a3a035c45500d5069e22a8444834b11cc57041a388ea2b820d0c47115c101de03b8ae080eb01d4570419f8b4e2b820cec50f15c106562378ae0832711b4570418988f22b820c3c46915c106162338ae083071194570417f88c62b820bcc46115c105de22f8ae082eb1174570416b88b62b820b4c45915c1059e22b8ae082c711f4570415f88f62b820acc47715c1055e3558ae082ab)))) (q (q (ReplayFast.packedGroup 6 0x5160a281770326059c79541779df205e4788416b9d223a540bc8e8e82d33a840b58e90828b3d040d98f20807700ec74a8ebd034a34b2077c0ef0a76038407c85df001e10f40e38009036d03be31a8439257a10ec32092f10171033e07080f9167101e60a281e880a7014c067805300f235140b38d4e80f3014c0bf81951de900b6077802d00f1013e02788dc828b05140ac81f6828b05a40bb81451ded05a677f81691e3907de0f4818303423bca0d6c5ef035a154a0dbc0f9036e002c24041f5826e3eaa0f9c0e1028602d412341e38a76078a0f8cdd902c633da0f7c143016a325a039c0e100e507b63338025109507a60f48efd1dea05e478341e983d23c6c0b58f3683d3059c0c98f2483cf56dc87940139fce004a015c02b002506ee0dd801283cb59a400941b7836e004a0a4c1490025078e8838012817702ec00941018202004a0f0d7470025077e7f4801281fb03f400941ddad6a004a074c0e90025076eb5b801281430284009408b8116004a0ecd781002500b6016801283af5b6c00941d5931e004a0e9c2bf002507467c48012839b2f7c00941c9acba004a0e2d2030025070684a8012831f254c009417d8b66004a092c5bf002503e62fb801281df185c00940ed8a2e004a063c639002502f63188012811b17f4009403180622bfa01dc03b1d26068c695404d809a004a01dc163007500c6076808d10ca058401880a982aa2c02018c0311d91023600980bd0026030458280a901a2292c568808d041a29f2054c01303d2030452580130006147c01880ed160a063c07780a91606038c07c8a6481532b4400983f50c26000c5818a7d0f7202a448b81911efe3de492294d510d61ce480382330fce02b4063861502f903be0778b0281f3490c58040ed802616e4035408f8c5e004a035c06b002500c6009803100d7000c30a808e80a35774025d6c9002500c600980310182000c28f8051009607940f49259160a3aec0018763149628b456883bd292e3b3c48b89190ece3dfc7bc8f851d9a4b5ca6a92d501f21a5c581814301da4b2a025c013091a129402880030062147c260812524b22c147678ead1d7634dc39e804b00d5014600987630006147c34880510b72050a028c0130d22000c2fc85c50b82029404387572016577437795ea8063004c0188763031e219430b816100a100c600985b9002607a4001818f0062147c66581e5145a2b445808a9516060f94185811515f501e62038078810f004c2fc8691010d063e0098b0503ca07a40ef8a4b0c2628b454a818f15a106fe65e8012834f190421f418d83ca004a04ac095002506262dd801282eb18dc009414f802617f426a8c98828f004c05c84fd0291050e37080010db104d60bf8d2c821735b47a3817f1e5d03ee0b18ea480cb0194809406b80d6069a075c16302b234a206dcd2d1d62062475e404d809a036c45581a31ea1036e0b181a51e2501360268d64819f06240bb81451a8102d637080011f7d02ae0e080ea81530f9c05a4081a9da4402028c0790dc200042038fbf00a221ba03cd44900021b8203ac1e70025006e00d95d280df01e408540518d2243e436c40499a3238c4685824f1a46211400d8d2a800f134c01e85592bb900060e48ebb000e0124028863700021b3c32091290cd2016674f8ead02d23b0a024c1470003004c31b86cf0002401c334802b80f203ea000c0010d921b3c3668641174500a66b881a51e2d001e33486c90d9e001c01481250a6600ac8038079026900ae6908e6b034a00aa014c6c90d9e049429980070cd219041369129005200ae31b8e76805339ac0b48e6c802f33e46ef81a51ba5001e32086cf01520cdc36686c9002e267c09285330cca199c491852f0982000433586690c9e09340248ed1005206fc69f8d6f1a96345c6aa86e70056460446988db0eba07e48118007236100a671880591d5a3a7c746830102d200ac1028ec311b6559481180291be901260378075037e012478b81751e650126024864f01563b647208efb2302234c3ae808121aa3c6419c8644815701240ba8f311db6390c34486e72302234c46d875d10f6408c114800788521e8400340a98d9a1b3c3648017049a267c33286670cd619a43278e3104420b746e58ecd1d3e3b449258ecf0056033c614401781521b2400086cf002e049429986370cd23b6469f81a51dd102a600b80db0d921b3c09285330c6e088405586650cce248c00086690d9a050c8c280a92b76411c0a7818d067638720c6cc7b1bce07140c68e1c838b2deca238a4c831b31d40e28c7d022a31a20a7c1250a6656ec0a7833b18f6067c63a414f9c26069468341438d921b3c00b8669028601e603c8185034a3bea0a1c1250a6604d631b80fba3a622ac0ba8f26802f036c36486cf024a14cc31b82210156312433380010cd619a436686430c8244a407d8143002e43e49b6940f10ea08e45bf960d06f20dcc9258c0a802f1b3c33480010c6e1b340a180fb009e088433586650cce193c12682c1080e03c416c93a7002e07ac1f5813500b654720a1ce811d0605a47434135a0be050cb2e40179c624dd4a59814320be005c09a88d30eba46c411382d71d0504d610182051aee0bfca6540fb9b8236ec0b48dbc81b71b2436781250442312400081c90cd61a9c07c896d10ea1ce413b806f026a22bc4c5877115fd) (ReplayFast.packedGroup 6 0x6e0378697039a006c41c4089849a00e404b803500fe014c05c8669003e1b7405895dd01ce00f49c98089015902c601a809700fe02e401c824d02a102b60e981bf2bee05c2042c09b01c2025c09b80ad049a04ac37080c709fa0474052807500d61a9c57f809501c629f45168085160502b601a809700fe02b204bc17502460246048803500fe042a048c039049a062437080b1006a03b403f812300a500d612680c1006a021e0708090806b025c12684a5013205f40c486e1020e06c401a80870182050409e952f09ea3e0c95586970ac9025e12680c100fe02cc0be8123013207e409180bc812304dc0634035849a00d4061809101a202cc24d8096816701ac0684097831a04f4019824d00d6025c0c4817d21a2433c02e919501e202cc4cb40d1849a03041038098812303441fc80c30066093403f8099022e0244a49849b085a05ec16e805b26be035c2cd40c3818601fc12680c1006a048c25340c3849a026403f80e9006b030404380348183030c0768098810f127403d81e9013100d606c808701820b7460e869707fe00d2060c13903be176c0608fce81b3199427a889f0cca3084060c4a503b9021e99a935f010d02b605c80ed028d026e076820680ff01fc091807f01c2077203fc24d01362fd403f900701b1026e03f9007183501fe126869501c201fc335809a80ff1b7c03f86dc813743fc8039450802b093400a80e101810056126809b002a138406d919502fa019a00ac01501d61e040568afe81d7093404d90071cbe036c0e6803f12e65cb40e840db849a026c8038d0a802b401c126809b002a19dc6854015a24a002400880e1087e00546ba40c181ea01fc839406780ce036a04dc05f225501fe0c4812a80a712a4029406781d6066c6954063816a05dcb3a40458d2a050a01cc067160a026c01c81b7037a205c07981cb248207540c780630b0601fc06081190002011439b81d7028903060688130808b00e408c8aaa8073019c5828003007203040de809b208e04041968ad1149601140b98abe8203026c8238039031a06f43478a2c813703cc025403995a2026c823809b000606f440b80f3186e04040258c6f152a0f940e581bd102e03cc57d95b116063a2c0e281651f0e00e2080cabf0136072c0db85830b0a401c081409b960a019e079804b0136047456883e9037a019c4ea8101145a219457d81ff0bde07147b68a7c8137019c08081bd01e6000c5168a4b00962bec0f5964916064744a9e89a715563de4713920f157d019e079804b0006030452583f5026e040451681bd01e62bec09a80d1020e2b4453e809b2dde2afc555832d1606019c98381fd068104060c680031d162c0c0de80750212292c1fa8ad113aa3e0454a96ff14fa52a448b811502022bea103c137026906f60de8b00840b0384063420380ea28b20ffcafb16062c142f687a52bb107f699283692a162a520fdc3b1092507de079806b0a5d033e0be80ce81df001407780b883e719247cc813a82b314ec0f9815883cf00ec03786950d69078604a87170e5243ea0ecd18500dd075e3d587a719a9072e09181d70005053621180c680db05340368eaa837b078400141b1831206c419681e682273cd47a6817f1ae500e6089952f02ca00e405541af81a604d20d3c18903b103960728afe833319fc359897121ad05be0ba8f4482db352c0af8f1282d74bfc53e41679e2e3ccc0b38f4a82d31a4486e415982fa0014076817d0075005625c84bb0c9a114400a415182fa03840b6413581c2048c06340bd817a05a2098c0990155042e098816f021604d2098cf451e46061c6af410b82f205ba074c0c303ee02f60b5816703263a92005c00b004e042a039c027001601cc6a98d5b02f2359a039c07302be05fc79440739e7e061c78f402782ea002c6b68f2f030a3d4a007c0bd000f001c0a8400b801635b401381a5001d009e0e58f46801f05d47a9400b80163b140078f14804b0624070813b097249dc012864c801f19a434a800f25e210f2007c1370cd240540708009087e05f405d84d3018d002e353800f1a9204c46b181591ab6009c6b5918b19fe002c09b84d30296401c7b28d1f01c204bc2ef8e250b16429c682400b8ce65f1c21e800b0012588c03940278262358c0ac8d5b004e3d94023c58f02961a7c0238453001203a20a5c13709a61622013c1311ac605646ad86a70f16009c09b84d3200e347c070812f0bbe38942c5807d1a09009e0988d63104a1a9c8128d1322e215148038e25004e33fc0708046826305f48b8817d232a344c32b85851a0a160c7b285790312038435384ed19e2401c0118d1f1c4a435c46f901d040a0be403e8d6b21a204c203ec819038d003e00781bc808f06bc817400f82c6057c0238f3901c204bc723825f029603e429d85df09a6003c03e414ba2e2401c73a80191b4a038409b84d30bbe16242c58f651c360d1486b88e311ca429444d92b118be380c6ee803d034e0cda023c15f02ea05f42c18585232a3d9470b8e452c72401c023865704be39c41a290d711be238c80e90a5040a4ac40cc82f91bfe052c2b141bd82be1a9c0de81751e0107e60ba849b006601ec9088787006107de061816982d23ac20b7c16f1e5907a6061804a838f1e2c05341b78006038409541b39d9a3b243b28ece82ef1a440a140fb830a03ea061c0c30061)) (q (ReplayFast.packedGroup 6 0x3da00ec0e103122014427884b03da000c00e81dd1c4e043409f87910fc500c605b9528805303cc2448044802b02340874009802606240048029006202e403c80330126016c00a4031831200240148031008703fcb098006806313f4014800903120522014c0130062010c01487bd00be45940ef80028087038401881890bae031a01ecb030dfe29f2018c0090062001c009912701e614bc09b80e10b16177c26a81b315fd00c60098009031203cc018852e805300240c4803d005200c60708137018e001c026858b232100a6009852f01dd00260098043006214d4004852f00362992004c18900520022021c029007900fe00981ea807b062407980088063004c4ea8029031200241c58029000e000c01884e317de501a018c1890052038409b80c70057001c8c2802a8053004cbf440238312008602681d9000d0076001808b01c500661ef926524520064493918b0391006600980e101a60064063922907be14bc0098007029e13a42c581c92be600aa00cc01324ca48a433683df000e034c0be85850afa039c375873109aa137405595f30391004604d8002800f001c00a80111d923a7c0d081751d85001e00390ff002a05d40088058802b004400a80bd000604dc0098007002a004402f916503be176c89280c703121e1457f80e501523d1200ac00721fe004402c80070026026413a800104e6000c0088189011e005400c811d03f6012c0408ec1003a02d4b24811b01063fac7c3816705c6244200ec11d000607542cf85dd19d6077c0b48f87172a078200cc189000e004c04c827504da00a400c40158312000c0038013013209d4136801100ea005400e8027004100760478189000604dc26e85df0af600661b18c371d19005600380130212046c17189d480230044009c0390061004600880070f7a026400982751d5a3b240bc8eba8027001c019809300ba02640098011009601ec13c40138022012c8ca40118006001c019809300ba010c0088099049a45543de8175257203cc70884c109c6004c0f281cd087e259457f8ec3003200546f140198306055c6ce8e6d1c863cbc84180df11a63cc43ae92e321f100566d48f591c9a005404e802321060a7c96d88d70356228c0654013800e1ef40ba81e500f5001e0038175000e384400c86a70216004c00e8d5f0326352c353810b009646542c18d73200e114c6858d2121a201f46b8401d9c22068c0af8f050b063d3400e92ef1e9500760af81a31e0a012c8ca8e4504be401c03e8e7280270064353810b000e384433d869b0d461a7cb3a801d0346057c7828f491ce63d3400982591e96435c58286530f16206446f81990e76264200ec6a702161a7c351869b0c92357c6b78d211ae6064c3b48d4b002635c43298819033202448128d0a8027190432481890ac24a343ed843901a6004c26c9192803300646b4800703123844001801d007700e40a1401d8c921a5c34a8693003634846aa8113068a00d200cc0071c2200647a2801d21a6380400180511e4600a47a6803b0c921a5c04890a91ce500ee0c4803912a100a60c48027807202d200ec027000d006600c801d032a3a7a013c0ab0312009601c8044803b05fc0288eac8033000c0ca816d000e384408580e10096160c2bc84ed232a3d7c2758da91c9a401c0148072800f001c004c19700ce038402580c7026e18d2003ce11000e00ec0048d651ea2061c79380191eae07dc26984e109c6401c0138da71cee096486b88df203a420c72480bb039900666b281871e4e03cc035814b0a5d00260038009003203ec00e4019808e00ea00acf5d1c9a5d347034009800e00ec708803d01c2166c2cc90c50a82073492e8019004e0094be38965002a00248039125007e35a469080cd0ca2207c0cc403f82c639346d480299cf6196c14f8060804b00f401d8105004a00a201ecd7302c63d7a014c02902c635c468b8d0119e601c2014cf5d1c9a36a4703829f00e100968178015200e00940b18e7b038e3d72012cd691ae201f469040079d860094221806f01e638440c280e103de166c0f28879107620cc1268d71000e3404097974d0189009607980250052013c037803d007e37f47218e1103de166c43c8833049a01b2027c0250012405a014c0250012405c79340259d86015c02981a501c201bc8bd8cfb01e6011434a8e11004a199c42088330dba1664862824d0a8624ac6b98d3f102e013c34682f92156062c6804025834a0384079806f008a04ec40b869500d63844014854900aa251c3ae852f200e04dc012801b1a42162486b8d7280af42c4aee84d30175014e079806b0a5e03cc0378045102e45ec6ea8e111a961a5409b90071cd6038401285890276177c78c801b0a6e435c1a280a711c623943c590a51296226c01492df00aa317c4208dfb1b3606b41b181b51679014680a800900a101260ee8002806b435449a80568037026c00d401f807200c44ea401b812e01ac4ea8039049a022401a801f012e01fc00d80ad00fe00e412680350112007c03b86e103a6014c33481cd0dba1a5c0244053812e00d403f806e803700e412680890036021404b803500fe014c27081e680a7007c2cd81d300d6014cafb81eb039e04a2056c0ad00a5022603f8035012e051a00dc035012e01fc0a3824d007200d40a88039049a00d4044809700fe006c36e866900dd) (q (ReplayFast.packedGroup 5 0x70200bc125085603b4022857319d61e6c37a905880232c0c008816b0005004614d8b0300220064516801380262c0c0068a7d00ba0102009c0170026000c0238048802f000c0068017003a29f400d805e803b00dc5fb805d19a9006e00288c713662c0c1e591d5006e3e5c5fb40178026063c00b80070322006c45e8f7f29ce2c1200dc00d15f6017c53e401781da06ba006c00d0005005603f8afa802706ac007c1c3007d0036020800f01360014004800d00c601c4088400f838601ca004c817000b0024002811d15a1002658080050212000c0b08041145a0ef4a4b8919117e3e140078b0300ba29f40048aab00462994a2e801a801322fca2f94f504023174004801c801f058402083bd292e24744468919117e000c0c4815300f201bc555804b09fa00bca8086a715f61dcc37a9522801b05d40768137040a018c0264005800a2c02005c497009d0016001801703120104028804b031210340428077000a0624017800d00561384007922900164e4c01e400d80fe01ec02c4005801202340c480690b26003406a80a50b16020c00a918508a6019401780310c8201e4002807f0fc500360c4800d02b602048c280a5005e0016002807100a6016c03384b90026027c03681f100aa028c34d8056805f00240c480430b2600ba00cc0390031019607081f28027004c0324085802603840a6408381c207d2040c01320a901fe00980ce80fb00e40bb407981c2069a031c03900c501de07081ba803f06e400f4075802618ca039c03900260252038c19d003d01be07080a080db375c00f406ba80e007a033c0e109d9018601c8ffa80bf4c7400f405da686007a02dc0e109d5015e01c875680ab049c00f405381c2177a028c01700ea2b4200bc03f002e2c02026c04d008500d63f68034809f004cbc8404d8096164c03491252ce9010e0218146809703840ee80068093004c01c80e1002e05f4067853b00964ccc0ac404781c204940ee40238722008a01ec03d008100b6637802c808b0494a68404180722bfa01bc03919a100ce01c86e080630624426402f8312213a011c5f5017d00760c4802e802f03840c480170092002200bc01301c2062400e802301f2076c08e80f30062047c01980a50a76048400181dd12522bfc099815d2322005a018c0310046062410d92408063038401181db003a00c45f780338066001a018c033000e004c070802303b603cc07c853b0066033c0228031008200da022c01301c2008c00e80cf023a06a40ed80f3031201d405780fd02a21f7c42781e310020372019c0e103120122011c0e1003a0624001813703ba04740638007035224a401195dd12ca) (ReplayFast.packedGroup 3 0x18005000203b40068007033e0052003c009000203b4003800d001601040ba800f00520162006c013000203b400381cf02ea0084271806a800304dc10281230002021c001400180220024006802700fa00049b28a4a80030024000807d008201c409640018012001401d8697006609340008027004a0104038802d160a3c8c7a680351ce5004e0068a4a802301042d0800f800a01c40aa816f1ea1003600982030082000c5688005001e003400881c307ce0efcae68115123224747c2888d15f600144298017007a007a00bc00910a603b42158125002e01d40c080c900c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34828 : (runProg 6 (evenMask 217) (s34828,get4 s34828 0) p34828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h64 h76 h80 h88 h103 h107 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s34828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3033 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z904 u17 17),Z4859,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1591 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),(R (R Z7271 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3321,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1041 u88 88),(R (R Z4961 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1846,Z5690,Z1846,Z1846⟩,⟨(R u49 Z2578 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z3564,Z314,Z314⟩,⟨Z1322,(R (R (R (R Z5033 u12 12) u39 39) u76 76) u103 103),Z1322,Z1322⟩,⟨Z2042,(R (R Z6763 u64 64) u128 128),Z2042,Z2042⟩,⟨Z2750,Z7743,Z2750,Z2750⟩⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,⟨Z1440,(R (R Z5269 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u107 Z2222 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R Z2889 u88 88)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3061,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R Z4907 u12 12) u76 76),Z936,Z936⟩,⟨Z1732,(R (R Z5551 u39 39) u103 103),Z1732,Z1732⟩,⟨Z2435,Z7490,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z207 1),Z3373,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1116 u24 24),(R (R Z4978 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,(R (R Z5728 u39 39) u103 103),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3619,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1346,Z5058,Z1346,Z1346⟩,⟨Z2072,(R (R Z6817 u64 64) u128 128),Z2072,Z2072⟩,⟨Z2775,Z7773,Z2775,Z2775⟩⟩,⟨⟨Z555,Z3864,Z555,Z555⟩,⟨(R u29 Z1470 29),Z5353,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,Z7010,Z2242,Z2242⟩,Z2952⟩⟩,⟨⟨⟨Z87,Z3093,Z87,Z87⟩,⟨Z982,(R (R Z4924 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1763 u97 97),Z5601,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2506 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z265,Z3454,Z265,Z265⟩,⟨Z1148,(R (R Z4995 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1924,(R (R Z5789 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2663,(R (R Z7670 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R u80 Z390 80),Z3689,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1374,Z5138,Z1374,Z1374⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6839,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2802,Z7805,Z2802,Z2802⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4733 u12 12) u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1505 29),(R (R Z5394 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2280,(R (R Z7111 u24 24) u88 88),Z2280,Z2280⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3208 u125 125) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R (R Z4942 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1824,Z5643,Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R (R Z7573 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z288,Z3501,Z288,Z288⟩,⟨(R Z1199 u88 88),(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,(R (R Z5835 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2679,Z7707,Z2679,Z2679⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨Z1409,Z5191,Z1409,Z1409⟩,⟨Z2176,Z6863,Z2176,Z2176⟩,⟨(R Z2839 u103 103),(R (R Z7845 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4750 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨Z2329,(R (R Z7157 u64 64) u128 128),Z2329,Z2329⟩,Z2996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3038,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z4872,Z920,Z920⟩,⟨(R u93 Z1595 93),Z5499,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2365 109),(R (R Z7319 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z179,Z3331,Z179,Z179⟩,⟨(R u29 Z1051 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,Z5705,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3581,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1328,(R (R Z5039 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2046,Z6793,Z2046,Z2046⟩,⟨Z2755,Z7749,Z2755,Z2755⟩⟩,⟨⟨(R Z508 u76 76),Z3830,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1446,(R (R Z5288 u39 39) u103 103),Z1446,Z1446⟩,⟨(R u107 Z2229 107),(R (R Z6974 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3068,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z959 u17 17),(R (R Z4911 u12 12) u76 76),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1737 u33 33),(R (R Z5563 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7501 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3392,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),(R (R Z4982 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1866,Z5736,Z1866,Z1866⟩,⟨Z2633,(R (R Z7656 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨Z357,Z3637,Z357,Z357⟩,⟨Z1350,Z5071,Z1350,Z1350⟩,⟨Z2076,(R (R Z6821 u24 24) u88 88),Z2076,Z2076⟩,⟨Z2779,Z7782,Z2779,Z2779⟩⟩,⟨⟨(R Z559 u76 76),Z3874,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2259,(R (R Z7026 u64 64) u128 128),Z2259,Z2259⟩,Z2961⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3100 u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z986 u81 81),(R (R Z4928 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1791 u33 33) u39 39) u43 43),Z5608,(R (R (R Z1791 u33 33) u39 39) u43 43),(R (R (R Z1791 u33 33) u39 39) u43 43)⟩,⟨(R u113 Z2512 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3460,Z270,Z270⟩,⟨(R Z1169 u24 24),(R (R Z5000 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1941,(R (R Z5795 u39 39) u103 103),Z1941,Z1941⟩,⟨Z2667,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z402 u88 88),Z3726,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1382,Z5153,Z1382,Z1382⟩,⟨Z2150,Z6843,Z2150,Z2150⟩,⟨Z2815,(R (R Z7814 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4737 u12 12) u76 76),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5408,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),(R (R Z7116 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2984⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3233 u61 61) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,(R (R Z4948 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1828,(R (R Z5655 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3510,Z292,Z292⟩,⟨(R Z1278 u17 17),(R (R Z5019 u12 12) u76 76),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1966,Z5851,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z476,Z3769,Z476,Z476⟩,⟨Z1413,(R (R Z5200 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2180,(R (R Z6873 u64 64) u128 128),Z2180,Z2180⟩,Z2846⟩,⟨⟨(R u80 Z823 80),Z4767,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1557 29),Z5459,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z3044 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z4881 u39 39) u103 103),Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5524 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3339,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1077 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z5713,Z1854,Z1854⟩,⟨(R u113 Z2602 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z3595,Z332,Z332⟩,⟨Z1335,(R (R Z5049 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2050,Z6800,Z2050,Z2050⟩,⟨Z2764,Z7756,Z2764,Z2764⟩⟩,⟨⟨Z512,Z3848,Z512,Z512⟩,⟨Z1454,Z5317,Z1454,Z1454⟩,⟨(R u107 Z2233 107),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3078 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z968,(R (R Z4916 u12 12) u76 76),Z968,Z968⟩,⟨Z1752,Z5587,Z1752,Z1752⟩,⟨(R u80 Z2470 80),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z250,Z3413,Z250,Z250⟩,⟨Z1139,(R (R Z4987 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1870,(R (R Z5764 u39 39) u103 103),Z1870,Z1870⟩,⟨Z2647,(R (R Z7661 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z375 u16 16),Z3645,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1356,(R (R Z5094 u39 39) u103 103),Z1356,Z1356⟩,⟨(R Z2080 u103 103),(R (R Z6825 u24 24) u88 88),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2783,(R (R Z7793 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3878,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5375,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2268 u12 12),(R (R Z7083 u24 24) u88 88),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z2967⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3104 u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R (R Z4934 u12 12) u76 76),Z992,Z992⟩,⟨(R u107 Z1811 107),Z5615,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u49 Z2523 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3465,Z277,Z277⟩,⟨Z1186,(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),Z1186,Z1186⟩,⟨Z1950,(R (R Z5819 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2671,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z420 1),Z3739,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1393,(R (R Z5165 u39 39) u103 103),Z1393,Z1393⟩,⟨Z2159,Z6850,Z2159,Z2159⟩,⟨Z2822,(R (R Z7822 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4741 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),Z5416,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7127 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z2988⟩⟩,⟨⟨⟨Z147,(R (R Z3259 u125 125) u128 128),Z147,Z147⟩,⟨Z1030,(R (R Z4952 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1832,(R (R Z5672 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z7607,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z296,Z3528,Z296,Z296⟩,⟨(R u93 Z1292 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z6726,Z1971,Z1971⟩,⟨(R u113 Z2720 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3793,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1418,Z5212,Z1418,Z1418⟩,⟨Z2185,(R (R Z6882 u64 64) u128 128),Z2185,Z2185⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4805 u39 39) u103 103),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2337 45),(R (R Z7230 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3054,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z931 u81 81),Z4901,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5539,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2412 109),(R (R Z7376 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3355,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1091 u81 81),(R (R Z4974 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1858,Z5718,Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,Z3615,Z347,Z347⟩,⟨Z1342,(R (R Z5053 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2068,(R (R Z6806 u24 24) u88 88),Z2068,Z2068⟩,⟨Z2771,(R (R Z7768 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z3857,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R Z1463 u76 76),(R (R Z5332 u39 39) u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u107 Z2238 107),Z6994,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R (R Z4920 u12 12) u76 76),Z972,Z972⟩,⟨(R Z1759 u97 97),Z5596,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2482 u128 128),Z7519,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z261,Z3424,Z261,Z261⟩,⟨(R Z1144 u88 88),(R (R Z4991 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),Z5770,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2659,(R (R Z7665 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨Z380,Z3661,Z380,Z380⟩,⟨Z1360,Z5112,Z1360,Z1360⟩,⟨(R u45 Z2090 45),Z6831,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2787,Z7798,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z712 80),Z3882,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1501 29),Z5383,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u107 Z2273 107),(R (R Z7107 u24 24) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3182 u61 61) u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R (R Z4938 u12 12) u76 76),Z999,Z999⟩,⟨Z1820,(R (R Z5628 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R (R Z7569 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z284,Z3493,Z284,Z284⟩,⟨(R Z1195 u88 88),(R (R Z5009 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,(R (R Z5829 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2675,(R (R Z7696 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R Z5171 u39 39) u103 103),Z1402,Z1402⟩,⟨Z2171,Z6857,Z2171,Z2171⟩,⟨Z2835,(R (R Z7836 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4746 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1533 93),Z5434,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),Z7146,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2992⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3317,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1037 u88 88),(R (R Z4956 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1836,(R (R Z5683 u39 39) u103 103),Z1836,Z1836⟩,⟨Z2574,Z7618,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3540,Z300,Z300⟩,⟨Z1307,(R (R Z5028 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1975,Z6744,Z1975,Z1975⟩,⟨Z2743,Z7738,Z2743,Z2743⟩⟩,⟨⟨Z492,Z3810,Z492,Z492⟩,⟨Z1426,(R (R Z5239 u39 39) u103 103),Z1426,Z1426⟩,⟨(R u107 Z2217 107),(R (R Z6920 u24 24) u88 88),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z2872⟩,⟨⟨Z895,Z4835,Z895,Z895⟩,⟨(R u93 Z1581 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z7250,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3034,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z906 u17 17),(R (R Z4860 u39 39) u103 103),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1592 93),Z5490,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2362 109),Z7273,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3323,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1042,(R (R Z4962 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1847,Z5691,Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z317,Z3566,Z317,Z317⟩,⟨Z1323,(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),Z1323,Z1323⟩,⟨Z2043,(R (R Z6767 u24 24) u88 88),Z2043,Z2043⟩,⟨Z2751,Z7745,Z2751,Z2751⟩⟩,⟨⟨Z505,Z3826,Z505,Z505⟩,⟨Z1441,(R (R Z5277 u39 39) u103 103),Z1441,Z1441⟩,⟨(R u107 Z2223 107),(R (R Z6959 u24 24) u88 88),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3062,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z4908 u12 12) u76 76),Z941,Z941⟩,⟨(R Z1734 u33 33),Z5556,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R Z2456 u64 64),Z7495,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3375,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),(R (R Z4979 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,(R (R Z5729 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3620,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,Z5063,Z1347,Z1347⟩,⟨Z2073,(R (R Z6818 u24 24) u88 88),Z2073,Z2073⟩,⟨Z2776,(R (R Z7775 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z556 107),Z3866,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1474 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2253,(R (R Z7015 u64 64) u128 128),Z2253,Z2253⟩,Z2953⟩⟩,⟨⟨⟨Z88,Z3094,Z88,Z88⟩,⟨(R Z983 u81 81),(R (R Z4925 u12 12) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u113 Z2507 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z266,Z3455,Z266,Z266⟩,⟨Z1160,(R (R Z4997 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1936,(R (R Z5792 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2664,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z392,Z3708,Z392,Z392⟩,⟨Z1376,Z5141,Z1376,Z1376⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6840,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2805,Z7806,Z2805,Z2805⟩⟩,⟨⟨Z724,(R (R Z4734 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1506 29),(R (R Z5395 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2282,(R (R Z7112 u24 24) u88 88),Z2282,Z2282⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3209 u125 125),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1011 u24 24),(R (R Z4943 u12 12) u76 76),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1825,Z5651,Z1825,Z1825⟩,⟨Z2548,(R (R Z7576 u24 24) u88 88),Z2548,Z2548⟩⟩,⟨⟨Z289,Z3503,Z289,Z289⟩,⟨Z1200,(R (R Z5014 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1963,(R (R Z5836 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2680,Z7708,Z2680,Z2680⟩⟩,⟨⟨Z465,Z3764,Z465,Z465⟩,⟨Z1410,Z5192,Z1410,Z1410⟩,⟨Z2177,Z6864,Z2177,Z2177⟩,⟨Z2840,(R (R Z7847 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z817 80),Z4756,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1554 29),Z5455,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z2997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3041 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R (R Z4876 u39 39) u103 103),Z921,Z921⟩,⟨Z1604,Z5509,Z1604,Z1604⟩,⟨Z2381,(R (R Z7333 u24 24) u88 88),Z2381,Z2381⟩⟩,⟨⟨Z180,Z3333,Z180,Z180⟩,⟨(R Z1065 u17 17),(R (R Z4966 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1851,Z5708,Z1851,Z1851⟩,⟨(R u49 Z2589 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,Z3582,Z328,Z328⟩,⟨Z1329,(R (R Z5040 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2047,(R (R Z6794 u24 24) u88 88),Z2047,Z2047⟩,⟨Z2757,Z7751,Z2757,Z2757⟩⟩,⟨⟨(R Z509 u76 76),Z3832,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1448,(R (R Z5289 u39 39) u103 103),Z1448,Z1448⟩,⟨(R u107 Z2230 107),(R (R Z6975 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3072,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z960 u17 17),(R (R Z4912 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1749,(R (R Z5565 u39 39) u103 103),Z1749,Z1749⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7505 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3393,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),Z1127,Z1127⟩,⟨Z1867,Z5743,Z1867,Z1867⟩,⟨Z2634,(R (R Z7657 u24 24) u88 88),Z2634,Z2634⟩⟩,⟨⟨Z360,Z3639,Z360,Z360⟩,⟨Z1353,Z5078,Z1353,Z1353⟩,⟨(R Z2077 u103 103),(R (R Z6822 u24 24) u88 88),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2780,Z7784,Z2780,Z2780⟩⟩,⟨⟨Z671,Z3875,Z671,Z671⟩,⟨(R u93 Z1485 93),Z5369,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2265 u12 12) u43 43),(R (R Z7030 u64 64) u128 128),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,Z2962⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3101 u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z988 u81 81),(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u107 Z1799 107),Z5610,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2515 113),Z7552,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,Z3462,Z272,Z272⟩,⟨(R Z1170 u24 24),(R (R Z5001 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1943,Z5798,Z1943,Z1943⟩,⟨Z2668,(R (R Z7678 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z406,Z3729,Z406,Z406⟩,⟨Z1388,Z5154,Z1388,Z1388⟩,⟨Z2151,(R (R Z6847 u64 64) u128 128),Z2151,Z2151⟩,⟨Z2817,(R (R Z7816 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4738 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),Z5412,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2985⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3234 u61 61) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1024,(R (R Z4949 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1829,(R (R Z5664 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z293,Z3512,Z293,Z293⟩,⟨(R u93 Z1281 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1967,Z5852,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z3773,Z478,Z478⟩,⟨Z1414,Z5204,Z1414,Z1414⟩,⟨Z2182,Z6875,Z2182,Z2182⟩,Z2852⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4776 u39 39) u103 103),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1564 29),Z5460,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z7204,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u107 Z3045 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R (R Z4882 u39 39) u103 103),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),Z5531,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2398 45),(R (R Z7361 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3341,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1082 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1855,Z5714,Z1855,Z1855⟩,⟨(R u113 Z2603 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,Z3596,Z334,Z334⟩,⟨Z1336,(R (R Z5050 u12 12) u76 76),Z1336,Z1336⟩,⟨(R Z2052 u39 39),Z6801,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2768,(R (R Z7758 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z524,Z3852,Z524,Z524⟩,⟨Z1457,(R (R Z5319 u39 39) u103 103),Z1457,Z1457⟩,⟨(R u107 Z2235 107),Z6984,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3080,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R (R Z4917 u12 12) u76 76),Z969,Z969⟩,⟨Z1755,Z5588,Z1755,Z1755⟩,⟨(R u80 Z2474 80),Z7512,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z255,Z3417,Z255,Z255⟩,⟨Z1140,(R (R Z4988 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1871,(R (R Z5765 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2650,(R (R Z7662 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3647,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1357,Z5100,Z1357,Z1357⟩,⟨(R Z2081 u103 103),(R (R Z6826 u24 24) u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2784,(R (R Z7795 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z696 u13 13),Z3879,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1493 93),Z5378,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2269 107),(R (R Z7094 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2968⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3158,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,(R (R Z4935 u12 12) u76 76),Z993,Z993⟩,⟨(R (R Z1814 u97 97) u103 103),Z5618,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2524 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3488,Z281,Z281⟩,⟨Z1190,(R (R Z5005 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1951,(R (R Z5820 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2672,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5168 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2161,Z6851,Z2161,Z2161⟩,⟨Z2828,(R (R Z7826 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4742 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1530 93),Z5417,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2313 109),Z7133,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2989⟩⟩,⟨⟨⟨Z148,(R (R Z3260 u125 125) u128 128),Z148,Z148⟩,⟨Z1031,(R (R Z4953 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1833,Z5677,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z297,Z3531,Z297,Z297⟩,⟨(R u93 Z1293 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,(R (R Z6730 u64 64) u128 128),Z1972,Z1972⟩,⟨(R Z2731 u125 125),Z7733,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z483 u12 12),Z3794,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1420,(R (R Z5214 u39 39) u103 103),Z1420,Z1420⟩,⟨Z2186,(R (R Z6883 u64 64) u128 128),Z2186,Z2186⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4812,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1568 29),Z5476,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),(R (R Z7233 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3023 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3055,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z932 u81 81),(R (R Z4904 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u80 Z1638 80),Z5540,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7378,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3357,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1095,(R (R Z4975 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1859,Z5720,Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R (R Z7649 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3616,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1343,(R (R Z5054 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2069,Z6807,Z2069,Z2069⟩,⟨Z2772,Z7769,Z2772,Z2772⟩⟩,⟨⟨Z550,Z3859,Z550,Z550⟩,⟨(R Z1464 u76 76),Z5342,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2239 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3087,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,(R (R Z4921 u12 12) u76 76),Z979,Z979⟩,⟨(R Z1760 u97 97),Z5598,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2492 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z262,Z3427,Z262,Z262⟩,⟨(R Z1145 u88 88),(R (R Z4992 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),Z5780,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u80 Z381 80),Z3663,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1368,Z5113,Z1368,Z1368⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6832,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2789,Z7801,Z2789,Z2789⟩⟩,⟨⟨(R u80 Z713 80),Z3883,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1502 29),Z5386,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u107 Z2274 107),(R (R Z7108 u24 24) u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2973⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3205 u125 125) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R (R Z4939 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1821,(R (R Z5629 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R (R Z7570 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3495,Z285,Z285⟩,⟨(R Z1196 u88 88),(R (R Z5010 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,(R (R Z5831 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2676,(R (R Z7704 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5174,Z1406,Z1406⟩,⟨Z2172,Z6858,Z2172,Z2172⟩,⟨(R Z2836 u103 103),(R (R Z7839 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4747 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2319 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2993⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3318,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1038 u88 88),(R (R Z4957 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,(R (R Z5684 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2575,(R (R Z7622 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z302,Z3542,Z302,Z302⟩,⟨Z1315,(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),Z1315,Z1315⟩,⟨Z1976,(R (R Z6747 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2747,(R (R Z7740 u64 64) u128 128),Z2747,Z2747⟩⟩,⟨⟨Z495,Z3813,Z495,Z495⟩,⟨Z1428,Z5256,Z1428,Z1428⟩,⟨(R u107 Z2218 107),(R (R Z6947 u24 24) u88 88),(R u107 Z2218 107),(R u107 Z2218 107)⟩,Z2878⟩,⟨⟨Z900,Z4836,Z900,Z900⟩,⟨(R u93 Z1582 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2358 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u107 Z3035 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z907 u17 17),Z4864,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1593 93),Z5491,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2363 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z174,Z3325,Z174,Z174⟩,⟨(R u29 Z1044 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5698,Z1848,Z1848⟩,⟨(R u49 Z2586 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z321,Z3572,Z321,Z321⟩,⟨Z1324,(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),Z1324,Z1324⟩,⟨Z2044,Z6774,Z2044,Z2044⟩,⟨Z2752,(R (R Z7747 u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨(R Z506 u76 76),Z3827,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1443,Z5281,Z1443,Z1443⟩,⟨(R u107 Z2224 107),(R (R Z6971 u24 24) u88 88),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3066,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z953,(R (R Z4909 u12 12) u76 76),Z953,Z953⟩,⟨(R Z1735 u33 33),(R (R Z5561 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2457 u16 16),Z7496,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3384,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1118 u24 24),(R (R Z4980 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1864,(R (R Z5730 u39 39) u103 103),Z1864,Z1864⟩,⟨Z2626,(R (R Z7654 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z353,Z3632,Z353,Z353⟩,⟨Z1348,(R (R Z5065 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2074,(R (R Z6819 u24 24) u88 88),Z2074,Z2074⟩,⟨Z2777,Z7776,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z557 107),Z3868,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1477 29),Z5359,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2254,Z7017,Z2254,Z2254⟩,Z2958⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3098,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u81 81),(R (R Z4926 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5604,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2508 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3456,Z267,Z267⟩,⟨Z1164,(R (R Z4998 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1937,(R (R Z5793 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2665,(R (R Z7673 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u80 Z394 80),Z3715,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1380,Z5146,Z1380,Z1380⟩,⟨Z2136,Z6841,Z2136,Z2136⟩,⟨(R Z2810 u39 39),(R (R Z7807 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z741,(R (R Z4735 u12 12) u76 76),Z741,Z741⟩,⟨(R u29 Z1507 29),(R (R Z5396 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2285,(R (R Z7113 u24 24) u88 88),Z2285,Z2285⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3211,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,(R (R (R (R Z4944 u12 12) u39 39) u76 76) u103 103),Z1017,Z1017⟩,⟨Z1826,Z5652,Z1826,Z1826⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3505,Z290,Z290⟩,⟨Z1254,(R (R Z5017 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1964,(R (R Z5837 u39 39) u103 103),Z1964,Z1964⟩,⟨Z2681,Z7710,Z2681,Z2681⟩⟩,⟨⟨Z466,Z3765,Z466,Z466⟩,⟨Z1411,Z5193,Z1411,Z1411⟩,⟨Z2178,(R (R Z6868 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2841,(R (R Z7848 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4760 u39 39) u103 103),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1555 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z2998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3042 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R (R Z4879 u39 39) u103 103),Z922,Z922⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨Z2382,(R (R Z7335 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨Z183,Z3335,Z183,Z183⟩,⟨(R u93 Z1070 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,(R (R Z5709 u39 39) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z3589,Z329,Z329⟩,⟨Z1330,(R (R Z5041 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2048,Z6795,Z2048,Z2048⟩,⟨Z2762,(R (R Z7753 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z510,Z3843,Z510,Z510⟩,⟨Z1450,(R (R Z5290 u39 39) u103 103),Z1450,Z1450⟩,⟨(R u107 Z2231 107),(R (R Z6979 u24 24) u88 88),(R u107 Z2231 107),(R u107 Z2231 107)⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3075 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z962 u17 17),(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1750,Z5569,Z1750,Z1750⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7506 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z244 u77 77),Z3395,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1128,(R (R Z4984 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1868,(R (R Z5753 u39 39) u103 103),Z1868,Z1868⟩,⟨Z2645,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z366,Z3642,Z366,Z366⟩,⟨Z1354,(R (R Z5080 u39 39) u103 103),Z1354,Z1354⟩,⟨(R Z2078 u103 103),(R (R Z6823 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2781,(R (R Z7786 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3876,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5373,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2266 u12 12) u43 43),(R (R Z7041 u24 24) u88 88),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z2964⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3102,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R (R Z4930 u12 12) u76 76),Z989,Z989⟩,⟨(R u107 Z1800 107),Z5613,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7556 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z275,Z3463,Z275,Z275⟩,⟨(R Z1172 u24 24),(R (R Z5002 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1947,Z5800,Z1947,Z1947⟩,⟨Z2669,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z408 1),Z3732,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z5158,Z1390,Z1390⟩,⟨Z2152,Z6848,Z2152,Z2152⟩,⟨Z2818,(R (R Z7817 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4739 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),Z5414,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z7120,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2986⟩⟩,⟨⟨⟨Z139,(R (R Z3235 u61 61) u64 64),Z139,Z139⟩,⟨Z1025,(R (R Z4950 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1830,Z5668,Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z294,Z3521,Z294,Z294⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1968,(R (R Z6719 u24 24) u88 88),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3774,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1415,Z5206,Z1415,Z1415⟩,⟨Z2183,(R (R Z6877 u64 64) u128 128),Z2183,Z2183⟩,(R Z2861 u64 64)⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4791 u39 39) u103 103),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),Z7210,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3047,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z929,Z4886,Z929,Z929⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5532,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7370,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z190,Z3351,Z190,Z190⟩,⟨(R u93 Z1083 93),(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z5715,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3613,Z340,Z340⟩,⟨Z1337,(R (R Z5051 u12 12) u76 76),Z1337,Z1337⟩,⟨(R Z2053 u39 39),Z6803,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2769,(R (R Z7762 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z529,Z3854,Z529,Z529⟩,⟨(R Z1460 u76 76),Z5323,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u107 Z2236 107),Z6985,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3081,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R Z4918 u12 12) u76 76),Z970,Z970⟩,⟨Z1756,(R (R Z5590 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u80 Z2476 80),Z7515,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z256,Z3418,Z256,Z256⟩,⟨(R Z1142 u88 88),(R (R Z4989 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z5766 u39 39) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2651,(R (R Z7663 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3649,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1358,Z5101,Z1358,Z1358⟩,⟨Z2082,(R (R Z6827 u24 24) u88 88),Z2082,Z2082⟩,⟨Z2785,(R (R Z7796 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z708 80),Z3880,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5380,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u107 Z2270 107),(R (R Z7095 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2969⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3180 u61 61) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z997,(R (R Z4936 u12 12) u76 76),Z997,Z997⟩,⟨Z1818,Z5620,Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3489,Z282,Z282⟩,⟨Z1191,(R (R Z5007 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1953,(R (R Z5821 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2673,Z7689,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z5169 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2165,(R (R Z6855 u64 64) u128 128),Z2165,Z2165⟩,⟨Z2831,(R (R Z7831 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R (R Z4743 u12 12) u39 39) u76 76) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2990⟩⟩,⟨⟨⟨Z154,(R (R Z3261 u125 125) u128 128),Z154,Z154⟩,⟨Z1035,(R (R Z4954 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1834,(R (R Z5680 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z7613,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z298,Z3534,Z298,Z298⟩,⟨(R u93 Z1299 93),(R (R Z5026 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1973,(R (R Z6736 u24 24) u88 88),Z1973,Z1973⟩,⟨Z2734,Z7734,Z2734,Z2734⟩⟩,⟨⟨(R Z485 u12 12),Z3799,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1422,Z5223,Z1422,Z1422⟩,⟨Z2187,(R (R Z6889 u24 24) u88 88),Z2187,Z2187⟩,Z2867⟩,⟨⟨Z883,(R (R Z4818 u39 39) u103 103),Z883,Z883⟩,⟨(R u29 Z1569 29),Z5477,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2339 45),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3056,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u81 81),(R (R Z4905 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5543 u39 39) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7382 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3359,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,(R (R Z4976 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1860,Z5721,Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R (R Z7650 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3617,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1344,(R (R Z5055 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2070,Z6812,Z2070,Z2070⟩,⟨Z2773,Z7770,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z551 107),Z3860,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1465 u76 76),(R (R Z5344 u39 39) u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u107 Z2240 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3088,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R (R Z4922 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1761 u97 97),Z5599,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2496 49),Z7524,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z263,Z3451,Z263,Z263⟩,⟨Z1146,(R (R Z4993 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z5786,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2661,(R (R Z7667 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u80 Z384 80),Z3672,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1369,(R (R Z5130 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2115 109),Z6833,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2792,(R (R Z7802 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z714,Z3885,Z714,Z714⟩,⟨(R u29 Z1503 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u107 Z2276 107),(R (R Z7109 u24 24) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2975⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3206 u125 125) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R (R Z4940 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1822,(R (R Z5630 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3498,Z286,Z286⟩,⟨(R Z1197 u88 88),(R (R Z5011 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,(R (R Z5833 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2677,Z7705,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z452 65),Z3761,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5176,Z1407,Z1407⟩,⟨Z2174,Z6859,Z2174,Z2174⟩,⟨(R Z2837 u103 103),(R (R Z7841 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4748 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1535 93),Z5436,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),Z7153,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2994⟩⟩,⟨⟨⟨Z164,Z3319,Z164,Z164⟩,⟨Z1039,(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),Z1039,Z1039⟩,⟨Z1838,(R (R Z5685 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z305,Z3560,Z305,Z305⟩,⟨Z1317,(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),Z1317,Z1317⟩,⟨Z2030,(R (R Z6752 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2748,Z7741,Z2748,Z2748⟩⟩,⟨⟨Z502,Z3818,Z502,Z502⟩,⟨Z1431,Z5257,Z1431,Z1431⟩,⟨(R u107 Z2219 107),Z6948,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R Z2887 u128 128)⟩,⟨⟨Z901,(R (R Z4841 u39 39) u103 103),Z901,Z901⟩,⟨(R u93 Z1583 93),(R (R Z5485 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2359 109),(R (R Z7264 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u107 Z3037 107),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z908 u17 17),(R (R Z4868 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1594 93),Z5493,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2364 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z177,Z3326,Z177,Z177⟩,⟨(R u29 Z1050 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1849,Z5702,Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3575,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1327,(R (R Z5038 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2045,(R (R Z6778 u64 64) u128 128),Z2045,Z2045⟩,⟨Z2754,Z7748,Z2754,Z2754⟩⟩,⟨⟨(R Z507 u76 76),Z3829,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1444,Z5284,Z1444,Z1444⟩,⟨(R u107 Z2225 107),(R (R Z6972 u24 24) u88 88),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3067,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z957 u17 17),(R (R Z4910 u12 12) u76 76),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1736 u33 33),(R (R Z5562 u39 39) u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7500 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3385,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),(R (R Z4981 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1865,Z5734,Z1865,Z1865⟩,⟨Z2628,(R (R Z7655 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z354,Z3633,Z354,Z354⟩,⟨Z1349,Z5069,Z1349,Z1349⟩,⟨Z2075,(R (R Z6820 u24 24) u88 88),Z2075,Z2075⟩,⟨Z2778,(R (R Z7781 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z558 107),Z3873,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5363,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2256,(R (R Z7021 u64 64) u128 128),Z2256,Z2256⟩,Z2959⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3099 u128 128),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z985 u81 81),(R (R Z4927 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1789 u33 33) u43 43),Z5605,(R (R Z1789 u33 33) u43 43),(R (R Z1789 u33 33) u43 43)⟩,⟨(R u113 Z2511 113),Z7547,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,Z3458,Z268,Z268⟩,⟨Z1167,(R (R Z4999 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1940,(R (R Z5794 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2666,(R (R Z7674 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u80 Z397 80),Z3725,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1381,(R (R Z5149 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2139,Z6842,Z2139,Z2139⟩,⟨(R Z2813 u39 39),(R (R Z7811 u64 64) u128 128),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4736 u12 12) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5399,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2294 u76 76),(R (R Z7115 u24 24) u88 88),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2983⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3232 u61 61) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R (R Z4945 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1827,Z5653,Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z7582,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3506,Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z5018 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1965,Z5850,Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z469,Z3767,Z469,Z469⟩,⟨Z1412,Z5194,Z1412,Z1412⟩,⟨Z2179,Z6869,Z2179,Z2179⟩,⟨Z2843,(R (R Z7852 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z819 80),Z4765,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1556 29),Z5457,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3043,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z923,(R (R Z4880 u39 39) u103 103),Z923,Z923⟩,⟨(R (R Z1627 u16 16) u24 24),Z5521,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2385 45),(R (R Z7338 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z186,Z3337,Z186,Z186⟩,⟨(R u93 Z1076 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z5710,Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R (R Z7643 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,Z3591,Z331,Z331⟩,⟨Z1333,(R (R Z5047 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2049,Z6799,Z2049,Z2049⟩,⟨Z2763,Z7754,Z2763,Z2763⟩⟩,⟨⟨(R Z511 u76 76),Z3847,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1452,(R (R Z5291 u39 39) u103 103),Z1452,Z1452⟩,⟨(R u107 Z2232 107),(R (R Z6980 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3077 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,(R (R Z4914 u12 12) u76 76),Z967,Z967⟩,⟨Z1751,Z5578,Z1751,Z1751⟩,⟨(R u80 Z2468 80),(R (R Z7508 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z247,Z3399,Z247,Z247⟩,⟨Z1131,(R (R Z4986 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1869,Z5757,Z1869,Z1869⟩,⟨Z2646,(R (R Z7660 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3644,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1355,Z5084,Z1355,Z1355⟩,⟨(R Z2079 u103 103),(R (R Z6824 u24 24) u88 88),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2782,(R (R Z7790 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3877,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z7056 u24 24) u88 88),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3103 u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,(R (R Z4933 u12 12) u76 76),Z991,Z991⟩,⟨Z1801,Z5614,Z1801,Z1801⟩,⟨Z2522,(R (R Z7560 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z276,Z3464,Z276,Z276⟩,⟨Z1174,(R (R Z5003 u12 12) u76 76),Z1174,Z1174⟩,⟨Z1948,Z5814,Z1948,Z1948⟩,⟨Z2670,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z414 1),Z3735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,Z5163,Z1391,Z1391⟩,⟨Z2156,Z6849,Z2156,Z2156⟩,⟨Z2820,Z7818,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4740 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z5415,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),Z7121,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2987⟩⟩,⟨⟨⟨Z141,(R (R Z3258 u125 125) u128 128),Z141,Z141⟩,⟨Z1029,(R (R Z4951 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1831,Z5669,Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z7605,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z295,Z3527,Z295,Z295⟩,⟨(R u93 Z1287 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z6723,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3783,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1417,Z5207,Z1417,Z1417⟩,⟨Z2184,(R (R Z6880 u64 64) u128 128),Z2184,Z2184⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4795,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5469,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),(R (R Z7215 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3012⟩⟩⟩,⟨⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨(R Z930 u81 81),Z4887,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5534 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2411 109),Z7372,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3352,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1088 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,(R (R Z5717 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u113 Z2605 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3614,Z343,Z343⟩,⟨Z1341,(R (R Z5052 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2067,(R (R Z6805 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2770,(R (R Z7767 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z3855,(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,⟨(R Z1462 u76 76),Z5326,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u107 Z2237 107),(R (R Z6991 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3082,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R Z4919 u12 12) u76 76),Z971,Z971⟩,⟨Z1757,Z5595,Z1757,Z1757⟩,⟨(R u80 Z2479 80),Z7516,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z259,Z3422,Z259,Z259⟩,⟨(R Z1143 u88 88),(R (R Z4990 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z5767 u39 39) u103 103),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2652,(R (R Z7664 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3651,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1359,Z5102,Z1359,Z1359⟩,⟨Z2083,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z2083,Z2083⟩,⟨Z2786,Z7797,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z710 80),Z3881,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1500,(R (R Z5382 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u107 Z2271 107),(R (R Z7106 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2970⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3181 u61 61) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,(R (R Z4937 u12 12) u76 76),Z998,Z998⟩,⟨Z1819,Z5621,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R (R Z7568 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3491,Z283,Z283⟩,⟨Z1193,(R (R Z5008 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1954,(R (R Z5822 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2674,Z7690,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R (R Z5170 u39 39) u103 103),Z1400,Z1400⟩,⟨Z2170,Z6856,Z2170,Z2170⟩,⟨(R Z2834 u103 103),(R (R Z7832 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4744 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1532 93),Z5433,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z7145,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2991⟩⟩,⟨⟨⟨Z160,(R Z3263 u125 125),Z160,Z160⟩,⟨(R Z1036 u88 88),(R (R Z4955 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1835,(R (R Z5682 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2558 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z299,Z3536,Z299,Z299⟩,⟨(R Z1304 u81 81),(R (R Z5027 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1974,Z6740,Z1974,Z1974⟩,⟨Z2742,Z7735,Z2742,Z2742⟩⟩,⟨⟨Z491,Z3800,Z491,Z491⟩,⟨Z1424,Z5225,Z1424,Z1424⟩,⟨Z2188,(R (R Z6905 u24 24) u88 88),Z2188,Z2188⟩,Z2869⟩,⟨⟨Z894,Z4831,Z894,Z894⟩,⟨(R u93 Z1580 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),Z7240,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3060,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z934 u81 81),(R (R Z4906 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1723,Z5549,Z1723,Z1723⟩,⟨(R u109 Z2424 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3372,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,(R (R Z4977 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1861,(R (R Z5725 u39 39) u103 103),Z1861,Z1861⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3618,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1345,(R (R Z5056 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2071,Z6813,Z2071,Z2071⟩,⟨Z2774,Z7771,Z2774,Z2774⟩⟩,⟨⟨(R u107 Z554 107),Z3861,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1468 29),Z5348,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2241 107),Z7009,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,(R (R Z4923 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1762 u97 97),(R (R Z5600 u39 39) u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7526,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z264,Z3452,Z264,Z264⟩,⟨(R Z1147 u88 88),(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5787,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2662,(R (R Z7668 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u80 Z388 80),Z3679,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1370,Z5136,Z1370,Z1370⟩,⟨(R u109 Z2116 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2796,Z7803,Z2796,Z2796⟩⟩,⟨⟨Z715,Z3886,Z715,Z715⟩,⟨(R u29 Z1504 29),(R (R Z5393 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2279,(R (R Z7110 u24 24) u88 88),Z2279,Z2279⟩,Z2976⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3207 u125 125) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z4941 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1823,Z5634,Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z287,Z3500,Z287,Z287⟩,⟨(R Z1198 u88 88),(R (R Z5012 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,(R (R Z5834 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2678,Z7706,Z2678,Z2678⟩⟩,⟨⟨(R Z455 u77 77),Z3762,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1408,Z5177,Z1408,Z1408⟩,⟨Z2175,(R (R Z6862 u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2838 u103 103),(R (R Z7842 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4749 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1536 93),Z5438,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7154,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z2995⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3320,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1040 u88 88),(R (R Z4959 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1845,Z5689,Z1845,Z1845⟩,⟨(R u49 Z2577 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,Z3561,Z308,Z308⟩,⟨Z1321,(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),Z1321,Z1321⟩,⟨Z2041,Z6759,Z2041,Z2041⟩,⟨Z2749,Z7742,Z2749,Z2749⟩⟩,⟨⟨Z503,Z3820,Z503,Z503⟩,⟨(R Z1437 u12 12),(R (R Z5260 u39 39) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u107 Z2220 107),Z6954,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z902,(R (R Z4851 u39 39) u103 103),Z902,Z902⟩,⟨(R u93 Z1590 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z7267,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34828 ok34828)
