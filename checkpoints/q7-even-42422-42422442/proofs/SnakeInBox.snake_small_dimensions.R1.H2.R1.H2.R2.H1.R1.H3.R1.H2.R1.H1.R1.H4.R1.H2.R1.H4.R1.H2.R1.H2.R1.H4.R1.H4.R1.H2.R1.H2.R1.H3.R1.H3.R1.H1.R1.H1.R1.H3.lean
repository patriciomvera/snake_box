import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310421719) (lf 7674737338654227218470) (lf 57349)) (node (lf 59926672416805) (lf 139648446742556) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377247941) (lf 138553498501216) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 882802294390292528) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 8523849793) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446957) (lf 112162400469046) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928551661581) (lf 9150539929242110165056) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1108015261108060268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3326245) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 9297933718055750565916) (lf 101717107957927) (lf 101717107957927)) (node (lf 7718215763) (lf 747682759421771784) (lf 7718215763) (lf 7718215763)) (node (lf 8855504637150434525356) (lf 7674485122781442850828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8117414155484147122316) (lf 3539291) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 136354475983060) (lf 1098963530759962638) (lf 136354475983060) (lf 136354475983060)) (node (lf 16443662547) (lf 8707908115977032499214) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 8121147449) (lf 8707755012281399296048) (lf 2483134469)) (node (lf 130304007577765) (lf 1409068) (lf 130304007577765) (lf 130304007577765)) (node (lf 117661167575174) (lf 9150503889449974857772) (lf 117661167575174) (lf 117661167575174)) (node (lf 1925349) (lf 1130538758212337712) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 7584096321) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 112163608428616) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 9371864833728054919240) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388489) (lf 8559928836122088685576) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283283) (lf 3391797) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 9372080982320913285148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1071941932593037320) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735783) (lf 9002947933666353479692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15101075613) (lf 3260777) (lf 15101075613) (lf 15101075613)) (node (lf 12685058205) (lf 139649654702126) (lf 12685058205) (lf 12685058205)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 112434676557187077582258228) (lf 7305658333195195957270) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 1006706695) (lf 1121531563521933496) (lf 9002947957855609290808) (lf 1006706695)) (node (lf 61026049777679) (lf 100067101294636) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 9298023799943902789678) (lf 13490512069) (lf 13490512069)) (node (lf 15906709733) (lf 1071964473856475204) (lf 15906709733) (lf 15906709733))) (node (node (lf 253967) (lf 3211529) (lf 253967) (lf 253967)) (node (lf 93091568025198314593337364) (lf 138552693194836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449862215) (lf 9298239989218691383372) (lf 7449862215) (lf 7449862215)) (node (lf 9224444023324234301610) (lf 7231916385199915925512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777044238822162438) (lf 3440961) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184567) (lf 9371720695450234617886) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426781003847) (lf 1130512367516958732) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584211049) (lf 7674584203072756809742) (lf 7584211049) (lf 7584211049))) (node (node (lf 125356406571173) (lf 3162487) (lf 125356406571173) (lf 125356406571173)) (node (lf 8523341855) (lf 109964048269376) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1130538756467507222) (lf 6241820701) (lf 6241820701)) (node (lf 139104664330421) (lf 8707908120375079010326) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13355835527) (lf 1139548161054572732) (lf 9002947965552190685254) (lf 13355835527)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638012041) (lf 9372062981116543303732) (lf 15638012041) (lf 15638012041)) (node (lf 7986864231) (lf 1062963871671484496) (lf 7986864231) (lf 7986864231))) (node (node (lf 5435940877) (lf 3375389) (lf 5435940877) (lf 5435940877)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223437) (lf 9372081032898448162936) (lf 6510223437) (lf 6510223437)) (node (lf 132507057873069) (lf 8707754990291166740488) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 221203) (lf 3391821) (lf 221203) (lf 221203)) (node (lf 1564861) (lf 8855301933377975222302) (lf 1564861) (lf 1564861)) (node (lf 16577650839) (lf 1130494775464869902) (lf 16577650839) (lf 16577650839)) (node (lf 132507192074449) (lf 7674674275065304383502) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 126455515504774) (lf 3506559) (lf 126455515504774) (lf 126455515504774)) (node (lf 12953559225) (lf 117661435084876) (lf 12953559225) (lf 12953559225)) (node (lf 794719) (lf 1130511269750145062) (lf 794719) (lf 794719)) (node (lf 69826975162423) (lf 8707755005684329529380) (lf 69826975162423) (lf 69826975162423))))) (node (node (node (node (lf 1138821) (lf 140204310192311) (lf 8707800042780114944038) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 98966650126366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026937276964864197) (lf 139654083887216) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15101321425) (lf 1130512369932877872) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 8523751521) (lf 13624270987) (lf 13624270987)) (node (lf 106114751783085) (lf 136351656640566) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 9371909865326282195008) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500738633) (lf 1130538762373087342) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 3309863) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 9150449837458353291292) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 828747552714588168) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 6789140486433576091660) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399830) (lf 3473761) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 123156845821996) (lf 8389140541) (lf 8389140541)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 9224480056519836713138) (lf 6789194534027151147028) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 66528306077753) (lf 8781587024572645507120) (lf 4630814725)) (node (lf 103915460010125) (lf 1572928) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 9150548925446248644652) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 136352864600136) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 9371909869724328706120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461640) (lf 7305577260705321746440) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136283269) (lf 3424567) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 105563719991326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916741) (lf 1107970729612066824) (lf 14295916741) (lf 14295916741)) (node (lf 140203773452463) (lf 8781316789903305113614) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 123158188507292) (lf 3244397) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091037) (lf 131953475846196) (lf 16980091037) (lf 16980091037)) (node (lf 2056403) (lf 792718756635082774) (lf 2056403) (lf 2056403)) (node (lf 136905641320661) (lf 7305703369191469744150) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1543626759) (lf 1007731) (lf 7674737355146901635140) (lf 1543626759)) (node (lf 97318524510375) (lf 116559775957036) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035271) (lf 9298276001523035996206) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 936857584546742342) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154239499) (lf 3375377) (lf 3154239499) (lf 3154239499)) (node (lf 99517816152213) (lf 138552827412566) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920481182422974478) (lf 9372026969911710318676) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 68727060930637) (lf 7305739390291907379208) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171532423) (lf 3178821) (lf 118208171532423) (lf 118208171532423)) (node (lf 1116998273120780468) (lf 9150368773764572102686) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12618104422856248672326) (lf 1062934733606715404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7584194665) (lf 9002749776382260445198) (lf 7584194665) (lf 7584194665))) (node (node (lf 1368103) (lf 3309943) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 136352327729216) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 891802896575283236) (lf 15101305045) (lf 15101305045)) (node (lf 9298276040563618382004) (lf 8781397866791225835556) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 7305658333200028598407) (lf 8523800687) (lf 9076861042636729712710) (lf 7305658333200028598407)) (node (lf 8781442908838841073806) (lf 138550143057966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 614411) (lf 9371810780636921724982) (lf 614411) (lf 614411)) (node (lf 7986798631) (lf 1130537660848177232) (lf 7986798631) (lf 7986798631))) (node (node (lf 3288440841) (lf 3490077) (lf 3288440841) (lf 3288440841)) (node (lf 9002857885867424645268) (lf 7526983236581629083676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7584096337) (lf 96767426125872) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091621) (lf 8707800026287440527368) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 3440975) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 9150503881753393463326) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 891797947900542990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856689) (lf 9076626824669780443150) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 1130517866820010022) (lf 8523604055) (lf 8523604055)) (node (lf 113039213253971786519461942) (lf 8560226089090658467876) (lf 113039213253971786519461942) (lf 113039213253971786519461942))))) (node (node (node (node (lf 1204363) (lf 9150697582724241866934) (lf 7305739412282139934768) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 112160789856286) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026937276964839556) (lf 7527082324569524437036) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 843877) (lf 1130531061630828592) (lf 843877) (lf 843877))) (node (node (lf 1946263563) (lf 8389599329) (lf 1946263563) (lf 1946263563)) (node (lf 105564995961004) (lf 112163071557696) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871749) (lf 9371954901322555981888) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040712) (lf 6789032397843495747592) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004465171) (lf 3457325) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 9150503880653881835548) (lf 135802102669463) (lf 135802102669463)) (node (lf 1089988771796639890) (lf 891797947497889800) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69826572574767) (lf 7674638245168773726220) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12819095703) (lf 3162467) (lf 12819095703) (lf 12819095703)) (node (lf 4094009373) (lf 105564793733166) (lf 4094009373) (lf 4094009373)) (node (lf 1007699) (lf 1130500273425743892) (lf 1007699) (lf 1007699)) (node (lf 68727329415253) (lf 8560181044298291658772) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221568645) (lf 136905775554745) (lf 7674728341350577111096) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1753174) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 9372026947921477763116) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1130538758749208632) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891447050372) (lf 3293443) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579221) (lf 117661435084876) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 9298239987019668127816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 6789077433839769534472) (lf 1925227) (lf 1925227))) (node (node (lf 954862087049461892) (lf 3309881) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 131951999451166) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832803989) (lf 1130484879725854732) (lf 14832803989) (lf 14832803989)) (node (lf 1144046262788374702) (lf 7305586271203111387150) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 29140078338053) (lf 3285391) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 1130512368188047382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104933028069) (lf 7674674279463350894614) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4764917767) (lf 2056435) (lf 8560226106682844512324) (lf 4764917767)) (node (lf 97318524477583) (lf 136350985551916) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 9150449850652492824628) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1062958374113345606) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 3522833) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 139653010145376) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 9298240000213807661152) (lf 6510223437) (lf 6510223437)) (node (lf 110016824881924623630630988) (lf 9076626821371245559816) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 963857191810515078) (lf 3293509) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499763) (lf 7527082316872943042590) (lf 499763) (lf 499763)) (node (lf 14430134471) (lf 1130537656284774412) (lf 14430134471) (lf 14430134471)) (node (lf 7584194609) (lf 7305658328797149446158) (lf 7584194609) (lf 7584194609))) (node (node (lf 1324114368627269638) (lf 3219847) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12819226783) (lf 116561655005256) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 936838890701586468) (lf 14832804045) (lf 14832804045)) (node (lf 2023543) (lf 7305739405685070168100) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9195012228) (lf 1148555360443678942) (lf 9003074071839315427408) (lf 9195012228)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9150666024534118629430) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225005487863463944) (lf 3440927) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 65425170178103) (lf 94568469331996) (lf 65425170178103) (lf 65425170178103)) (node (lf 132506252353737) (lf 1130480481410842632) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091565) (lf 8707908112678497615880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10478164980977407000588) (lf 3424597) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 9150666011339979096094) (lf 2056383) (lf 2056383)) (node (lf 15101255881) (lf 936826796073680910) (lf 15101255881) (lf 15101255881)) (node (lf 1085498367919587504) (lf 8560181040999756775438) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11611234443) (lf 105563585773596) (lf 11611234443) (lf 11611234443)) (node (lf 11953940565911115726917) (lf 138552693194836) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 8523603999) (lf 1130533259983028262) (lf 8523603999) (lf 8523603999)) (node (lf 136905775538391) (lf 9076734923155465437220) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 1409359877) (lf 8121147509) (lf 9076626843361478115376) (lf 1409359877)) (node (lf 130303739125925) (lf 131951999451166) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504451858438) (lf 7896026213243641315372) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 942183) (lf 1130534360165761072) (lf 942183) (lf 942183))) (node (node (lf 5167620109) (lf 8389402689) (lf 5167620109) (lf 5167620109)) (node (lf 131954281685166) (lf 131954281152576) (lf 131954281685166) (lf 131954281685166)) (node (lf 130306155323589) (lf 9298276011418640646208) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803303) (lf 6789041405042750504968) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981059645083369476) (lf 3457327) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 9150666010240467468316) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158293) (lf 1044920334828765192) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523735087) (lf 9002839847275296391180) (lf 8523735087) (lf 8523735087))) (node (node (lf 8191210140077751713934) (lf 3342691) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 117659421818926) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 936833944576983060) (lf 1810635) (lf 1810635)) (node (lf 66528305913909) (lf 9076861015148939018260) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11074183301) (lf 16712114409) (lf 8781541992974418231352) (lf 11074183301)) (node (lf 1433647) (lf 2064508) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 8855256906177794457646) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 1130517868833275972) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747527) (lf 9150539935839179931724) (lf 7449747527) (lf 7449747527)) (node (lf 15906726059) (lf 8707601867903835865096) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832446984211) (lf 3506491) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405189058732695606) (lf 6641602572536254922782) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510330671253) (lf 792718755963994124) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 6493992582353198022670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1315106070263537668) (lf 3178869) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 4228309023) (lf 131953610063926) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 1130533258909286422) (lf 8389402717) (lf 8389402717)) (node (lf 136905641205941) (lf 8781541974282720559126) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11208302727) (lf 114852565098911132447113276) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 13490495625) (lf 8855392017465150701620) (lf 13490495625) (lf 13490495625)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167))) (node (node (lf 95668115988614) (lf 3162391) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025301) (lf 138555109113976) (lf 134702591025301) (lf 134702591025301)) (node (lf 7584096337) (lf 9372081019704308629600) (lf 7584096337) (lf 7584096337)) (node (lf 110016824868412175078228012) (lf 8707745983091911983112) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7896026205551422750854) (lf 3260743) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 9150395795362336374814) (lf 516147) (lf 516147)) (node (lf 16577716439) (lf 675618017685717006) (lf 16577716439) (lf 16577716439)) (node (lf 111225344864161882050265136) (lf 7305703364793423233038) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 127005875364007) (lf 3539325) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 136352864600136) (lf 4362543153) (lf 4362543153)) (node (lf 14832738461) (lf 792724804284579878) (lf 14832738461) (lf 14832738461)) (node (lf 66528440148023) (lf 7674728330355460833316) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13422895238) (lf 9408965512754617893054) (lf 9076897092324469669996) (lf 13422895238)) (node (lf 4362477615) (lf 136351522422836) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 8855355995265201438784) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 1071986464089030764) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023082331209736) (lf 3178789) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 30239992635415) (lf 117658213859356) (lf 30239992635415) (lf 30239992635415)) (node (lf 131956429430984) (lf 1130484879457419272) (lf 131956429430984) (lf 131956429430984)) (node (lf 130307497500845) (lf 9076861008551869251592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537312397) (lf 3359067) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 9372062969021915398174) (lf 1400987) (lf 1400987)) (node (lf 16711950549) (lf 1062934733740933134) (lf 16711950549) (lf 16711950549)) (node (lf 1085497268139327664) (lf 8560226076996030562318) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1053937981860438154) (lf 123155772080156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 11953940565911115702276) (lf 138552827412566) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17114587351) (lf 1130538757541249062) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672183) (lf 7305703377987562766374) (lf 140204444672183) (lf 140204444672183)))))) (node (node (node (node (node (lf 155653) (lf 140204310421687) (lf 8560181054193896308774) (lf 155653)) (node (lf 59926672416781) (lf 1294366) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747289221) (lf 139653010145376) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321745) (lf 1130511270421233712) (lf 6510321745) (lf 6510321745))) (node (node (lf 11476770955) (lf 8523817073) (lf 11476770955) (lf 11476770955)) (node (lf 7583703085) (lf 116560447045686) (lf 7583703085) (lf 7583703085)) (node (lf 100344237589254090412032012) (lf 9298113881832055013440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 1108015258960576620) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 9150368772665060474908) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151123) (lf 1130494775062216712) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368015970476) (lf 6051198665889813790732) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 112161729380396) (lf 4362575925) (lf 4362575925)) (node (lf 136353804878024) (lf 1130537656418992142) (lf 136353804878024) (lf 136353804878024)) (node (lf 16443662515) (lf 9076861011850404134926) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 66528440295481) (lf 9002902917461288992816) (lf 4630618117)) (node (lf 103915728511117) (lf 1425454) (lf 103915728511117) (lf 103915728511117)) (node (lf 126457260597382) (lf 9298077842039919706156) (lf 126457260597382) (lf 126457260597382)) (node (lf 1990885) (lf 1130511270958104632) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 14167666970339759226976) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 116561655005256) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 8265105225299742343240) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 8707502788712033533960) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516339626117) (lf 3424565) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 94568603549726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879364) (lf 1130534357481406472) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192058031) (lf 8707908114877520871436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12886196380) (lf 3309929) (lf 12886196380) (lf 12886196380)) (node (lf 16980091061) (lf 109963242962996) (lf 16980091061) (lf 16980091061)) (node (lf 2056415) (lf 1130537656821645332) (lf 2056415) (lf 2056415)) (node (lf 112434528969722038816768052) (lf 7674593214670058078230) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1543577607) (lf 2056315) (lf 9076734934150581715000) (lf 1543577607)) (node (lf 91276186993368266130636814) (lf 105564659515436) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 7822338317239982850094) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1130534361507938372) (lf 16443580645) (lf 16443580645))) (node (node (lf 385039) (lf 3260681) (lf 385039) (lf 385039)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449665551) (lf 9298276018015710412876) (lf 7449665551) (lf 7449665551)) (node (lf 1941613) (lf 7305703361494888349704) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 3473729) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184565) (lf 7084333437505344225310) (lf 136902151184565) (lf 136902151184565)) (node (lf 65427317907527) (lf 936833944040112140) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129856913489) (lf 8560027918612425900046) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 125355869642884) (lf 3211639) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 792723704772952100) (lf 8389369933) (lf 8389369933)) (node (lf 134705544077493) (lf 9076861016248450646038) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208417415) (lf 1139548160517701820) (lf 9076734941847163109446) (lf 11208417415)) (node (lf 131404458745999) (lf 117659421818926) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560226109437932765320) (lf 9372080995515052818484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 1130533262801600592) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288457225) (lf 3391773) (lf 3288457225) (lf 3288457225)) (node (lf 9002857885867424759956) (lf 6420178592157042720796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583965261) (lf 137997836312584) (lf 7583965261) (lf 7583965261)) (node (lf 139104127639757) (lf 9002902895471056437256) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 221195) (lf 3457357) (lf 221195) (lf 221195)) (node (lf 1548467) (lf 9150449838557864919070) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 792718756098211854) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192074417) (lf 8560117990604973473806) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 126456052375686) (lf 3244417) (lf 126456052375686) (lf 126456052375686)) (node (lf 12953559217) (lf 123158993305676) (lf 12953559217) (lf 12953559217)) (node (lf 8523620447) (lf 891803996086911014) (lf 8523620447) (lf 8523620447)) (node (lf 69826975031351) (lf 8781541981979301953572) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1204357) (lf 9372063017957968363734) (lf 8707908129171172032550) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 100066161770526) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 954875284611965060) (lf 138555109113976) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1843421) (lf 936845489918836784) (lf 1843421) (lf 1843421))) (node (node (lf 13624500363) (lf 8523751489) (lf 13624500363) (lf 13624500363)) (node (lf 132503030849709) (lf 138550679928886) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082885) (lf 8855446067257749012544) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642313) (lf 1130538762775740532) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161436819) (lf 3326247) (lf 14161436819) (lf 14161436819)) (node (lf 135802505339063) (lf 9298023790048298139676) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309215443) (lf 1130504670667014152) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574827) (lf 7305649320498383061004) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10551960982613777399822) (lf 3490145) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 131952938975276) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 747682760227078164) (lf 761931) (lf 761931)) (node (lf 2007157) (lf 9002839851673342902292) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 8121032761) (lf 9076843016143592292400) (lf 9463472261)) (node (lf 130303739076749) (lf 1638472) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 9371909854331165917228) (lf 44535120453701) (lf 44535120453701)) (node (lf 133056612319460) (lf 1130533261190987832) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112711552966797) (lf 3195139) (lf 112711552966797) (lf 112711552966797)) (node (lf 1089971177462849682) (lf 138551887888456) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8117504253868195217548) (lf 8855446071655795523656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425608) (lf 7674512142180183867400) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 810733704834072708) (lf 3178809) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 16443416787) (lf 1130538755527983112) (lf 16443416787) (lf 16443416787)) (node (lf 1144046262788374758) (lf 9002677718788222386190) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15033958558) (lf 3260781) (lf 15033958558) (lf 15033958558)) (node (lf 9298023808193998979228) (lf 136351522422836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1728667) (lf 1130500273559961622) (lf 1728667) (lf 1728667)) (node (lf 136905641320629) (lf 7674638250666331865110) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2617368583) (lf 1007723) (lf 8560181070686570725444) (lf 2617368583)) (node (lf 97318524510351) (lf 117659287601196) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455614601) (lf 9372080992216517935150) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 1130517868967493702) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154370575) (lf 3408145) (lf 3154370575) (lf 3154370575)) (node (lf 134702322573477) (lf 139652339056726) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407054862) (lf 9372062998708729348180) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727060930605) (lf 7674674271766769500168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782210711) (lf 3195205) (lf 118209782210711) (lf 118209782210711)) (node (lf 136351858475188) (lf 9297942726354516951070) (lf 136351858475188) (lf 136351858475188)) (node (lf 12617996332616565440534) (lf 1130533258238197772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 62129722695761) (lf 9076536752677232869390) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 56628540203047) (lf 3342711) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 138551351017536) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037)) (node (lf 9150688575524852891828) (lf 6789194542823244169252) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1122313) (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 1122313)) (node (lf 8781505959783715651726) (lf 139649654702126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 9150485880549023481910) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 1107999867945271376) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435924489) (lf 3522845) (lf 5435924489) (lf 5435924489)) (node (lf 1499191) (lf 9150296715071022415900) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 138001057775643) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057823949) (lf 8781587002582412951560) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 3457359) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 9298077834343338311710) (lf 1564851) (lf 1564851)) (node (lf 15101255893) (lf 1130512367651176462) (lf 15101255893) (lf 15101255893)) (node (lf 132507057660081) (lf 7305793436785970806798) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3154468875) (lf 95667980976156) (lf 3154468875) (lf 3154468875)) (node (lf 46734412161093) (lf 139651667968076) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 1044926383417786406) (lf 6376054815) (lf 6376054815)) (node (lf 113038991888536552793096246) (lf 8707800041680603316260) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 80273610948740) (lf 9372063017957162926262) (lf 7674674293757002055728) (lf 80273610948740)) (node (lf 97318390292645) (lf 116558836432926) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 7822230229749414133804) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1062946279485440048) (lf 876645) (lf 876645))) (node (node (lf 5167489035) (lf 8389599297) (lf 5167489035) (lf 5167489035)) (node (lf 1080969475564880044) (lf 116561118134336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 112713566560397) (lf 9150666030031676768320) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196222757368004680) (lf 7674476113383164837896) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 46732801122323) (lf 3506477) (lf 46732801122323) (lf 46732801122323)) (node (lf 100617327796375) (lf 9298077833243826683932) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 1130512367248523272) (lf 1744981) (lf 1744981)) (node (lf 7584210991) (lf 8707655913298387664908) (lf 7584210991) (lf 7584210991))) (node (node (lf 12819095695) (lf 3195235) (lf 12819095695) (lf 12819095695)) (node (lf 8389107757) (lf 109962840309806) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 1130504671472320532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329415221) (lf 8560226080294565445652) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 10000375941) (lf 16712130793) (lf 8560172056890246201400) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 1835104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 9298276000423524368428) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 891820488761327684) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707914) (lf 3326211) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 29140480991253) (lf 131955086458956) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 9372026963314640552008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 7305586267904576503816) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957683957892) (lf 3359035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023605) (lf 136350046027806) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443416773) (lf 1130485979237498892) (lf 16443416773) (lf 16443416773)) (node (lf 1144046262788341934) (lf 7674521152677973508110) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 55528894341157) (lf 3342703) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 109963377180726) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 936833944711200790) (lf 1810525) (lf 1810525)) (node (lf 139104933028053) (lf 8707691947592964833302) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4765048839) (lf 2056427) (lf 8707800059272789360708) (lf 4765048839)) (node (lf 131403519221927) (lf 138550008840236) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399365) (lf 9298023803242437673012) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 1130533262130511942) (lf 15369543845) (lf 15369543845))) (node (node (lf 86871016292486) (lf 3358995) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702859493557) (lf 136355548954736) (lf 134702859493557) (lf 134702859493557)) (node (lf 7583965261) (lf 9372026976508780085344) (lf 7583965261) (lf 7583965261)) (node (lf 110016824881924623630630956) (lf 7305793433487435923464) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963870386419851410) (lf 3342661) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499755) (lf 7822230222052832739358) (lf 499755) (lf 499755)) (node (lf 16577650899) (lf 1107970729880502284) (lf 16577650899) (lf 16577650899)) (node (lf 7584161873) (lf 7674593210272011567118) (lf 7584161873) (lf 7584161873))) (node (node (lf 1324114369164140550) (lf 3391869) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 17114325167) (lf 117661166649416) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 1130517866685792292) (lf 16980353237) (lf 16980353237)) (node (lf 69827109511283) (lf 7674674287159932289060) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 109960357789828) (lf 1148555360443678910) (lf 9076861048134287851600) (lf 109960357789828)) (node (lf 35737416622125) (lf 112162266251316) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388921925) (lf 9298276005921082507318) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 1099005862830047336) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023080049508360) (lf 3473695) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 31339772698647) (lf 100066027552796) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 698136016694919176) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057627309) (lf 9076842994153359736840) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10478164998020038606868) (lf 3539285) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 9298239963929923944478) (lf 1466539) (lf 1466539)) (node (lf 16711950551) (lf 1130517865209397262) (lf 16711950551) (lf 16711950551)) (node (lf 8892402629997261095088) (lf 8781541969884674048014) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15772000427) (lf 109961632350236) (lf 15772000427) (lf 15772000427)) (node (lf 11953868503918762827780) (lf 139652204838996) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15101321431) (lf 1071947981182058534) (lf 15101321431) (lf 15101321431)) (node (lf 136905775538359) (lf 8707908128071660404772) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 2483101701) (lf 66528440393833) (lf 7305793455477668479024) (lf 2483101701)) (node (lf 130303739125901) (lf 136350046027806) (lf 130303739125901) (lf 130303739125901)) (node (lf 127008023060679) (lf 9371765739143089799212) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 1098975076504469552) (lf 942187) (lf 942187))) (node (node (lf 5167751181) (lf 8121098337) (lf 5167751181) (lf 5167751181)) (node (lf 131954281685164) (lf 136352327729216) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912724033677) (lf 9372062987713613070400) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404873) (lf 7231763262812585050120) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182981059645553156100) (lf 3506479) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802505322663) (lf 9372026939125384740892) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327672045637) (lf 1130531058946473992) (lf 64327672045637) (lf 64327672045637)) (node (lf 110621361578709332567834670) (lf 9076626823570268815372) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12953313437) (lf 3178857) (lf 12953313437) (lf 12953313437)) (node (lf 12953559197) (lf 123156980039726) (lf 12953559197) (lf 12953559197)) (node (lf 2056413) (lf 1130517865612050452) (lf 2056413) (lf 2056413)) (node (lf 68727329169461) (lf 7305649325995941199894) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221666949) (lf 136905641238713) (lf 9076689898154307928120) (lf 13221666949)) (node (lf 26941189316623) (lf 2080894) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 9371765740242601426990) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1130531062973005892) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154239499) (lf 3514795) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864357) (lf 123159530176596) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436399631) (lf 9298113888429124780108) (lf 5436399631) (lf 5436399631)) (node (lf 16040943819) (lf 7305658325498614562824) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 3350935) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405189058732695604) (lf 7527046288075924013086) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 134704470204565) (lf 1130500272888872972) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211053) (lf 6789140487533087719438) (lf 7584211053) (lf 7584211053))) (node (node (lf 99517413499013) (lf 3195253) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 136351656640566) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 1130534358420930582) (lf 6510321693) (lf 6510321693)) (node (lf 136905641074869) (lf 9076689879462610255894) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13355786375) (lf 139104664527069) (lf 9076861041537218084932) (lf 13355786375)) (node (lf 131403384971431) (lf 105564793733166) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 9371900851529957670964) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 3277079) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460773) (lf 139654620758136) (lf 134702859460773) (lf 134702859460773)) (node (lf 794705) (lf 9298276037806919712880) (lf 794705) (lf 794705)) (node (lf 110016824881924623227781164) (lf 9002893888271801679880) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1269787) (lf 3293511) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 9297969747952281223198) (lf 516139) (lf 516139)) (node (lf 14967038103) (lf 738675560569667598) (lf 14967038103) (lf 14967038103)) (node (lf 132507192107241) (lf 7674638246268285353998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 127005875298439) (lf 3383707) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806208975238779568176) (lf 138551887888456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353181) (lf 1130500274633703462) (lf 16980353181) (lf 16980353181)) (node (lf 69826975260759) (lf 8707745998485074772004) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13422895236) (lf 8523849849) (lf 13422895236) (lf 13422895236)) (node (lf 62126769446959) (lf 138550545711156) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 1130534364192292972) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 123155772080156) (lf 65424633159703) (lf 65424633159703)) (node (lf 1080987069898653896) (lf 698140414741495816) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127393965) (lf 6051171644292049518604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12684861581) (lf 3391835) (lf 12684861581) (lf 12684861581)) (node (lf 2056363) (lf 9372080983420424912926) (lf 2056363) (lf 2056363)) (node (lf 16711852233) (lf 1130533258372415502) (lf 16711852233) (lf 16711852233)) (node (lf 1990771) (lf 8707800029585975410702) (lf 1990771) (lf 1990771))) (node (node (lf 1417261) (lf 131951865233436) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 139652339056726) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 828759098861748272) (lf 14967038111) (lf 14967038111)) (node (lf 136905775440087) (lf 7674638259462424887334) (lf 136905775440087) (lf 136905775440087)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 140204310323415) (lf 8781541983078813581350) (lf 1161938600137375748)) (node (lf 59926403915789) (lf 94568603549726) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907840311429) (lf 136355548954736) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348688) (lf 891809487940616219) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624254603) (lf 8523817057) (lf 13624254603) (lf 13624254603)) (node (lf 7583834161) (lf 117659958689846) (lf 7583834161) (lf 7583834161)) (node (lf 100344827885064449117683724) (lf 9371900858127027437632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642341) (lf 1130538762238869612) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 3211559) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 8855247889082935050268) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150867) (lf 792718755695558664) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 7674512144379207122956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551816850382935736334) (lf 3375457) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 116559775957036) (lf 4362575917) (lf 4362575917)) (node (lf 136354475983048) (lf 1107970730014720014) (lf 136354475983048) (lf 136354475983048)) (node (lf 16577880275) (lf 7305649324896429572116) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 8121131113) (lf 8560226095687728234544) (lf 2483200005)) (node (lf 130304812916909) (lf 1474612) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575462789254) (lf 9371864818334892130348) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 14167666970339759226944) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 123158724870216) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 9150548940839411433544) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579048063176) (lf 9002650693891923230728) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117108525670533) (lf 3359031) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 95668115193886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200348022960848916) (lf 1098963530357309448) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140203907735727) (lf 9076861010750892507148) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15033680028) (lf 3342697) (lf 15033680028) (lf 15033680028)) (node (lf 12684992669) (lf 112162266251316) (lf 12684992669) (lf 12684992669)) (node (lf 1826971) (lf 1130538756333289492) (lf 1826971) (lf 1826971)) (node (lf 112434676557187076642734132) (lf 6789194535126662774806) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 2617319431) (lf 1024123) (lf 9076861034940148318264) (lf 2617319431)) (node (lf 91277957943850287122169894) (lf 109962706092076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 110514274869385) (lf 9371864819434403758126) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 1130537660042870852) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 3293449) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879407054918) (lf 9372062994310682837068) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68727060930667) (lf 7674638242969750470664) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118209782145171) (lf 3506497) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897460) (lf 7379481342685233922078) (lf 105565532897460) (lf 105565532897460)) (node (lf 52232641372183) (lf 1130517865075179532) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856913457) (lf 8707601871202370748430) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 125356406513796) (lf 3252619) (lf 125356406513796) (lf 125356406513796)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 1130504672546062372) (lf 6241755165) (lf 6241755165)) (node (lf 9298276040563618513108) (lf 7305658340891777351716) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13355901063) (lf 9335178535360133824700) (lf 8707908146763358076998) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 131953073193006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 7896071254737473241142) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1071971070926241872) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435940873) (lf 3440925) (lf 5435940873) (lf 5435940873)) (node (lf 9002839869819446395028) (lf 6641539521041959993372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223433) (lf 85221681618958) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639725) (lf 9076689871766028861448) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286299) (lf 3490125) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 9150485867354883948574) (lf 1548459) (lf 1548459)) (node (lf 122609976533143) (lf 882790748645785614) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507191877809) (lf 8781478919489890746382) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1035927981531652230) (lf 86871887822876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12953526449) (lf 131955086458956) (lf 12953526449) (lf 12953526449)) (node (lf 6510338079) (lf 1130512369261789222) (lf 6510338079) (lf 6510338079)) (node (lf 113039213253971786519593046) (lf 9002902910864219226148) (lf 113039213253971786519593046) (lf 113039213253971786519593046))))) (node (node (node (node (lf 1138823) (lf 9372063017957968363702) (lf 9076861025044543668262) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 105563719991326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026932878649892996) (lf 139654620758136) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101305041) (lf 1130517867491098672) (lf 15101305041) (lf 15101305041))) (node (node (lf 7453250302387237781643) (lf 8523620417) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 139650191573046) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323595) (lf 9150593972437638709312) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751488355205487820872) (lf 5239505895649074839560) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7748434236364146507923) (lf 3375405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9371810766343270563868) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 882790748243132424) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929839) (lf 7674584201973245181964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86441664369572064459407374) (lf 3514795) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 136350985551916) (lf 4094074909) (lf 4094074909)) (node (lf 778315) (lf 1130494775867523092) (lf 778315) (lf 778315)) (node (lf 68727597867123) (lf 8707745989688981749780) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 10000343173) (lf 136905775554793) (lf 9076861030542101807152) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 1671244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 9150666019036560490540) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1130534360702631992) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3219847) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 139651399532616) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 9150593976835685220424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117024664621465800) (lf 8559955857719852957704) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 954848892909928580) (lf 3211577) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 112160789856286) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 698136016963354636) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 6051207674188580175886) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15033958556) (lf 3309933) (lf 15033958556) (lf 15033958556)) (node (lf 1564735) (lf 138550545711156) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1130504671606538262) (lf 2056395) (lf 2056395)) (node (lf 139104664576213) (lf 9076590800270807924758) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764852231) (lf 2072827) (lf 8707755023276515573828) (lf 4764852231)) (node (lf 131403519221931) (lf 123156845821996) (lf 131403519221931) (lf 131403519221931)) (node (lf 15638012103) (lf 7822284277342989189172) (lf 15638012103) (lf 15638012103)) (node (lf 15906676901) (lf 1044943975603830854) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3457297) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 131956428636256) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407022094) (lf 9372081013107238862932) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 62129722466349) (lf 8560117987306438590472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145159) (lf 3227973) (lf 118209782145159) (lf 118209782145159)) (node (lf 136352328261814) (lf 6715425577628246376478) (lf 136352328261814) (lf 136352328261814)) (node (lf 12618104422856248672278) (lf 1071941932861472780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 62129722695729) (lf 6494001589552452780046) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1324087980348203014) (lf 3449251) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819292319) (lf 139650862661696) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 936838887815544859) (lf 16980386013) (lf 16980386013)) (node (lf 9298262528114529304756) (lf 7305703376888051138596) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4899020807) (lf 140204310388959) (lf 9076843033735778336848) (lf 4899020807)) (node (lf 8781505959783715618958) (lf 100067638165556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 8855401025763917086774) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 1130538760359821392) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219405) (lf 3359007) (lf 5436219405) (lf 5436219405)) (node (lf 31339772796967) (lf 9297870667660967264284) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 138005084799003) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823917) (lf 9002947931467330224136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1286173) (lf 3539279) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 9150539910550412492830) (lf 1564843) (lf 1564843)) (node (lf 14430150857) (lf 936826793187565582) (lf 14430150857) (lf 14430150857)) (node (lf 132506789224625) (lf 7674728318260832927758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7181000715) (lf 98966515908636) (lf 7181000715) (lf 7181000715)) (node (lf 55531042086981) (lf 131955623329876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040479) (lf 1130531060959739942) (lf 1040479) (lf 1040479)) (node (lf 113039213253971785714155574) (lf 8781587017975575740452) (lf 113039213253971785714155574) (lf 113039213253971785714155574))))) (node (node (node (node (lf 1089541) (lf 9372058511608756486326) (lf 8707691961886615994416) (lf 1089541)) (node (lf 97318390292621) (lf 117658348077086) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839069255) (lf 8855247897879028072492) (lf 5839069255) (lf 5839069255)) (node (lf 942181) (lf 1130533260654116912) (lf 942181) (lf 942181))) (node (node (lf 5167489029) (lf 8389533793) (lf 5167489029) (lf 5167489029)) (node (lf 131953275027628) (lf 117660629778496) (lf 131953275027628) (lf 131953275027628)) (node (lf 130305886871693) (lf 9298239982621621616704) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282196226605860044872) (lf 8707493781512778776584) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46732801187861) (lf 3359023) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 9371864809538799108124) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135158341) (lf 936833943771676680) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523735147) (lf 7674674273965792755724) (lf 8523735147) (lf 8523735147))) (node (node (lf 14966579343) (lf 3228003) (lf 14966579343) (lf 14966579343)) (node (lf 8389107741) (lf 112161863598126) (lf 8389107741) (lf 8389107741)) (node (lf 1827037) (lf 1130511268542185492) (lf 1827037) (lf 1827037)) (node (lf 68727597867093) (lf 8707800032884510294036) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074117765) (lf 136905775456441) (lf 7674737348549831868472) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1966192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 9372062976718496792620) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 1130512371275055172) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 136353133035596) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436432455) (lf 9298276015816687157320) (lf 5436432455) (lf 5436432455)) (node (lf 16040960235) (lf 8707538817509052563464) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248516) (lf 3391803) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405158271937331252) (lf 138549069316126) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14295802005) (lf 738675560435449868) (lf 14295802005) (lf 14295802005)) (node (lf 1144045712696983726) (lf 9076473702282449567758) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1315079681447600132) (lf 3457393) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8523358271) (lf 112162400469046) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 1130517865746268182) (lf 6510321749) (lf 6510321749)) (node (lf 139104933028021) (lf 8781478923887937257494) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 9597689991) (lf 2072701) (lf 9002947964452679057476) (lf 9597689991)) (node (lf 105015240155279) (lf 139649520484396) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035269) (lf 7822338320538517733428) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 1071965573368102982) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95667109314694) (lf 3195157) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (node (lf 663629) (lf 9298276029010826690656) (lf 663629) (lf 663629)) (node (lf 110016382146554406048989228) (lf 7674728314962298044424) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870385950048390) (lf 3162439) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499739) (lf 7896017198347805163550) (lf 499739) (lf 499739)) (node (lf 14430134423) (lf 1130538755796418572) (lf 14430134423) (lf 14430134423)) (node (lf 7584161841) (lf 6789194530728616263694) (lf 7584161841) (lf 7584161841))) (node (node (lf 10847144912193109417990) (lf 3416479) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114325151) (lf 123158724870216) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1062939682415673380) (lf 14832803997) (lf 14832803997)) (node (lf 69827109511255) (lf 8707691955289546227748) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 109960357789828) (lf 1148555360443547838) (lf 9076861061328427384936) (lf 109960357789828)) (node (lf 3288719405) (lf 117659824472116) (lf 3288719405) (lf 3288719405)) (node (lf 59928551710789) (lf 9372062982216054931510) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 1130537662458789992) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023082331226124) (lf 3490079) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 65424767508519) (lf 109961632350236) (lf 65424767508519) (lf 65424767508519)) (node (lf 131955422757064) (lf 1130481580922486792) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127590605) (lf 8781713103371979554824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606860) (lf 3359063) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 9372026940224896368670) (lf 1466523) (lf 1466523)) (node (lf 16711868617) (lf 1044920335231418382) (lf 16711868617) (lf 16711868617)) (node (lf 1085498367919390896) (lf 9002902898769591320590) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 11953940561512800755716) (lf 123159664394326) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17114603743) (lf 1130534359494672422) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672231) (lf 9076861023945032040484) (lf 140204444672231) (lf 140204444672231))))) (node (node (node (node (lf 4630585349) (lf 66528440393785) (lf 7674728336952530599984) (lf 4630585349)) (node (lf 103915728511141) (lf 138549069316126) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023044231) (lf 7822338316140471222316) (lf 127008023044231) (lf 127008023044231)) (node (lf 1594336947366314084) (lf 1130537658700693552) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 42334217805837) (lf 8121098305) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 138551351017536) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301325) (lf 9372081002112122585152) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915977) (lf 7305550239107557474312) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516339626131) (lf 3522863) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 9298275991627431346204) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 1062934733338279944) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735787) (lf 8707754992490189996044) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15100797085) (lf 3211625) (lf 15100797085) (lf 15100797085)) (node (lf 16980123837) (lf 131953073193006) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587)) (node (lf 112434676557187077582389332) (lf 7674584207470803320854) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 13221798021) (lf 16712114361) (lf 8560226100085774745656) (lf 13221798021)) (node (lf 61026184060967) (lf 95669054717996) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 8855301942174068244526) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1062957274601717828) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239495) (lf 3547567) (lf 3154239495) (lf 3154239495)) (node (lf 64325255864341) (lf 131955623329876) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747471) (lf 9371900864724097204300) (lf 7449747471) (lf 7449747471)) (node (lf 16040943787) (lf 8707610875103090622472) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256632915856606773254) (lf 3375425) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 9150359766565317345310) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 1130504670935449612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946257) (lf 7231862345302922264590) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 125906229502117) (lf 3277173) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 138550679928886) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 1130537656955863062) (lf 6241820749) (lf 6241820749)) (node (lf 139104664461525) (lf 8707800033984021921814) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10134610055) (lf 1139548161054703836) (lf 8560226107782356140102) (lf 10134610055)) (node (lf 131403384971407) (lf 109962840309806) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638077641) (lf 9150666023434607001652) (lf 15638077641) (lf 15638077641)) (node (lf 7047274567) (lf 1044949473161969744) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739465) (lf 3293463) (lf 1006739465) (lf 1006739465)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 925777) (lf 9372063014101892137072) (lf 925777) (lf 925777)) (node (lf 139104396091627) (lf 7674737322161552801800) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 237595) (lf 3342663) (lf 237595) (lf 237595)) (node (lf 417835) (lf 9297978755151535980574) (lf 417835) (lf 417835)) (node (lf 16577650887) (lf 1130493675953225742) (lf 16577650887) (lf 16577650887)) (node (lf 132507192107217) (lf 8781442890692871716878) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100067236438150) (lf 3408255) (lf 100067236438150) (lf 100067236438150)) (node (lf 12953575609) (lf 139651399532616) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 1130504672680280102) (lf 1826911) (lf 1826911)) (node (lf 69826975260727) (lf 7674737337554715590692) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1138699) (lf 8523849841) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 139650057355316) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162573) (lf 9298077853035035983936) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 1130537662727225452) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3260709) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 136349911810076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 6493893502061884063756) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832345229) (lf 3440987) (lf 14832345229) (lf 14832345229)) (node (lf 2056347) (lf 100067101294636) (lf 2056347) (lf 2056347)) (node (lf 16711950537) (lf 1071941932995690510) (lf 16711950537) (lf 16711950537)) (node (lf 7986913395) (lf 8781587005880947834894) (lf 7986913395) (lf 7986913395))) (node (node (lf 59926403964965) (lf 136349911810076) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 131956428636256) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 828759096714264624) (lf 17114587295) (lf 17114587295)) (node (lf 136905775440055) (lf 7305739406784581795878) (lf 136905775440055) (lf 136905775440055)))))) (node (node (node (node (node (lf 1106053) (lf 140204310323383) (lf 9076689888258703278118) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 95668115193886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125908377182341) (lf 138554572243056) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843423) (lf 891809493645049904) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 8523817025) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333678124) (lf 131953610063926) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100344827939109294114947084) (lf 9150548936441364922432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227529) (lf 1130537662861443182) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013723795) (lf 3260711) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8855301932278463594524) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 1130500272620437512) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 6493992581253686394892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960965571011592206) (lf 3408225) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 136354475966664) (lf 1130538755930636302) (lf 136354475966664) (lf 136354475966664)) (node (lf 16577880243) (lf 7674584206371291693076) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 8121131065) (lf 8707800048277673082928) (lf 4630683653)) (node (lf 130304007577741) (lf 1490998) (lf 130304007577741) (lf 130304007577741)) (node (lf 126458200121478) (lf 9298113870836938735660) (lf 126458200121478) (lf 126458200121478)) (node (lf 1990887) (lf 1130517868027969592) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3162371) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 131954818023496) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629901) (lf 9298122893429356281928) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117024664621465828) (lf 6789068426640514777096) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 117110136348821) (lf 3408183) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 100066161770526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879316) (lf 1130537656016338952) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773485231) (lf 6051198666989325418510) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 123158188507292) (lf 3195245) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091053) (lf 116560312827956) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 1130494776001740822) (lf 1728715) (lf 1728715)) (node (lf 139104933028083) (lf 7231916392896497319958) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4764803079) (lf 1040507) (lf 9076870042139403075640) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 112161729380396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399367) (lf 9298113871936450363438) (lf 14027399367) (lf 14027399367)) (node (lf 15638241445) (lf 1130538759554515012) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080497675) (lf 3326217) (lf 2080497675) (lf 2080497675)) (node (lf 134702591025331) (lf 136353804124246) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423588385046542) (lf 9150666041026793046100) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792478797) (lf 7231952413996934955016) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488007) (lf 3547567) (lf 100615985488007) (lf 100615985488007)) (node (lf 1116998273120780468) (lf 8855220868584682405918) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426780905495) (lf 1130531059214909452) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584210993) (lf 8781388847497343172622) (lf 7584210993) (lf 7584210993))) (node (node (lf 1026919682631049348) (lf 3277175) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575583) (lf 131954281152576) (lf 12953575583) (lf 12953575583)) (node (lf 8389369885) (lf 882795697320525860) (lf 8389369885) (lf 8389369885)) (node (lf 9298276040563618513076) (lf 7674593222366639472676) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 13356032135) (lf 2089087) (lf 9076843028238220197958) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 136351119769646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 630859) (lf 9150449851752004452406) (lf 630859) (lf 630859)) (node (lf 7986798663) (lf 1130534362313244752) (lf 7986798663) (lf 7986798663))) (node (node (lf 5436219407) (lf 3473693) (lf 5436219407) (lf 5436219407)) (node (lf 9002857884217955877012) (lf 6715326497336932417564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7583965257) (lf 137999849668635) (lf 7583965257) (lf 7583965257)) (node (lf 130307900154029) (lf 8560226073697495678984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302683) (lf 3359055) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 7822338308443889827870) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 1130511268139532302) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856721) (lf 9002839848374808018958) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400875) (lf 1277980) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 136353133035596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778327) (lf 936839992360697894) (lf 778327) (lf 778327)) (node (lf 113039213253971786519593014) (lf 9076689887159191650340) (lf 113039213253971786519593014) (lf 113039213253971786519593014))))) (node (node (node (node (lf 1204359) (lf 9372063017957968232630) (lf 7231952435987167510576) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 109961766567966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1026937276696404100) (lf 139654889193596) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1843409) (lf 1044931880975925296) (lf 1843409) (lf 1843409))) (node (node (lf 1155085) (lf 8389599345) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 109964048269376) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082829) (lf 9298167925027583557696) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044900) (lf 6493884492663606050824) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1220629) (lf 3391789) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 7822338307344378200092) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309182611) (lf 1130511267736879112) (lf 16309182611) (lf 16309182611)) (node (lf 8523751535) (lf 6789194529629104635916) (lf 8523751535) (lf 8523751535))) (node (node (lf 10671546511) (lf 3539297) (lf 10671546511) (lf 10671546511)) (node (lf 8389107765) (lf 100067235512366) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 792718756500865044) (lf 680011) (lf 680011)) (node (lf 66528306159701) (lf 7674737328758622568468) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11074084997) (lf 16712130805) (lf 7305793459875714990136) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1736788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 9298239971626505338924) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1130537659237564472) (lf 7315726437) (lf 7315726437))) (node (node (lf 918820095354028164) (lf 3285391) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638579237) (lf 116561923440716) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 9150666034429723279432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621449416) (lf 6124994647185017716744) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 954862087519248530) (lf 3277113) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524279136309) (lf 123155906297886) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443482325) (lf 1130481581190922252) (lf 16443482325) (lf 16443482325)) (node (lf 1080995317913796782) (lf 6493929531958414721038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1351717) (lf 3162479) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 139650057355316) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1130511268676403222) (lf 1663131) (lf 1663131)) (node (lf 139104664576181) (lf 7231952421693516349462) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617434119) (lf 2089211) (lf 9002902928456405270596) (lf 2617434119)) (node (lf 105015240155303) (lf 131952938975276) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490512009) (lf 8855301945472603127860) (lf 13490512009) (lf 13490512009)) (node (lf 16443547845) (lf 1130531063107223622) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3490065) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 9002839845076273135624) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 819742003734659206) (lf 3260741) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261812) (lf 7084360459103108497438) (lf 136352328261812) (lf 136352328261812)) (node (lf 103367511432038389123694614) (lf 1130534357749841932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584194641) (lf 7231871352502177021966) (lf 7584194641) (lf 7584194641))) (node (node (lf 1324114369164197927) (lf 3187075) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 17114325175) (lf 112163608428616) (lf 17114325175) (lf 17114325175)) (node (lf 15101304989) (lf 936838892849070116) (lf 15101304989) (lf 15101304989)) (node (lf 9298276040562678857908) (lf 7674638258362913259556) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1188989884648439812) (lf 140204310388927) (lf 8781713142954398154832) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 105565196386356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128656552321162) (lf 9371909859828724056118) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577798375) (lf 1130533264412213352) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436219401) (lf 3408159) (lf 5436219401) (lf 5436219401)) (node (lf 65424767508531) (lf 9371657643955939688476) (lf 65424767508531) (lf 65424767508531)) (node (lf 132506252353741) (lf 698134917183275016) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091597) (lf 9076734907762302648328) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10478020865789331144716) (lf 3391829) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 9298113863140357341214) (lf 1564827) (lf 1564827)) (node (lf 16711868629) (lf 936833944174329870) (lf 16711868629) (lf 16711868629)) (node (lf 1085498367919587536) (lf 7674737325460087685134) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11745468587) (lf 100066027552796) (lf 11745468587) (lf 11745468587)) (node (lf 46734412128261) (lf 136353669906516) (lf 46734412128261) (lf 46734412128261)) (node (lf 778271) (lf 1062940781927301158) (lf 778271) (lf 778271)) (node (lf 140204444672243) (lf 9002947946860493013028) (lf 140204444672243) (lf 140204444672243))))) (node (node (node (node (lf 872488965) (lf 2039929) (lf 9002839867066505691184) (lf 872488965)) (node (lf 95119232770189) (lf 123155906297886) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839052807) (lf 7527091331768779194412) (lf 5839052807) (lf 5839052807)) (node (lf 876647) (lf 1071953478740197424) (lf 876647) (lf 876647))) (node (node (lf 3020136461) (lf 8389533761) (lf 3020136461) (lf 3020136461)) (node (lf 1080969475564880044) (lf 123158187999296) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510062301381) (lf 9372026958916594040896) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282196226605860028488) (lf 6493893499862860808200) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10182836931262867980292) (lf 3408175) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418967) (lf 9298113862040845713436) (lf 135801968418967) (lf 135801968418967)) (node (lf 46734814781461) (lf 1130517864806744072) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449960495) (lf 8707691942095406694412) (lf 7449960495) (lf 7449960495))) (node (node (lf 105014031999119) (lf 3309923) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 116559910174766) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 1130512368053829652) (lf 1810643) (lf 1810643)) (node (lf 68727597867061) (lf 8707908119275567382548) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13221601413) (lf 16712130745) (lf 8560181064089500958776) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 2031736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 9372080991117006307372) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 936856485035114564) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538930286613) (lf 138552156323916) (lf 33538930286613) (lf 33538930286613)) (node (lf 6376005703) (lf 9372062992111659581512) (lf 6376005703) (lf 6376005703)) (node (lf 15906726091) (lf 7674584199774221926408) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3473723) (lf 1237015) (lf 1237015)) (node (lf 1405189058262908980) (lf 139648580960286) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16443416725) (lf 1130494775330652172) (lf 16443416725) (lf 16443416725)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 1315106069726666756) (lf 3482023) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4228309039) (lf 123157516910646) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130531059885998102) (lf 6510321741) (lf 6510321741)) (node (lf 136905641205973) (lf 8707745990788493377558) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10134560903) (lf 8389566573) (lf 8707908145663846449220) (lf 10134560903)) (node (lf 131403519221903) (lf 98967723868206) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012101) (lf 8855355988668131672116) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988618) (lf 3277077) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025317) (lf 139654083887216) (lf 134702591025317) (lf 134702591025317)) (node (lf 663625) (lf 9372063005305799114848) (lf 663625) (lf 663625)) (node (lf 110016824881924623630434348) (lf 8560172030501967134728) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 963870386419851398) (lf 3211591) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007677) (lf 8855247890182446678046) (lf 1007677) (lf 1007677)) (node (lf 14967038151) (lf 698140415144149006) (lf 14967038151) (lf 14967038151)) (node (lf 62129454063665) (lf 7231916388498450808846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100617059360903) (lf 3473789) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 1130537657895387172) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511223) (lf 7305793448880598712356) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 109960357789828) (lf 1148555359906676926) (lf 9076870070726705397868) (lf 109960357789828)) (node (lf 62125695688749) (lf 131953475846196) (lf 62125695688749) (lf 62125695688749)) (node (lf 42336231399437) (lf 7822338327135587500096) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 1130538761970434152) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023082331226120) (lf 3522847) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 65424767508503) (lf 116558702215196) (lf 65424767508503) (lf 65424767508503)) (node (lf 131956429430988) (lf 698139315229851656) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127590573) (lf 9003074032256896827400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85837127663780156267462668) (lf 3424599) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 9298275992726942973982) (lf 2056371) (lf 2056371)) (node (lf 15101239497) (lf 1130531059349127182) (lf 15101239497) (lf 15101239497)) (node (lf 1085498367650955440) (lf 9076689875064563744782) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15772016811) (lf 116558702215196) (lf 15772016811) (lf 15772016811)) (node (lf 11953940565910847266820) (lf 136353804124246) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101321375) (lf 1130537658029604902) (lf 15101321375) (lf 15101321375)) (node (lf 140204444672215) (lf 6789194543922755797030) (lf 140204444672215) (lf 140204444672215))))) (node (node (node (node (lf 1409392645) (lf 8121147497) (lf 7674737344151785357360) (lf 1409392645)) (node (lf 97318390243469) (lf 139648580960286) (lf 97318390243469) (lf 97318390243469)) (node (lf 126458200129735) (lf 8855355984270085161004) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892581) (lf 1107982275759226928) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 8120967233) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 139650862661696) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 8855355999663247949896) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803301) (lf 7674485120582419595272) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117108525670547) (lf 3244337) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 9372062967922403770396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 1130533257969762312) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192090799) (lf 8707800028486463782924) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15101075615) (lf 3228009) (lf 15101075615) (lf 15101075615)) (node (lf 12685058221) (lf 138550143057966) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 112434676557187077582389300) (lf 6494001593950499291158) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1105927) (lf 16712016057) (lf 8781587028970692018232) (lf 1105927)) (node (lf 61026184060943) (lf 98967589650476) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 9150449847353957941294) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1130533261996294212) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 3178761) (lf 3154370575) (lf 3154370575)) (node (lf 64324987297813) (lf 136353669906516) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449698375) (lf 9150666036628746534988) (lf 7449698375) (lf 7449698375)) (node (lf 15772246187) (lf 6789194527430081380360) (lf 15772246187) (lf 15772246187))) (node (node (lf 10256777031044682629126) (lf 3408193) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136901614297269) (lf 9297933719155262193694) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 1130511268005314572) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 7305649321597894688782) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 98967590576260) (lf 3309941) (lf 98967590576260) (lf 98967590576260)) (node (lf 8523341871) (lf 139650191573046) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 1107970730551590934) (lf 8389369941) (lf 8389369941)) (node (lf 139104664461493) (lf 9076734915458884042774) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208351879) (lf 1139548161054703804) (lf 8707800060372300988486) (lf 11208351879)) (node (lf 105015105872015) (lf 112161863598126) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399305) (lf 9298276004821570879540) (lf 14027399305) (lf 14027399305)) (node (lf 7047274535) (lf 1130531063778312272) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288457229) (lf 3326231) (lf 3288457229) (lf 3288457229)) (node (lf 6936804533563976614036) (lf 86871887822876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 9372081028500401651824) (lf 5436448841) (lf 5436448841)) (node (lf 132507057873101) (lf 8560181037701221892104) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 253979) (lf 3375437) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 7527136360068471586846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14430036119) (lf 747682759824424974) (lf 14430036119) (lf 14430036119)) (node (lf 132507192107185) (lf 7305739393590442262542) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 126456052433063) (lf 3473791) (lf 126456052433063) (lf 126456052433063)) (node (lf 106115557171377) (lf 116561923440716) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338135) (lf 882796796832153638) (lf 6510338135) (lf 6510338135)) (node (lf 65428660084791) (lf 8560181053094384680996) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1006739467) (lf 8523849825) (lf 1006739467) (lf 1006739467)) (node (lf 4362477613) (lf 105565330604086) (lf 4362477613) (lf 4362477613)) (node (lf 59929625468997) (lf 9371864829330008408128) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 1108015258624950299) (lf 15503777959) (lf 15503777959))) (node (node (lf 82814444134824463330082835) (lf 3309861) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104703966975552176150) (lf 7527046286976412385308) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 738675560167014408) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 6789041407241773760524) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 121506572181645) (lf 3473755) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 105564659515436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123159665344712) (lf 1130534357884059662) (lf 123159665344712) (lf 123159665344712)) (node (lf 16577896691) (lf 9076734911060837531662) (lf 16577896691) (lf 16577896691))) (node (node (lf 26941055082509) (lf 138548935098396) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713432342661) (lf 136354475212896) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144037465621446814) (lf 1130504673351368752) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 136905775308983) (lf 8707745999584586399782) (lf 136905775308983) (lf 136905775308983)))))))
set_option maxRecDepth 524288 in
private def p39510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d41d08155020e442a88ec047008200fc17590f122360bfc7a680451ea211747b8860f035a09241278d6b1ad244740aa810706fe0e84514911f865a289288ec047008215842ba8f77104628da88dc03f2233157c2238420a22f0bac88851158ce2108a888c03f21ad44364458a549f4f157c22384249e9b03a40758043008a011c01f8f4d1f563ea42238fa69e9b03a40758045008e010401f90f11eb23d3433f8423088e3d6a878c18f21e143a632c8633000243a4349809b134a24060db88b5916a2402046c16b0119442e127824906fd441e85e83f6a20b3cc41288fa09f3f3ccc1288fa28a9f19dc246c67f04cd0bfe17f816d091a023c03680eb01d2153c04c81a507d2010401f8a2d220e3e7c5154ffb911221fc6174f2fa176358a526c01102b127ce61a8891186d23b61e283e688ef441447642ff8a9e123417f82eb01d203ac0478043008e010401f910713e611c423b89e702ca0e6c0d083c5149a07bc8568f2f03de0f1427b875d04d6099c069801103c6053c33f8fa89e5f38347d58f5706fd29365028a4d02be06142f290fc93e7153c883848d05fe03a4075806d011e3cbc7fd89f3148a2a841cd81a1215a44345524f2fa20e0f141758043008a011c020803f1e5d43f626390f5a1a223ca2a7c48d05fe0bac07480eb00da023c0218045008e010401f80970136153c7fd89f3154205941cd85d90302443c7d34ffb807e0104023804305d6153c7fd8f5b1f5643c60698011029d3fee02080470086153c7fd8047008243f27fdc2eb0086011c01f80d30022053c8784f9fa1da13ac8854f2f9ff605941cd90f51f3e213c7978f591e9a055c7ab85f90ace0dfc12d88789f3f213c1e28043008a011c01f80d30022053c7d48f9f0cfe098421385f910ed43d61cd8165007e0104023804305d6153c5568ab90bb2060488790f49ff70f144fa81a513e628042fa84eb109e21dc7ad82611ff522de42788768a9f0a342a789e7146a06844448a328a9f0f1450189e71476057c0c281a1109e23c44798a33116e22e42f2897712d6131c266858f0e12430443b87d10bf2153c518510d8de6222455350f78d6a1caa246c48d220e067c07480eb00da023c87c809921ee29145508aa5073242b437986fb22032a9c44a8aaaa1ef441c023804121ee3d6c87ec4471eb143de0218047031e43d67d590f1888e3ea2246c09721f10bfe07480eb00da010c0228047008200fc17f848d21ed3e9e7d48f9f141f19fc21149f98cfa078a246d0fd07720edc4fc8a0721fa27e41dc83b707760eb417590f521e205b404c8a1f034a283c508884f091a17d47d384eb10ea055c2b3901ea1e343d41758a17218e213c50281a5141e0e640f7816506fe44447abc107029d27e61db808f13f2026451191071eae44045508a45073207bc119849921e144067d3818f22193e9e7d5843f1f513d5e7ab818f1f4d27e60cf83b9220227e2889c7870c5544467d58fa9087e3e9a887c101029d44367ad843f1eb1442e7ad846d01a54426506819d13e1259e4b3910593b6261217fc2ff21ef0ebc514411f824a047c00942ff87d20ee41db80e901d601b4020803f05fe1236882808f033e285c5028a0701320e6414490ad21ee2844236848d01a63d6a882c097142d43ee0f7826a85ff01040238045008603ac87e808f21f605b404c81a5076e288c1dd91050bfa441c519884f075a178443b82ff0e4a0cac1f3839d0732294c44a8a4ea20f0a24510510595a2295455c8399051242b437986fb22072b5c44a8adca1f70ee44fc90fb220317841dd83b9218e0edc1d6819b0bfa27a44f5839905120bfc19583e6a1fb025c87e50ff8cf6109a87ed0f921f70ee450150f98336279a87bc19f142243b45074a17833e06844f249f993f2066c50b50f585122c8a879c67f084d43c67ad818f1f5543be33f81e4a1db172c27584aaa1d7141429e50c7a18e287a874c659217d439e4ed896691af26c446b49a9938a26a2872c77f0f89438e2e584aaa1c327144f150df8b9a43761d190db909a218a86cc9d11295435e33f81e2a1ab26144bac9db12e9434e4678986a1a322e44b550cf930e243e4ea890ea19b22dc4bb42ff909e0eb41ac887510ee1f4438482ff099a24a44e68968a197287c864ca9f218f066c50050c592a2260c47f50c3873242b2491c923139a2392842c61d210a2522860c84f10e542fe000863307ea1a4c85ec94b13a2267285dc16702d6034a85cc6b50dfd1abe0f782668d5b1ab430f86aea16f189c314872aa16b187c310872aa16719d440649b5917226d2858c32906e609ba45ec58b11a2132c45e896ca15f190c35750ad83de08ca855c903139e2522854c84d074e1bec43250a78012034a849c3af2125429605c90a39172233407a48e3927e233e4ea88e2917722ec467492193aa2482247c48f0b6142863bf87c8a13f13fc293509d89fe153284dc0650845426614f909783de0e7c1bf509582ba171c0b95093853a0bf2848c64f081d264647c8733939e240a398c7310c4a1cca06bc0d7001a036248ec8bd123922a645489910c39277e12389df123326dc48c491593b624524e9c9d513a5423e49e908d93b623b2845c9e111eb263447a5089873e08ba843c61d133642164e78990a107057404b8175210303d483fc8e313aa232a83ec46b095141ee26c84d1197d) (ReplayFast.packedGroup 6 0x7c405751a3810202ba8d0c16b02ca02ba283c5070f11467e4ce919d93a226ea8cdc08101a546660f88012a32f0bd40e9519584721cba8c9c053083126f64d889bca3230a7c1bf518f807604b28c6c6790c55462e39988bea31304242aa8510923f271448f51878d2246160e891838e66266a8a3c00f228d460621e84311a2545fe0f78264a2fb38bc15c8da292e327344b8517b88b200c420751798c5621443c285b0a2ef19b4353517586622a2a8b9c4d9146545c64e78954a2df015c039478190a21e028b6c633086e0fd28b5c72f03de0dfa3c0c7810b6145a615c8635004a06e28b3c04f05e607448b2c3371206273c49547c18f8221828b1c1010259458623385b7090502de2fe83d510ed02ce0598009016d457e27080f4a2bb213c2fc880910e9456e0af83bd0196062a8acc6a309da1de28abc3c922ab213c3f78874a2a71ef43d6862aa2a3213c1e485f510ea19d41ce85cd10c6453e35a90fea29b17d48a5448983de0a241354485890a162c244514b909e0f2443b51378a9a334e86688f0959b2b346488c8b10fa323a566cacd19a622046684acd9116225c66c4a97959a2b3c44b8a96a26b175c43150ff909a218443190af8efe19243154135851a1dc2097c12f001604d2803c65105ae071203dc07b000e01e2802c05700f1400e01d840a9ffb19ec2114ff9918222b600288ad11553eee35d846e9f5701947d54fb9909e1fbc43a859f0f113eae2b390fe9f530f4c89d4fa38c8a10227cfc6470d513dde3a286590d293dce4348bdc9eb318d40db4f4f861a078a036c0e9008601140238041007e01b47a78f311f523e841288f591ee23ee27acc06d00863d3c023803f008a3e840748fa900823cc4128870903c2077433e8fbb10d228ec7a9c3cf21813d3e03680e901d6010c0228041007e3d3c7d58fa31f3e3d4633f81e092d719dc89b48af90d21c6a43cc7650e6118363b684490d590bfe2ae842480db03a40758045008e010401f8f5300da3dbc80f9001031e25aa036cf5301d20114023804110f23fe47a8806d200a095c7a6406d9ea60114023804110f23d440c780e91ff200fc03680d9031e183c0d5828d146a226c519406d9ea60114023804110f23d440c7803f01b218343848f53008a011c02088791ea2063c6f280e91ff20f2c0368ffd06220f9480381ab0c1221dc8a1406d81d201140238f5310f23fe430682ff00da22ba45cc601035122be1e58709008a011c0208f51031e00fc069801102a222e445789a12236400c3b68a37146a1ffc3879134917324bc19c83d70c1e06aa306cf53008a011c02088790c1a3d4243ccf5301d2011c020803f11723d6443c8f731eeb094c7b8c67903c121e643c88171ea603a4023804111723d648a5830d063a3d7c7bb8823103a3dc47ba876d08ba42ba43cc709007e21e40f081dd0cfa0c645118719226b430451d48798e12011c7a98041117235ac6b480e91eb2093c8a5831d0626442c1f191350eda28d414d870f074a28ec0d685f510f144d6074804700823d641f18f770cc201b47b8860f226a06b47b583a5217e026c510514b85fe289a45cc03f031e25ac45c4e058ce6078245cc03f1ea603a4075806d0086011c0208e071c12381445c511b8cb21d0434a496b84a2036212cc08704b2034245cc18f1e9a43c412c825f06260dfc5158a030bde061c47988b912d6131c2338a2d09d606ac1cd81a49ef31fac30a86929ea703ac0228041007e3de488d8f530abe063c8a4c151228f004406951458356173c0d1514390d228ea89cc2a706fd44462e884aea1d319c42125029853e0c827bcc03f0cfe3de40f04f7d807604c27bcd11106260c6418e830d205244e4075806d0082094412982491ade35cc7b08f7f1efa0dfc5158661088211347b68f79104643a485f8f4101360874510514191f624b289fc2bd1fdd44c6434874119b940a6075804101d244e47ad8f4d01d6010407491391eb619fc036803f04c2097c898831d145640a42268776a05340a451a84270aca1c3c89d8a3aa26344e407480eb008200fc898513d8202055289dc84f10f144e633f803f226f111c2115121936224ba17fc2eb01d203ac0218045008e010401f82ff22423cc47d48fa104a20772890c2eb00860114020803f1e9e3eac7d18f9f21dd3d3e036912085ff0bac07480eb008a011c020803f1e9e0bfc7b7901f200209448915117807a004a16dc2cb05b60dfa17fcf4f05fe011c02091171ed601b489ac4531455445e175860d807e43c224bc60d092e13ca7a7c2ff05d603ac0368045008200fc88b8f4f21e23d4a7a7d0f11e9e10fc51551338c9612842085131a1e23d6a897ca9f11122a62896c9d111a926be4e789aea25735fc6be85b0a24b23ec4ce51058ca600f420642ff85d6010c0228047007e0bfc892910501d601b40218045007e43bc8908fa2a253260c4a851278cee109a892c2ff05d601140238041007e448c89281dd1ea1449601f82eb05fe448c0758045008243bc88d8f52a247063c0a7801101a144160ee8fa091f7274447d4f4d831e035a17fc2eb1e9a03ac0368043008a011c02082ff1f3e4414890c44714554476156834885ff0bac0758045008e010401f90f105fe3dbc86b8f5285ff01b451582ff05d63d3401f90f12236010402380451ea2183c0d68d6b1ad244747af834d068a)) (q (ReplayFast.packedGroup 6 0x24c446089d112960bac19a927aa5a3128c24985b0a48f491c17f5299847247b2938c56102a9491e93b92711f8e01147f585591f9e491c0374559a4ee19ac02280e301d215647a08f0d1fa647ac94081d105e608e47ce9269831e46ca923c8c524d2260c17592988ab303a478680e31e82020433580450cde374c6e792770ab23f64968924725a7074411c80d4a48f03a478689051216274449d894b12ba0fd41fb841908e214fc9098831248d4b4602282eb23d64a022acc64508ae00dc206840f0946124c29485b10ab24b3e3038584a4e349c417fcfdd0cde113417f52719fd619bc02381e124e249dc03752718472011c33788c1118e274449d899312ba26cc9448fcf01c63d041308fed0d661cfc331871b0832219c29f92711015484e01980e324263d02966c179006602ba965c08703f148e61759238a593115c29987cb1f461f141d19134a58f4ac47ec52c58c763fba961c4910b614b063f7862aa57f1e0c1bf431b85d60ce218ac31506360dfa95ec7690d4d4aee3ad929aa57324ec4e552b793a2264c30e52b593062722959c9cf13814ac633884432517191435551b9807646e2169c77d1fde374c22b853325161f147d182d322694abe29d82d90f954ab604080d490c7173443152ab806605e4041821501594aa602291978cd2465a953c6b50e014a9632086a6a5473f4c950c30f03c54a7e15683d906754a7600e83f6a5371ad4397529992124a0294bc75b0cda1cba94ac2eb02a94a4e2a38a30a4f719cc32083390d4e1da493d52838efe4a0a19ac641102e19cc35392770ed23f3c41083351fe11fb646788ee8fd307dc1bf46198fda18643f452918cd20bec0e9528f8ce24a362268422a5171dec3be8fef1072190c3e5527d8b021614289845724f94a269318251250f3fb42618f40a50b00ec93a4335902e209c1ec8fef066a190c3bf82ad25071f2c289853324f94a0633581d2a4ff19cc7a7527d87ee3f6293dc3d91f9d49e609e8005030601f406380db1e8149de00a801d00323e1c7ec85350c8a49d622b840ea4e7063c7a052698cde19ac46088c7118a49a44e8893b13061d8c4c9895d12123fb493686b324e31dec30e526f84760742936c66b03a61064175853f102149ae11c80daa4d319ac46088c7118a274449d898313262574484841903a214fc11c88110c521dec397861d0d663fb2933c3d9067149960bc803322c5498e1298e04a46b094c0f05001a00248d492e8eb6a4c310a403d525f8efa1faa92ec45900f548d68009235085210d47ee806700ca01847e38f9d1e82037478692591fde492c7c3925b104a3f4c32f8feb146e20dc7f892110e92483e907890aa4b70bcc41482bd22ca47a292cc0070c9e4946299840ea46b40047f5803f24a2019c0308fc71e82197c06e8f0d24963e1c00c923500dd49468008feb007e3f74928806f0cba48d28e6c03f00c601747e391cd1e81495e4e79255917e01ba928c01924123e1c925c179000e003c29a812ca0033fac8008fd91d6e10ec00e803f2496019c7e3925100dd494e4128feea4a3197c91ac8c71276269491a524f844608541bf524d8cea20944188feea4973f7432e90011fd63f6475b843b003a00fc8ff9236a49343644ab52479fde49162908f86a487001c007853705b204c291cc3e5069940067ec805b1fba01547a080591f8e40047f5803f2471490640788110cea453291fc983121148f62d084a8a477207c7f85239a3a248de21692358e921a42919c227016211c42528fd9003a0fd2918c007001a18bc7f58633044e3f6425280b0a45f18bc349522d8cea2054915c6290e6915562ad85550b6148a611e81d0a44f197c30e52259e82063c0a95223857a0462910cfcf01c6487e8cd8f40941f019c507521d8efe193c315521b80a210b42a39205a40648140a052198c9e14cc8bd521780860504001806ea42b00cc909c1792345484617d91e8a41f24ec4d2868ea41b10a422086930c663f62905c3e50345482600d80171e19481e20c813f240b478c4ac52038cce151c20c5201a3a6011c8ffc9a323fb01bc193c98311890c96192836b064d47ee32188390d5547e6321883b0d5547de3e282a30e0d47d617a81d323061a528f9c55f084947c60058007029d47be0038150a3db07448f5d18b00dd47a632f804f03a520c63bf88311021479e07e82f303a647960a0890723c726c446d51e188c201ea174c06108450b96174836305c9435e03390d6a3bf157420f49c38c3a1f944c989d1138547768ee8899111a303a8eecc011102300a8edc59b0b2a0f3c43a4157805601c400680b082a7055c0078152964b1fe47a947cf806a06fa3e4c0c101862c92383c7cf0c461f22381c7070c421c0a8ecc36906c221da8ebc4eb0b9612ca4ebc9d7122326dc4884c838f2e1e6464151d589ba135455951d38cba1a4a8e8c99b139e473e48191cd818607428e5c1e9048d472632981c68a5b14b42d851c7810202b28e2c30b060a0dfa8e1ca0d14120cb450551c187960c7a8dfc10102a146f649d89a4a3770b3409550018cba197c80051b9820204c28dbc12705c546d635a8704a367020406851b1810202c28d7c7870555204e3bf87ca901f203c3138812a35b19f40f24489878a12228d5c0d503e2020411a51a98b92172c2084929939a24a28d3c7d90faa2a328d2c22f046e) (q (ReplayFast.packedGroup 6 0x11340718fcf0d5a47ec3b18fef1fda477c7f882fb103221a46358f53196d07360338fc700c23d0402d8eb700ca3e7401f8007001a3f4c17980e31f9e4ad496386170c2219a47f8882d1fde4c6459381cd120a240c4e889cf134e252c45f806f003a48249198fd902f202b47f58645088610340fd885708e21b62593c06500b6019c7e38eb71fa600fc0308f41256a3e7496386691fe20bcc0718fcf0cca3fb43b18dcf04721cc43fc886d10de06640658b26a63f19c420f53199fde3f4c7c382e5057a2892963c2f30ce2074c4818907139e26c445f88db00de485c00e853f1fb2110c20f52b59f8e3f4c7ce80e31f9e4ad433486651fe23fb43b18fd30ce2374c226855d0d4a188c3218641101620447f78feb079e0c7c1b1882710ae217c65a52b585e6074c48189cf117e01bc00e92c6862b3fa48f08314a4970bec95a4863a58a45ec7ec43159fd2036418a883f10c547ae126837e90c73fa406c924b00ba3d048f58fc71d6e0c5401f8862a4fb0174457c0e31e81218e7ee866b1ba6373c0718fcf07ca0d3c1a689b30612218c84c88af05361d8c3b48fed0d663faa92bc0ab02590c161758305067a075411c8290a4973e747ee91eb1f8e00fc92592db1fe1492e01f8fdd1d6e47ac7e392770cd6492c20c925712a9492e01f8fdd062a3adc8f58fc724963e72936c77f1015492e29f866f24ee28ac03784571182231c4628fd913a224ec4c1894b12ba242493692810efe0bac09d8fef069a280c31d819f24f947ae75b8315107e017c7a080e31f9e0f941a681d7061e218a18ad1e11fba0c5475b45318ec64c7218acfd3007e49dc18a806300ba3f1c7a0853110663fc48f591968a6349dc33591ed00de08e411d8241118e23147e78fed1276260c3b1866d12ba242420c9197250214fc7f882eb0e5e18a44084315a4ee3f4c01f8f9d23163f1c02f8f410ce63e74003800f001a373c18a80e301ba3f3c7868179249604ac09680af015a14c429b8223044e0b84254836b053e16840ef81990512068a18ac05f1e823f4c01f8f8701fa038c06e8fcf1e1a4c6402f8f411ba6373c18a931d89863fb218ac6730ec6094c14c829503be0f8c10a8314818f031c002531b8c521cba98ccff1240b151c17b9204a62f18ec98ac52107ed4c4e321877f0f961f14408829f07460b7a988cf871fa63fbc172930f857a14845d3518b80de462c986c2f32501036606c930b9d6e3fa42308078a613465c3be92b98fd64ae448553078ffe0c92982c02d00e529c67c38fd31fde0b9415e8a70a60748fc20c5271a502465c17592711fe14c06310872ea5ff00b403852fda3663d0297dc02b00e14be632186aaa5ef00ac03952f5939e236206cc0d91fd1293652680d0a5e70c7486b40d9a51e0362910c2f303a50796252841081b303647ee81e50c5a49dc41c8fef0c6e18ec7f58fd908ae0bfc78680e924423f3a17fc03705fd4bae30a86110a8e480c17b92b592b64ad43f552c58a6a14dc9628fd8a5d315841888152a5470b6429b87ca93670c441a648af87ca0d34175834f1ba6373c7f8886304720f2c0ea909912160a6c49d87370ec626cc4578fec81b33f746e98dcf254603647e99221003248247c3928987ca4aac0bc81a3069e0d341e682d185a20b141bf5221808e0794308806f1182231c46288bf13a224ec4c189cf11562574484841924423f1c8e781d303a23d0411c928900fa001409c92ea81b349dc0f2861101b248847e340d9808e01bc8f688c5117e08e44c189cf1212473c0e98f4105e64ba406c52a39fba07947e780e301d23d047868081008e184493b806f118e22fc944893b139e3f1c4ae88d925463fc406980d50306063c1308f9d25e60bac09e80fb01fa3e1c0198012a5e7184420c853f25e3374c05b880e8947205c41988391fe23fbc434877d0fcd07960f284a325bb20fc7e944a389464b72977c8690c31128e0f2804710663fc42518fc705ea4bbc94044a3a442128a977d27723d54bb642b8aaaa5d73d347ce52e9831e3e72973c23d1741128e96e81e51066128c7f84ad18d661b52431cff107ca374c14c82910ed21d8c7f68f5310d20d3c56d8a9f073e224c44f8add10c62b42842c6b321094b960bc80ae860b0c14185924ea5c703f40a052e182f2068a96fc18f01a507960f292dda51e3f7296cc2511c0945260c78667008e45220f2d27703c94a26462898312124b4a0f2c1e51fe2011c9448fc725b63e7433392d91e1a03747a0818f2292256c4c189092502074417582392245452620c853f22914b6e17d9203250248fe91f895aa5b307947f8804700de199c46388bf1276273c4ae91cf25463d0296bc667008e038c0748f411e1a4a8c4ad898312124a040e882eb05f608e48918f9ca51307947f884a324434a2470244a3808e374c6e78fcf01c603a47a08f0d01024a8c4aa89cf117e4b5400a801d00323f647c392130026128c24981050b62065491052d5808e01ba951d2031f3a491e0c7919a83cb19bc9238641257a07947e7527b9296274443bc8c100dd0cd6320803708860bfe252840c83cb0bfc923855903ca0cd22acc0e91e1a007400c8fd91f0e129490943358ab23f1a0f2c66f254603a478680e31e82491c023806f008e19bc6e988c71276257419a81e504be09847f68663083214fc8cd880f032a21da19ac8c51306) (ReplayFast.packedGroup 6 0x4a8602280431f8e3e74937c30d21ad484e32f926ea3cf20ac03c51cd80c2109a2acc6330cb21d1434842d3a4de3d0212cc2591d6e3f741698817008e01e421a865d0032473403742d39d6e3f7412c82d31f3a205c7c3855924ca4c828e6c8c71276269446ac7550d29156603c84350a6a4b147ec91bd23a50b4e40b804700f210d413882d324063fc44178fef0c621d54900801924123e1c90985591456456451a42599d6e3f740238079086a19748f3825887c318c441291d284b347947e982591f8e3f7403c8eb7086a197446a8f9d07c23fc48e68755103e1a5293bc6311036474a8e6c079086a19744cd89cf1206473496b43e187c24ba206cc0d924c923568f28fd304b23f1c7ee8eb700f21a0c93b846300f210d402392db1fe228dc46a927d9f0e494c3bf864f255d235603c8a31086a011c00c80fd00de230446289d113062354484928105d604ec1a5834d14060ab408c819f0a26160293bc07924cf10d4515425980f23f7432e8eb7086a011c8f38258934f19f49504259a3ca3f4c75b89a704b23e724d3d1e51fa63f7475b804700f210d434182d31456480c2318ff10cfa0c3c1a5834d101e20c440883971fde188c3c3878505ce18c44d351e78a7e0b4c20c51e580f220ac51b51238c623fba7abc75500f122be03c882b0d290f860c788ae84bf0fec2c0421b84360dfa12cc30d00c6374c6e780e301d23d04786818f22463d5c12c825f06fe05ec1f081a2a37b007403c8633133a27444a583f508e203a49098f0ca353019c8794fe9a17a474a702c0790cb6207c90649a780f2197416984190a7e374c6e780d90076160420885f5235216c4249849124123fac037874d0947231c8de869085a701e421a865d12b625544c189cf134622fc03785591fd6093e317874d0d21036603c84350a2614d49628fd9003a49ec1fb4079849e3fa441f8fe900f219c406c842905a6128c75b42d39fd201e433880d9085245941698e0505f6269c7f842d39c0a01141278fe900f219c406c842923f21ab43558fef0c5a19047f591e505a63f3a8f2ce051fd201e433880d908521d8c7f691df0cca1acc7f881d30efa242c30e893b13310b4e03c82d300c222ba8b2d09b1f3944fe0328567084938167f480790ce20364214892b839a3f1a40ec04f23cd093e03c8fe90ce20364214824f0947016c211424f849e3f1c7e980791fd23adc40e82d300ca3e741798e051fe20c9440b8045232e240c4e7892b0672242c49d89cb0cd220e42518fef1fda499c3be8fcf0fce1d8c4458a869c0b20744198fe8975f11ac315492d8852108a40ec24f1f8e3f4c03c8fe905a601947ce82f3125a190c7f789a71fe20c9440e8a88934f03647f480790ce210a48ef492d80f23fa433892c690e70114334881d26110b4e03c80d9085244547f4424f9fd201e433880d908520736033842280f33fa40e692dd00f2093c75b80591f8e015c7ce82f31fba19ac0e68817007e3fa441988391fe23fbc2a3877d0fd6271c4d889072619093e0e68079007e001c7ee80d908523fa42178fd9107e20cc41c86452446103c7e98ff11fde3e1c172856f057a093c53a8fc70a8e018c7ce41cd839a3adc93080d8839b01e401f8fdd01b210a47f4842f1fb249649118fef1f0e0734339866f1f8e3fc41278fd305a63f3c048927d1f39093e15e881d0c2d045e4e889a680f33fa403c883f00f2205c7ee8fe9106620e49858fef1fe23f4c06c84291fd2011c21792771fb219149118f8705ca0af408b8fcf0c2e093c7e3461785ea45948cb424f9fe23fa46e992631c0a3fb4127886910e62eba08bc3d9067624b44e888d501c603a47a0913f1e1901e67ee807901b210a408b82d31fb210bc03d8eb685a73fa406c84290d5a1d8c7f687691fd61acc3318dd30c8a1aac313866f25923fc47f7886905a618dc40c84151385045e7f491e1022d14c6101863909022b4208bceb71fd203642178fd924463e1c08b86731f8e19bc7f88fcf01223e7432284292646374c6e7840d081e1744294853109264c82048c04701fa024208bc1171d6d14c62aa92cf0b61024617d854723ca4a0203cc0d9085201e47ee861701b210a47f4842f1fb2191491180911e8214c4352866d26394a162998582a447191491140919fba4c647e380911f3a3fa406c842f1fb2191421481cd0cde3fc40c783150a66429c20743159f0e0c547e9513f806e020420780130a2614cc07d913f023107367ee81179fd203642178fd90c8a4ad2048cfe901b210bc7ec86451fa649dc335805308524c3448289d1115623540e6840f250a00dc7c38f0d23ce03f429f8547000a3fc4048866f262644fc08b5305831e054230bc6171d6e3f3c06c8429260a4c9a938c05324e14c1630b8eb7260a0364214807325bf002496f53279e82037c97b8f0ca64b3f640188072a60b185c75b80d908524c1406c93191f8e014c7e98f9d0cd63e1c20a91e68c2f3f3c06c84291fd210bc7ec86450d5619bc7f88617081e4c8e01b932181d23c3298ccfe90ce6036421486ab0c8a3f64217807980f23ada963c0d9256b10a435552238a6a4a12593c9db12660d7a30bcfd30a6a14cc7c3831585ca3fbc15e881d14f1073628985350a663e1c7f780fd244503667f480d9062a073441f80611e82016c75b80651f3a019c30b8fc68db30f9414d46178ce2)))) (q (q (ReplayFast.packedGroup 6 0xb4c7e380670cfe07942128ff10cb64832169c65f2441079616980039d6e01e47ee865d008e0c0c29f841912b625544c189cf134622fc00191d30c6218cc7f78fd90a660794904806e800701e4181800301b3158491d400380f248ec7ce8eb71fba011c06c80790cba0c0c29f841912b6260c484895713a2252c3cf8fc703a208e403c865d1d6e011c20c8955139e22fc4ab89d1129601bc00a80032412481c8d48183017e4bf23cfceb7061e19f40f1800700be3d048d4928686073f7406c8eb7008e09647e780790f3e3fc44528f9d138a278c7e388af05d60c0c940883d12163fbc49d89a524ed22be75b8153115e256c4c189a317ee4a1c93948af9d6e011c03c865d115e3d0494391d117ef01e493b91d31fde18cc7ec853303cb00dc0f2430380f219746e98dcf05d60c241819281121624ec4d289cb24ee474c34a8fef0c2a18b431987370fce3f64433870f0a663fb439890b7049a1f143e583a306fd278e7ee80d9114a3e7412c8fcf061a018c8de81dc938b1e7c4ddd1e51fe122be02e9148914b1e7c7f88fdd01b23adc02380792406151c4ad8983134649dc7f7883d103e2fda3cfcfdd01b23adc02380790cba09647e78837115e0c4440788671ef219d47028811106218a43bd8fef0c62474c4ce899b133e27444e789c51376240c4f191231f8e074411c872f0e6e1d7c7f58857114a1e7c1eb911ca247094c8d64f7981b24ba441b831125e122be7ee80d904b23f3c7ce88af1f8e3de48918eb7008e01e432e806f002a007400c92091fb23e1c29a81e5133a266c4e889cf1296240c8e791a903a23d0411c92aca24709647e78fdd01b222bc7e38f9d1ef2036441b8eb7008e01e4037801d003249f47ec4f7981b23adc02380790cba231c462893b1306269448491e903a20bac7bc86751c0a20c489191d29ef3036441b880f0472374c7f682411e8202dc06b4e05a49a01e2457c8371ba6373c187867d1022077c3c3910b07be0d3206cceb7008e01e47e992171f8e462c7ce80d90ac214fc7f8882305ea381206cd2171f8e3f4c75b804701b2231445789831fe224248cb40d99fa6485c7e3918b1f3a036475b48af80f2197446388c51276260c4d2890903a607441758239115e48bc34a8feb0e6e1c4c7f68675253522be7bc86751fda1c4c457518b9d6e011c8c582f3261a00540019209120a241c4e889b11296236c8d4813d0306030490f52179fa63adc02380790cba485c29f841912b625544c189cf134622fc96b8ff11046474c97592cea42f3f4c75b82591f9e01e49498f9d00c648cc7f88823258e01e432e89a5139646f48e9869503c2077430a867905d6485c3f35293a5ae4a4c7f852d79fa63adc02382591f9e19f496b893b118e01bc00a801d003248247ec8f870a6a479c0f2899d13a2252c8d492dda37a078296bc67d00f219744d291bd03c2017c7a084c31fda479c91786951fd61cdc94d52cf81b23e72963c93b118e0362943c0dd1e190366023806f0032482406c8f86a46746f48d652178e1e3fb28d6c063063a46b28dec25104a64a1a8d4c2591f9e3adc03c800d246248cc8004f7980f2205c41488110efe3fba0f2c0790cba474c917862d03ca3faa702c65f03a6242c49d8bb9934a272c7bc49c19276231c46f921692fb006403742d38cf625f212cceb700f209641698817177220dc41e92a11fe23fbc3aa865b0c621df4347899b139e240c4e091a91c0a46f4212853f0abe1fac7ce924585d60bec86b8fc6a37b26744e8894b00f218c421484411fb200748de924507ed381633f86771f8e48a47f64bb985a609647e98bb90aea15742af8ff11f3a0bdc5138a0f260d2ee616982591d6e4b1c7c38019259e2ee4214857b08823f64988882f1fe23814037803f084d2ee69678bb900ca1092967c07904e21a0c33b8fed0e8a1ddc51a4bb980323f4c40b807904e21a0c7ce8043259e10ec7ec89cd084a19ec33f86771fe20c947f682f70e8a1ddc5dc52cf80f201bc46388c51276260c4d289091eee46a47f692c98cee1092963c2d304b23adc95a84411fb201e43198429102e46f43aa8696a56b01e4515843b1fb214d401d840f0c3e107a169c25905a615747f88079103e28da957c06508410b4e75b82d3085201e421d8fd900f228dc2c1853324a546a603c806700c23f1c9098f40939b01e403392591f8e496c7f742d384b23adc03c91a91f0e00644e68fd325420b4c29f855d0abe3fc47ce80fd00de231445f8983139e242446c921102823f1c17590d685a73adc12c91a91f0e27347e9801905a5381670288c685a7096475b8a2b254201bc16988c71fe2381649d89a51c090b4e037867b05a63f1c18790d6939b006403c8a371052208c7f78ff10efe157433d8811139a3e7418e8fc7008a01bc33d82d325e63f1a4e6c01900f2010c03788c7127626944e68ff1104638145ec49cd8032010c037867b05a63f1c4bec067084d25de4bb89cd12f946a612c8eb700f246a42ae8ff10cb647945ec92af2419479640f8078a35347947e982591d6e01e48d48f9d00ca04040aa82eb061a0c447e38ff10cbe01140e9890b12762694702858317b214dc40d8feea35301e48d48fc7256a189c30f867b0cee4a8c7f88fed1fde206c90891831eed4ad607191cd1e814abe8de84411fb10b4e03c865f118a260c48491cd05a5) (q (ReplayFast.packedGroup 6 0x78c33c8fed11663fb47f8883d10b60c54563430d84b201644d38ff100f2197418681dd03c619e47f6851d0a7e156c20c8fa912ae256c4e889831326268c42d88b39fde18c43a0868c90b7096403c865d107a48645448adb1fb21f74319861d0e161a3228ec259067705540058070862b17e47d4411380b201c2063c0c71f0e3f4c12c80791fba10b47ec92191fde00c421481131f8e496c8b78f9c822701e412c8fdd085a3f64018842900ef016403b40c79fa63e1c03c8fdd0cba37446e680c711663f6431981131f8e0bbc4e68027133a266c4e889cf129625541fa83f70832147428b85e708ce0bc62c989770a990bbe4119197056f460c349411384b2031c7ce80571fba07b40898ff083db0c744fc411384b2015c7c38fd311663f6497d8f0d004e01e4319865d1b9e208c0f68fcf00f60adc29f85750ada106418a8abf12ae27444a588ab07ea1204049809901363fac00289fd14a21924089822514f2060416f885b23ed0ade12c805700e2002c0a8818f1e8246f426181e10cf23fb20f6c0791fa6208c7c388b31fb2009c319865d1ba237345158a370d2615d42bd857d133a26845188a2f146627444d885430a3a18144c988ab125e26141ec89db12660ce419d82ef05e21f7c15b811306be00140f6861c9167096490c845914e1031e7e98f871fba096407e92051fe227047e38059018e3f7433e92dc818f3e1c07e8fd304b201e47e789c11f8e28ac22c8fd90c66009c4dd8ff10cfa078c175892b1362236c09e818313963d044d2893b1166031a4d2c079134a27368f391d2939709648538070938301e412c82d324b6242c7f7893b243226947ec86331056474a4ddc2f7243524ae03c865d13423d5c34848dd8cfa077a30cc1e303c20c0488542599d6e01e40018429086a3f7412c803f008a010c7e38f9d0cfe47ca12cceb700f2000c21d8fd9086a3f7421482591f9e186429a803b081e18b430f864b0c9e3fac7f7841f0a7e15742af8ff11f3a196c922881b0efa1fac4e389b1120e26848f4868f1f8e1ce403392351fd9186630c8eb700f2000c21d8fd9086a3f7421488dd0abe019493784251f8e195c33d86771fe23fb4495890b127626944dd8fef0c62206c498c7410d1d24ae03284250cee3fb432b81d303a20bac120922491bb3adc7c38079000610d47ee84291f3a03f446e853f0aba3fc4922814111b626c448391e9141e3f1a46ec0791d6e000c21a8fdd08763f64214892b00c249647a08fef0c622372495c0791d6e000c21a8fdd0852108246fc67b23bd237680080dd0c960bfc78646199d6e01e4001843b1fb210d47ee84290c3214d401d840f0c3e459475b8079000610ec7ec86190a6a10a401d840f0c9e3fbc30f84351fba3f4c46e853f0aba3fc417b88731255237675b8079000618642148435256a3f7230cc00308523adc03c84351fba1864457c55f255d18667e98eb71f0e000c214807908763f6421a8fdd115e3e7407e89c10a7e15747f8865b05ee050446d88df11ba26c449d89831342272c49886190fd60ce430a888b0d1d2706001842900f23adc21a8fdd1fa63e1c21d8fd91f3a2734212867b0cfe3fc419282f7144d25be4c388c593aa25ba457c0791052208c7f78ff10ef749647fe470d803a01ba29cc41122664b0a296c8e307b50c0e084851083cb14e429640039d6e01e400181e50a7e15742af8ff11f3a1c3492283028e1b01e40f280030aba48ea181c9c10cb62ee20f2c0031d6e079495081e500063adc03c83031f3a1dec457870d1fe2196c462897d1f0d271612081d0918b019403c913d05d60c347e381d3121624ec4d28693241a18c49628fef107a160a386c8af00060c0c7ce806503ca3adc03c867b062220c47a7913d1fde3f1c7c386310cbe006434990bd0e1922be03c923b102e0c0c7ce81e51ba64ba4188880f1c0a02da3bdc00306063e7403281e51d6e01e446088c7118a22bc4e8893b13063f1c4a589a51212197c0e982eb227a05547c3800b00321c347f891e50d26483431686310c663fbc9288fd88e1b019489e8f8700f219ec89f883108823fbc7ec863126290c0e0f2800300f21dec7e3865f06063fc4908890b127626943868693241a18c43198fef1fb226ee41e92848e1b26ec181c70d000619ec181477b8e1a000c33f83028e1b079400180791182231c46289d11276260c4c989a5121222bc7e3865f242207448f48ff105d620dc33d883110223fbc3bd86310d221a4c7028fed0e1a489a457c8c7127626940f2800304b23f3c03c80670cfe109486b81e108820c3c1298fd91fe23fb4319865b114b1d0434841e583ca3adc0228fc700863e7401f82591f9e01047a0825100da49a478641e580f23f4c4528ff11046196c00181e50cfe19dc7e38fed0e8247d2452c2591f9e3adc4528045008601047e38f9d1e8209448d648a5800619ec0f2c1e50607000c12c8fcf1d6e01e4037801d003248247ec8f87088214d48018425094a48c480041e5800609647e78eb700f2231c0f2893b007e01140218041134a3f1c7ce8f410cfe094421291ad1fe2196c411920c83cb000c12c8fcf00f2231c462893b1306269448481e500ca0c0c7f8865b1046465c9068fc70f3f19fc212430380f219ec89f91e7241a196432f8fed22463f1a0f2c8c513062424463893b134a000c03c8f9d23ce) (ReplayFast.packedGroup 6 0x1ec03c845909763f5a7f0c60103493f5e2148fdf1f8a3f5c32f804b223218cc7e883e501c23c2c6e692fb214e3e6c4ce899b022e43643998fe703aa08e4148829903f6089c39b8fe108f21b6c8b68857004e3f949218f849fcf0bac17d834d106e3f9a8c2c2270ebe0a528aec47108f2055c1138fe09f8f012c7e351198c661a4c4ce899b21b2457475b805725f644628b2c5cd10b94586317874b0d194576025873305a612ec7cd5151933a436475b92fb1df5452602782d2a27f43644ce90a6a27b11647eb4f9f9eae1d5c7cf513582f204ba899c1790a2604ba891c471016144762e584a89f9312f421386771f91446625d8f0a9f8f01fc0118fc6a213048408651078c6220a43494eb780463ada878c82b0c2143be9018f4aa16f42f41f850b1a606074a854c535081d429e3a9868ca14318cc3f350998c8a1032849c65f0cd63f7a841c66f106a1aaa800c2a102193ff6337882d24d93f1e7e38eb69fe3008c32e8eb71fdf492420c469780b23dd2308c6970c221a527f6c0fd003e01fc4564fe393361a32652c4bd09763f8a635c53b21212d965b28ca5027631aa4edc82313b53fae2fe81989fbb11b40464fd9879642c27e9c75b0d513f3e41c853c9e0f039c0708f069f8f00144a44fa7a17a3d027cfd1831e813e7604284931f753e1e7a08633004e441a7bcd0d907ed3d5e02592129e9f197c0e84f418c661a42786d23f17ed3ade23d916c9c0b18c441486969ba70bac40a4dd1897612e47a349db8cbe47d24eac04523d9273e21a9200938f0e448414933806624ca3f3c65f0fcd036632f80d891ab197c46a42ef8cbe0bba30bc0450c2d26de02e90f090e70154038473f85ea21ca298c73f0a6126c632092bc933320f4951499780a64b6a4cac0532619263608191ba8f8321343e0498ba2a245324c1c4d122c1260650b910882e705740b9418582be06120c5c15f03152166422885882eb05740ba417782ba05da0b7c15d02dd05c60ae8170928f0cb4849418d82be06320c4c15f0311061e0af818690d7211c43548f7928e23da475c94711d523464a388d092cb26344c5493b931a2592463c93b118d22c64c188b092b7260c4ad4963936e258a466c9b7119924d64ea8934914f2754453496193aa258249bc9db126d03fe4ed80fe924b276c492497f9362271a002c9cf000918764cc861c92f7265c30e4979932a18722c9c9810b2524e64bf8592926f25e42c9493592f6164a1afc93906bd234e49b835e914f24d41af40ff91a603fa002c8a7000922c645880049b9f19dc20f4dcd80ae4bea5fbc0532501141e4288506977317d48ec4a71909a44d24fcc5ef22b5278e032911893a3018c7a749cd80ca3e9a4e5c6731f3d04360b4810c8f1321443c44871909e21c243ac84f10e906060b281808d83214c3604861909a218242fc84d10bd2176426885c8333059c0cc4865909a21920f6c06303d9272633d913e9383018c93f49bf80be4b624ddc3cf22b902de42780b6934b019c87749938bae42a24bbc04d00a63cda4a8c49b0819242e1b9836d064109661a58397069901e64a88fdd00f209644858057009a3d0496f807092a325442278258856f0c4441842378cbe0adc0e9423184620d9411b490b84b2242c02c899312ee01e24c9c259121601647ce80511fba25de33f844f0845256602d807092ab1ce4346495180f609624a5c81b24bd242e7ce8fc7009e242a499c179125f04ac495c0110159242e12c80791207113c03d48e98cee108a17fc64b05fd236e14c9097053523661e59098915723a41af898d12710c360c780d0818b01644d34079818a0c3440b807923ce3f4c8f28ff11156494a459c93b121522ae29b82d90efe04bc85092a30752176c30f862121fd0c3612c80c51fba4984186486388da12ba186c30d146d1476180837e861b096401688631f8e0c347e9851d1f3a015c080916f0aea15ec89e833f02610c36186825900f21974349899b139e240c1698f9d00ae0404938486384b2016497f430d84b201e4316863310c504f602b807081b33ddc11e9184818b096493080c4818f015403940c5818e0c347e38f8700f23f7409e80d91f3a0314929485b80aa01c43aac00901a9031612c92191fb2009c07e88170eaa3f3c91c92db1fe2096403c92191fb218cc40b865d23d2289c06289050d2248dc4e88feb12961924941833d113a28a23aad2db1fe203f403c865d04b248643bf8fd90c66009c42d82eb0fce3fb433a88110a7e1d5242dc0790c661974062833a81b301e4455807901b2216a455c3112475216e18a82588fcf08f43a291868eab10644ad898313460cee3aa8690827b031c1868fc71fba0cec7ce851d146d031603c865d04b226744cd89d1139e22ac46c8903000a04f40ea80c5047249e402a8f408a3b01e432e8837107a3fc47f7877d0a8e492c901433b9fba3e1c063825900f2197419d8fef0c62156c7ec80270a420fdc4a489cf12aa106429f831505d60c4428e8ff08ab700c422c916e8a3b1df4318865d004e14841fb89511306268c4df89c90d1a1e7443e87e68677031c41e8a36862b015c19d430d84b201647ee8079061a10a42169324861b09640638059134e3fc47c380791fba207c12c8059134e3fc403c865d061a3e7407e85472406255c4ad895913a2260c4d889931346236c0a082eb03ba))) (q (ReplayFast.packedGroup 6 0x18fc1fa51518e6607448a89204a3db19c48f642559e163be412a8f2524021832903c63d03714806900876d068d4806900845d20e5481611c8f4d1f8548067858ef904aa03ac79251bb8eda115435451ab88d61b028a0c6710d51186614f83228c1b03ac83942559e163be412a8015003618647fa425584aa1db490290771e163be4306900d0cca450445f806f0852110c834867105d21aa47c1864704823fd48dd81d0a28341dc3329201208a09543b692050e6645440e88fc30472090414a8f83043e088c02e91aa8c1b480482282550eda481483b8f0b1df219cc4df8f83228201bc4619121098641a4224860d21ae272c354881705d63fd43218337057641e28a0c6730852110c35689cb0d5241a440b8ff50c5a190c86b907905d60aec0dc9141066d48167858ef9008a010480689bf1f05480612a91e58eda47ca46bc8d70231477e51a8a3910fa28ea8ddcf0b1df2006c48483271fa301bc259c429068d110e7858ef91fa210bc01b905a868f183c27c42c580ba0c3212ad0731e163be412a82c51e163be48fb90770cca3c2c77c8045208a02041a384b323ea41a4030844320b6007403789d5117e08e439980d122a2063c7e144b38966063c874c05d233512ce0e490451f860c941798bb2868f3c2c77c8429087210cc82d9069006e191420791df00c215bc874425587ca41cc7858ef904aa0b16900900c84ab3c2c77c907323ca095410f8ff5003607ec83b80450cca01bc7858ef9008a006c46088bf11f61ccc0db81b503a618f415682eb20f220ec1a34255896646ec80690770cca3c2c77c80451d0a3a040728f83052208e412a824b03a20dfc484832712fa3e641628932a3b3191482d44b39e163be425991d91fea006c90291bb2019481683b8f0b1df201143329299052112ce1b08363065641dc7858ef91cfe3a0c00a8037006a00cc82d8ff51f3218fc902900d008a199403788c1096623ec09b81b906520ab441f8346a40b3c2c77c9201937e47de0728f82a3eb12e483b51f3907e117435651ed88920ba28f4c83f0d4d479e98a9078a3cb10a47858ef9107e1ab48ef876d20d210cc83951df9e163be4958860d20b610e483951d9843a0b3c0df51d184260dfa7e8cf0b1df210a4219842f1fa1473e30081aca37726fc7c18f0b1df246ec8dec0e520e546ee3b686d88c33087c87742298452087c0e187cf0c3e18841618619221600340ef81f9060e0dfa114c2cf045146b63ab84310d2146a6355866d0ee9465e01781c2a31700840ff81b6a2bb009c15c81b8a2a3013c910513f8ca2071289ec059124d448e30f8422a2330e7c85650ef8c8e070a853c8fb1fe326743484fe992a622d40dc4fe79ba202047924fdf857241127ebc63320b508a611481be9fa341cc82d864512a13f3601588729f9300bc0394fc78ce6191c0f181e1038a23640e14fc58ca607127d3c36d04653e7e22f807a9f37194c0e14f85897a41ca7b8c21f03853d2e1f282909e173c2c7c1807b089e117c83484bb20e53d260fd821f1eb23fd27a2c23505213d0e02a89269e170154785905b0062116403a4f0b90e601ec214844f08c2117c834907520e6197478548d791ae23f279fcdd112913cf600881309e771d0483b4f39893613ea79bc1b707ea07ec8914f2da05a3c9e12b92ac9e1700ac792875312fd3c1e32f8f9e924f00bc03844b3918222fc47d8733037206dc0e881d307160acc0f483b7114e249c17e44ad895a16642594efb8e6637445fb80112529374633580530e664b4a6e5c6f30ee535763198fe91d6d32961308f7092ff3e9c75b430b933a436426a916c8193032402c830b12fe43cc79f49b38a260ab4097497f8616032402c807900e200ac77d80ed1e723dd46e849778f4e18aa185c07909760c2a481c3c307cd236e48888d28d2f0a7c16f44458cfa0782185c07b089e032402c8079088a1a5c185486d8fd625fc4d0445183ee18aa222d0f319490c1635e8083810607e2064c07b085201e406483051e6e3ce42228f3f12ee19ac0768efb1b9a3cb423084591e863cf43ab8f41132e266c7a5873322e226548f484191e760bac26d813b106e0d34501819f1465111679c842908a2016c2228f431e7a197c3ab91511e810c1603c84bb019201e4182830b81ce3f32182c05b25f63c1a169c66d0c821d6c35340c980f610a403c82d3102e03246ad8d5d1e6e113c79f89770cd6118422c8f431e7a20ac79d83e5069e0d344d98f2d1206374418592891e4e009c8b689490e6645c418290ee86173cb440b83e5069a0bac1a7829f0cd635746ad8efb1d6e3fc44a485470e663d2c0ea8675061608e446d82910ebe20941cf82351e921af416c873510da06640d191450301240e23d89031df526ce40b83e51366207c7a5490388e211e40ab82271e89032603d846100f212ec03c80c91f8a016c7e440c980f201ec16990a70192113c7ef40c99fae205c2278dc91b963e6c4158fd107ca3f9c0648f852512240a064c65f009603f40138fc71e1645748b689490e66001406481d4a14f3734070844f1e15424e23c916c9faf113c89e42d380f61184169490381c23c2a169c07b085201e44818fd71ab6357479b8f431e7e424c22c89771e7a18cc89f8eb71df637348538f2d13361ccc8b882d324063cec7a583e5106e0d34182834e9fcb0f3c1bf4fd79206) (q (ReplayFast.packedGroup 6 0x23fc1938fd0836b0ae40da50a98cda1aa27e8cf0b1df201047e85077827e1d9490b49a59e1647dc77c41cd9f32269483a9213205a3c2c77c8019039a40347c18041027e03740728f2520e60f943078765035a3ce482d84f70c6610ec23880ab07ea0a5c4a482390e663d3a79cc4531e711a5632986949faf157c21349a59e163be47c1813f01c6039481690730ec647ca496c76120e507367858ef91f060734071902c91af00e490648c38a260fda3c1c7830555229643c915d1fe921e631686530ca2479c82d4565806e102a29bc441215112762b284268887194c01e841087bf02147dd43398d7a07e20e6c13f04a619e47c181cd20ea498c3b1806703be41a412a83df118644842219177102e0ce441f904486730bac19c83d70531110e09f8763260109567858ef9085210bc8ec86a8839b04fc33c8f831e163be412a83df085210d40e6906887bf3c2c77c804101ba3c941ef8ff5003601ba1efcf0b1df2087c01a81c30ca61c3482d4255827e094c33c8f831d0a3a0412a8ff503c2077c003806720d212ec839876510f21cbc1e786210d7a070c0e2821d2321095646088fb027e094c33c8f0b1df2006c31a81b9055a0954822920722d241e47cc83df20d2019c4968255208a0c9c4d184430e6e43c2221c13f04a63c2c77c86790c6a006c46088fb03720ab412a9045240e41e48b48f9907be41a44d28067027e109c4dd873087bf0c9c4d1813f1e163be421a865d23a61a4440b87370e5e14dc149c6290c421f2a12ac8c111f63c2c77c801b1eb207ec31a8327134604fc12986791d0a3a040f081df00ce0c1c1809069086a197434887370e5e0a4c35e83df06fd04fe452813f1e4a3c2c77c806d1e163be409f8f25088603747c1899b20ee095483a88d71fea3f5c24e902c9faf18d432c8745214e462a452d0770886095483a88d71fea18d432c88a49f0b040416a813091af04fc7928f0b1df201b47858ef9027e3c9412a907520ee03ac06e80e920e63e0c8168741093a266c46b449d893a3f0c83b825520ea196439989b71e9a0bac12881d3201912762218f0b1df204fc7928017008601bc09f8f25093a41cc78580eb1df1155e01c82dd227d127619389a30aae3fd446b87370939235e221907704aa41d432c86911e8218b4318905b20f2114c2998695807a103a24ec8c121b2183c12a907509f212742298fd6893b110c7858ef9027e3c9400b849c8aaf3c2c77c8443027e3c9483b825520ea196431a84971149127627b84f908e2114c1fa905a892f010c00b91fe888704fc792842904aa41d47858ef9087a41cc21a90690876110c82d448b8aae15442d844439e163be47428e8101ba3e0c030860f0842125c27985570aa2122c2d8413f84aa41d47858ef9027e10a421e8435087641cc834905b006e126c90d9105081618b430f864f1fea144c29a89cd20f2006c7cc8fc3057e03f446b81b8827f3c2c77c844304aa41d409f8ff50c6a1a5483b86591e163be4037832713462292221c03f008601047e192471f0508a630783e5035904fe34a8f0b1df204fc7c1804100de04fc7c1844320d241dc12a90750cb20c9c11489a3205a1d147a0869120b618b490d8f84827f00d434a844320d2095483a8f0b1df20204030801301f6466c0c190f300de22fc39992f5093a14fc0a1813f1f8543ce7858ef9008601147e1900d028643ca24ec06101aa109c11c867f23e9123e01a80610102004c0828e851d0248c4839919b01024b940ca849d091d08a67858ef9008200d412a907520ee22fc1938733134608a4806923384823d3a918cf0b1df203940778f83205a05e410f91c68d2b110c8348f0b1df2007482d801b1fea194c90d90730002095483a9077097a3e0c040806101aa08e434a899b0e6603bc7a7902d04a2403234acf0b1df200647cc801d20b6006c7fa844320d2194c90d907320ee12f47c1808100c2445c08180d523360f4412a90750e86005432c8e851d021a4434a8631102e41e429d82dd0e0e071c1d3821706fd486e21f89509e770b5409544439e163be4023907704aa41d432c8443002a00dc82d86331e7647fc3484f3b84aa3cec83a51f59e9e4032221d077088647d2114d07704aa41d432c8e851d02087c0e182290c5a19448228693105241e28fac4c31f0547b63199226a00714d4801444381023c2c77c90770886007400c905b1f324b9424d84b920e5110e221905b23ea41cc229860f093613ca221d07704aa41d432c86330886436479bc99d1149110e12a90750c663c2c77c8047011e41dc32c8e7f1d0601bc45f9171083212fc26084b9244d09567858ef904aa40b4077907308ba3c2c77c8255205a03bc83980e91e4a115482d801d243647b483484431e6e00d47fa863f24620fd4238860f09e548c67858ef9003a110c023927a9e6f3c2c77c8255205a03bc83980e91e4a115482d801d243647b48348443008e3cdc03752298c1e15fa79bcf0b1df2095481680ef20e603a4792845520b6007490d91ed20d2110c023808120ee3a1474088c1117e436447d87332442403402f8fc71fea18fc79b44558c8a11544a84c6b807631aa4a8c03712a1489e1fb83f50b7a489627f848712c624e2910c6652451487e0bc91c6a437095490bd02d24273c2c77c80e31f054836323920985aa0712903c2bb240d48160329114a403) (ReplayFast.packedGroup 6 0xc248e9889d111e220c5e08bdb13162f72184c47100fa3fd431a81091e163be400d899d092e436479283f50936416a12ac07d1fea18d40848f0b1df2006c09f811b131a403402287370eca1a44816899d133623ec39981b704ea3d3a0f5c109023604e402e8f8300fa3fd431a813f131a40343358f0b1df2006c0f587370d2203ac077899d1e4a40b447d83e51e92095c148413980fa3fd431a813f02362634806866b02123c2c77c813920e607ac39b869101d63f9c4cd41eb8212065e3a98bd6827301f47fa863502123c2c77c801b023604fc09c8bd7032e23e40db81fb036b0a0c81682570529065e7858ef9027e046c4c6900d008a1ccc6e88f4f010e08e403e813f02362634806827d1ba240b4040829505320e6411a413980fa3fd431a813f02362634806866b02123c2c77c87370eca1a44816899b01d23f9a084c11b027e3c2c77c8429023241a421a810920e9046603088e8821304fc3368f0b1df210cc496825480fb04fc7858ef9023201f421488e920d210d4219907520e619b432381b480fb04647858ef9027e046c4c6900d008a01f483488e902123e6422690750882111c82d9073003a49ec08d8eb7091e3c92084c11900fa41a409f8677084e23a4084905b0272113483a41399e163be400c813f0236263480680450cbe18cc223857120e601bc8b984a28213046403e9069027e1104474407d823204fc08d898d201a3a14740813920ea191c0f58f99061a042403e8fc3096a0b0c16b82cf20f212dc0e1919906fe065c184814e896f3c2c77c80190236002401e84b720b512d61868f0b1df207ac7cc8019027241d43238119027e046c4c6900d038a002401e803520b612d483c84b79e7e4c5a25acf25027e19b47858ef910761a9c3b0860c80fb04241868f0b1df207ac7cc8019027241d409f811b131a403408c804501fa01bc46088bf21b222b4399807d17ee445c175905b107e4c5c83c82d7069504261868f0b1df207ac7cc8019027241d4323813f0cda046c4c6900d023201147428e810016071416182d7059e41e4084810d0a1201bc46090d9262e49d482d4109802204243c4862b0d7a0dfc131819701b50c367858ef903d63e6400c813f02362634806866b02323e0c4ea8239096a004418644b5827e046c4c6900d0cd63c2c77c804503d63e6400c806f117e45c420c853f0e662fdc1758f8302320b6e0c7815883d704e483a813f0232046c4c6900d007248347c181010cd63c2c77c80450236063c982910f0a7e0bac85841399e163be409f811b131a4034022813903d63e6401c855705aa41e40e286310ca6416c00e806f139e230486c83f70f3228920f5c139027e046c4c6900d0cd63c2c77c8045003201bc46088bf0e66074411c81eb05ae41e43188825139d07ae7858ef90032436443c811902361d540e24139827e046c4c6900d0cd604647858ef9008a3a1474090451f0604e47cc801900de275446088bf064e08e486c873322e2268c43c8bf708320bac29f910720f20b6c00881eb032e056216dc30d023507ae004808705b6071209cc11902363c2c77c8557020241e44148631139e007400b905b1e4a020488b41198236017403090691e163be46529075086a3e0c09f898d201a19ac7e18045027241cc25a82d51f32006403788bf0e66074407e8bf7076e3c2c77c8435008a0b547cc801900de12dc460912d05ae41e415681190a3207aa25ac1391e163be408d806120d2329483a8435000e04fc4c6900d008a071431686530ca2416c2319079003a2e8c03789cf11821e647bc41eb9e163be421a866b008a046c05c813f0e1239fc74182ad05aa0b5c7cc9079003218c403788c1117e0c9c89688ad0e66268c08c81d1235a147c0f584b5048e24742c94469a1a224e209cc13f02362634806806120d23c2c77c804500ba3f0c6529075086a43cc4848bf7231604e400e845320b504e62678f0b1df210d433580451cfe3a0c03788c1117e43648b884190a8a04e422988ad20b611a4319922701260fd28c5c11b00c241a47858ef9194a499c83a50f39e163be4193806f003a005c82d8f2520ef194c22989509f0704fc08d898d201a3f0c82283251e730bcc5134ca5827e046c4c6900d00c241a402e8fc3000e3c2c77c8647038a0ab479c9045132a0bcc4839121066e205c6524f398c8e04fc7858ef9107e32968bb87610ec641cc4d9c0ef2059263602f8ca489670fdc4d981b8839b2b4c56c887d15b5046e7c18f0b1df20374792811b01c640b495581790066039483984b3039a416c00e8e851d02183c0d281ad078e0f8c1bf8103131a04b409590790a260ab4164863b07ee3fa47fa44b39e163be40e6905b087641d421c9073027e1d8425941cd9f060734792813f1e163be407180e5205a41cc30787651e713f46313931a839b3e0c78580dd1df106d63b086a882373c2c77c8f83237a06d47cc8f0b1df2073482280191f0641dc06e8f2502363f42878c65103812296329803d0385046e46088fb1e163be400c811b1fea0ae48b481b920ea18fc22a905a823723048968f0b1df2006401a88a520b6194c24d91c901661044156816d0a26046a452c8c111f643647858ef9003226943168647114a10ec83a49a5806a070a0dacf99039a41147c189a520e641dc909902d03f63c2c77c801901ba3c9410f8ff5036a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b1468c52a18d6a19e41b783750c824b6c169918d0fe60c8a93fc6410d51494e96f927f24a633bc92d92a0a4a74b7c93f816502ce03b407492531a294b8e3b090a8a5bf49fc018805524b64b7c69680ed1add4b7e06f80e71a8549fe0188d3924fe358c070925b1c1549fe02a927e8063496c01850a78c6a429a57ac1b9022a2bd294bc6b5252d00c6971803121764b7c0738d2ca5bf4b7c97152e58976359296bc37906de4b5a971cd430062037c85d8d6ea5bf03b401852dda17644aa96dc64106ea16ac35a82d30c5620ec41a87889bbf379c21c8dde9c83399421c8e40a5b31e9c4304f3b82d2059401c8f3aa557114c95552d784ce48da969c64106ce167435486ad0c4a20e443086fca59f20ec35352518ece190424c87010c4a4942963c26b03c126464c881d09a6b006c00b8d348a4b00e4292529386de4a4a958c42911d24b1421d843525614b16688842d1a194b0e0718d6ea57b4af421d843d1c6d4af668a84371a194ad640f8d28891b0de41b7816b02ce036c24682e8a56325ac71951918c964642955c53308114a9e85d8d5aa54718a438252a181de03a46a152999a22348425c8d14a52b014c3f3529390ea1caa8c8c4992321046e00b811aa513011c20c52878d6a4632935d26b039d49ee7008e0b0c9649ea941c16902ce157c0a84031a44e34e42d7859d250600c492d8e011c1612ac942c47b14594a0e93f8d38a50318cc31a8e01007a370a93fcd0502ca059c07592531c152bc604c8af0a4fb192c229927b8932103293cc8390d4d49de3d98860994321a465052758c4a1c12939c6730d5149c6320876708ba1a92937ce171b1e38041b385a506de16741ba85ab107220cc41f8e1b0a7a22dc70f8dfb05c6148443482bd18b5494622b83670b3a1d9c24c925110c21c0a934c16902ce0542931c457107e1aaa730d25b1cc1497e85d8cf2a4b705940b392538c1e0692928c64310721a92926c48108760fd2923cd69248e378a925c891184149260b58167248f098406d49ad935a44a41fa5245a48a00f40188cfea48b34340178dc6a47f0344679523b80864b8a91cc55d064508fe91c823f047637ca91cc5af0b4a16742d58d5f047a44aa91bc16b02ce036a91ad0bb04c948c68538f58a44f05a40b580128f83174c1d187c0a42f0b5c0e05213813a05d2906c6df0dd618aa28cc4d10b6e02740ba851923cd25061d485db21fa436c3d391d8925324a44a051ff90a647de35d85b0a3eb050c0a48012a3e715a428285868a4b0b7429251e78b6e121a8ecc6e90dba18aa8e4c7af0f7e18aa8e0c5df0bc632228dec6270c3e1f2a4c7c5bb20a12346468898ea0bb193c635840f0423029c0c0420b84220d4c10550518722025c0ba4ee7a0a23b9c217905ca3231d74953518b885610e476451738baa1ecc87e515f8d6e11ba87ec3a910c10f7e1ef85b09e93176c7a4458f870a09cc87e45258ca2071a239c58f08e614928a8c3d3225b1fdc136c5f910e909a6136836d04d143f60f4820ca1e713fc49b50b18e4a41e2845c5f520f30f4c45b50758e32091a839c96311e541a62e690da93bf1c644ef886aa0b71e6c1605059873a436a0c6c5f107821f8c0c6504593921e7c190502d8bf2452a806c64d0385147e123851f09953fd63c285109fcf1e1c0da418d827621ac845818c9fbf3e641234fc38c9a07027d0c7f910e93e6647a891a9f0724541234f7983d209dc1064f4b8d9e170c42c4f498752436a79fc7251649121e23384869e5b1ed44304f2583ae4702785c8b112f53be637686e10c553aee2e683a70bea0f3c86d8875116e1b946e84e81874e3a02759c5a1095d3abe325840e9d0b169c2574e83874e173443048f1925223c2740c5cd12d939fe33c81de9ba319d487f497391d625ca652c22d0c9a0712526c467099526ce02f801292db1bc486d4933a1ea132a496c67b083d24762f7813b082a43f40c6490986e608ba469c58d090d14ae29585b091830a7459342b5856a083a43cc11502ed1d5685a90a88c1b19cc0ef451f923a25b228cc96311cd12de4b18486896b00e40df44a38c8e070224bc09b017e09d40c5915f061b2334479426384c60c3402980511d5d0c361318ebb009e3aca131c043008a011c7d0417f8c86191482c4133806604cc0b2817f0b61095633581d0836b040c155413f86720dfa09cc18f00ba293208dc06d00dd0426123891911a501f609f811b00fa0464084844720e5042608d8061027e3c2c77c80eb01de3cb4792407d9e163be403e8ff5003604fc08d906904c60c3447c81b7037207ec156810920e603ac0778f25205a24cc12b8f991e963f7a084d06904c63c2c77c807d1fea006c18688f9036e07ec4cd8139027e046c4c6900d0cd6042422e907504aa06d4348430da0d204e409f811b131a40343358f0b1df2011439981d10472035c186907308ba41d412a8731091f0f542fe8874861b41a409f811b131a40343358f0b1df201143998bf705d604e426d80ef205a454482283e514660c262be834c84c704e403e8ff50c7e18d482d845720e904e609f8f0b1df204e483a826320e60c243b189b2861304e483a826320e6042426e8bd684c704fc336811b0ec21aa431090b50e5e098c27c81eb8bea21d209cc109027e046c4c6900d0cd601f47fa8635027201747e181eb20e609545eb84f909ea) (ReplayFast.packedGroup 6 0x1c01880d10c821ad43ad91f893832704003803101a201043209235000e4b5c0718d5e93832704003803101a2010432084f51afa48d635a875b0cda47e68fc86b506ce167499a872a9afb072400392d701c635a46b784b91af913d6003803108ba13d2918d231085e10e472452319c6610cc71b44f58ece127c27a51f98dfa02a437f49c1938201028aec63f22b947b623881fb0165468600391149383001c947448d8ce21d9c224927e808301ac0689253008210a417f928d138210d421d92bd1c66449400392b1091a47b2862c0350025010602089c1a4a627047074ce9845600d405649c182ce270400380e3233635d24e0c0d101de450472e496b806e056e25291a08083056c020925312d627048628ce913823754924803723f14316929804102b625ac4e090c51baa00dc91850c5a4a601040ad896b138203440b4816b2462445c86280791cca382c6f386351b9148c685d91f99c0247b60718d64a18b192c90d49c181a24cec00391a092d7056c020925301a225ac0038061228243124b5c96b02b601044e08ce9a3da33a485d92c299d303441bc836f19d147b6068837906de382c674d23523f127064b5863302b601041bc836f04ce33a46ec8e0b1c2e111c24689c1172544968a080d099d342ec0718d5f19d2372602287e692d7056c0208dc900ce49244b590c5a586382a797c96b1c153726033837906de42ec1358f5099d316bc2d2859d0b564b7245ac1672335056e0ad800701de0394797415b82b6494c26080d102ca05ac07780ad19d243146e444c1a342494a0add25301a203bc6724041a4a613040ad8041002a0074077933d01a1010603580d102ca05ac02080ef015e4504056912503f608ac4a988b50005449623892db267521de11580ac808303440038877224a11c402090d925b603bc99d4877806a001c0fd804111f63d6407192a6808321dc0b58167008e01140209246a24b0594059415b82b6381a6e4c471093e1294705916d1c0133a606881fb04563d646e14ce582ca05ac99c415b808e03440b2816b267203440b2816b02b602bc8a080ad08e2129470581fb045638048b68dc312a622d645a8f5882b71974674808f02b6059401b8035250238046e18ce5016607ec7ac88f911fe45c4894841907ea119c2f384d523d9339601b8e010cba034424f8e0b061613747a044c1a4a603446728e071c2e011c6e480150981372670b91412615130632e8ce9011e03440ad8165006e00d47008dc30972382c24f80b303f63d6447c88ff22e244a420c84c1097e47b2672c0d10b5e16942ce85ab01c603bc6e48ce52256399499b914099cb197406881650e8a339499d91a10166005401b803503f6371c31a923099cb1974023808f02b6059c00e85590c6626744cd90d922e20fd420c8471098212fc8d091ed000e466c6724dc981a2059472a8e49093e450468e80b3002a00d471981fb1b9215648928f58a67b468499dc49f094a38da99cc015003a006c7008dc3094a08ac05a5337800e42ea99ad0ff266716941b78874a59f1264967533188e24b6e31983f4a59f43fc37e528d9c1e10ec700520b8cca48840e889c18482358a21fc43f138147e635a86770eba1cba4e0c49922091ac601a920a8cc34b3c70b89c11b5219cc32083750b56387c94691f90cc221a47038e1b0f12151c3be863d10321ac2967c67325b51ac64e186b10c5547e63398641259e47e43b3875b089a4cbe9858e16a54319b435a87690c820d9c1ba8e3d044200e40e086ff25b6472417141df8ce63dd412980632542077a637c70f18dd4cb601c8e3ca65700f471e5329a62a33ca993c75f26254c863a08cc6a62719e4129929aa4c7117441c86aca417193411581c2a283127c8d04f9b8ed219043804e798ed219048a04e6186ce167438187010c922182728c6750e5d38f6110900c9c2700b409644b3a1b223ec2594d7982ce05949054d4980522406900890112a503460688e609a3b00dc24d91a093230de41b3816502d602bc0598035045d03460688d79264234749898d49006e264402d92269bdf19149314dd582d205ac03380129a3b133c2ce85af09524c4c6a4816502d6264401580ae9323347406880e51af103467cd8dd52626352426785af0b3a05ac0b393271c264c740fd8e5100c24ca40688e3d095208e412b8251005218fc8d08e791bde00ac3328d1d008a26440db4e51a64e384c0b38e5104ae035a728ce51097239e2994d3131a9200dc0b4816b00c2004a993cf9b26263524267837906ce09c4992c22f263b16bc0b2859d02d602cc056803709513e6e9898d49099e16bc0b4859d02d600d498e8f9b1ca24c9425d8d78a64b4c4c6a4803502ca05ac9928e13043e02b2992c05501de34727cdc0611af2016c68e93131a92133c7cd821f01c6384a991c035244d4c8625d8e509f3700d42d781650b3a05ac05a8f9b09514c7688b84a923414c4e98980eb1a394c561289314a62703849898d78a51b19cc033928ca63717c40c5523780c248da98cc62f0d214c560b5816700be036a989c05521754c4613380d6a61b382c73292211bcd4c2e70584b91c0d36fe09d87e31b7d3d460338f50a61324fc1ed530787b64c0e4888942a5fb05940b381a2a5eb20f443052f382ca059c0d24fd38c8219b47e952f19a2210c4962927d1a294bae1798b8ea5bf)) (q (ReplayFast.packedGroup 6 0x157c0e8804f19f5056e03092d68083056c001925301a20bfc06480411a32496c95e4041a4a6190433891a100821aa20adc00324a60324068848d1a32056c679925b1a2a3f4c25e8d20891b000c068925324b6345417f8d0d1a0a03243ab84c10c66001c43b899d0ab21a44690865b25920cd62ae8d288193496c246800301920cd4068925305fe4b1468686331a2219746828d150eae46b44ce84c110ef23ec86c863302ca0054019803507ee33dc57a8cfe8983494c068804117ad1236064833b24b6015424684c11c92039c6b444c181920cd492d848d06de01641bc805504ca16942d78057098203442ce83750b56059c32e88771ade357c6ab84310eae12e44cb912b1b0a1ad433a8e510e6a0104696897f1aca192c90c862b1b023ee44008803104a2d9243bc0c9066a496c246805900ae00fc26080d102ca05ac43b925301ce0bfc05680af120238dc0fd847100f218cc6a4487781a210b42188e371bce36cc325917b05fe3d5c29a8d43120a3fb46cc448d80aa381c70584bb1ac50cd692d83351c9a000c68c80c91cba21dc19dd2f70061032619a816902d6123419d845908be13040648e4d1cba004c43bc055097635d2260c007005600c2064c0c901a205940b5887724a50326929842901a20de40b285a506de16ac0b580ad015e07ec23886e70982489c01f805900aa015c4d382651ca215a406486351a9238cc9728e368983370c700802909810cee19a800301a2494c6888d19067625ac231433b8cba000c9298d050852114c19d8d0c8c7f4c5c15f8fe8867718cc068849f02ca4504059803503f633fc0db88fb133a0cea246c429066a000c068848d0c7e494c6828d111a32340402988b51a3a1d7468690a11a4122d631f833524a603442318037008118fe929863f01a11236068848d00b200c431fc02b0081123639b8429066a000c068816524a6344468c865d091a347424f80411a1a02cc01a8f4103f633fc4ce88fb036d1236688816902d6118c68a80370026017c25d8cf2866b000c068833508c21174246875b25311236001833508c211740688641253219b48f4848c89eb19ac0298733232a0742246c66d01a2000c23084571a1a494c214816502d613d4674848c89eb190493c448d9a1233fc014863f06fa16bc0b483670b4a0dd42d582e11a4a481c47f912907ee4c5c289813319ed0cd60688641066a49cc19a80d10c8242a492984f5000e05940b5848d03f602b2246c0d109ea001c001848d007e22d48a082ff00aa269e69c80d102ca05ac056822b134d34e62d785a50b3a16ac7328e55097644aa4d3c9a71a7206dc47c873324424c340738d5e9a7338dc0738d64934f01e40738d5a916b000c068816502d6494c6908d0105fe48846869299120a127c47d80b503f608ac67f81b7805218fc0db44f5800603440189227005613d494c448d9a0a1234018802b244d12367038e1700aa269a19ac0d10eb61d9c0018335006201040159298866b03440039253008305940b580ad0de602ba001c0d100060104214925b24620bfc92940418082494a11fc06121750106020815b80c222d2020c0d1091a3754020837906de09940ad800308520104902848d1baa0cd411f836f06f20994001842901a20bfc2d283751a72377c72088df22760ca46be8439097a35926becdb31cd60bec4348c3a9a730344246914080071234001912524a5000e00183351a7203bc7244d39891a05ac0b48013066a0184672415b8ce24aea001d25301a21234001801b003a34e40ad8dc69a730344246890182ca05ac43b4003891a034492991410006494c19a890119ca059c4e0c05f233524061bc836f02ce099c06b8ce48007494c19a80d10082190435a875b12021bf437f849f0456000c068849f0cda1d6c35a872f047227041308ce581de4b0a4e0c0d1093e11c402380ef1bce4cec12a90ab2401000e03580ef000524060689253091a05940b580af0df602b2330c5a506de455219ac04101a2198419a8fd31c2d1306068816502d602bc056847103f608ac6e1863f12010cd62608335261519862608e0b01a2123419a8e070cc20104672866f1382489a672d2530082115c700801d01a2123419a8e070cc20de41b7816719ca34e46be8d6300be4c44068864106ce167435a875b0c5643fc3bf86fd0dfe386c23881fb045618ec4808dc29afb13040728e0a9a73494c2608d7c99cb130419a932f066a381c02380d1091a19842608e0b13823394929816701ca358c13091b299cb387c333816902ce37644cb8da924d214fc20c814f12ba0bac4598bf69383387c0728d6300be01746ec89971b51130606884c1093e494a260c48d09811986214842f086649ea19ac661008203449298429066a380421c8e0b0ece127c96946618cc201846b189c101ba34e24e0c66106de12346ea837900c209946ec8045008219c40688ce500de22fc399920b2576385a330d227091b01040688007006200dc01989c11c02123421784391c0e382c797867124de49c2246c9c10cc2381c0038031008203442468d7d9c16039445a8d628cc3001c01880331382363c01a8dc3006e380400a80d100821904023915d1bf6198491a8e1725ae269e2618d628cc3269c33049c1800e01041bc836f138219cc6be91f9258d45768ae91fd11fd47e600388b5006135f602089c10ce6) (q (ReplayFast.packedGroup 6 0x19640b4816506760fe4224812b000e10942ae856f1a52206c3a08c0488930ab409481b91baa23e4680873313890fe632c816902ca04b40978007055a10940dc853f0aba23e447d8d292566267440d877d0d1e22a438587e48677349467f8d0d06ce16741ba85ab19ee14f41738521057e2e9a0e3c0410852032468c8133257a4b7c1748cf31a1a273467d80490c66000c06881650b3a16ac11081c71a4a0cec79d8e3d0d6233dc29e801519de148407e807f170a2bdc002809d12920fe219dc1c701a2000c110864d06ce0dd499682e30381071e06880030442193402080c902664b7c68c92bd139a33ec214815b1a4219641b783750a4a33dc0e384250a7e157490b8d090646207486b8d0085e7032440f8d18838f034400182210c9a0104064813325be346495e89cd19f610a41748cf302b6348432c837906de0dd40038067200e071c680826f1a120c7c156824105e630e434591668267010421480c91a3205a40b58133036f18d43188cff1a4a496488b4133808210a40648d19026634940db8d150862344492c8422836f03440998d250932192c9554133808210a406882ff19de0fa40ad8d21019234641b383750f1604cc0039245007600f431f8cf705ce23ec15f899d036e345424c8741066b0594582809918ad06de214865908621d0c688868f084a206c19a4133808210a406882ff19de032468c815b1a42196400192f11d5e14d467b801f265633dc6ea8d0102d205ac67f82bf0372004c47c803f00c21ccc2244041819234640ad8d210cb205a40b580411a2a1d0c0998d250c621a444ce88fb036e343419d8cff098218fc00946618192346432c816b02ce074411c8241247d13063a186590d22266c3998007007e12e46888dd500c23404224c9c519e50cee001932b01a106de0648d190e8619643188691133a4364068844912fe33fc677833b120104ce0648d191a42196468a8743096606dc686863312fe3d04677899d21b223ec2608cff0052230c09944c182ca05ac292803519ee02d4013847122d904ce0648d190c660df42d7816902ca16942d5802907ee06e415681330cc233da0dbc0c91a32348468a8743036e2a9a259c0c91a32000c0688221032e429c67f41b79a2a348422084b91a2101060648d1902b6348432c800301a20104110819719fe23ec31a8f368083056c69080c91a3203441b3859d0982436411b8703036e01044ad89a310c212cc0648d190cb24aac2468d0c808303440ad8d210966032468c84c121b208dc38086290cb216941b78167102e22dc415881f1a1234a4974880b101a33ec29f855d061e010420c8d10836f03440648d191a42130486c82370e060d9c2ce81b710c10cee00a8039067506de0688d210966032468c84c121b208dc38086290e06215447d865902ca16941b792ab116e34343a081b719fe149467b80271f0e4b6c33086a50f6a3012352c165038e30545828035013a33ba330c11513f506de0648d192236267c87086330e82059401481b725b60fdc0dc838b0a260ab43e5882f1a5221a458d8519114518fe00a803b037213d615f8cf6846f126411b44c1933a032468c865901a21d043488f410c6a3434922927c8967032468c865901a218b4325864d0c92343467f8d2508922674246c7411e811126014863f19ee0594259433ba62e33da0adc15b01a21ad4224415b82b60cec220833b02b6032468c8d0d0c6612342ae8d150852000c06893132536109c6808239007e197c3a99186891b0cec223815a8677056c21480d10d6a032468c80031a224c4c94d8d0104ae13d467984bb11f2252468a81972322398411bcd0d08e2127c96d802319dd065e0648d19000603440fd8227044233bc67f80211eb1056e06886b5019234640cb88df258a192c0ad4197832e032468c82371a4a20945ec423781a21ad4857419781a21ad40cb872b0fee24b20efc2f3046d065e40b80d103be192c0cb41df9a22034435a80c91a32000c68692c50c66474c4cd84f5262634020cbc0d10d6a032468c815b03be12640cb8d1483bf0d9c2ce840924ee1bf20adcd1106ce167421892cf1a290326068800306764a8467f866d02b634440ef8d0100a61da4320929b0472095c12a8cf3120a12ec47d8d15019207ec0db91bb1a1903260ad8d110676000c06887690cda4a6c12b8cf3097634540ef8d0100a608e412a8905091a4a8467f86b50c820d9c2ce92510dfe343443080c9105a10a4352448d867619b406886b500061da4224c5a525250cee19d88330cde03444d8800286770cec69081df1a02056c68880d100061da42d2836f06ea16ac0b581671a5244ec069805d19f60ca42b482fb0a8e31bc636433b9a42056c68884c319e5077e0ad8d1101a2000c98a81df047f33cc2618d2082b7000c068815b089239e20adc67101a2000c3b486411a2a08fc67984bd1a421ad4395844d0ce21a94330862a819300a486c88fb240206dc23881fb1f35010602780511bc5000e00180c900b6113c19d40038192000c068816524a634140208429088e11342208d151a3234343ab863302b6375400a8033006a33dc67f863f1a4a1924246899d0ab21a44690865b0d6a46343bf8d28891b436447d916d23da06da0adc4411a1a113468c8d05088e34543ab84291a02197c7838f4119e6266c030873302b619dc91b84270472) (ReplayFast.packedGroup 6 0x4ec0c24d5b8c46187c4084d11873e34426abd08f07b535261cf82c323a1350e01b84109a7300440aa4b9b84f22e6a696c7850c5534a602a823e9a4b02ac0d64d1d87f612a268cc0c10bde062a68ac48f1ca202da688c22f1a1b0b0c1bf4d099126225c6674d058bfa0f5489d4d01824e060267fc7290c5533ee401862a99e7026c677c4d5090d33a636789b099af17ac0c54c6f874a02ac1194c6d8e4e46aa61cc3cd06fd2e164498cd696cb00d47b84b1b82762c162f581888b4f169c2544af7873e049c055818095eb171c828465587fa19523fec62b0ffa076419049c586e608d24d9c791256d1ff63f987fd0c5526c604d820c934f091c48a893c93330e7c14581bd12ff07bc117471f8e3e1c8c315491d8772247224bc3bd092d25ae32f931888e7162c2394519872214624aac4311ab924e632e91ac921310dc4bf4901886e3c1a37dc64f0df518f62ef909c8193196406440418c620102014c63d005123fe26891e68093012496248fd80ba4c12461c045246503fe0b080fe916b0e4440e452587461492259c3950965036e02d80da84ab014c12a417f8c8205fa456c027262d127633b849c91470e4c7a54537807614da166c0512405040e166810290ef0e74834482d8bb643f23cfc0670f3d20762e292128a5b171429692128fcb441417f822c824b04940c0477b8fe61ff4906471b8bea0f3c43a470b870a09fc1ed46fb8812176482e46a58b8241421aac5c506a91a162cd81808cc31c9405b430da26e062207bc18b061a03da31fc283138d159e23385bd0b2514963da885e89eb099c1358081136513061cf890905c112ce2e381748943119419a449987922a3a248c4e301e9112637d8a7087f318040d54355813205d219dc3d30e4a430219ac5ef10ea21c41d687091266062a179c7f525810bb61ea85fd016e21d439092c0847f0f547f54237875e09cc0f483db06be071e1768242836f124425085b0832f1924943419383260f4c06b415b8d661c6a0acc35706aa24e2099c01b0c6a273a081c1030f0503f60228f4e81b7112c97b40c98c5e255205ac66f10661aaa03fc6b5009b19dc3954049886a10ec71940418cb6206c3494029857e06e200fc00301a205a40b580c91a3200a43b5804108524af40db80c91a32000c0688029008210a43b592bd1a2a10c4688804905fe33bc325875f1a42196439b868f133a23ec00f8d25016a18fc01081b90a6e13d200fc0290e6e032468c80d100061d7c6908659008210a43b592bd1a2a10c468880490d1e267447d82ff19de192c0b4816b18d649642998cf7222e102400f8cff0dde45a40dc8d09055a20f43834049904a207c692877b1a5101060648d1901a2000c014875f1a42196439b84b30082205c4158825103e34246928d290c92485c3bf8cff133218d467b8691004a267486c88fb03720ab43e585130a660fdc686404181923464068800301b6032468c80290e6e18444cd8733000603443b58d150ebe34840208d290092340490884b919f63444032928280830104680804980060344014876b1a2a1d7c6909315097a33ca020c0c91a3200a439b861113361ccc06880030ebe34843b58d1509723444260866101923464068800300521d7c690865902d205ac0b3804f009633ec679856702b20bac935402981923464068802900823444024800725e2013407e91d3133a266c03f87331a2a130425d8d2119e619e433a805d1a0234a49088cfa81fb032468c80d10006036e31986351a1a02d69958cfe809b01040648d1901a2012400392f10052187c32b804d0c6a18c43428cff1a4a12cc90b882b1a11013602080c91a320344024800725e23444014804d00fe34542608d210cea4ad2026c03f0cae24144ab899d08321a4405a8d2109861c4c67981d100be3402024c0411a2200a4312861f01923464068816906ce0dd40b592270092036c0268429258a10b488b8037007612649228cef19ee1c0437e84092556065c42a85131a4a0b9c47e82bf137a0cd434587a4809b032468c8029244e036c024800300823444026865700fe24144ab899d08321a4c05a90bb047d036e3198635248902d633c86751a0234a43ec8bf680ff00a4312861f0192346406890d911f608dc0cb8700809334540208d110092000a026c053009a4ca4680404982d6059c25c84bb1a4233cc12b80da808300a402486771a420dbc2d2867b227634a433f8d0106f20dd4030806519e609bc67d832904820bec0204049a50600a433b836f0b4a19ec89d8d290cfe0dd467d832924be340417d8d2106f20dbc05c824104de010661d870f187100a60648d190b4a0dbc0ad8d21008210a40998d0d257a4b7c1748cf3139a33ec0e38cff00520cec1fc883d009210942ae8d2922760bcc89840498092032468c865901a205940b5800700ce490c6808cf7048203f40e8890511f622b40cb807f19de127c05a43f98082032409992df1a324af44e68cfb08520ba4679815b1a420de41b783751a120fe40338d0104de0c7c12092ea87f334240998d0d0082032496f8d190c6610a40ad8d210cb210942ae8d2910460fe44cd893087f3032468c804102664b7c21484250aba34a441192bd139a33ec17b853f02b6348495992ee867734940998d0d038e33fc01480410852032468c92bd25be0ba467989cd19f60124319815b1a42)))) (q (q (ReplayFast.packedGroup 6 0x23844738b2712220d761ae82af040d4b3e0f4824683af075c13252c783de42b4962c22f258700d4485c6470389141e15387a90a0d0926124890aa583190c29e52bd8d861de295dc6c3095924a64948946a0b7045482d4d658ce63592494c92907b54ad61c685c1022a05ca58dc3b916353f1646e8e7f227523c601e8fc485fb04ec2f582fd11e20622476c28d11d94ac649182c0a55b002c00780708f6f1edc3154efd8b8e0e5477e84b2a55708cc11792a7806a44fa3d2c03500660b7a3d0c7ed116918563d286150f414a8678a8ecb01ba3d82104c385041133fe3938cfea5330e141065293800e04b2947c3a3247e2192946d16324d54a0e171803905c126960bc89a4a503003400380b0a4ff025c92f527b87824c6a471c8e30e1549e63a48d1ea4e7167c0cc51eb82ce213c8f580b6a4e3349c42b8d1e9f9707d40508fdc8c5318a43128810840b40547e582051e1d49be1d08d01024e26924e0c26b1382099a935c2df1922070a37fc64d0dfd49a63f1886a8ffb0a7c3dc87ab0ff91fa642987e8a4bf030426e89131e214946647806304c9482e1cb88ec9e230ee468c4d6390a2358a668c033006a0b92647c26b04ca19e40f14c8d87463cb2108ccd10422323a19cd20b2559021e0438338970b2e146464e97a5f600ac00680ac9d1f3a3c74b80dd01ca3c4266cc5db24a23d2266ac5d714e21b8c5cd478d8f1a22a2039cd2900e5048e2ec83a10245323666c8cd5191d2e166468b84a4b714342d852578f7638da4d2cc91134a0b7a928c0b70d6a2e6a839d07319dd3e861e78fa099230b7c32882e2970b2e146485249877e030c38c85ed09aa119c28f4c8d910232324ebc393041a275c42c4c39853e30e2923d2431abd17760f485dca48b02fc2ee41af85c20dfc0d781e70411438605f90e11abd490e47a835ea47f0b843268dfa93bf17b44ef523788da0dfa7efc7091fbd48d60f480bf0e32371a919c3e7078e0692918ce790419390672088e6829f01740a75219806e471a90bc5fb0331484e3fc8322a417001c8e35075877e030c83a52078ba212a288dc5fb029606622eec7131b8d091e1de908d122a062c12385dd223515363ec84ff027615327fccff900dd071e47788f3114e24640e34efd91d63bf2901c3c907cd03c604b80f0a4031c8486051fd81d63a628fcc8e1077e42346af51ed89aa47a606180f4a3cf1f648e8c4ff061b17ac18651bb9352267a6e8c05500b209925cdc48f1ba202da16ecb9b17890b0e1cf82dd045708ac0c0421b909a0e7c2ed882d1e920b64163821b030108661cf82c3043146de2088443006e08b28d9c3c505120f9a8d6c7b5105a06928d0c6790e5946562fd8149033146461cf87bf0dee217a8b4c6f10ee105c604c8170a2cf0e541aa5095872a42523f8c50b0fe21eac151515d8bf241e28aac6b51a213b762168edca2830a7c18f4d2980ae34a277ec9d910b1086610c837e9d2f3a5c77e80eb1eb544c61cf91309d1f3a5c74780e11d8944de46784b29a931acc4d486d48d0b0e7c6a4821f05aa1a1257bc5d515ed44c60de864305c102361bf85ad011944ae7a7862a81e312cc83f80f09d4b3a9442b8ea2991b21ec64651298ec602da892c29f0ff20c8288dc709116d13060de84c0a1fb39fc46e90c0a1df015c02a8198a15701640f14dd587a6375284bc7f9091d41761e8909693331bb44cc4fe387a21c9482e8d849a03175468047e18fba1f844548fe29a130a7c7a588d910a242aa668cd0919a12026404913aa1c31c447ef50af83de0e8c378828b10ca0b5c11749b183d226c236dc3a31fd11b5e37885248c271b6c30986d6999f221c4458ccea1570a7c46c83cb10a61ff24e2c39f138a0b7a66ac88719a942a63948fa89bab1ca43938dd4a14f1ed441650a389ba34640608912a1432584677509da606163a847c6f11e9141a63f68354a0bb0f4c39482670cfa34127f6c0992101334666a889d19a13fae26e80f48a4711e42914fe98dde29c27e9c38706a93e6e1d98d189f0723344a183da9ee30a2c0f783d30e4a0cec6c2867d0d5d3ace2ca8eb29eb30dac16f4f4f90a607cc1bf4f4b873e06f43dc82e0830b057c8468915030a2c9a6afc5f11abd370e0558dc29227428c47948bb81ea22ec4894f3b886a40f279bc4d7082a131a700c1690542425a645c0cf1c010846645888f1919048e09182109e5f02fc1de8cd69e0f163c73cc91111cd39ae27686f30edd372e2768dca87bf06ec8d142ed816e1c74176417d82fa02ac1ef41e180c60782732cdb311dd39863e282e29cbb07a449d8af49c9b047409180129c930f3c14f86a31bce2c943fc8dd90e3a46341904e4192c633ba71bc3a1236d33ce2e186cf19e5159e27f85669c6714847c34e1f8d6a08ba70dc61f2601385e01992569c0f0dcc1b282e09c03033400942a385461e226fdc2e105c600e40e14de785461eac7dc4de38962114c2574ddf8542004a6ecc7b91081375684b82a30c55371e4fc83bd1fbd24ee7c188e085f309d40f483930b861b3c04d8ce9122624ec677418584860be40c24dc38bb206026d9c8cf15e936a6392877699f7201c67d41a9816e06a26ccc27f171136161338d6504d511b6235846d03f1360612f84629afb16742d7931d095d35be228837e9ad300d48774d6580be078a6b1c2a306fd357e05f818a9abb) (q (ReplayFast.packedGroup 6 0x214c42687370e72347c37fc2210dfd1c3621d870c9b8301144298851109e3ddc315862d0ca24f949f393e31b823a2c41481dea7cf214442793e6a7cb214442793e527cf4f8c73b53e590a2213c21d8e4727c7157440a53e1886a10ec71a53df8c5e1ce43474c7585ea2134427882118ce31cc4408c74a7bb34ac72d842f1c8d4f6e6818de5085e37829ecc5130afd4f5e32985369c6320ac40f8e30a7ab214c42786770e693dde42988510ca618aa702c853109e38146ee8e230cbe15647a08e2d0e6e0132702c8530b5a21441be85a30b3638149a0862b0cae19dc9ea8e431c8e208c7bb53d58c66156434988231d114f4e73d85591c7d38163268651220e197c6f88df70e9a3812883c24f220e39f29e8c65d0cbe37926b0d3d11ad6358494a8d7ea7a31ccc7ab8df5098637929e7ce4f1c7610bc68d53cd8c6618c4722423b80a6461a025c04b0476461a7e4c0591f91474e1a188ec859318cc21691d2836b0b240da53cb8cbe1a4a8c3c65f230d4f2637987748bbb032c2ee4dd5909e3752796c3a30b9a3cb29e3c3c910e94f1600e863907ed4bde22f92f6a78700d410f81c30c3e0782953c2d7254d4f061758bf6a77f0bac3998bf6a77b087c4525193843e35a24d6c66b232514c62408023135a14c29ddc9c90f3e0c7a64fc4e509c2327a9dccab3149e02744fd5293801e4a4a9dbc89514654ed643e8bdca767434c30253b1873a217a84ac5cf03011fb684a87ed03114bc688d848f0dc64bc29d7c39d1fd14eb61e990c0a7571b8c8d5533f819624ca115c1650432166c1155125867e44922a6c5eb0a9945a6147916882e317140b84e49867e3922667c88d199d35761d3933e98db0ee46ae402983ee31b2012c02500514c5e1549316893b019424e53a986f2000c36183670465006e00d8078846f246c11b4efb80ba3bea296c3910a59411603290448983190c26053a785c231ac16f53a5872205d29d1c5e30bca2cda903c535240d4e8629982e2a73f018c8df4e939d1e038c06f80e71d253a3607780ed1d194e76006800701594e6e33f862a9a8712946a153998b6e16d45ef422b873e0b54115539787462192058c011001602c29cac10502590f7e1cf822f07be08ca9c9c5db10c94e4623183fd0c55334666891a2a71f16e42db8be8a71b1e948e3412180160a84090926a9a030e8468051098a12442261cc16718714e2e2dd89c6a7131a5410f84ac870f0e1c0ba4c778b6e16d463b4c438b6e16d46215361a6b628a2594d36116514e1e3268704a70b1b0c00153839bf6189c3e253818c86191c170537f8c8a103a643c7d70fc6321a587c5bb0b6e16d4587537d9d223afc0768ecaa6f70e8c8e48864a6f304b493552a38c464a8a9bbc6e90dde10429bac829139d2b8604c8ae0a2130a848845373824214f28cbc64d232d49d630f9274821b054c086452f8b7216ec2db8b128a5714bc295537185ca0b8c1cf81c2962f16e42dd85b5162d4dbe32584089a87192c6a15319879e200c98c536d80b63f229b5c4770311343604d809715d10b3e1678d0c9fcb213c14f8fe4a6d3356c8725367944e28dc1988a28a6cb196434853638c8e420a8a0c05d00be45029b0c27f16454d7e9a88b9104ea2dfa9aec6270c3e1f124ebc6cf13ad32ee2dc85b70b6a32ea730c2e30efe3244730535b84f2288a9acc9750a914d4613c827f147934e60068d388f6f1fb458d47a98f521eda88dc5d32235207604e86cd10394d0e0b3935103314ac632487009f8722947e187cf095927762e9915310c121ae3cc92b087771c442f8815f053a0eec4238277114e07a44ee88ef122e21ac9a18244a6af0a74453535582763cca180c37f060209929a9c5db21fd1f1e32887c6a6a30c5c1bf413f80220a9409f4cd9875233628d7c3d5212e44b40aa4e79a63a46ba18bc3171cf124a61d789289ef300247bc534f8012001c0694d2d9a5a16c2409c81310e94cfe37b87b110bd39e608391ae9b870a7417ec3b905f921e62f680c3267d0ac61c685c110f105de0ae8e79056205da092c3a51b8502962ea83a5014a0492934c3bb24d1357e1df8d5ea69b43d4981534ba1e23f0c42f5349873a4c161e19304a68f0a749585345873a49da4a3c137128d4d0e17d8188a68319ec8bc48a783d20e2c4534c6f8de631ba99fc71926054cf61c788589e7b002479e45ff8bfe16c2834d0691a314b661d392d8a6770cb46ab5339874e0dfa99bd07f23d94cd62358e5092530cb4494532f8c9a1bf2958c38d25624ad2996c7ed1e5d4ca6044846ea0b7416c86d47838f064c76008800f01a9416e3728b9a91830edc4604923871a4ad4491905aa6371bc4955885ea6330a9c19053178a1e1e2298ac011015d124613e8490a1c309f487052698bd249a2989c8cf256911261d38448a62346ec36a530d846607cc39a530b878e0d2c1f3530586820f9a93bc5d324ed4c0e23384d509954ac608a92b0a6031bbc42e52dd865a4b72978c11105e54bae33589d48223175c97540ff822203fa977c39d10c14bae37a8a718f622172404c3cf101125de2eb8a7110c21b8c37a8976a1c30ef487052d38ce218aa88dc7b310b93de600380d491b70f3488d42b185720ac446d82069cf30e2c969481d9ef239e440e52e58e121dc2497c033125d4b7e12b8296a5bb0ebc38552d786fe021e12e8086a5a7) (ReplayFast.packedGroup 6 0x187435686ab0cda10b43588d69043e278c22a877493c70d1c214861d0d5a10b46b4821f06d24b0c57b86b10b5a0dc42cd85a90a7a12a416b860f0c6f0f9c0d6442d8b5a166c21688a509561d9c258461d868e166c2d4861d11e23f3a30ec36906ee1eec41f82e2885b0dec2d683690b361bcc257876d04650d1e216926100b610a41b48377279e346c72788a511e2441434a843315ee397c1a385330a6a08a4171442d80b649842168429220a18743078636885b4f84689842d1a1d18de02d92610c3a10a41b4837713c6344c21686371a1d278e02d92610c3a10a41b48377087610d471a8637914a23c434a834715ee14cc29a81ad07ca0b8a30ed1811a2e10d47254617935644121a3d0771149016e214805b26da0d1a21fc23d1739016e02d876b0852214c2d6837d0b46166c30e8e3b0ca623c4882939b268237b473b89c3265626ac737843f0c6e185c73a49c38ed6460a4d5c5ad0b364cac9de84ae8c2f0ab416b86171c5110fe30e876b00b638ec32984291eee19dc738843f1cde1acc2d1859b10a616b41be93411cee1a54289865711e20ab42998e750efa26ac3d188a9137126ae40c8e768c3b016c214843d0c3a25e6343895190da1a5440f85a30b36214c2d6837d0ca64d0429988251d1521b640b8851109e1a3c9fe8e468d1f205c411881b1c4648bc72246878826214c2d6837d0b46166c34388a50ca623c47bb91050d2a07ec9cd9341055a195c33b84710a261a3c4368e671d1214cc743877d0f4626e43998931a422278c6dd486d9eee195c4988045220a11c445281fb133a266c08b873310da1b5635987390da921b6209886d1cc64cac910486d8b46166c42985ad06fa194c9a0843f00fa48444f18db88d1f4fa46fa86b30e724c449ef46879c721a1c72289511bc2435c033879f05d623a429f855d1c86391c32c868f0efa21b24a8c1c90cbe01149168e430d1e266c39981d305d6278c9f18daf05f6391a347c68f27be1d14344ce3f27e6380a343c41310a6214432887c7273618ac9f88e231bc248b432b920f0e82390a30ec05b082610a442985ad06fa0da42d183710b360ddc316862f27364d049f4861d1c724f349f88e3f0f8e4fcc1908e2307ce380c17a83d91761187634a853327ed0d1e02d876b0852346c68788a511e2441434a83470c5e18c434386891a3e349c37987bb18090d1e02d8d0f0ca64e6c6818f770cee348c2d1859b10a616b41be93411a56195c47882ad085200f43b58d1b0c3a345c21f83471a3e26ac4d486b3224225e43be8d27200e342c41182f5066d187621486950a263ddc32b88f1055a1d0c2998d2710361df43d1919d133a1a3a1a3cf770cee348c8828471114a07ec329876b1a360dec1b4843f12a208cc68f93e515a1016e1a3843b00b64e6c214843726da340c42888530c5619dc69185a30b3616b41be93411a56345c1b8837713c633f419482fb109e21a45df405b868e10dc21d8429007e4db468b403f8ca2193430f863306e20ddc1749123007e0194033805b19fa340c68f8d2719ea197c9168d230d66090430e8d2b28060c7c9f1461d8efa0bec30e88b3916607521a3c76b068e346c214936c8ed7191c4ed4347887210a41bd83711cbe50543e394031cea39dc31d877d13c636dc021941721ae37b417d8669245a39c461d806108420d1c7088267047a2e3a1a3c53f0f8e39d431d83470efa1dac737881910d21acc4e1522d90a6213c33b922d28331d943954c3b9aee37b41bd8371109e39c4137824103aa30ec4828715256d505ea01837106ee283c19454158852278c79cce2906e20ddc6db92391bda0c7c79c53e390a2213c33d93e2a473435c91c879ea82749946cb541180861c32719ce291c4638bc6c9874b1c65503e5558aa10d9e2912a06c01d21254e6e42988512735502e0778e028da3045c4d986d0863b158418e53a18d8e4ada90dc6950a6a4e82130c853109e19e439a8261243550261649407a17a4fea18ec851109e19f418e8814a80b2144427867d10153e1601c8f84a80310ec3e38df7280637e4020899d21b24fec2899400a8072144427883727f950064568d8d05aa04bc0bc80e91a6d4ffe21688aca45f2144426922ea7fb19ec2ae880aa7f718cc21d929ca7f3396440d8e5aa44338347ab92211cce392c08c8d72a0ef00f41bd836920ed4fde31786311cfa39a421f8e588f8f214442682d7107a1f1a9fac63310a2213416b86510f9a1f1c289881707ee4b4e85e93caa45f0b5c3e3522d90a60dec1b8884f0cee04641328734a0ef41dc93e8232a437038c6bb51838ca638448a38d47243603bc72f514781d2384237fc75f0dfd0b6e02e810105b53c36428884f1016203429f82eb1e1923f68a388fc996b21344278cb5196e21f46574c7587ce31d2786cf0d1359276e429885125a522c601a821f236107460b08163116104e621a80470cba37844ed8e47027248bc3084139886a011c32e884f13361ccc8b881d103a6106411c82eb0a7e48b472184c30272359a4edd2a92306276a9f9c76b0dfd276e32f89db245f48bc39b86ff1c7d4fc642985ad06fa168c2cd8e47268238d2907c823241e4aa29f7c9a3064e1c329f6d3a10d29493600b862f24994fae24083f48c2f208430b53e99bd237846f2843f1be14f9e02282ee8dff214c42686fe809b214c427804ca7cb))) (q (ReplayFast.packedGroup 6 0x268c31b8f0d0e9237c23b3c2eb03aa1c643898cc88d532f6c5e8879b1745199e45690d9133a18de412868c8a8700bc0b1c2d5255a04c2002c163000a1db439b86670382016c3e3845f0c6e150c68d8d270c66206c346899d133643648b893ff059a33e467e85871f0a144c5d845438eda00140b186370cce070402d87670b0e0b54316864d0a861aa44ce899b21b245c494e82cd0a263e140978db9249a05e469945438b0e193431682d5003a016c73785431b6e0b344ab90d9253a0fd42898481025e05e46a345438f8e39d42c3861f05aa3e144e885430af637b44a493bf06951d9e3b6800502c618dc3e384f10cce070402d859b0b5214f44e78e751b3e18ec3be88ad0a4225244a79171137a4a2429f8581102e1e7442b87671cdd273e02386670c664fbc354463788be1f1c39b86670382016c71d868f1a1e4f34346899b22e20b346d786370a263e146ca80190382273c71d463780b61f1c0e08e3b279a199c39b868f0d1a117c687899d233a39143be879d10ae38fc35893f30c6d058e002876d0e6e199c0e0805b0b3616a43e381631c761a3c72293cd0d1a1df44ce899b233a45c41668daf0e22343c9448bf30a2614f43ce85870c9a215c71f41638f8e1cdc33381c100b6058c3888b9d0c662a8c2898f851876349c354899b22e22fea354c73700b61aa43464bfb8cce2fea61dc5130c661cdc333881b0a421a344cd917119f22fee9448bf38a7e48a2551cb9d03821cdc0b187110f8e199c02d859b0b522ec42c3853d15452ec6319805b0c3e19344e88bb11a4e39f46fb929d217a25aa5d8c6330efa206c346899d21b246749fd83f10f3a4e8468f4b9d83821cdc0b187110f8e016c2cd85a91cea346c31d877d0a86253c4de8b9d154614f42c3864d1cde13ec42b879c973b144c2908f851b3d150e31d805b115a4a746cf85131f09058e3e8841300b6168c426884f0b5215a40b18db70a8e183c6538ca910fe328a0b1c5a300b61f442d484130ad2199c31986a90d1a26744cd90d922e20b340b1860f27b24fea0b1c07b19f900163b681c1000a058c2a184f113c73844714836906e2213442783e707b2208e5ce8bcc8a870704002876d02c63844714805b06d20dc41f3854187b22f0220bc8691799058e4278765228639c2002c9e30eda1cdc33384cf00b6210c4278f41133a266c86c873322e20b340028ceb1b5a1c44685801d25124fec96d85430a8216f42338937130a18140b087e317ee2ec20b0cbdd09e2300a002c6670e6e016c7a0899b099e210c427882318762f7460684ed09e215d42bd8beb18062fec5f985bd07de119c2f08541082e18144c2893702c2058c0024c3b80b6199c39b8f41133645c416686331396267486c8bb190d2016c4268bb117b62efe43f860f17a92ec61b48371109a213c278845f23ba2e7447683e727e61d9473d8dbb1bea348c9e1924d1a9d2e765e28b8f90fe2f2a4f1c76d00b60da41b8884d1c46278c4348e430eca0f9c70183d917822f2c278887f1789278e4278a3a9397014c177481f8afa2b6240cc05b109a213c6598cb110fe183c655476d909a213c8ef4767a7e638443588d4700b625248b882cd01d236dc3888d1a8e8f214c427825323411cfe68f93f31a0d1a26319862f0d111c46017845f22dd1aa63e884fb0f8e38c22c3c039241101de017845f00ed13ee40f88191ce9070622e81c088ab1a6c5f643479c8e01f42408d5483830d1c0e0864725c6016c1bd8371109e11544e5826717ba2f5c3888b9288ab191c02d885310a22134427842c868f191c971805b10a62144426884f03820d1c216cbdd17b618ac43d869917b10d1e70c805b06f60dc44e58267172609f45eb41c18eda10b430784fa80b70da41b883770852016c93083470c8e070488280b527ba161c39f92e30d5219cc9ed84551a461d9c68f87471a4e20e493187c70eda0c8463a8d0a8ecf214c42687670df91d1e434874688ab498421481c1220a161c1a3805b0e7e1aa432392e3016a4f74429884d085e390c43484551c8a278c37e8e3f0e8f1cec3a349e38e6e1d9c3a38e3e88ab498421481c1220a161c1a3805b0e7e191c97180b527ba0da41b892630f8e1db41f384548e8f2134427881910ae337c34c8ce08e7f1cfc219842f1c711cfe68b842b1a1d1aa61a386470c3b2144429862a8b0f0d1c323885310a2161c339862a8b0f498421481c1220a016c1a38647016a4f746898e350872392c9718e5710d2213c9ed858727e61db4729873b1811161e72b837b06e2213c13392e71c111156427842f1c86380c711886907b22f32216c4ab0b5a166c21641c1868e10a42d6859b08aa1a5425581c1085b4fcc8c984b083830d1c214864724c2016c22a8695016a168c2d484ab0c1e15fc2b4853f0b0e20e430e93dd06f60dc40e09265085a1aa44e5866d27b6099c3a38d131c4a1cfc72c474793c6348c6838747087d07061a3842908aa1a54255860f06d20dc430e83e70c8e161c41c837705c6070409281ac93c710bc31bcd3f01d2380a30ec83f0b0d12ae2d6859b095511562d6859b0c3a1154255c4ab0d6212a222ac455068e00e4485837711ae155c71b864703860da43078637043e48cc0d646378c3a183c22a83470072242c1bb88d70aae38dc2d6836906e2166c2588e3d0c6d187622a9223068d11561a386470852) (q (ReplayFast.packedGroup 6 0x35446a380511a65077e01c80050826118c17892ad02590146414805103be12e41318d37131a353a178c47b007201c402a817904c712ec69742618aae0014209805b109a161c16a864d1cfa1aa42a18462849f2f9c2be887f17c5075600284ab14590746717885310a20dc41bb86470c5619cc33783211bee3a2c17a8bb4838321ec5f34139800a12ac6cd81d5038204e45ef884d17d2016c5e7884f0f8e368c3ca879b17ce2e942be834300ed07060028d9b03aa12ac02d859b0b52144c29e865103a207046cf41d588f211ec6d086b11a61074641c884f179e2f9c5f5856d17c23ff43ea8da48383214c426865d038234c448487370e961bf46d041c18c66016c3588b651b42364423c90b7049d04e600284ab1b3604e46c9885106d20dc442681c10f8a205c41c8d9f0ea6255469886b116ca36441f3877907b22f1a0e0c0051b360da41bb82e3038a00bc01a8cf901d634c209cc3690b3621341bb85a90c9a19446488da11b4614f423c8bdf17d21e6c5d2406f8cea18aa029c7150e1e26cc5f6400580a6098c426884f00de00144128c0d1816011e43f887d17fe13c4602400580de15f42ba81c103aa098c3c58841102e014c318865d000a133c02d836910860dc4426884f0d2626744cd90d922e204e494480470bce388c675801d27f601dc1fa851b0a2a0f9c23393f3126e38ac4c288570c0a300209cc06f0afa15ec22f805304c61e2c0ea84cf06d2210c1b8884d109e343c671807707ce4fcc93c9271180e303c6008bf10eca13b42f6938f0c0a14546918985097e24da03bd1dd1045011e32e805b0d262684890899b22e21ccc4ce90d913460da41b8884d109e011c8ee80771bc245246d7813907ce208a03bc851109e19f418d8814808f011c193884305e200740e8406f8c1e016c426884f00dd014e13181d5000a070402d884d109e38ec73b805300ee04dc2b0870d099e2134427857b0afa278c9f98e6f10ae2fc45fc8c0f1802146c2f4863d21aa181203bc05b06d221344278db700ee15ec2ba857d04c2146c4f193f31cde215c5648add159e1514444888d15aa2a7427688ed156e29a426782db8c0a2614873887884c32134427834680ef2134427870c80df2ab4555887f1549014e00281c11cee38ec13181d510a20dc4427837700a6187c326880b101a39bc29f85611b6e0c7c03780771a3501be028805b003a0b6c708806f117e45c420c866304c239c216dc2db1ce21d943a342db803a014431d805b109a198c359841912ae256c86c83f712f61e443c78ad880a700140e08e7703aa38ec131885310a21504029867d0c55014e714805b1bda014c7cf8d1a80a7014c00e8f0d0cea39c42618d7724aa1ccc8b8899517ee26b46db82eb0a7e0b6a2a0ce291c761e2c1b4859b06ee16a4171853d261e367a131c2630382075473a884d0ca221440028e77105e1f143338e6f1c76016c2d6859b109e15047088b651a8e12c4240866b97d62f9c43d8be88a8309c4714836906e21502333ce2900b60da41b893f31c2215064f183e70aee1502131c1d5000a0da41b882630c664f343448e471c4609c441783e710560f645e4426383aa001402d88430cce26744cd89a321b21ccc8b883270cd638bc6768e4505e2349c3888dbd132a098a178c65d003a4a74a08928907ea13fc2f384670b7a0bc2335c00500b619442ab866b1c8e365438b845f1a1e011c4be47178e66214c428884f17ba18ac33e86751bc2390c38c82548cd7155c328805b10a2213433587c50a260fdc9fd8027116519ae02d884d109e20bc3358d2b08be1c365ed8bbf17b9199e32e805b109a213c34886670d2519ae023870c8ccf223c4418c0e84c701dc6fb41d5800a070402d87c703aa39d4745865d279a20dc46a8df704c6266c78686910cea1d047434263906e23546fb80530cba213c3999171083214fc9e0880e83ab00140ea81c11cee197472387c70b36213442785a90c1e098c6d2853d0a420d1e5618ac110fe2aea131cf9f1a561f1c9e6805b0b0e0b5425a864d03f601f43a4807d1c8e209442b868d133a045c86c8613253a44cc1a341d58f8e070402d88370ece199c0ea82631b3d075671d863b11aa37b4029866b0b36213442785a9021e1484456853d12921ccc8b8876d135a19d429f8e71101e0bac0ea87190e2e332c3c68ccc8ccf20dc46a87370f8e016c32e93cd0f3a378413186671b192356428884f0cfa0c3c406479d8e6e1f1c41b805b10a2213c3ce89ad0a7e202c407867505d62352459cf9f19f11e769e6865d12b6268c31b4767906e1f1c0e0805b10a621442cd884f0b52098c29e87670cba1e74405880d0a7e1584175830f137a014c4a789ad0e5a257411c88b2937b37846c68da7115a01447f7479d80b6070441b82630b3616a43e3853d0ece19f433a879d1bc236346fa8521104a4c823cec6750f8e016c0e0883704c6166c2d4853d0ece4f3432e884f129e0bac407853f135a256c4d1879c929f1f1c46acbf7279a197402d873313361e76412868d11aa1d243a08e7b27e638623b3c84f1c76367c456852112921ccc8b8876d0cae19f433a8ded1ce2014c4d6853f0ece203a3b6c851109e202c406853f061e26b46f64263906e070402d858705aa18b430f864d06960c441878f9f04c63c346f642638cba213c428880b0a7e104c131841912b6) (ReplayFast.packedGroup 6 0x3782127d1710e662fdc4d687df0fc622a460786c717d504e609c8e3883ab009c0028e3910a6214431586750271070601380050c8e38e442988510c5619b409cc4b91c850146336862a804f0014255805b10a62144426884f00a2009c09c86390382191c0ea8479179e2fa45f583f50c56252432b869d0cda19bc34d8be717ca1cf43628e890fa622a20eac1c10c8e04e431c8051004e0014255805b03aa093c28983f71292254c8b888c725aa345c017846122de02d46da82cd1cd9093e428884d10721f120eac10f10a621442cd884d0b5214f473485150a42146c5f886c908aa18aa0e0c13900a2009c08780050956016c2cd884d0b520704328853d049e19740ea8e690a422fc45ef86c91f0d075684990bd03a9093e72f8e7508f214845ef41c1827218e40288027000a12ac02d885310a22134427824f0382397c23c8be917d60fd45f286c50c56252439e86570e6639c4454918d0cea37b473b87dd17ed07061278139000a12ac0e084790e962f920e0c65d027218e40288027000a12ac02d885310a22134427826316ca07046a2873909020d1c7338be917d6252486c86c50c562674454867505921f4c73642638cba093c09c8051000a016c428836906e221344278e0d0e9a2f5c7c385130a4239a43e287c70afa09861f38076849f1cdc09c86c300a2009c00284ab00b62134427877916ca070472f8479179e2fa45f5887b049d070631c865d0d22267486c9093068e351209cc051000a12ac02d885310a20da41b8884d109e04e4731864d0e0a1bf411087371c1a070472f865d1f0e144c2908e690f8a1f1c40b830b1c4d07064298851109a213c216869b0c55058e34c862a8273014400284ab00b604e40b181c1250a0f842908bd103a2098c73741d190a6214442686b10c9a351c315869b0df9070600284ab0272058c028865d038211ec4848bdf0eae1d0c2908e1d1d0e1bfc73e41c180a20014255813902c6197402d83e10a422f7c2718f8682c7016c428836906e2213442786510f8a1f1c40b883902c625540e08e2b1a962d941858e148383016c429836906e2213442786b10e0a34f4110830b1a75058e02d885306d20dc4426884f1cde38a438282210616384209cc051021e0014255805b0b3616a429e81390382058c0e88bcf0af62f9a0e8c05b0382058c26881d117b215e45ea41d18af615dc5ff41c18ada15ac5e784d117a9058e40b805b109e058c0e081d117a615dc2688bf483a3213c3ea8bdd0aee134460141c197d61f545f041638ca2214c42681630d621c1411081c11aaa03b471041c190a2213c7fe880b0cea12e47384163909e39bc7fe807c8273144c32e87531f0d014600284ab00b6213c09c81630a260bc4028802308f62f3c5f583f30af615b42bb894921b22f9c5f08be30e6626743ea81d104c2070432e84d9121109864298851109a191c315866f0d361bf403e41d18aae016c0ea81c111ae07420e0c84f1cee501440793c11bd90146178813902c60014255805b109a213c0288479179e2fa45f5857b0381075632e874b1e8101462ab82610636144c02d80510b0e0b5432684b51a9639bc10f8e151272267486c84d507e101462ab83e104c20c6c289803900b6075403d857b0aee0fbc358813d00a10fbe7158e6f10522f9c2688bfe83ab07547158d1f1cde20a4a0441d580b61ac467881d51a8d0f8673e86b11aa10c6e319863b1ce909862ab803911ae0744130805b08c228aa0e8c84d08f22fa442b81d085e304e42ab81630072001425583771cd20c6c72f864711ae242c1788e371cc60f842408d4516ca38341f78d1701c633446b943e1909a0fb218dc1390aae0014734816309560c6c73183e11c1a12fc6a28157083112fe426848107db215c5f443e18a260c6c731865d0aae39a431d803900b61d34348899d21b24a741a383ed1a2d0756a0383e082c704e401c80050956104c02d81d502c6345c25f8d450a82118c5e784811cc638f40748e0c8a83155c734803900b6214c428884d0c8e235c1788e630902146c28a42f18c8e016c429884d1c7a0bc437e451b97d22f7c31587950d3a2f9a25fc557000a39a431d84ab00b6214c1bd885106e221343588e630832383425f864710ae18ac339866d1bd2099c733823d173d145642692ec897f104c4268e5f08c619743a68bd117b62f3c34887910d8e421a20cc0050956104c02d884d16ca087c3238463281d058e0ea8139000a12ac0b18e0d083235140abc21f02ad10660ea8005095604e418d8e630aae39a431d805b109a12041a38bcf17d22f7c86c8795133a11841648e5e82c700e40b1800509560fbe18d85570072016c1f791e11cbd0fbe7138e631cd218ec32e9107133a43641a383ed9a8a01c400692cc868f008c9f5431b8aae39a401c805b10a60da41b8884d109e193471e86fd0b0e383471382f11cbe20a4185c3e703bf0f6403b81df17810bc67138e0d10a621441b48371109a213c1f3882707b201dc21681df8afa2f220eac139000a12ac429884d03aa11e423d81df0c8e098c35886fd0eb612e46a742638c8e214c428862b0cda12e473d42618c8e09843588b651a3e03bc70a426199e2352c71e80ef1a75077e23d84790aae016c13081df17a20fb41f7807b04c634f46a88d4710520c2c16442638aae1ac47158e6f1cfa4dd468f40519a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2486c899d0ab10b2602d88ad19f2161c01fc447007d058602d8559133a436402d801d25b611c4307844709e5056e0b0805b04e215644cd89af133a436408b82630cb2005439c837b06e24f140ad416180b609c42ac899b135e045c1318659002a1ce41bd837102c2056e166815b088e0b22166c239047a3d44681416180b615644cd89af133a436408b82630cb2005439c86b30c5e0014421884f003a4b6c23a847f01c60b34604815b1152058411c823d0bc2131c2808f5119ce11a2166c84d022e005439c82710d061b0c1b48371059a301c44083e7178d0b3613892e485931c2438c8a0f04ce2e4a131c0150e1218bc002805b1c6a14c46a08559133a266c4d089a321b2448419382631a264f1428982c90a26016c9538e59115a365c16a9134859300d402d8e25282236c41648e59115a504a164c851109a19443e2913f102e4a7a131c0150c5e016c97b805500b2358200ac005002a394c3588d4127e638241318d13005e037c143c8731ad5098e3588d4127e603a470440158ed6005473786b127e6351c70880e90046346a00ac015039f111c08dca0f2459005602d837106ee00549f98e7b088e036c03e94030aba4eec9f140db909e3dca011c44b26d9005606d8023023638540e790bd0029046e08d8e7b0d62465c6a780e91a45046e02d8559133a268c86c8327002a046c0e1861f088e273401f81eda82236e208dc05b005e00d468f811b1a95005602d900d05e2005499840db800a016c1bd83711c7e390c701864d27364fc46f082670d1e08f406c8b93008a112c687402380b6214c2d6837d0b46166c06d81cf27a61564358864d1a9e4e6c9a080231bea381474493f500823a1a0e7c05b1c32196424640db80b6214c2d6837d0b46166c42780db1c3238543269341039e388206dc99b0e66214c2d6837d0b46166c06d8e7b0c9a4e6c9a08df512623a2206dc05b0e8a036c2238bd681b7267486c863300b6214c1bd85ad10a20df41b485a30b3621340f6867b26823be432881bd046639f406d8d1f253a144c22386a883db1d144cf891f03f60dec1b8884d109e094c13381ed1bf208f45d08b9f11020a1a129c447141d07b602d884f039f21a42238bdc822f001402d885306f616b4428837d0b460dc42cd884d109e12ac7258e390ed6397c16681171cc6193437e80271df24e6c9a08e0d0cae19dc6f482671cda399c11e855917422e4c4cd841b0e662e643f181ce822f0b340fd8e39000a392c3b58e5f0c66016c42985ad06fa168c2cd86c3061639a413181ed1cce1acc39c8659019226744cd811721b21b4c1a38d45043e1dcc454877d0f2639b45d481bd268107b60028e4b0ed6397c1858e6904c60b3471c863300b6214c427867703da1cdc3a6872d1c1a087c1298d451bd24b4c1a341ed859a001472586770ed6397c18d830b1cd2098c71c863300b618444ce899b134643641938347115a35146cd821f0592197c32d8de91cda019c0f68db528224bfc68b42c99cd2397c71382630592389c72f8e6904c638e4319884d1cda1df419b90d71bd20bbc17a88a9217e1b1c5de433786e20ddc190832300ce3f5a18dc0051c961dac72f830b1cd2098c71c863300b60c6c6f490d700ce0bac1878e6d0efa196c19b8e671eea26347068d730e9a1a344cd92b30fd614fc964844f01c6345a19bc65b0efa18cc359908701910c6e0028e4b0ed6397c1858e6904c60b3471c84ab06361dac72f863300b64f2c4ce90d9068e351410f8e0d0e9a012c90a8d7286370c6c3b58e5f0cbe098c319805b109e366c45690d9133a1a340648737216a399a18dc76b1cbe197c319805b10a616b4428837d0b46166c9a085870c5639b46cd86770efa22b48428e6686170014725876b1cbe38e402d88530b5a21441be85a30b3619449cd93410c56195c33b8e670e721f1c7368de90c660dc41bb8e2706420bd49078bb3089e345a166ce39000a392c3b58e5f0c6612ac02d884d059a35141788e6309020d1c86c899d061639a4328939b17d22e0c6f486cb12d50c2e25f8e3885e3214c4269386859b00d40e186511cd21ac4731884d10ae28e2164ce0d10a20da4426884f0aba4f8c405930503bd098e40d88291cda500c71341d590a621343ad86fc8383214c1bd8371109e1cac398867904c904e640b8ded104a20ac6fb922f1bb90316429884d265d009e429884d0c9a08843824005800a12ac0138e39018a365409c8d3f097648546b34139804e03146ca85571c8a00e40028e390956213409c8e031c7a38fc23e83ec8273009c00280ed1c71031600280271c7212ac429884d018a38fc358864d0e0a34fc11080ed1c0503160878005004e38e4255805b10a62144426884f0d86070471d865d0c5e1d2c348899b018a2f6c5e78bd70d9e11f45c08d3f043e1dcc09c8717231a391c1278de08273016c2cd884d0b5219440de853d0d523912062c027038238ec317865d00b6001471c874b0d22266c399841310a2213c23181d50c3e194409c8e47018a37847868bf70aea374a062ce451c7618bc3a586911342448408780c5215638cc1758829057a0cda09cc027038238ec317865d00b6001471c874b0d22266c255884d109e093c09c8de1131a12ec6b341d5838200140138e3b0c5e197402d8e390e961a444cd84ab10a62144426884f03aa391c09c824f231a) (ReplayFast.packedGroup 6 0x376ca008e04807f03bc7084027804e00bc3b58001002a133c25580e501d635dc4588d46804f00140008015099e12ac02d8853109e1d2c31780271bc2197c022896b01fa266c11c873303a600fc23e8d3f16ca22c430f8d6711861cd4721403f85d600bc00a84cf0956016c4278bcf17d64f8c4368e4717ce1f8c2ba8be0804f016c0008005002a1d2ca0690d9133a25ac017876b02721842002c001002a133c255803f000a38fc23d8d4b01de385445880e51af5001601f802f0ed6000400a84cf0956016c42886b10c9a009c06282f11df24e6c33b800508f6351c6a78d3b1a6e18cc6e44005805e19349cd8015099e12ac013876b0002001402d8e3b00ae4fc47018de10d1e011406c403f805e005426784ab06f60dc401f8e3f00ae193401387092736380c1338de1047a2e5201fc03f005e1dac0008015099e12ac0268e6f004e451c0e8404d800200740178015099e12ac02d884f0c6645b44a4895321b21ccc463899d17d6013406280750e6e4d92026c633005e000402d804d1be2197c02293cb03a60bac3eb93e300f90136017800100b64e6c3288e7d008201f418e81ec807f005426784ab00b62f3a017c00100d6005426784ab000a016c71a802f08c600fc72986b11a8211ec5e7403f800a38d40178015099e000403584630956016c23c8bce805f00040028e35003a005402d8647005e394c31c847907ea25344d4804d03f6016401f8e5680b31cf4568404d800a38d400a802f1ca611e4000801d00b618e41fa89490e66191c4298851094618ac3378673009a396c6f28e5925520b5c7124001802a001400086470ed6344c01f80519cae3d0c08b403f90a62144028402f800a1dac71a8647002a133c255805b10a6214442786b1018a07546a08e5708f618ac337869b1942396a000c0050002344c727802f00ee35040388005007e394c02c93d102ad01de03b811a82af00543a58005121238d208dc015000a38d4727802f1c1244f46f28901050d045e25e8d6a81bf1de40e0403f800a38d400a84cf0956016c3588027018a350470487371d6e43644ce80df1ad600fc4c685591cad00fe9e889088003005426784ab000200fc0118d1f1a1e1ac4062807519e21cdc32c890880ef005426784ab02ad01d600a84cf0956214c42886b10c9a031431587370cae19dc4848d4e80af214c4288e3f1c861934023c6770c5500fe0008015099e12ac73786b1004e351c0768e108003008c01f86c3002a133c255805b10a6214468d8d231a1e18bc3a5867708f218ac3288d27008e015c8b0899d13364364959909307e20004368861b00ea340c8c3823927a901d633b90d700ce0bac213853f0aba1fac69540579a36197c68180671eea1de45f24047903620a469594031a1500fe00a873d0046346c6878659007e341c023890919e1011e00a84cf095622c425e8cf4807f00540118d0f08f21cf438486c3099e12ac138877317c9008e0178958802b008c08b8015000a016c4298851007e38d472786390c8e011c46b87c71b2e396445689490c56013632b866d0cde395c72d86b30efa22a2023c647002a001402d8e2510a62144427845d016a4b8c72d8e57104221a439d8cb702c632ca01fc0230ed6045c00a805b109a00fc3e38e75088e4bb201fc76b00b60dc44278377088e3ce45ee855f13922f4c8228e770fc62eca011c117002a001402d8853109e18bc01f80471c6a390c02680230cee1cdc6878735047203f40b04047807e045c02380570046073c6914057800a3e7c6894047807e045c00a800500b6015c03a80470f8e3964426884f10ae20945ed8c0f1816207c41b857500ee396c5fc83410fc62ef2023c0051c4a395c02d836906e2213442780470eca38241f3882b03bd011e02d884d109e2f5c6048c0710fe21ec023857d17f901d63a4801480af00fc08b80150c5e016c03a87c700ae3a1c3a4801d0c5e2134427811b1bea197c022896b133a266c86c8733088e500c9e292db03a62f6c5ee8e890f2a1b1c3f0411ba1ae0bac1878e890cb6206c3be868d13364acc22387eb0a7e1e7a02bc853109e19dc39a872b00ae08e439b825300b603f4a008dda81fb01148c34075807e045c00a862f088e046c223868300b60dc41bb8e2d00ea273491c831f1b7637d45d982f71b8101d633f867b1bea4f9c744405790a6213c33b9418807f045c00a862f00b61acc39c865901fa015c03a803f1c06341c0ad869113460c9ca088dab109e111c2af8bdd13922f4c95b87db1c4100fe08b80fd00ea015c32c80150e7218bc02d884d109e00fc0ad90d9088e2f6c5ee8bd712f2007496d86cf17020a3c4408bc082b7196439c862f00b63fc201fc0150c5e016c7f88d0f002a18bc02d90d9068e33c401f8b64818f205c917868309f501d602b8659002a1ce4317800500b638d47048d1300ea031c86c899d12d61a346f2881711aa48bc9fc40c780b60d1c6a0821f254e1f3c72c82d5115a365a03ac01d0cb21ce4317805b06d20ddc7a0899d21b20d1c96d8d4108e2087c05989a50f9d015e002802308be00bc384805b06f6168c1b88fc9018e01d46f28d6b04de015c120819901822d1207ec11704c6008c08b82630cb2005439c862f00b6056c687869113361ccc07e816184a6378207ec23d01f9056e08b8263002a18bc02d853102b6058467892a71a4e)) (q (ReplayFast.packedGroup 6 0x1643f8c0a80030004478836906ee005400284532435001601780050046397a017c015000223c41b4837708ae488c9f64023802a0014713802f1cd218c44148022805f0054000865310a20da41b8884d109e14cc3e28695088615f44d58260804700540028e2700023ddc32b88f1114a016c1b4884d109e0ddc3c582e327ae14d47258695088626ac7068693133a008c73386790cea37a44e58e6c80471a0c38487451b96301c0298c08802b001400088f105ae00bc73480231eee005433e8e6d103618c43be885310a2194c8c68e670ce6195c15688a500b6213c3a088690d1a26748ce87a30a261a542218e6b181100be01180011eee005433e885310a2194c8c688f105ae195c156803d00b649f422986950a2600bc73d8e891d0e18bc42b80c70e921a348cf8614805f0004229910508e200f493e80231eee005433e88f105ae195c45281fb00b600bc03e8e8b0e9218bc36a882523761a32017c05b0002114c06d402380023ddc00a8673000a229401190771cbd005600280011eee22940179077002a397c3368457107e44149e486ac802b00540028001114a00bc83b8e6d11e20b5c734877d1bd2194c7068f770cae0ab402d863110364f2c4ce899b233a1ccc8b887a31eae48442898d731b6a1a548bd84411a2e392c944853f1df500be00a800111e20b5c138932b005e008c01f8453220a11c4020807b00023ddc32b88a503f6016c39f8d2724f2215c31786372376184a020c00111e20b5c00a802f004600fc22980051eee0fa40208681082625449fb86868083000447882d7002a00bc011803f08a6016c426884f0eca2f5c9da8bda807f000499580051eee195c47882ad00b621344278e691bd2185c4d58e631cda18c43be84410886206c72585130f46093c4dc402f8002115c8f2861680470004478837d06e2229434280050452397a00ac00111e20b5c0028f77114a19bc33a8015277a4cac0118e5f1cde39c422991050d2a1cec40c84ef005d008e00088f105ae005499588371eee19d4011800111e20b5c020803f1cf6215c743403f8002114c882805b109e010401f8bdc80830004229805b109a2f6a01fc74110f621fc65784ef1959008e000932b277a001447888a5109a213c73386171356398c39c84430aee00bc020401580023ddc33a866f0cf60014452805b20ee38347258e691bd2397c733863125290016000925d000a000400a93bd2656347c0758d4a802b005400280ef1c2a1ac40758d3a802b001468f8d070d6203b46784005899e00047bb86530d86001400a80570046346c3a58045007e344a022cd0706f60dc49cd86771a061dcc6918267087d00fe00088a50d860dec1b480150466016c3298f77000a015c0118d1b0e9618bc0258081082600fc6818045047619d411c8d2b132e0b1467e403f800a008c000865310a621448c6803e8097341c68d885310a233d40258d030cfe46340268d128047008c361801500ae133c7a180de8047008c7a1804c8047008c0284057800200147bb876b0cda011422d807a809b12ec25c8d7e802b001426780011eee185c00a845b0ed619b4022cd13007f12e46914015802a00049de84cf1356110c30b80050d86213422c853319e2346c23e874b24e2330200ac00111e24ef426789ab0886340430b88a5051e15dc0d64005899e000400a8005007e26ac22185770e9e213442780419812301c43f8bfc807f0014020803f0e96136c5fe403f8002005422b803e80830004002801508ae15f401f884d109e1d2c6048c0710f63012002c001002a115c36184cf000a15dc22189ab0ef1001600080150d86133c002857b088626ac8ac400580020054002825f0002005422b86c3099e22944788443005e4ef43bc402f86f60da41198d01051e06b200ac6c3099e00047bb805b0c2e00543b589c30cee1dcc3a58bd6802b000434a85330d86133c30b8f7700b601143368675002a1de42bc80ef196a13ec710401580020da434a853311e20ddc2d686c3099e441490382e3114a2bdc0028585068606b2002c6c3099e00047bb88a5007a16b42d1859b000a12bc05180ab002a1a542b7856b005e013433a8040809b000400288a50b5a166c36184cf095e028c00a8695005e26ac0224041808247ca017c0011eee23c420e855f2212445a00ac001114a00142d6859b0d86133c25780a313563ddc01e85a30b52110400a802f008b03bc70484b91c3100be33a856923ea43a200ac001000a15c42208457114a16b42cd86c3099e12bc05580a313563ddc01e85a30b52005401786750ad201068fa81a4805f168c1b88681004f15840cc81a4802b00047bb865310a60dec42885a306e216a48c6867d04d615a40319117028a0772002d1050ada110a000c05b002a0004017876b000a009c7a8867f21ae019c9cd82eb0ca201047ba8251084e14fc2ae8045009a03946b3404da81a252486c92b3133a013474384bd1b05013602684bd1d12196c4a5404d9afe361c40d80c8808b39c425e8d76808300bc3b58001002a00fc0178027273619440028001002a016c3a58045281a43644ce80ef1c3a184402088291c42500c6ff4045802a502c0004027800a00bc3b58001002a016c013803f0e9618bc0268e031bc2011407e87e704724f54721404d802a001402d8001005e1dac013803f0e96503486c899d12d6) (q (ReplayFast.packedGroup 6 0x24b43c044098816102400391229047030c28f47818e4210b22e7c5cf02ca17cc4168f490c921b742a2842d0e4247648e48781079611bc79e811a903f10249b7864f10b920761e9851290331e640e8480d8752144a405d3af1fd20ea40d147fd818603045a347f38bc224f44a290e712ca132c2c58604898f2e142638899113e223467044c7970a131c64c88851939085e10b82ce8fd7322c0cc47e7913e2b62263c87f1122326a241c1ef06c60a9411790c50ee5062e0f7828b255503ce233818b11de23cc4b088cd21a2120c079842f098d1f86198832f14dd1f7e53c832d153500ce019931502591f760608b708fb71bcc03347d3813607a413a88bb0e591f3e0f48275249113ee2e289c689030f241ce85d70901136627d84d88f8f192435b862a809f013c94847c5a57e21823d2ccd903551ae61c186b88f47027478388b48f3b14a42c14793a35e08fa203c39f1fc907960f28407244d1e4673f88dd10e11e3e3bb86b50ef10c660dd8dde86270c64189837e854f1fcc15383228f1b170c23385928ee70a2c856476d8ba61d9a3b5c3a927251d9e321864110b91d5e005800702a91d4e0ca81a48e9322345c74631846223c4256447b8c621ecc23d4743867e1d0a354c4db0d5119662e886588d030ee434041df822a077a3a3c16720b9014e21b80528bbb09dc2ee474580023f1a309c399236511c61e9861288330f0c20c40db867e036a1e5c49508e10c9e1b4832682ef0e440bb41c7876e071a0c2c3b7030908de4a2823686030f2c180417d82ca05f209fc169027d1d0e1e587fc8e7f08849c4473d870624a21aec3d523d50d461a8835c8437059410d42198002086239cc5e71e6d1cb61c98ce88e570cfc6844717877e277a260c64109810b3e00082ce8e2b0e9c82d47118bf23ea42ab85448e1b17e42a288748e03226c4428c088dff30144448c0c8dab17e4369c39d07921202368c2a70f111206240914a8d9707bc63746c784ea1a42362c84d26711b061e9837e8d730ecc99d8b1a82af0e9c0ab46b389b647a2354c27501864e2a24bc5e5092d1a761c683548d27138c7f68fd28d23150c05f89128d1f4cb457a468d85ce20f416f4689906e20bc172468789fe0742342c3af11c62bd2341c27307b51a0609d91e68ccf238445a46638bae4c0232fc2730a59197641b848e866f136c19b411b8bb6046a0c6c7190196063232dc7350ee919662768d1c83ff3f5480a81ff1e2d195e0608fea85fb1f8c17e463b8306068a31bc29d1245055e14581568c6717d485846318fea1fbc8ec911a8b331b742cc88b70b2a168486d83650d8116661b0836d21b61664360462f99f63d4a30dc8050a35185e19693468c2b134c52646138e4a44ea308c671239917a67478e931d1a3a7c0748f0084d709ac94382648b53166c64745a3991609aa2cdc00d000e02ba2c2c29f1e4901de03b83548ab3179c26b84150999155e0fb93aa8903120443a42d185a20d2a2a2c805100218aa2a1c5e522b5150604b9231131d14c627f860512de149a28ec5f5278d146e2fc88708a2f176c7a4882d09464ac228ac3a310c1144e2fa85cd10ea120445b4501a67e27e20e8c5c1022a074227dc4fb10fa222c5e544fb981e225c5e644d9978e30244408c06897f19bc88944b5827a08fa255c8610b2a0bcc43a4225844a0e7414d44a3874e4b646ae90db091b1b9431544818cea453c86d447f8ff21c6a23ec0610841011e35a804688f749dc88d836306c23ee486084778e42476223ac5e526d61812239c8111fca202a238c6b7010a11ba114c3970451116e2fc87f710e1115629a91b8888b14d47be42bd8066487a0eec4450646077215dc001057637146eb82bd1b110aee8be82bb057e364a229c8a7127d113e30f880a83af0f2c0f7829f11b238040b593a90f4a004c8a081d688973b2476684311d95111e5148441946e0ccc5124031a64600c221fc00b23dd10d621a8c7f113e331221ac885111a31ea216c5f510e110761e788b6883717f48a543f787860fda20cc33d20510c6e1e4831a88270f1414486ae87ef0cf430c43f382be211c1e0924686f70f24860432786f60c9a1f8c431087a3b4a1f7c00104590fb6239893687c34d3468c4117872e045a1a3c83110e90cde2f08604864f0004117431f8722207218ec00106f60da4144822e86370e741f3430b9226062a183c6cd0a31016e144805a84770e5c11d42f7853e49aa17ac3b905e304ec8e842ef89d2327a175c4351da90b36419848e8593258c4c442c592c223fa143c3d7239d098e1ea912c84c343444c4860484bf423458d425381864c0a127c4770c0908f62e8853c84770d0c1f34057867a015a114cf5907cd07b63778f4883bf17043cc909e83ab0e9c378885e83a70e9c4b641d1a56a25cc29341cf85564b5a0e0c27303d2058e0658dc682c3174c0adc6f120b1055e378897e82730f24896411b8752060208bc33d1205037e2eb8c8c81b70a7c1e7921281b30a7419787d905f9032614f833d07860c7a063c6a30ef103163b280b680ef4c0c87388e080eb1b3c28c4071879e4492033c2892185016e1e2917e80b317e42d84057872e480a029c43b1db901461459118809b06b4025c39723a5011628b89368083030493d403f8cea1d7c94d403d860e1472017c6b50d7209aa011c61f0c4a1c0200ac5cd25dd) (ReplayFast.packedGroup 6 0x2d0c5d28bb30c0206b43e583a7137617e4427816519b2176c7a482930b621bdc45d854508de0f2c2b4800d221e06025a1c6b7177e44ba3eec889153d1ade26d8601113e228444688991782331c65f8cdd19b6119c2da86b7035a336c8c88cdd0bf22d0c7a487dd16e21b942a283348d6f26ec63883a70bf2119c6638c5d0f961adc58c8fd30132185c473878b12c6257442f46b7909e059466c85db105a1f745b885b1237a1adc19a4bc1911a228456b8bbf8c022ef613181aa9753119c19a477196c22ea43b84bb59386443a5d9cbb31136225464c4bb39926224464a4bb1976221fc4448c949763325c44a8c9c975317941274ba5974a22144448c92974b325c44d8c9a96872d0c13190a719bd2e8e6ab85429687336c66c8cdc80a31c7c0284771987a150c5b047458182030c5a143df8bf242c2028c28b03de0e7c028822f07be1dc42cd81bb0e892e863bb87750d323be24c1c5f90dca1bdc6ea85451f51169e2cb85a686af175c9bd40458b7605742f083550132119c0b88357008a260a5cfccff0e211ade35b90fe8f970e9c2cb850b10c21f2c86d48b18aba22c201ac03523452e7655c8a7d0d3a2802318c0a90c612e660b4925a8c6f0cb431b4b9583e608ca360c84f03de1b025c2c5f9109e123c05b855302f92e0e400884f17060aac7a785449707187c3118621055645aa458cd05023208fa404c3d50bf2063c0448b47116211bc4048fe71e9d0a4e37282930ed52db613c828514c92d1e35d93288fbf2d1c3ef408d847e023424747df8fbe29fa538ca7116d92dce72888b6968f1f7c5a34b6781822d2a5a3ca89066629b25a2c7e118a232643cd8c808fc3320c629879518991b861ea86e10dda1c323efc7e10fbd0ca614f832895ef1be4373862a8fd701ec03442eb8d96035a0c8cee700a60bac824409f87a21faa046c3a502ca050c0a48191031e47d418b9199013e0232568ca0f02321aba098c0090262046a567c4e918ad1f2e37b87ca954b16d45524abb83de0a2c1164aad8b6a16dc5b34aa58b6e32f2551cef9063929c63cd879516b129365268b7711362dca526c89511222dc24f1d10310fe222456a49df86161624469403d807a06d438f8266939f20b44a0883b0e461dda2ffc3cb0bfd272e4e58ac6939b33ec19d49cb910a2b2a4e1c00f000e04c24dec2f30e420dea081c5db020526e614a934893671c7c3ba49af8b8a39024d6c48f05da20bc374916493570304185486b813625e21acc3330d4a21ac4678359261126a61d392768e1f03042f780410e1e4d32132c06304c9062e1d386f1031607522ccc7250b3242c42ca833b0fea1fbc0d991d914e11d163a282689327357417947738132121699b8fd287d716dc1f58605059212120abc99302ae0e9c3778773006a168c89f41b385e64eb20d8c1b103663c2a4d3c0c3071a01da4d0cd5d016e267c247410393460f4c1d48165109a429c4d0882d1e921e9c3d8802319fe35bc592810305562696058811a93430ea4416811112ee1e9c4d049a39aba128c96c89a199fe1fd49d6499f8fde33fa4cec3a9214e49dc098499b8e26472a181c7850605123637b848c8c2b178406187130c2926666448c8718c9265e06080f292f725ec61546578182195a4cac38d02e926362cd919a92ff4cec4fc496d818613544b6497d89c6234a4bdcc290fae306210ed13711dd084e109821d06fd22f68fc91668caf18fc45e865687c31c2406085ef07c125e626a80c1122525be46488cb048e233c1a9835492db02644aa41b590a244e201cc3d3109e07bc09280ab074a05940da82350c46358c01c81c4836b05941d280ab024a0dfc0da823492772bd4061893a92d733ec2474107820e103a495c3c120d105464958150928b0a3c4a2495d8d8633ba3c4c3990f11256e06080768b7f16fc3cd933c92b3012c14683990de607bc3ed92c50ef1255e1479202818f13c4063472d84ea07a439645a387a2059c379839f03de0a2c4cc80511ac60c9c054871f1c02168a4aad0810965244e489927a92a709d491a48d3817e03d446488cb211a2584469915a92a32b2444c8a948d970a2c365494f811e34024a5c279076207a44d3870a92030a2448044739ac611ca4a4c28f047524e61c98938928b1bcc8ac493983d2071a49bc3f7273e1062498c5db02b524a636187a292471fd421649098bde242248fc3a70a25242638980cb13f243d430a49038bc613440aac46713f2032c38c8932820f002c2884063820e018c0aa49018686482a3c4c28f260919ee33d87888f7b17e428285d3109a217486d87bd06c20d9c38691f7116d238e1ce89dc91bb1a843bc48d78ba6454c42e4789884e3eac030823e8da3210434f86d10c55141e3d488410d3e141c3154477991a14941d187b50b2e165437486dd09560bcc1b5878908ee21c246ac0232535231e28582a28d6f1adc86d432f853a0cbc43548bf8e3a1662458cd050a0a17f4458823e8a2f17ec8fa819888b70ea422d897712821ad428b48bb8a8a1c3428d83d30cee1cba37dc3a9117e1bec45d811a81430284461c0a7002522fe01d8c6b1d5e1daa45dcd430ed522ce7a4882d0dba454c30dc7210c3522c62b4856d023104762868143023a4002456c72108b522a62e986d290db17f424048538512045a2a5ccd30a95210e3d3871e905300dc8484781883e)))) (q (q (ReplayFast.packedGroup 6 0x13dc1498235015e4d3c0d2821900fe0d2c37e89bb1382466c85a806122ee15b203fc02703de011414483c50c0213dc1cc8613052602bc0d28219165a0bbc193822b045a141403f89c08433011401382890c0213dc26d8399078a184c1498235015e2b4417786ad269e07bc10c834b0dfa26ec4e090b5081a06445e78bd717ba1c3c5954219808a009c14483c50c260bbc59681ef064e086c28289e2815f01141cc802705120f1414982350c0213dc59681ef05de066c01a8411015e26ec5a1807f082607642468b3080ff0b4c85a807f0ad902be2088045004e0e6414483c50c260a4c11a819b006a033430084f7165a07bc177834b043208b405780370a0a1f942098d8521ae19cc23147e585a601fc231450593062cc2208c045004e0e6414483c5052608d40cd803509b6180427b81ef05de2b4435687e503221042149c1ef1ba20a4a11ac045004e0f14309805b091219e44e8921705122cb4177839903de18040d2823516610a4e0f782930a0908d64268f490bb608d23aec71d1745009e01382ef08922ec237bc2ef08922cc21ffc3ff08c51b865b8888916f11ad6498800489e71bc400244358e3201da013c04505de009c816870c800b00146068891181d1046553889b15510b5e7bc91a28597030c0608b4884db2dd444d8b78846b1f14246402785de01141cc802701ae3de411a819b23460b2c136866d05a64c32136c04505de009c06b8f79046a0b2c39886010732066c21a91a310b617ec13682d7022e10443ae8233234a07cc0e2861f0e69104639886b70cea104216bc601008a0e64177802701ae08d47bc819b23460f1c21a826d05961cc41f3885b0bf602e4384930b172a1044267875d234a0b5c0ea852f171e178413044118e621de435b86ed0cee15a420884628597066c1e385fb02ce0e644dd8875100220145d4930b1df21c748d281bd174509b606b85fb09e604648f9867511761adc3708778846b009c02280d7078e17ec0b38f79263a0bbc1cc828f0e6209b44dd887503e61ad47a78b830336468c11a82cb10be2cc2193c327073234441f34027804e26ec39880450c021bdc49884a0804f0bbc013870d946e221451d4027808a0bbc0138b2d17520e641e492030e3a1c341a5919117612cce59a889116652ec651c8891146d2ea61cc8731109e0f241f3826d069607cc8aa4ba387921c325cad0b30cea48aa5c7cab711222ad25c2c1f31c3d2d0e1e181b48adb118c2b691b6800b2214002470194ce22445344027808a0a3c17786010e6217e41e48875007e009c7a48b308dff1c0437f426d8e6239441364b37a1b6217c2e991bc96632cc444d8891180d2cc66028895181500d614481ef073200d2596c00324a626463618990961b1e645b74059909e0162585c5b70b6a32e24d4c595247922ee94d88ba924f4bfc49382e48a17142c0db49a79ec2404c0718eca85d70bac0d248bb972a1cba41ec19b176a046a28dc1990e46274201ac067006a08ba177c0450c020e64177851b24660a3c45d451b808a146c09c883d03aa202245dc139101121465468a7d268e2b0a404ca3b0ffb222451a47e790a22bdc19346fd851207bc1cc8ca500cd1416493822c8823141420846f791b6069221ac18f034900be1e281ef0732019c0d4802f0df90bbe2ba80450a3620b42249345211e066c09c82ef107a184c9cc8435049e288a35bc7770f1e1cd22c3d3a30c0a2614873824f165a21e459b451b808a04e4250424f8bca093c2a144c794d621fc53444a1947621fc51c4435966e222459842db845a06a42c342939ba24bea0d4c2330c9a08b20beca19112a2872046ca6514d6281c3878a5e80a3222462d40458d6e011422484a10d6e011422480a4808b1adc149808d0352131c37881d503a646443e08f490f5e16742d9817d086a011402882da808b13844428b0d190a17843028985130e233c4b0804485b7138464d8c3f0bc60b6a263c6b7035212865e4845f91222a72130c261260506a604686b70526227c44680a503aa46443d78adb02fb22fc2a2862b0e42146a052c8990fcd023614986f70d6e0a4c30084c70bf242c44dd84a10ffa22ec04680c302fa029438481a882fb0e3c1c68b0a814b1784052889118fa01dc58540a598f601dc584408d8c0206ac1d281650c021adc26385f9109e02dc22f85050baa02940be85b103022024046445f8d6e180426389bb06921f7c14985f92162128426d8707168a410427980c5170a117c80b8f1901d23b3a45dcc41112230fa3fecc511122314a250c89f113231cc6618c5f18920ebc196838304f212841ed8b77127a02dc87387090bc2094a35bc2930dee1ada3e5c719134d1ade1fc86b7239d1dc63a48a9e8d6f2efc35b8b8f02da432235bc2930d6e1bde84791ce89430ecc25046b7911a22645df8adc866b119c0608334894309e45d140cb88ce032c19a4293852611241b78bbf07972ecc44f88a11132336a1b7cbb11142223444c8cde85271804149836f07962e945d985d30e2a06aa1e5c56f05250dbe1498505113e22844468899079641ec66e8cdb109e17e42e987bd0e2a1b9437b8b710e1a15141b783d30b621ff425043cb91322234450829313522efc66f42938c021adc5a18293035a2ecc8c88ba50bf231dc26d816519b23d2437289830a8a1d143b8889b18f62ea45b142938d6e) (q (ReplayFast.packedGroup 6 0x226c4c149bd804e0f7c471c8e31475240e481860491c7222451a86010356009c300870d11c6128235aca5313d228fc9a286b49307294445a89fc92a7293c45a89fa920742844c346b5a56a29222c4c7270e521ad40d2426d8b1209b2471c39d11c51ffe3008ffb0ffd22ae4558885111230b2471c1a511da176c97a48d193e621fc4428c3283b31f0447181d906952006391880091970cfc0eb47fd96e2227c5b046e18c022e94667889f114233722c4c867110a1b822c3cb21110a2c7201ec1ef15764ea40d4800100790cbe532889b14cd0986535888914c9009e0138a22808b299c4428a6a804f0114013858b0b6616242db85b90c06098443385f922961b544688709033614045b54261804e16d42db804504c20cbc9a28aae865f009c2db807f065e01143fe819b0b0e221455c458784ea16dc2c38cc48ffb16dc2dd8b15110a2c42197cc25110a3082130d38f004f011403f8027027217e41e488752296201438482610ffa1b5445485db065e1b542ed86a913e90cbe4dd8c1715fe308460e889b065e232c60f47fd8ffa09d40f481630d52240c0cd8b6b11222da2481cb1311222c423fed24b1845098602280270bf2452c27087090bc2030c1304027804e1ff455c48ab9862226c61a47fd804e01143fe84971156431a282c4e10bc21412455c6a90ff91ffe61b93b718611ff603f8a548ff7294444d8a4e8fe322d404e9230856b0e4c3678845116a027447088e71dfa2c9c48882b48f971f2c617889b18651f2e44a88911859072626893b282972c7c4488b20804f22240138ab3004e01143fe88ab0fe2052c0e487cb033628423e5c045004e1ff445587f10296240c0f483bf108e2a0453989f5053a0e2c3fd41c980fe0724523424383063f820e4c15f150229cc3e58d5e829701143fe88ab004e0efc2f187ff06824d2413888ad1422052c46d83250172072448181e90486246c4b2892789b61812481c07f148d22b626d824e915701fc0138885008a30844a98b6903361aa458847fd804e21fc55b47fb82ba22ac82847cb924e23ba2c3d23516d1009e3fe8027008a066c43384d10b0d009e022802713061fc403f87cb0f9e27a23e5c07f0bc61f2c45a88cf130e240a3e5c7cb147d1fc63da87f10a4a0d0c45691d90ed21fea4c8c15514091fee3fd8840930721fc03f89830d52294a4c1c7cf1601249e1df884726ad009e44280270f9e2942481c5e309a2181245dc5db0da914be45d852e91a316ec2d9852f0daa2c52465c56d182122ee9a28b0e9173026c57046bf8d7e11ba458c6c90d9a294a456c39d0f6a149436b823b06860dac91f482393ce28bc08a8a2490031a6c3bb47e7877e281a3f2ca6b13f2287a35fc6bf06fd0e964fb8abd063e292210cc3a5043113ee13f84fa8f1b21143c645318bbe14c23a9c55f1161040e2cc81028c1318944de43cb8c121d4a108c3cb04211f6e1b78acc83171b5c0c547bd80fe28c23d2c289241508de1c282368a6316d42984541872215020ebc39f03ad1dc62dd86048d6b0ea49a9465f913e228465f456d917e0e8c0b691c90b2e217c37491d90a8a0a8a0d3c3b1076a3112022c4db008905b61d191c910c10116022856d113229a42b6888d008a29ac2b688a1008a05b4300865f034e299232fc56d113e0114533456d94b601160b6856d111a22640228add008a226444f84f38bf2287455b865f15b10116450889f111a1ad450f888d11422b5c55c89f911de23cc46788cd008a423c2794045911a011450088b514a91bde44f888d15b51ad635a86f7225a0d8493b87f70bf21dc4456847712821e940658aae8f4b27e406588ef13ea4c4c53947718fee17e40658ab28def1ad42fc8ab515a622fc4fc80cb11de20144008545119e47643de8f4905d62afc4fe92b514f11ad63008a1b034e28622b6c16d152228342b68749153a2a7c44885f91536197e3fb80ca8adb2834548856d12062a7a2b6ca0d117220b47a486490ada242454c456d8bf222fc2a280ca834f22b44a081a68a370ec45008ab90cbe2952244c273149d0b1654f8885153505b60b682c5111a227c44c84891896098c624448982da226444682c515ba05b41d88899113e0b1413180b719861c242f08467008a30cc0f4827310450b160b68489111a29ac0b6888d09122ae40b6888d0912473c0228f490d862954279809b058a232a282c60511a2104a279c41314a9123651e88b513d5122666c91ce8907158411f4413813609d48f64411841a0c76867860485d70e8c3df885e82db0c74175816d14b62a440c18cd9219601fc206c7cf14850c7654e88911536098c3b842eb93e20bac52d42ef93e2098c54d889b1376123c05b8a9914fe2014400871d23b2235c549832f14de0e8c8e4885e85d701fc3548a4285b7223444c826315b90b4e63c889b18f50b463d281ac85270cc452c4235800626449d4422ba1de249a057cb850e5d01fe022860105de009c03f822b015e0bac379831d0fb6028c1e2828903de0e640b385a3019e0dfc241930a84570bbc022802700fe0f7c11a8601045508d6022802700fe0f7c30982ef0bf6066c11a84f3006908d61e284890a36016a115c6b50349086609280ab05b502be30983c505120e64244805b0cf227443f3921703de4bcc0d2830105a2049203fc6f7008a009c30983c5051207bc17783990c02) (ReplayFast.packedGroup 6 0x24d423f908b22a2134c3848a3101f204cc105c5c5116a239c4b18486826727b496e89ee81f3134c36683e1127a24fc4a190e7121e23344da820b0eb2119c2f380f90266131249ac6cd11160f8450088b18b8a390445a47b38752067440e828511161c5452a83b30136428a30bc61701250e1e2e283868c2f24cc40e83a9113a29444c189fd0d9a239c2e2809d096f119c26984b680db28d4458802f126a3cb474187b300da1e2c5578a9114be29cc13d861713ea1e340ce8a111e5a29cc1c183b11d7625fc54046178c2e2a0423f878c926b01b45488933913a2ad2469c19d140d22c651a802f074e20740368a910f1b222c55c473988fa0b0a38aca0d1116287a19ac285145101b603683348e0727c4549811514dd0cd651d888b14510b0e33b8a0f04d10a4e52d888b14d5064e52d829314cd024e0498a9b11062a7a049c88b113a2b6a036c02f074e207414c802f074e173486d86e510c2192438a8513103a3aec2fa806d01260b0c79682f303260cd448491c301864bd47aa4335940e138c19a42c3874e207404985cd0a260db41618ebb0fbe0d24271860f20250b0e04983a721b61b0c43087150f820b0c11684d9011e1ce444e8a0d0e062a4a39cca1b157e1c0e27185bd11a5024e13e8b6d14b501b61d385cd10c21e2c38a881d1d7601b479692770126097c4848a0d13ca284c30b8a0a80db173438a83a7103a13640368909143501b644e806c89b3296c44e8a6684bf2424504409394b627ac52c8a570c2e2982036c909141900be519806d012600bc26c8ab3148e21f44478ab9156a068423f813913ea2a045588af5033e238412f8a1089b301b401787030126136452781a112a61b26473896319e5136636481a101660f8427184d8892306840cf8491140d140e502925f148113663078f1e87c3026c57841a9863e27f2017c02f145902560cf8a10805f068404a83e1012a024c4fd916711c242341cc81a915ae21ec6af927b15a6299405c83c5051207bc01793050b5106a60c181a887c3067c50c41a9835227e45324095812621f444781a1012a0d6e0cf8a02812b1b242e183e1012a0d6c04c8a00812b0f24248809513cd12464f58a6722ce11fc09c88e114b2097c53143e183061b241cc828903522b6c500916712024c1404c88e114fa2a3477e908d0f362c6c561856b15950d6e535827d12f906a60d08613051208d40f783c50732213c8a6851d0d821c9c39491c50f0e18ac0d4859b131a323a049c09315ba2b5455b819f0e1e2872049cad5156e06844ff85c50126294c458828320a20e443f888e106b6067c8468d191439024e55b81a113fe138c1e4809314d2025407bc19f1439025605f827d013225bc248409387324534384851d109e2adc309828903de067c11a91c5143a024c545406d89b22a5c51c806d15222a642e186c9111e0254506819d13e2459c04c8e40812b138c54d847f14fe2aec84587090127119c78885ef018224ca036c89711262b4c0368a19033a27ec5598fd311d6098c562819d13f62acc0ae85e70f1a13fc2bc8abc80db11fc54383af1566170c42285f507c22db453280bf02be0ebc55991d508ce3e6c2f780cb061623bc47980f70fee0254049893521a201b456287390a063fe24efc0bf13bd2b360ce89fe87c30f848454abb9212296a553c7f7085927360ce8a1082633d24374908f0bb622fc1d48165109e0f3c0b689cd026118be34f862a88332d7c44f8b68836b123c0da881082db22fc0b6861f0c5d092619e87f9260a2c9412486bd08310bae4018cfb23b20baa20dc84f074630e420d833d091e1af44038cfb23920bac3268e068c5f1c8431749f383ea004a4eec8bf03a607546ae89930b2a27ca4d0c91523951a0e1c283b10d051e0e05b848f0cea17f41ce884d078e059c84b84ab1326268494d81f31e9e4ec43c1934292af1b3c1c987f09197180416841b5816e1c74330848f07aa059c427877f0f0e07541bf81f92596232a09fc39912ad04c63178721027e27748ec81b5060a04c40fc45078ff22c94724833f0e3a1c84283857e951f463c172458787461ed4292833f053e48fa0a5c58710fe052a4f0c8f513c249a24e6c8bf139a1ba486d426587aa099411f49f38f4e21c4390862a93a31c945928f7091b3021c0fc88cb9a7208fa20cce510e5e19e420c47dd8f0e1b0234bc33d0d2d1f6e7a485db25de1924304894089570e7c3da85251aba1b94255465f8cea11ca1f7c39f03de0fbc3a341d7909a23640eb859d215d162662c934518b90df664387d518cd0bbe395837d11950b6e1c2838318210b4e32f82d2804f28b427080270b120f4416d88e30fb61b841318cd905dd1b8637088a10fb91b8656b888d15310bbe37082ef0ff7227c4508ad28fb70b6c2c4807f03361f6c09c87fb0306274444486cd0a32431a4e8c9fb12a617844de47fb949e222452a47db8ff6274446789870fb6226c366851913f91f6e4fd85e10ee115d63ed826304210fae583889f16310b6e01383df147627cc4468589004e0f7c16d82c50ade2a4c03f8a430136178c30081ad1e921b0c1f58575151d0b6e002874905b62a7a4f9c07f004e0f7c2c4819b154e295450085e113e52a9e2f18a2113ce27ce45a89bd919e261c3b848e393c644b45984589804e180447185f907a626f48a8915d10ea162459849d192a6))) (q (ReplayFast.packedGroup 6 0x221c4fe898304fe239c2968963034e1b0c86d83a30881069e2e28cee820b08240ce81a7020a08263198a3a838f1ebc8ec41a7910e286a0c9c739083d04ce5188567145d042614e82fc819728cc01780cb02662a4455c81c70266291c5488a5f01962ae40d3819313ea025c0ae884704e60e140f480c30e3241d4443894b0212245c55a890f1e5a0d4453941938326071e4408ab683273d2436189cd108e291c139838503d2057c05f8d5f07e623bc84688f5121e24f411b888704121a0c5408ab5055e161c5394133819604cc52d8a3d14d6211c1da9351013622045348193091a27ac47388eb02ba17142968963110e299c7968a57065a296423385ed09aa25e4677859309f6281c36180b911b6446c51884ff14c1064e04d8a6b12f2234a099c0cb0266103454f4133819604cc17c82c6826704cc2098133019607a413980f5019617340c98f2d0f9e0e945ce41938f9e280456d851b0f460ccc36190dd14f904ce0ce80cb0266295412f8a048267032c0f482730266492450f4133813609cc0f480f51e921b0c2c7890d211a357c3f240f5a4922b72065c0cb1522291c52f83b103d209cc07a8133142202dc0ce8709127627d2099c84504e60e140f4815f017e04cc49e868311262ad423f8a81038e27e2099c185048e0f3c54040f59522291c55b85cd117e03d40d180b717361c241d180c3129626b45398333156903d655b827319b204c40998a11150228c479786b9211a29cc49e8f2d0d060cc455a40cb81ea170c0658a5b147a1b3c04d889314ce064c720848c8327296c23f8a59075e170c0ce857d140e297426f85ef132d032e07a80cb05f2290a065c0f501960be420940cb81ea17d40ce82f9140a02fc4498a5108fe15f45208a4509be119c065891d0fee28c207ac0f51486296c0c983ad13e1064e13a809b153a336409883a90266283453f851314620ef405f85eb063e0c2c54d84df0d0212642bb8a9281eb03d45348a3d0b9a22fc1c293510136064c24689eb11ce17144b181a3016e2e6c39083a319de295c36188d714c226b41ac8a66832733640988133140e296451883b316361ae48468a57127a3cb40c9870a81eb03d405b8709033a0e1c209c3e113d209e424243ad916a0e9683f8412870f09cc1d884130186268446440f581ea0b6c1c38a531282068a1c3c0f5076209cc0d1831f85b6205c2be8941143a2aac04d80bf09be0c2c27985eb14610b6e390892281eb03d45298a0514a209e40d181310266290451886b90d0228fc3e08a4881eb03d40d141339166173a07ac2db04e60e141d88133137615ac2b885cf15b22aac545809b017e137c1988f8301e90b6e13983850762287450d81311e92026c50586c306624c1c2c74133946209cc1d88f2f0bd6423449e8683026615dc16d8aab013602fc26f830a85b704c43e087de826728c4797908d127a1a0c47788c5121e17ac13983b102662b64560809b017e209c2de84ff0b1e148c18541339e921b0c09942c791022952149ca55110e294201ad1670132239c4b18cef0d86019c01a85a884d707bc1e2828f0732056c37881d50b3a0c9c955425f9abe23cc868887882ef1b2445a40f9a11a346204ec3b1065a0a742298682811b171404e81770a5901b62e286cd013a0a4a017ca33005e01b416d826b0342023455989fb14ca262c56b85c510ee1b0c0cf8a191abe0264839408d83420b6c135898b01f23cb49a2808d14be2ae44fa8a73155e4ad4470908d0353357c04a408d81f24d140d08f2d025e0b6c13588771316067c39880d7011a1c4c061827d04be3ca47ae822107ca3d1c15c8f6481f3262c0d482db04d6262c0cf80f884d7005443b8649073a173442683c5051207bc30982350d8a1f140cf81a1058e09ac4c6934f0df90b6e16d8a4f156621dc361809b034227ec4d7895285b728b44c58a21147606841f088770d861c3c50b85c5052722d425b88e683532ae44418ab481f303e450d8883143d03e607c8883121229aa07cc90914cd01b6017806d01f104ce04d858e81f303e451a4105813609fc4bc40f981f204145488a5b148609dc18f86cd13e20ea40998cd90a2628341d684e30136277a099ca9114b60c7c4f881e9153e06748708a0c820b03e40828a4714be04cc7968a7311162ae423f8a81065a1a0c49e893f211a233c0d489f5256a2abc93b911b11aa2ee20d4c47f150206747a48a110046116c58d8ab0826724cc082c0f902663cb40828a3d147e09ec1d88383035227a4886847f14820cb41ed893f119e4ad42bc83a4835306740d4410581f21b34140810505260a5c1f080b31e26068c011929b016d0a4e08280f905260c7c4458a00820b04cc07c85cd109a05940ce9173105a3d243d380230f8e0b6c2fa845b0b62144408289a485b70a04149871303d2058c38a41338266227452841a992122812099c0f90266136444e81a882670a0407c809319b2136444e81e9248a286a07cc0f91522290c366809b026622c44f8413381f22a441d4819d103a28343878a9e81f3185c79680f9148e29cc16d8281026627d404b888b157211fc1e981eb150247543e883af065a1cf40d183db026e250c852823e8267040c3c640f98c2e3cb43d983e1050a222c07c89e9147e29541c3869308fe0f4c0f588e10172290428187d1124a251c11f40f9850a0f8479688170d9a) (q (ReplayFast.packedGroup 6 0x23645b88751fa219d472888110aa647fa01ec3a30a2500d6392833b0fea3612017c02f1466023404a8e81033e03d431981a1006a284455c89f5008219ac477804b119e29cc95a8579155d00d60cf80f50342184c01e828f046a07bc1e28e8101e6279450e85c5006903ce309832b03420f14319819f051e0e6474080f707820414025815503a2026407984b311c2423458d81a883a30f040aa89ed021206a62b98a3082ab2a2c15a89ee820b3a041cc828f033e18cc1e281a10c2603dc1e082af056a03ce04c85c51d020e64147819f0c660f140d0861301ee0f042f881ef09aa030483480f3071a2aac53d84f11002358c77c8326807b0a3c11a81ef078a0e6401e8b43131a27041808723154503de0f78add140217bc060839500ee41a438483b9138200f454640f5945a067c740810501ea068407b8a0713ca287406183950bda10d207bc5f1078228e416384d502a903d60cf80f501ee285c50f8a07072a453409c80c30e12074451840f583421e240cf8e81147203d48b388e1211a0c2c3f28f2f027228c2082c19f1d02068408282fd078228e415a8208820b067c0828a0282df2a2c3f18ac881ef3a0407b41059d0228e407a8105063e459a082c3950306459c470908d0fca45344dd8709146217ac4ad40f593d6280426a914d08ce17bc1234095811a28cc01781a102de04140d480f5148e27d455b8af511c24234020809481eb041407a804b034207644f48381147e0f041c6906883b306840d4810507ae076445a88e712c6082c0cf8cf31439082e1c8892a83b327fc679895f211a01044c041a981ea012c0d0828d073a4d1443b8015269223b436186e90f161e9c41d832b0e3e1ddc26781d9035227d45398aaf268e2a020d4c3e1035107664f48a3f14924d1c52041a98416279a082c0f5034218cc55c8a55020a06843198a0100960a341ce9345002a4d24476878b065621420b7c08d146600bc07a8633035219ac52380f5034227d41c8809702ba18cc55c8847051a0f141ce8877002a067c47686c30dd21b7450883c1008223bc47a88cf121e1a940b78aaf0f821eb40ec8a730e3e099c0f3835f0566083a0d4c08d146600bc07a86330352294452a820d10f6294a106c1a113d217143198a5507c221dc0cf86c3140a41cc02041a9811a28cc0d083e1035209cc106819f05fb287443d8a1a841b06841f0827307820834157c9fd10f627fa139c1a110ee067c361827311622792139c3c1035e08361c89068835f06844f341a9811a28cc01780f503420f843198a0107220d544738963020a06843198a010b8a257443b40f5835203d40d081af041a09cc1c0835103d209d41eb819f1302255c50e4273841a067c5028273140d08361e0820d055e29a4163c9eb056b0e5483442af8be20d4c4f488bd14a5083642a8f2d144617c416391f90d6906be17e82b508fe06ba07ac0f50353291c52f81e904ea06844fa82af1572083447781a8841b0e4404b88cf121e2bd41068ab70d8621da157c27503d245343848163012903d607a81a1055e0d641c0c19f14090d6615783d706b20d44139c8770d860f5c0f48981072209ca1acc98106b20e440f482750fe21b3c07b4351833e281a157c5f103060abc2f8835086b329a443d8a6686a7456c47788cf121e22d439689fe86a3288c163d15b11de233c45a89e6855f28f426a899081eb03d40d7c1af03420bf415a83e107920b1c15784b3063f238484689f906173c4452c42c793d227ac17c89fe81eb03d40d742b594aa29ac5008add07221b3c16341af87ae067c0d08981140a281c17e839104ea07a450e86cf0fe103d61e181a107c203d417e89e7055e12cc4738911035e29543968a6a835f06841f084b311c242344dd8a310bd606bc4fc8a3c835f213c0d083e1096623ac4ec88e712220e541e186cf11461e2c15a8117053e0cf491f827101a206ba15ac1a107c212cc470908d22b60ad2157ca53055e199a17ec98b10ee29545358a010d860e44163c1e904e709d43f840f583420f841e18381073a0e5c13985c502ea2384475908d13b20abc07a89bb146217ac8ad8a3d11460ad6248879714ad0abe56e8a6914a609d405f92ce84e70f844f489eb13fa27b44ff81e904ea1e5c2e189d6841321ec4fe40f582be29545358a7d03d20ef415a408d946600bc04680f51452082444082c684c7447c513425f93c22c6a07ac0f5145907f634f86ed0ef103d607a8a2883a3179c03b41338f36074207aca33005e0234740813303fa04cc12f80f48267288c09982af1d0209cc501827907120674131896d1401098e13180b714621c2406185e700ee279a099ca23055e0b1c422815f09aa119c2f78f9b0a0223dc3848a3b154e15e409942c79d0228e207ace81058e220413c886701ea17b4061871906a601dc56642c79d02220450e425f9d02097c0fe42af9d020a4e51c8893146d09ce50e8279033a1dcc4ff42478e1214020fec88114d1069e67d871a819704ec3f6408d946600bc0658a2d145202343198a3b02ef220451c410595ba05dc500408d944209fc0828209034e0f840598f2d144a0ed44238f2d0b9a091c361885d223643c409789e7145e023408a81fd1e05091e45889e6834f067413f886b140504160828633034e221c11bc88115b1069e56d889315b9041631982930b9a08241da810507c2) (ReplayFast.packedGroup 6 0x188c30f8814891b13a456a4489879208ec6f3834306f61c7439087631bb218aa038c397109e09840384487867a0a7c93781a4890b286c56c8adb07463fa40b687c1156a2c2c544845b8276138423a43878db61b5c85385871522290c4f887a1070d0eb64488885153a2a7c3e0816d074b2a4c3408a7e870f283458d8a7e86df1fec54c889b153509b61c3836e83cb1ff4450889b16c5052e518826d0502288c22d8a23007e009c30081e5074a009c9d7807f115a16ec301856f11a21b1c4a7814a874b17e48a583ad0eb9079603f81e5004e4ebc45685b90b6a309c1d28ccc83cb17e48a587090bca456c479908d21a226140f2858b066d120613a91ca88b7116c03f84810ffe09d42ee923515ad1206013845b01be1bfa22dc0270bf2120409c807f077a17943e5902d22b602fc0f482751fbd0efe8d5862a84db0a0401f826d077e21fc09c8a1e877f009c06f8a1c874b0efc38c83a484db0a0401f826d007e009c9d78b32875b17443e1840121d6049c0d2426d84da29321c4c3b7141509b601385d70daa09b2189c7350cda1de2124c5b90b6a2dba06dc3b9027611d2038c0db1f4201c412485a506250cbe1e7872f21810a0601f83f884c326ec28341dd8b7216d4623412183ba032203ac281147900fe01f8a5700ea00fc130803f00ea0cbc5328895071229a2052d0d3131d01d622d803f014a295c0da8a6900ea22445334075833627ac0da8a690c020eb40908a3d00ea297a090c2ed075a1bac090445b807e029452b845b14be29ac2db84e10bc6066c4428a670c0a0eb44c388cf0919116e9d784c684ef09dc4cd445394f6224453c41f98b7607e2221c4e1159d1106628889b189d10d653c888514f9106e53e888914ed0ed613e8275182900fe01f8a24876329ec43f8a7c84a719ec8938d0483f313a431f415991362c220a3c9fb112a27fa01fc159014a051c03f803f072e0ec40da8bb083cb136c06184ca828f066c21a80270bc200fc1cb85fd07aa213c0b380b7091e1c2433a867b08e60dcc04386bd11b208fc67d81f91ca2106c19e8117028e4e04648800901164e3c94683b5018a07942318252886b066c01f85fd09020fce1f9889114a21aa44fe4413876e0e92106c4ed11b900fe05b85fd278e08341d683d5047600fc292840d8c0228d41f0d3b714710ed642d84b4841b04e42fe93c7016e0f5411d803f0a4a28c42ef819b076a0f8430083f3276e083455943f394a61aa44ff43e1833614bc05b870907aa08ec09c85fd278e19ec1a183970c020bb406291290f7208ac1e3857b07c2094e26d860503222614873825287c315ec88285350d11094e1298aa0878f15fc231844305c21a24150918e876b18042fe93c7016e0f5411d803f052a04861ea823b016e04e42fe93c70cf61fd48ab834303360e5c176871d018a44a43dc822b272215fc0908327273a3c9c3c943b187aa059c05b848f1ca219d40f98472874b09d40f485e10186136c8e5851f1236162c4b28336814b0294514436f953a225454c435986fa2662110c36f0bae0e920acc15921f202940ac89f1153e1d2485382c482e316b491b4159814a08841da87c1004e17842dd815d0d52136c0b88a3b108e22140ac86d70a4a291c5258a490d860264233922482b31c640618ab5158e2afc233887900ee13fc868815884431aa41ac887f0442278c00283b115390d66354822113c6001452a83ad153d08861d1844901be3fa445541718b76136c37f86e10f6a14941e383430d8608ec13883590442178c4448ab302e2293a110c0270b762ae45658a550bbe05c6110860505ca261c08788cf02e10ed60138a310bbe00144f185bb076a21fc3a48ab7075a138404c8a53137a4e921dacab9153e2b741e383ad0476295413886cf06b10ec652983ad878e25221d2cc8d06dd0e4e40b897b0fb2306a1c4c3a307aa1ed4255885f016e335446a41b588ee06d21c3c8a111322b52168c1f11fb90a1e01591c6814b02941688287111a227c66c8ada814b0b44052435f91322b620e4c1c911690d660f4854086af0cdc4b3855885a3228444c83d705a229dc5328ad507461ed43708525105a0f5466a84ab0d8627ec55987a3149d0b461eb8601111a28e41ab82d114f90d5e23b90a70dae037c2928a6b14aa28044948ab886ab201c401920d064d0d4e3fc8b2510821c7439087a886a34a6c30f90b8864f12b48888401175d0c7e7658ecd086e3b1a185c75f016d0406080918e84f7187c85a8d84846708c4119865106da204a0dac16d074602dc13d872103690c062eb86ef10ba1e9c7f48361022222fc17992010c550bf60f487d50e2d0b0e161842285f3046488a877685d7008c952400f801e001c9bc402980521b8c37a8b9f0a8a1ebc46340298bae4e5c01483570f7e1ca438842c79f32472a15ac3d302220ad44bb8363058e33fc2ab862a858f1e9c7dc42b58c4a1ca40d942b38b2a0662158c54d19a631b2157c8bf067642c42ca90fe84f7186c2b6416d917e05b48ed880705d5077e158897303bd09ce1e989a30b2a41e443a87271325091e3db88b4841f13fc40c420d85f2293a105c3c10fcd08264f2813b13dd07663f18a8883a335344348d52835318843554155872a0e4c4f4410590fa220c56c40f785fe14cc42e40f58fae2a12079c5e721e5025604a84891531025613d82771485))))) (q (q (q (ReplayFast.packedGroup 6 0x52a051c0a305a106ce1d3931a82fb16ec2db8ae8823b1c946d4811d0c8206ca0b9cf05057e3c820b8cfd1039d05b62d7817082530ebc5ae411d8e4a1dd207ac8b91a1a2cea065c529036d01c69c086aa80472b1c07a8aca800b01c41568281000a214c065828b03ae0bbc1104005855a0a040388023000a0fe2065c6e106de09b41e984aa800b180448083c50f4a069410d80051ee22cc2038c023055a0a0430080710196009c08e812900961664130938f02da02944a8817311322adc22d8a8a82e7032c0138071055a0a04094804b023a16644a8860104c2008c0b680a5271e2a4422d8a7e82db287444c8a0c82530ab41408071023a0cec39280cb004e04a41108397051a07e447686291ab61c1409a877508ba420a094c2ad050201c408e90b10b2a0cec39283d310ce032c011885507461f040b682af21b62184337867d0d861e2c094817302fa0294242889f075905f62ca83a310c20a34476877704ce09a416c81f501a60f2c940811a82e7009c51841298e4a009c5088a1b140a284c50a889f0a32134450689e50a620a34087826902364d3c8d8411d80e2032c0138023055a0a0408e804b0912429c2c3812902e60e1c4468ab914aa2a341238a0082e72b2c4468a948253287c4468a0c823b032c0138498819701c408e807100460ab414086010db6001459983df21620cec2f2859f0b2a1f441108397051a480c0fc8d5b02fa04a4337908310620fec29e810f024e05cc4488ac7151227f41dc80ca82e72a2c56487b702e50886110835f1535088644f845e83f30a3402b417d82fa224455f8ac705ea2a220bec4d3159105ce529817313fd04a6094828d0e4a1ddc0d2849f1a0104a63928397051a0f7c8a584872406168419d81350cb2356c84141238b7216d4560411d855a0a043008023009606aa038c0230c0206ac15682810046132c08e817d0c020f1447189e3146201c426d8a390b72225406d8a86823b132c01186012359037e4508a9114860c1c4f840a587660ee453f404d887e49aa011c2ad050204740118901009a19840c58488809b0ab4140811d004624041e886e1095609b2011c0230f8204741568281009a029401387c10f760f44300826d13c60d0c2fe848f045613dc33d88330af6131c1c88a2a809b008c3e0811d055a0a0402680a58cc2012c2444063814a1dc2026c2ad0502013403180b704ae18041568281023a018c84b80230ade0f443dd8129016e379c67f8401091e20cc33d87c10af612d427c84db03224402031c0230f82278a026c0230ba21f0408e87bb055a0a041e88601047608842ba80b71bce33fc0918401009a322c2849372809b008c1568281023a099426a865d24ad008e08e82ad0502018c30081ad055a0a0401180b9023a012c0fc4023823a0ab4140804d0046018e853819b09bd008e30081ad004e0f440b3860100960e5c1a1825d004617f49e39157047e094c27b883307260c541e340238c02059c1e88343072e0974025802713c61ed44308525056613142ca802321ee09bc0318198809b138c08e82ad0502037c026819b05361984244c74909b1013608e82ad050218040268601035a047406f8b17055a0a041e881670c0209742448a310bbe13942fe93c722ae08fc12980b70e4e1ca43e88833026e0c542bf9391099e18144c289750c7a2af49db8ac089cb047406f89e289130ab4140811d01be1222271c11d055a0a041e8823b09aa429c26fc74904da198426ccadd11322a7a26ac11d055a0a041e8823b239d131e452853505c904a62e8840302521d5c939853c898b37ec24684911bb10e4e3dc84c485671ed41b28373247e1dac94783930565131667f80b6867f165c742425d867e0a7c39581ad072e0f9c3f4874307260b84000825c896f09fc5c5448da70237ea1c9d28325190e462728190823b0ab4140811d0cc21c320ecd1a703b22b6a126c4ed1002483410689b2838727cc647411d8386047429f82ad05020dbc1cb86ff07a2059c05b848f049a0e4a0b9c3910b7605ca12ec29f072e442c06441c38386066c1b741c38386473a036ca2d13ce01b451041c3823a14fc156828107a2059c1cb81c3032a1bfc8a5848f04ba0e4e3948472861b1f541c941c3872e0ab414083d107ce045c08e853f0dfe213c2fe914b091e08fc13287291ab61d5c3a3883103860b9c8b187c1166109961b9829f04c9048e09181ac83f307e44f3411d855a0a041868661139604741868027275e0ab4140866100090c361868027158e226c562430d94620c34156828109130f44471430d823a21b437f41f9946a07e4510425380ca094a08ec2ad050218045188027035a0f4408e812319163f2c28b4281829600fc14084b70c0246b42504281850200fc511814b096e0d0c2ef853f0c020f240388153235a1234244894901ae43f43e887f5034a280c1de8543211a261426287bb0baa3404093910905ca28e445285b90af614f403d841f09fa1814034830d09a2028409d8a80898b131c2dc8543211a26142ef8926891b00fc51182810296180425b91ad02fa0f2411d8343034a12343dd8d01024e0b9410f8294891b150c84689850bbe12342dc8926891b2b0424684c4893300143e0849889a72b6456086811515132e51b889b146912de25b87c11761131e56084db098b16d412744b78a7e126630085808923) (ReplayFast.packedGroup 6 0x223403b8a6a82c3177c031415980ee011452d4077808a01b403b80db9486223452a407781b601dc036827503d2056444680f522e607b47a48aa5004e2ae43618a3109c2026c2ef831d253105660f482750716036c03b804500da03d48b981ed1e9231dc0138a910d864704270815881eb0114036848881b701148e7407780da09b4022c0df00ee01140b0893103aa1ef43c589eb0d0e2982022c07701be01b407a80db008a4d14621802714d6297c51885e309c218144c2819b211a281c10587c919ad036e03b806d01ea27ac51e8a6b14be178c0e4404580ee01b4022407781be0e7403682ad01b60a3c0b0893103aa1ef40d9878b06da0f9c14d883b22d21c2403b89e682b7261c30240db81be03d40a3934501b63d243618027043628c451684e102b6093c0cd8a0482b713842ef838b04ea07a40acc09b0821036e06f8147268a01b407a852f13ce009c08f88e111ca233c4b88987145a05640ae8a551492292c42385e3022a036a0acc4e11476178c031411f8d3a263c08f414780da1c3207ad3af01bf01b425040db89fe0fb430240d984e6040c15a80de80db056c03688ca817739e49a1406d832e03d406c860100da1e0c0ac406d81ea065c2fe9157016e066c06c82ad0c0202ec67f80db073a4d1443687b1025e02cc8ea84f7269601e40b9806d2771036e0cb80f5033604e43008a310bbe036c9db84e913fe018c52940bb832e03d484b83c901b20ab405d839d016e123c2fe8167109e345435e9343263a05c205dc197016e1c2407a90970336036430081b1276e2a2c53481470176294a0d8ca8714ca051c05d8a4e832f03d409c8fe11462036430081b101b613a40cb815302b6040c2ed8f490892357496c80d70dca13dc179837b008e1f240e5cf7f1e66151c7b7419781b603d40d88fe101b20d0459287f90c263f440cb860107c1065e4168f49032e03fa0d8c0f51fc20e6c06c815b0206176c14a92f5063505f62a180bf077a0b1a0adc60102b30f8406d40ff82720f249a483410642089c19282a5023610fc4ce40bd87d622840ac40bb876e0a741c6815d131e025c0f4827511c2239c460891512221644424884b0902091410380b9017602f40e5823f036204dc07f41258e26104a07ac0d90995036e51a80d98442036c06c80f50cba04fa03bc38d0b76177c061807706ae28b44a28a2a81eb088406c819b13ce03643308a230d52288206dc0d90cc208840cd82ad01b64ebc07a85fd11524ebc1ce80b7091e19d4330819b00fe0a3c09f81d50de20adc11982d7047d03d62fe86d30b6608ac2f08605130e233c07a89e913ea14144f540f580c61a7452340db81b6088409f82ad0696088406c80db027e0a3c3de80b70e3a1c24247819b12d60c4411f80b904de0e342dd85df00ee0d5c109820d1552224455540db81b21984380822101b2066c1f940d98442180406d80d90fb6069206cc22101b64ebc06c80f5004e285207ac0d9055a088406d812502b64ebc2ef80f51e921b0c1158a0503ba284207ad3af13ca03d40be8995119e261c19b40d9855a088406d812502b64ebc2f28fe11e9222ec51886c30456078406c8b1b14a22ad447785b7013642820f0ca41150207762db809b1205056e03f815b027d049606d86010262069208fd2b51839036e7f08bb104420e6c06d833b106e23b206dc22102720e6c06d81dd02a61784518811f1446035c501915b11de02fc0928a2683bb2c941a093050ec60d4a092c3bd02be0a7409d8d59114e288208fc22101ae036c09c85e114620f240eb878902a643f409180a381462514092811f083e1faa091c22b03ea18144c2908d023a280a06dc2210272178451883c90736075c06d89d106761c9479f828d11da1fbc41a8135006a48342678cbb0c0a26144c3908d12c2048c58d8a81148233cc5454123942228746798a0481b708841cd80db0246077411081390bc228c4300826703c20cdc4c2908d023a281a133c22b14be29a451e82498c0a0b24679412381b6088409c85e114620e6c18385d909b6048a0f0c3c903ae04e45928fa106821fe4982871d0eca1d7c3b1859f0da2099c759857f093a07846e693192721048e1248123049d09261248605130e262446288cd142613fc50282750d66023c0c0810f0a4e1e6c50e4307845632ec3e4824f143a28443e98a0481b7088409c8a310f120cb41158cbb060e296406d8a06865b18044a2857e860f08ac65d824f14050886465822107f2198484b80b70e1228a444c838309b62a2c53483af065a09e406187f307b50bbe08a8a2e85db1bd4371854485b3313c44f8c5c85a3001453b42c595a6083c55e41c98b760722159ca77113629e2157ca77112a29ea14dc29b110a0a9e500868715850a6e4fe8687157d09be4fe889113fd063650089e513de06344f541f7a41a09ba08ecb1b13f2296201acf3f023a07dc01a42818ec220d41bd426f8eea1de438e862e84db1bdc162425384a6326c3ec8c68826713fc09942698cf6123a133c619054e1f34906864f1351056e1e4839d02b61bc40ea8595166e0d1a132cb1b14d909860fe82ec839f073c01f8a0884bb219c1ac40f78ba603da129c53f06f9091e2f7850084272e3c017420d8dd60832000c001042508ae26d802e84374e6401741f9873a23b20fad38f005d075e30f8608839f0ab4140414b855a)) (q (ReplayFast.packedGroup 6 0x363c6ce8cf70e9a012407e407f82d6059c069801f02ca4e74929401f85120a3436c90bb04a20a24146801f078a095c0b0814f04e20d9c0b2837500ba003c2c2807f229a124440787bb1bf5053e2d290292276059c0b4814f02e20d9c0b28375271905c651d81d102e2025c0b2816715be2bcc6df8af882e3059c5918b7d1b7e2e1a0b0c01f05120d9c0b283752176003c2b592f2803f4bcc12b914d051a0a240b38a3504e2059405c801f1456279c5018a211476139c084c0971225007e146828904ae09440b28167047210a485d934f00c201549ce81bf021228d43a0801e821334846f98e551a6a4baa00fc01f01b313ac017401f803e1cec068401f8afa10a42d786c3003e34d4084845701b1042623190ed05d503666f5866513a902f61bc836700061b0c992407f82ca059c06c807f017a056493f810882b719143258778800b001416e4159800a2e2206cc00515f502f60028bfc8163036405e80b082972014854402f800a00ba09ac135028f0f4c0f54135933e422a098c3611f4d04a613881ff0402080c7844125824a2d4c3ca8b5a824b1e5c5864123800a366208fcebf202603ac787411b81ca3d52084c005165d040e0028bc481ff3afc8078439202503d684e868281bf269c07380ef1d31036e06d8bf10f2e2e9a06dc7950f322eb2051ca7116ed026e051809a81b3036406d88971102337206dcc9310fa326a06cccdb19c2222c64c40c3818621ec4438bca8187303c4498bcc817b224c447887b192d02c60588883110e3252058cc9d113a337a051c8811126318204dcc63110e317a04cc15f071e211414e924318d901fe0028bb680ef0014519406d83d21c5a031c0bf056101460f7839f07de0c64116404593fe4ad4560403f850a12da01ac3b30251009e0618b66800b00d401386e1000a228401a804505a100160318027008a001401f806d19b2429c5a7403f806a018c0138601042233640f24005800a01b4028803500c6009c0228c4f169e036401f406d806a1032028c03500c6009c0228601042201440f280bd074600fc05b8cd50e4e1ca416991c90132028c42f4035800a00d4022806d111a29f2036c045004e29ba01ac063008a01b403b889f00fe00d485885990b2a2d640e986db07462cf45b490db0136028e36180f4806b01dc031806d113e01fc0138a2304f200d423b86db0f82052c20c8aad0bbe138430293b3130e3f4c4878aeb211e3d2459e86c3070a26c201ac077008a018c036889f00fe2d644ee847b06022ce401a850516a101fe03b889900da018c022800516b501de013806d00c601140028b4e80c7060c01383f880a30b644508440806b16dc2da8c54804f00140138045083601140138077006a1124221807f00a21804031934504e61e0c5568a2301ae178427b8b5716a62d545a880c308ce185427f8d6d1ae211a203bc02700ee011420d4077806a018c022813900ee040c26d8a3f14ea05844f6407780c600d40288027008a00fc5118b57167226e40928b4c80a3009c02285e5006a018c03b84490f7a014422185b5049e18145118985051242349a4826480a3028c01a8063268a205c013804500a21622051c0770f7a00d40318d5d08924d140c18027008a18041398a2301ae136c27b80bf0486176c7a484a325b229dc3fa827d06f63d6c0239327230a072c07f883c80ef01140518077006a018c0c186010206069203bc04500ee028e0518027008a29da051c88914f901de01a8243105a1e2c0228a230a8623cc48c8027076a02fc1de8063268a205c09c8a3109b61a44047811b021e14c42c482771825018e0228027056500d60138045055d009e002802700ee4ebc0228035141229cc0e785e109c2062c0cd8a3f00c627b201ac035008a10d2013c005006a01dc9d78045004e29f45398a75110a0f0427085b714f2093c23a8a2302760a349a48a6c80ef001401a8045076100d6022806d01b6001401a908f11763d2451885e10d8604c450493af09b6078453983b9027616dc23a403581be00d40228a3f00ee27445114077808a00d406f8139146228fc3c4806d0bc208e4091806d01ae036c1e481d702721e24196815321fa028a01ac06d008a282406d839b0792011406f813903ae28c40588a2306761c941468f3f006a23b43f78d85099e0a0422881350dd629ec0fa807714e502c606f8045092e29cc06d827502fa1c248a5837b0fde075c09c86010162136c36340b1a41a16842ca839b011e060405884b10a6a15fa06fc04508a5036e0368fe08163483427684ae80db0114330803e808b01140368808808b01b402280df01620424136818b01b5042605880df00da04240f68f490d86051c446811f1571051e548811f813603d2084c0b1239d03d62db88ff05920cda058c0df008a01b40fc93af04d60cac01385e1028e4d141a0821b016229545208a47149604242708a050c0a066c4c389e9119e047a058c0df008a09ac0fc8147275e4d1410d834100da178430092f306560a3407a882d1e92066c4e787a7099e056c267878b004e28c42ed838b109a18044908159021e046c05885110bfd056629882c1053a2a0a07ac5e109b6018c4f340778bbe0922022c0770f7a01b4022888d01ea075437881d30f163d242e982a6808b01dc3de804501ea075437881d30f163d242e989f10d0e2a4a03bc06d02b2) (q (ReplayFast.packedGroup 6 0x10ec515424b89ae28aa124c4e71455091621c8a2a848710dc515423d886628aa11bc431145508d62178a2a846710ac515422d887a28aa115c68b1455048619e812083930a2c0e4407f84ea01fa04cc3b90131089e09c812a8443158c1814125824a01da01ec03d00ed08767968076843733ec197421384c628a209cc5730271080e266858d099107e62b9807683c728a451c88971469071635f85b0837b1f8c036414b872e123432186ab0ed221dc0b04075812a01d208dc00b034500fe01f8a9881bf037c4d3811b1d7d047e08f814b26f90696950820323fa3bfa0cdd1bd0845064e33f867300a5048e0d28a2a81fb105451540f184ea3972062c27501e1027e0cd86cb020501c61e8854f037a064c174919480cb0c544398198801708440fc814300ca129424a84a70de61bac37786df00e228ac276816700161874696807708e20f440ce939d0292109c0cc80b9057a0a1c029876903c60d349b380c480170f440b3862700ee15dc9ae819d029220040cc8b6504960af48e3834d26ce0b9400583ab0556036c717837e80cb00ac0fc8071145613b41e880770bee06fc0328199039618443b7406587a2052403289b7224e0712015c1f900e228ac27680fd013e18cc894802b1b01027e07e828d03f2027c0388a2b09da048c0dfc19d00ed048e4079367069a28c41e88149035a17dc0cc825703b240ec82184b9208d03f60fc809f00e228ac27683d100ee18cc2fb819f033a203c1a69367273a3a5c0a4819901720af48e383ff0d36078c062c123101e031407e827f037e2e32091c123203240447c48ff701223afa04fc28b03de3f8c4078077051607bc0ff80a902ae168c0388a2b0bee027c2bb824d0e0e4c5a0ffc3d1136e49420fcc071145606562b88076829334e43ab80ac80e30524038416b8a164832038c07100ee067c9b34071a4c201c2061cf1b01da410a038c0ff018601c40ca8077033a07e40b581fe83f3033c21482f882d7033c21481f901de052c713816b05f206920fcc0cf0852342c76580ed1d2205ac0d29115063d05ae06680cf08520f440b3803725a248640098ad10a1a1424287816b0c8a041a0a5c0ef01d23c52062d04301de3b42061c0c50bf610a403881f905d2052c0679115051a095c145807709de06743b786ef26ce030c5108afd1792302c102c685177507e606285fb051a0d349b3842900f601c403b84ef034a05ac2b5818f0ed2191420780b5006e0cfc2b440c5851a10a403d8071019e10849b3834d03f20314894816a83f30d349b3842900ee172c27781a502d6160c3b4853310ba070e0618c0d046e2f220b5c44b02d607e481a407182864d9c0388429040a064c214807b069a03fc0e14205840a08462fb8076840b01c4518828b26ce0d3403b807107a206643ab8d39085201ec31984ef033a203c0ec8205015a080c821407180e20a34105c0770c6628a451b8207910e28ea102c4d71ec1080e07280e11d2106960d2918b1d8e10cc81741c381be07fa038c07102930d340a1c19f00ed01c603880ff89de01da038c3d1242e49440f7836506e610a403d81430292070c1618077033e01c43ef80fe80e33fa4100805300e215ac0b04201914a4e9a0ffd0131d7e10cc80840ff8bd2037c01b80fe83fb056c207402b80563f3425a408982ce16c4044819880a7118c0298a2a827304e45de41f9887a10cc81b41f58a52169a0f9c6f30091075e0eb81e58dde00ba0ebcf4903ae00bc9d781e50ede13bc0d641e58d321a7c0eb86631fd21e9c1b283be83af01dc0eb875b107245920ebc1d70cc600ba0ebc1d703ca1d7c43b8e81052107960f085730afa1e9c3d88dcf03ae15e4740878f0ef218ac377936f05b607945c98bdd179e1f3c5c041e580f6014a0f0c07709de00ba0eecf49276245940d641d78f62210a0eac695274d074e05985e883a3211449c4121853e0f0c09041cf872e1a5a0e5c061224d07260fe871f1741048e7aa818f1f49022e045837e8207048c08140bb81760dfa0e2c28b21f506fe186897a81b7036c0d8c1b1181506f62a784228367188c22741b190aa036c5f7879b175504a609482048163213405841a5a06240d42178eca832f065c54e888f1535065e44e889715b1064650c8a0d113a286a0c5c2b91449060e37c818282e305c45e3418387fa475a058c84f0161060651b8a29112628e2080c535020105f61a68407069d05ae2198f3a80a705ac0c8805307e105ce16f868d069905c66038893180905ae0c8816b087210ac76f416b9dae10cc82541618c3e4e0a0a7c5f506da07bc0f98b7303d504ae20f892d0cee10b2092c5cd0a2903f612e8253191101361e18341072e0a7c49b804d0c31028e3c3924080ff0ef405f82c71e5d017e09280a2806300c456a404989de1de2018ca87143227ec10e8f10803f007c1b383c507ce007c00186c306f205a41b380b9078a01fc11a93a9045e02a47e692a7006213d402f8061009224040de82d5254e023c07e849b0256053c0018a350ea2382c3a58e0e829f4af4001412b8cda37ba07ec0030d8616bc2ce84a901fa117497140fd80061b0c2d7859d0952133c2d5823d25e613bc361859d06ce21940b289e7147228bc51b8a3512aa1e543a68e7280934ea405480030d860de41b3822f02d205942d58239258e23c40e2812b047a18b441180031b16) (ReplayFast.packedGroup 6 0x33c0388051015206140bc81391462092c07e903482f307bc13d8178830b02a40f78345042e0e7c8448ddf0df21b040bcc18502f1014608f8051068906163aa8d650d5d05e60298579081d034e10c80ab023d002e040800b01a500ae0158119945209fc510402b80f613bc07c85cb02c209c43798179068a18c408f80ab005607cc0d182610af220cc41c937f04ba072498b8c8a805709c40b0807b09de05e41a2811f01561bcc07c8119034600ac9b0417989de09c40f993c90cda05e4355834d098105e613884ef27921c242b98a3114524d6c51386330b4628ec12f8a0282c30f6451440f980ee01ac13885e902f203e43bb87790afa15cc17f816081f309c403b806b02f2075c07c80e7004620fc41c88330c0e037c7768eef07b22a7442b8ee90eb63bac438841681f301dc01180f91d423a7c03582710bd205e43bc857d05fe090c74d40f984e2008c74f806b02f21a8c125406b84e217a4090803f03de01ac0d180e3815600ba035c27107a207fc1088198804701dc07c827100d617a467280e301de061406f818b21ae3dbc0118a35046a1d447b682ff1ef5008e303806b0afa15c40bc834b04b20f74011914d0a3a3f1433c825b08e5062e51a8283050a09f45108a2900b6288a0c2c0f90656061451a8283050a09f45108a290f4a288a0c2c32b01f228d4109828304fa28843098a2281f301dc07180ef030a03e42b98a3126b6289c514819f02a64d5450140f980d609c40c280e902f2067c0d0802f13ce288c50193af077a28e425980f911c106160c2827100d617a40bc818b0bee06741e8819924a215cc0f78148831709c40c2806b02f2038c07781a3005e1b2c2b98b291462054c799813b14fe09fc520418581d201dc319819f034228ec4f38a03005e010440588ef226e28e2011c57d0ae2203c0118f7e82f30d349b380de82eb3b8c1198eec824b071c0924171834e1c7420e416d832e05c20b0cdcf00a5052e01f863326bd04c65e18279172d04865b68250807f00fc141828516fd046608c87748193013c17d92b8818b05e49494099800e103a041c5ef09fe04ec07e854b18d9013607e8f3080470764011400f81060354026802f275e0a3c1468271001e28e44228155144628844f38a2703d22bd40c288e0801f031404c8a2500ee00bc277857100f60f941f1856b0ae603549d7828f051a0a7c007816103aa052c090909b00a5031601793af14620354026809900ee13bc0cf828f051a03141e18175053e0e5c19e816d019209cc09880f1001e073c170853b21c5032606a828f051a04849ce828d024203240ed83f7067a0e5c1e18077005e0a3c135829f09de172c0b684af053e1b7c37581a724da37ea0baca7b14ae27b43478a3e818b013401793af01aa01dc277819f051e0a3406b81531462061c2f58f3302ea03ac51c8a23144203144f34187827608245458a590d1e29020bac18711de233c51c81518966279a078c43f273a0542026c04d010701dc0cf828d0f91013603b81a1013200bc03b84ef033e172c9d7828f051a01348a683e30e121d7c38e8d7d140a020c50e8a09140e27947f2838901e1020e2368083095d01b61508a8e809b00bc03b819f275e0a3c1468271009a28c42b9856b142615c40368b3f04ca2cf2036c06d0316286a036caed0b82092c4e3404d805e01dc0cf828d01324ebc14782710a7e06bc0ba8b5b16f62d2c59f806d0fa21f8c0268b5c82eb026403b819f051a09c413681bd02ea2b920dec26d051a0a3c01793af00ee067c0d7853f04e20e5c1a1826f273a09cc09081bc84e7054c21f91bf05ed09be146828f005e4ebc03b819f035e09b429f827104d606f60ba8ae315de06f4573426d851e0e0403b426b872e00bc03b84ef033e172c147828d07860a7c026816d0ef612ba0d7c271035e286c0c5826590f62d020c5c17510f62bba0bacaf511c2281c50f891503d241d2098c8a5223a1ac4871409987ca0a3414780770262026451880bf144205d4511409984ca02fc04c82ad005e01dc0cf93af051a15ac0d08707025e035c13587970f92062a135c077005e067c14693af0132068406b82ad0ad604bc3838265026206c4060818b9e56062c7b34265826202fc03b828f051a09940d08a311446288434789e684cb00bc03b84ef051e0ab47e180790ae2092a05fc0bf005d06be5a58b3f16ee0bf45bd40d5834201da04cc02f013202fe9d78a38813301dc0cf8a0301aa09940f480770ae606bc51880bf0d1e02640d089ee84cb0a3451141af80ee067c14681af140e06bc03b81a108fe035414682650b8e4144470908d008229aa132c28d13d506be03b80d50ae628c409881758d1e06ba098c35b00ed03561478a208113022406a40ed82a627f40178a8909de0ee409d80ed0a3a18cc06080d70fa23ccc12591d10aee2afa076c02f275e2b642e3839515122c6c47788cf02ea04ec277880f03b23efc82880ed14a20a3c7d6403386860a3c11d836b1e9604fc025839900ee06842be85790c16183c0ea825d006604c43bb82650f56011c133c07b00a509961a1839900ee15e40ea85730c1e0684171884100f64a4c33a842500a504c641c88330d320b8c9418ef9272a0a8a019c36b02621de4019883905c509760f986f320fa1a6432d406f8efe01ba129c65f116d09465e3827d1721093e21483f4849b)))) (q (q (ReplayFast.packedGroup 6 0x14744338035005e1124275857100ce007c02d830f2752023c01f803080cf07bc1cc851d109e1b048e280a2809b28ec08281cd10f62b5201cc02f0892477a011ca3b0bea00bc2e5803500461074384804d0346183c01c8633001e05c40ad84a908ca288c501824b048d013638d8803100e26ec055860f064e160a011c02f089200d40c08a3b004604fc01cc035005e112451b8a35111e28e2011ca3b229a147433a8709079200e401784490bea172c01a83e500ce01ec036804d2112079c1bc80d70f9202340f98a391446280c8fd8ea50046058a026c51d0b9617d4974879100f60f240dd9363009901b651d914d0a3a19d41cc83c9006a00bc27786ad01ae1f24057814f059e28dc51a822b1ae9019e01a834a809b07cc06b808d11be01a49134039947600bc224803507a618cc0f780390346184c144839900ce08bc04780310c1e00fc10b834a807f000c3a8874f1c1500d651d803f00ee00bc026803508fe04d437c8039027228c40a387d10346184c480832b144e280c6e18a24806b00d40d0804d005e15f431982b5027211fc5188579013a027c44b8a87143201b455e409f951628740368ac0813b29fc5068a9300db030404140358c1e01340a387d1106600bc2be82270c660ad423f81390af220dc4178073006a0f5c5188081072e01ec02988a500da0802040c09d010226045098a1d02662822040c3b90276020204ec9ef15062a2c0998a6c81032c148e888ef149227dc6d98ac0806b00d454a8a7f141a0bd45494035912e00d2039ca8714322b1417a8abc806b2a2c50e803515920bc4560404d827228c423f804d140604ec513404d8afa089c3e480d7027228c423f8153009901c60c3804c80ab14743fa85f522ae13bc00781f6807f28ec03b8055005e067c01f84490cc2078a02ac077005e00fc2fe83d502ce04e42e5857d016e373c0f587ef0fea067c57b805500e2345470d809e80e300bc2be847f027208fc3ab807307aa07ac3f7803f033a17f40b3884f09de09842bc91290cba20bc8c491630e7e014c17292d10426069202ac02f033e0f540f5847f007e06742be8449263a3de402a84ef04c215e432e882f0e7e04b41728a3913ce289c5148a2f0c6e289202ac139016e00bc2be80b907aa07ac3fa803f0fde2bdc3e88a310e12172c2fe81671a2a386c8ff84fd0102133c2f380fd040625a48668548807f00bc01f815900e20ad404e805480e300fc0ac802f14a601c4527819f112e290a04ec3d503d602dc2e585fd02ce04e415a81d725e2345498e8ff523fd00fe1ea813900ee15f405b81eb007e072c4e4823e807f01dc30780770afa0b341338077005e172c2fe8579033a00fc1ea81eb0fde1f4409c8a31016e15f40b3809d05e6041c8ff409d805e044456089ff09fe1a9447085e701fa4d6201fc077027200bc51883d503d602dc2be847f10aa01c405381351b9e20cc05480b1033a15e40cf865d105e099c2028653007e08fc8b181490d120eac18b835d042604a201fc03f25be0272058c60f00ed02a61ea81eb014e04d44198139016e15f46e7864b0c1e099a053c02f10aa01c41ea81eb0fea1fbc05b857d0b9617f40b381390e5e386c1a8809fa3fe183c040409d81fa408c42b90208103172c2bc810720f901c61ea81eb0fea1fbc31984ef033e0a440fb406b82ce0eac05d40618db6070a02ec09713e101562fb81670bae075c05b848f25e2345411f822123fd01460178077022201440eb8a3500aa28a414c813500b901560178077089228840eb8a3500a209c40cf898b0342280c51d89e7012e0f04851405180ee0144195821d144a01549a2801526920684517878b144e4d1c4f34055843a075c51a8a2900c20d12028c02f0222112410e81d7146a28841418051145201ac501819d13ce057402a909700b901ae0288a29043a00bc2248a2103ae28d4141811102be0154030c47f00bb222c51d4055944a098c5138dfd013a222c51181351475014601784491442087451281d7146a0e749a4819f13160f9c5138a0314760f141dd8a22805712e425d8f64802713b4017400b80ee4d8401780610c6628a451d827f1442055c0bb40058016001406c8076801701dc002805d001600ac02892fb0afa004a028c0050612002c02a80050afa00ac518805d26ce0142015c5710009002e0028571000a0c2402e8005001615f451893670055018619a8a3480bb4d84319800502960f4c2be891f02d9014640781d91ed2039c821402b901e07648214013a6ce0d34518880f03b2030a005c01300160144017400b800a15dc005801384e2133c015811e801700bc26780f9000a09c4015801300a2115c6a18049007e0484055800b019e068a015c00500ee15f49b34013805e133c07c80ef000a3b1c028857d0ae228c4009805d00c2031475880531d923a9c2a38ed1101e356c337814b08921a9c9b486331d9e1484098401380a2133c01580f90102004c005931c80a33494081400b899e03e4002857d001600fc224816c805702a4053810326be00fc08d857d000b00bc0b0807b04e200ac002810303de06ac0d6809f09f2034a015c16100f609c42e5802b007e04840f780510d5a02c41a6860f00d6034c08f80a90346059c2fb80711916014c24992d117321e72028c60f005600fc09081ef02c201ec138806b01a6068c0b380cd07a2) (q (ReplayFast.packedGroup 6 0x3fcc29b80170c5a187c0dc8423055a270a04ac0b120d611f40728f808043008400cca0f0036010c82b8fff240a3edc04a8f8d00320264316864702fe3f6c15f81b911f2237c399804f00f90266338931f03f21aaa04ac01b20ae4c7c017809501fe07e435640958036415c88a931f005e12b406580c480e339bc71f864513b5010e00d8ed91de20086322931f222a001c065840e8037006c76c80430196102402180cb0d2a3ae431a855f1d6a157403e855103f203e429f8d1f01a24b4474a8a0f00423af4027890511f606e415680711dee49640cd407190360252021c0b11dd211f47518dcf097a3bd200dc159045a02c4038853f019615742af869500fa3ef403c801b141e010c31a900905f6013c482890711f6478c0dc923b02820ab47ca80fb088901c6058879f2012026401f853320e211f445788df1b9e3dec7de807d20de090417d881b14ce01c454440998842107c30f809882b308b405890528103020475540c7818e3b94116906282af499c11b8eaa82ab0d3c194834c82a328e44408a28829f03b40698564812b1df404a414b888e0d3c03f40b3815a02cc04281388293192487240a3a6ba4be203bc0a300ed051e86f8076827f05c403b4139a23a01da09ac1a700ed04ae09580768267060c03b4131901a01da024c04900ed04be0a38076825310b403b4121903a01da08dc1eb00ed045e23f8076822b147403b4015802a01da089d09500ed044638d807682173a0403b41099d7601da083d1d700ed04164c580768207453403b40f98be601da078c57700ed03b62e4807681cf17d403b40e18c1601da06cc5cd00ed034e2e5807680e701dc017873703c601cc37a86e3034e28ea067c60700ed03368ba8ad8819715ac03b40c981963aba063c23724ce3bba061c4ad005d03061898774808f1ddc023805281770f5401e40af8c6601da04ec09d059502a645f90fe80af015c0e240a79e1e404c0708f54811b213c2fe85b08117022c04640a38b96218a047c08f2039027e42b8ad8813b009c4498744812b19a4064408d811a414a047cec5046a407a046d05f046a3ba2045c08b046608f476c408ba09a091477040838eee072c02940819d5a08dc754407f810201fc12282431d9902068188ecb049a40f203fcec7045a40ca03ac5dd14b501ce4458883153501c64968dcf255e3f62025c04b20c23bb411a905480db06cc05a4067a0d60914778405d848609347744057811616c202ad1bd23f5012e025904f047a3b6a025c24502e90116381812f168a3e2a020c25310e900ce02e8a42806301dc4338035033e065a011c867006a000c506819110ce00d450d802f1016224c50e400380ee0d6c001802f00ee00c40cf86330f924534384805514624ebc007802300662b62011c02f00ee000c01880550b9628c428e85f5001e13bc0d080230082160c022817100ae0d543758401125e01240fa92c0808b000c0188077001e00bc518802300821e040cf863301ae1f249d781a102a601c2020c02f0b9613bc033851d0fa24534390871d0c660f242fa93af033e06841eb820d0aee05c43159179010211b41cb8d62804700bc0cf863301ae17d4433800f09de068437981f30046478410685e902e2023c08e88ef119e0542019c02f0c6617d4433806d0de6008c106857702e22b041588a8a806300bc00193af147228ec43d807706b600bc0018077146228ec007819f09de0684018803313fa03b408b804111de233c57a84b314a2023c37981f3046218c4485403380ee000c007802f09de172c01f8033008a1bcc0f9895904ba2514318937e808b01dc0d0802f0006003c0cf84ef008a0f0c1a0930506c6012c1918321087e03c447e81130bd1012e3bd883300910116019803f14760f040018077146217b4007819f03420114104813b008239945204045831223bc4e9804513da27dc4f780c10b7e020c36180c6808b062447788cf0fda2bd45248115147d00ce01f8a3b078200bc00193af00ee28c42f6800f033e13bc0d08397047600cc0258343022e0dac0aa8187023a06343f688ef0b8e043c46789d304520b8c259857d0d2a1e2c04792bb10b100fe2bc8076806300bc9d7800f033e2b6402088ef119e06842bc857d008a027c08b8a7a800701dc0cf8a35034201cc01f800309ba294c028898b006228ea01fc1fb00ee067c0398a35034228c426e85e7007e0a0c26e81a1131645344ff8a1d0e12025c32b4073946a0684447887d006a27f450d80030b8e030426e863f14a101b650e8a6900fe294a033d3851af900fe51d806700a200fa033c4dd034200c201fca3510fa27fc5298a1d0506025c1e089aa8063220c50d89fd14a203041418108803f025403a8a5a800700e42fa884f005e172c0d183c9229a14741cc86750006007c2bb8571146200c499a85b1007e1e1457b403f89d617d442785cb0b6244747fa878507fa042c8954031805e15c42bb84eb0a3a1f441cc83c910ce00d401883e7007e27ec03982c5067a29da018c5af02d20dd40178577229a147433a839910ce00d422485cb07ca00c46f18e171cc2289451c89e7026628ba018c867006a00bc37386f90436280c5138a2f0d0228da00fc0030072068c8a6851d0cea219c94d8022800700e40d1914d0a3a19d41cc8867005e0a2400f80230d862bdc00187dc803f068c14486130072) (ReplayFast.packedGroup 6 0x1de40108d5b22f21194408877f03ba06fc518800f0e1201dc1ea80e7007e0664009876f0ef202bc247819501e24c74390804900ba059c01088110efe07743c38f79037e04b4040800f000227141498044807f017404080130ef2003c3b7871d015e0124048802f0266041c7a6813508b200fa01dc16701ce213c237803a8123004c3bc800f015e0a4202ec0130ef2003c057805d052102367b18f67104a06c2045c6230a1e0aa409a810c80bb038c0098779001e068c0098779042a088c10f810b032a1dbc390871d01ce03c4427804902ce123c1ea924f00ba1e1c38393430c563c9c32a859a8103004c3bc800f015e0124040808b02ce0a4410a817c8117004c3bc808d1e92022a046c0130ede1de405780d701020654518800f0e12039c024802f0f92008c0d18d7902f602ac182808d0692054c020886f0132025479a813b0121026654d8a510382299a04ac7d9012329fc047c8931515023642791c50221022e00781a28103004c3bc800f01ce02bc024834d052204fc099802e80430f3c0ca80e70332038498e8ff5004101de1ea80e7033202e403b8079947201f40408079112627c2040c89314fd01f64498a4280f3171c0ae884515ea1a1447080f3152501de03b8a9b15b20814528407793d22c244a58b0280af038402b406785221ada02dc2910de600ba02cc29103a5015602480550db6028a028c125028d013605882668093014401ac04902a200d2024c1f9000500ee07085b08073016c01c9035045a40da01cd267047a40f200ac0670ab601642af8025002a05340a2803b0072012201dd0030202115401d8e4d0142013201cc06700b200540fc8039004a043c34a8a3b146e01dc4f382ef110e28940e78a2880ef1bec06a81c2809302040248f91047a3e4a02cc0250b0600e40018a3b00a20542026ceaf00ed01260408157045a3e3a01cc0151376005408b8037804a160a00ac0670ab6009400a875702a6160c8488eaf081e050c51888af006e219c01a403783ba124451d803702de1f8c4408a7e806f031c8368ef3047a419a00ac03700ce156c01281f9009200e40268143002a47c4848404d8df601e40d140498ac207e40128115091e046c0d1834d06d60d8408981d508a900e601280670ab603840fc8561007200dc03e91f11d5e26dc02c804d001e012203ec14300f3063c02cc34d007f4d9c0d240398816207c8f88143011500de0128067006e103c31191890aca124c0a7803f0ac200e49998058807300940338695029e20a42b28493006e103c311918924ca0bfc0ee803f03f201e403e855502ca02f46be81a3001e00e203ec37706e20da4173834b0576026c03e83e7001e013203ec34b26ce2d14717407982ce02340a181c2807f009493280cf006e103c31191890aca124c414814f0d2a054c2c18167011a050c968849106ee0da401f884080db21340e14067a00a22bc029403f82e60d12012c0250196000a012c0b1007e03c403c86ad00da0d3c01281a31a02019c32391930d6246a2033c0f1007e01b41a7802503460e84093834d053e1f0403c86ad019e0b9c3e1813f0385009603c80cb01e24c7c01f80f100f21ab4058806700f601f4894808f00160092047c00b011d01f601f806d00fa0d3a045c48f038501b603c80b100ce03c403d803f019601b43cf8193024647ec355804b0eda1904413809f002d01b601f80f100f21ab406780b100ce01ec065808b0246111c9b3829f012a068c1e68091205201b405a90b1225244c49af808e812b00fc07886ad0162340471b8127074247ec16f866d23261ac43ba4091807e019c078807b0162022c091844726ce0a7c03c86ad019e032c1e6902900da02d4858912922624d7c012408b81e201e4065931e80f303c4058803f00f6019c0a5807900fb1f040e1407981e202c403d806700a6032c09540678196000c058853301e201ec01f80ed005e019c3e080f703ba198c430834f088e089408f407185220122033c03f03010176073804080b73b2c76482371d99013e33181c2808703643b34025804a08cc1228ec2804b3b0411e901a8043213c20e85b123fe2d1c09a801b87fa041a00bc043004a005c058808b0042006c9bf8037047a016a012c021002e02c4045801b1f46034c9bf8037095e11ac01d86950086417c03c8f1f1f2a03a406e90271ef626fc9a78f792012063c11c82551f7a241404888fb00fa0094337921d20e1006e02780cb0035013e00b80b101160084021905f1ca60344067804f00b703ac78e404f806e42649bf81f525a1010e058824b1dd10086058801700423b8477482371de10086010822d047a4192010d06b24ce417a00dc0fd1461006600181e2802f02c400c801700ba019a00cc01707d202c406180d101c24c7c07c8017016200642a885b10ce207e435688df222a001c1748a0f07d2008483e801b022a003c06a80c100b602ca00dd1150ce202c498f81f901a2038407c8017003215442d880210036237c021812f0385010e88a867101624c7c0fc80d101c203e400b80190aa216c4010801b05d2010c04e87530385010e75182451ef5008600681a908dd006e003800d1e92112405640199a3e09147314017805e006c038804300320084507900b01a222bc46f8fc100fa0bec0278905120e23ec8f180950a7e03e42a880cb24764b4434a8f971e46))) (q (ReplayFast.packedGroup 6 0x14cc001c0490b050006001802f000202bc51d801f275e008451c40038092082c000c00103c20014006800f05221e3c3bb8735002a07840068005001e0a443bb885b00060844012800b032a4ab431385110cea06fc74b80130ef24d7c00080070032205c0b381c3109a036437780a70b6200448af8009027900560f0800d000a003c14887790002001c40b8003004a06fc00a86270c3e011c0e186ef26ee3de402c401583c20034002800f05221ddc3c780010e69004e0f0800d000a003c1488777000219e4033400f8002001c40b800500250036005869b08c200040038019102e001400181bf03c2070c085805105220d3c06f8339023d002e0008007102e0094002800f00163e8c02a804e8017078403d8001000e006440b8005001a002c01c400d80060844012800f001a00040038817000a059c2a881c300da0364085881f036e01c2007c00d00f6001c00c8817000a000c0f0800f002a014c03f8f510aba00461a683cd02a9003e0008007102e001400786710d56010c0e1400f80f600040038019102e00140f081230017006c1a74007800e075c51b4007800a01240e1800180060124002936103c20004247807b001a237c4dd801104960d349b39129202500160a180038006068c01781ed0092070c00192fd228a035c4278001009200344dd800b11be122c09488e9000a000c0f0800101ae012400689bb0016237c0949367069a01ec003807f0ec6037a003c00101ae000c0f0914501ce012400689bb0016237c09488e9000e046c1b683610e42213c97e848b004a05ac34a81fd1f3a3d12005d367069a000403d81e10022007409187212515000e0f0800f000600040828103022a012446f8025001a1d740ad800a800728ec00181f9017e008643d8a36803f075c01a401d803e40d400e903e803f00ac01190388033009c00c8021137620844158817146a00bc44781950d5a00b43ef81e30052051c224801f05da0a5c815402d820a28e2013c021003226ec40b936703c2032c0578001102e045400781050206050c3ae815b11be002a010ca3b004221ec05f887b0042081c40b8027153900860168a348033008451a8019005b220c51d401980060064010802d06622274543402d8032205c3ef802d007a0f4c3e080bb0042064454a8a9314b6018c53f40198032000c1e7802d0262068a00cc021006602ec00c403382ce000c073841d0222201c1e7884f0042205c0168109026228c401b8333146a00cc4f8807303be077454991530d7614aa01bc003004229dc44e8a6e805b0064010c8170042000c013c02f0db6111a010c003102e070c000800c803701240178061002f01240498a348027042c0e14011a6ce0d3401c400d809200da005c07b01ae002c029802701464a5c0258857002d002e005800d1eda08d47b7400d847a09147b5400b9d3e3a741198e9a800b00347dd400180160084024800506920004073813f0dd600ba002c011015e0014000875b0016012401080f103ca035c22387070f920232002c021000202bc02d80e7116e0d8420e8129001601240108447002203c400987770d36065400d8a3102a61c1c0028fa5202e017c0d887e10276023a011c4bd1ebd007625c84c31ec1006e06c80a88023000418583d5091e06fc0b3800b0042039c078884f0022088418b801b041a1ba437683ab00ad006e07380f1091e00441108fab000202dc3ad871d07aa059c4278013027e15143ab853900ca014a008c001016e1d6c390871d06160f5424781670016008407380f1015e213c00981991ef2004431585450f0a14e404180e11a520222008c0b70eb60c2c1ea848f037e02bc073884f0dd2192c376808700d626ec42d80828017000407380f1015e01240098195003602dc24783d5061606d4134875b0292002c09f820d0c961934029801105ca0c4442d8198802302dc38e81bf005a384c9ca80110075002e00e80e701e20004024801b036a123c05b8721032a06fc0b380210d8602bc4278d5b1022002c3c280d30b6228c4232936700f229444fe8a9b14ce025c07a401d81ce0004024801b091e02dc390871d032a0f540b386f3073e3be4020878503e200ea00dc1950042000407380f1015e012401786eb0de61bbc09f8a3100461f2408e815f211a24f400d801d074a224c066401d94a22a2454d8a6715b24d440e8401b814a006c528870b1535006e052801b0e160e9200dc07d14a5002e073813f254649d48da881102510006057800101ce1a8409f80f10092004c00d81bf016e123c1ea91290e3a01bc25f854503ba050c1a69367003a066498e8f79025a4dc400580db202d007618a89b701bd006e07380010d4204fc02481950036000c9b3401b81ce0004350813f032a054c057804900261cdc00d8021069a3ecc7d8845708c23ebc75880ef0c72007423c8fa5049e1d8c148894d1f6a07ec6a44021832a000a00dc195000200840018457003604dc057800101ce1a8409f860d0d36004c01780d3027241f4230844d25c2068c042862b00d2022c4614021815e035a00dc0010026115c0614001815e004c040805d0002035c00d81a508b2030a00dc0130ede1de402e800f0e3a0124017801b026a4d9a000c05d00261de400780f1015e01240b3848f007e00849b3805d00261dbc073803f0e3a038424781670e4201240ca80af01e2) (q (ReplayFast.packedGroup 3 0x2c00a80110006065451880f1001a00040028017017622744f88a93041e29ba002c1bf0015000e0088049002a003401782490456001c00580010026409400180090892065a001c02f002e001405b800304ae003a00bc049002a0602009c015005e003408c84490061002e0098049002a002a000c0150001001e02480068027004c00ac011001a220c447802d1475004e006863b0092065c017801108920ea4441889d1476290c09080748023012451b400f8906123a000c001002d00360008a34801700040c8400980020a5a002c001019e03c4065884d02ce012413486ad009a100c00280c903b9001e00086ac800b) (ReplayFast.packedGroup 0 0x162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39510 : (runProg 6 (evenMask 217) (s39510,get4 s39510 0) p39510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h64 h72 h76 h80 h84 h103 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4057 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4058 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4059 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4060 u12 12) u20 20) u76 76) u84 84)
  have u8 := (R (R (R (R (R Z4735 u12 12) u20 20) u72 72) u76 76) u84 84)
  have u39 := (R (R (R (R (R Z4944 u12 12) u20 20) u76 76) u84 84) u103 103)
  have good : Claims4 f s39510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3037,Z7597,(R u1 Z3 1)⟩,⟨Z1108,(R (R Z4920 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1755,(R (R Z5410 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2435,Z6454,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3268 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1216,(R (R Z4993 u12 12) u76 76),Z1216,Z1216⟩,⟨Z1943,Z5735,Z1943,Z1943⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5100,Z1388,Z1388⟩,⟨(R u45 Z2089 45),Z5978,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2783,Z6893,Z2783,Z2783⟩⟩,⟨⟨Z722,Z3741,Z722,Z722⟩,⟨Z1500,(R (R Z5317 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6158,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u113 Z2927 113),Z7158,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3059 64),Z7655,(R u1 Z41 1)⟩,⟨Z1134,(R (R (R (R Z4937 u12 12) u20 20) u76 76) u84 84),Z1134,Z1134⟩,⟨(R (R Z1813 u97 97) u103 103),Z5478,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2507 113),Z6488,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,(R u64 Z3284 64),Z282,Z282⟩,⟨(R u93 Z1286 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5760,Z1967,Z1967⟩,⟨Z2666,Z6742,Z2666,Z2666⟩⟩,⟨⟨Z495,Z3564,Z495,Z495⟩,⟨Z1408,Z5192,Z1408,Z1408⟩,⟨Z2156,Z6014,Z2156,Z2156⟩,⟨Z2818,Z7013,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z819 80),Z3797,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1532 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2969,Z7323,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3100 u128 128),Z7709,(R u1 Z89 1)⟩,⟨Z1167,(R (R Z4954 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u108 Z1846 108),Z5540,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2549 113),Z6554,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3352,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1330,(R (R Z5040 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u39 Z1994 39),Z5812,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2731,Z6819,Z2731,Z2731⟩⟩,⟨⟨(R Z536 u12 12),Z3616,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1446,Z5221,Z1446,Z1446⟩,⟨Z2203,Z6068,Z2203,Z2203⟩,⟨(R u64 Z2845 64),Z7087,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z3850,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1569 29),(R (R Z5363 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2336 45),Z6288,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2991,Z7383,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3207 u128 128),Z7773,(R u65 Z127 65)⟩,⟨Z1193,(R (R Z4972 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u108 Z1864 108),Z5651,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2586 49),Z6610,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3451,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨(R u8 Z2045 8),Z5872,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2764,Z6851,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3672,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),Z5264,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2225 108),Z6120,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2872,Z7120,Z2872,Z2872⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z3885,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u80 Z1644 80),(R (R Z5384 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6412,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3017,Z7534,Z3017,Z3017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3044,Z7607,(R u65 Z20 65)⟩,⟨Z1117,(R (R Z4924 u12 12) u76 76),Z1117,Z1117⟩,⟨(R Z1759 u97 97),(R (R Z5414 u20 20) u84 84),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u80 Z2470 80),Z6460,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3272 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1229,(R (R Z4999 u12 12) u76 76),Z1229,Z1229⟩,⟨Z1950,Z5742,Z1950,Z1950⟩,⟨Z2642,Z6696,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z447 65),Z3505,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5145,Z1392,Z1392⟩,⟨(R u109 Z2116 109),Z5986,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6948,Z2787,Z2787⟩⟩,⟨⟨(R Z747 u16 16),Z3761,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2942,Z7227,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3067,Z7663,(R u1 Z45 1)⟩,⟨Z1138,(R (R (R (R Z4941 u12 12) u20 20) u76 76) u84 84),Z1138,Z1138⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3318,Z292,Z292⟩,⟨(R u93 Z1299 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1971,Z5778,Z1971,Z1971⟩,⟨(R Z2677 u84 84),Z6755,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z505,Z3575,Z505,Z505⟩,⟨Z1412,(R (R Z5197 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u108 Z2164 108),Z6022,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2831,Z7049,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3813,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1536 93),(R (R Z5348 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2323 109),Z6246,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2975,Z7334,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u45 (R u29 Z3124 29) 45),Z7733,(R u1 Z99 1)⟩,⟨Z1175,(R (R Z4959 u12 12) u76 76),Z1175,Z1175⟩,⟨Z1850,Z5584,Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6570,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3392,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1341,(R (R Z5045 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u39 Z2000 39),Z5849,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2748,Z6830,Z2748,Z2748⟩⟩,⟨⟨Z556,Z3632,Z556,Z556⟩,⟨(R Z1462 u76 76),Z5232,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2210 u44 44),Z6082,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 Z2851 64),Z7092,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z936,Z3856,Z936,Z936⟩,⟨(R u93 Z1583 93),(R (R Z5370 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),Z6366,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2995,Z7497,Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3216 64),Z7789,Z139⟩,⟨Z1197,(R (R Z4977 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5662,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2590 49),Z6620,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3456,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1359,Z5064,Z1359,Z1359⟩,⟨(R u8 Z2050 8),Z5907,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2771,Z6858,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3683,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5282,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨Z2879,Z7126,Z2879,Z2879⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,(R (R Z5388 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u45 Z2394 45),Z6420,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3022,Z7540,Z3022,Z3022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3049,Z7634,(R u65 Z28 65)⟩,⟨Z1121,(R (R Z4928 u12 12) u76 76),Z1121,Z1121⟩,⟨(R Z1763 u97 97),Z5434,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2490 49),Z6472,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z249 8),(R u64 Z3276 64),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5003 u12 12) u76 76),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1956,Z5746,Z1956,Z1956⟩,⟨(R Z2651 u20 20),Z6720,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z465,Z3531,Z465,Z465⟩,⟨Z1396,Z5162,Z1396,Z1396⟩,⟨(R Z2133 u97 97),Z5994,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2796,Z6974,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z756 80),Z3765,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2307 45),Z6188,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2952,Z7259,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3082,Z7689,(R u65 Z65 65)⟩,⟨Z1144,(R (R (R (R Z4946 u12 12) u20 20) u76 76) u84 84),Z1144,Z1144⟩,⟨Z1824,Z5505,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6528,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3325,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1310,(R (R Z5023 u12 12) u76 76),Z1310,Z1310⟩,⟨Z1975,Z5784,Z1975,Z1975⟩,⟨Z2681,Z6768,Z2681,Z2681⟩⟩,⟨⟨(R Z509 u76 76),Z3586,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1420,(R (R Z5204 u20 20) u84 84),Z1420,Z1420⟩,⟨(R u108 Z2175 108),Z6036,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2837 u103 103),Z7059,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z900,Z3823,Z900,Z900⟩,⟨(R u29 Z1555 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),Z6260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2983,Z7345,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u109 (R u93 Z3150 93) 109),Z7742,(R u1 Z103 1)⟩,⟨Z1180,(R (R Z4963 u12 12) u76 76),Z1180,Z1180⟩,⟨Z1854,Z5605,Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6582,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3399,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1345,(R (R Z5050 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u39 Z2032 39),Z5864,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2755,Z6837,Z2755,Z2755⟩⟩,⟨⟨(R Z560 u76 76),Z3639,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1469 29),Z5238,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2217 108),Z6092,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u64 Z2855 64),Z7098,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z3868,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u93 Z1593 93),(R (R Z5375 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z6371,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2999,Z7513,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z3258 u128 128),Z7809,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1201,(R (R Z4981 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1924,Z5702,Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3463,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1367,(R (R Z5073 u20 20) u84 84),Z1367,Z1367⟩,⟨Z2073,Z5956,Z2073,Z2073⟩,⟨Z2775,Z6869,Z2775,Z2775⟩⟩,⟨⟨(R Z693 u16 16),Z3710,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),Z5307,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2273 108),Z6139,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z2888 u128 128),Z7139,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1733 u33 33),(R (R Z5401 u20 20) u84 84),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u45 Z2398 45),Z6432,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3028,Z7544,Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u64 Z3053 64),Z7641,(R u1 Z37 1)⟩,⟨Z1128,(R (R Z4933 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1789 u33 33),Z5448,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2496 49),Z6480,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z262 8),(R u64 Z3280 64),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5008 u12 12) u76 76),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1962,Z5750,Z1962,Z1962⟩,⟨Z2659,Z6737,Z2659,Z2659⟩⟩,⟨⟨(R Z483 u12 12),Z3540,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1403,Z5187,Z1403,Z1403⟩,⟨Z2146,Z6006,Z2146,Z2146⟩,⟨(R u39 Z2807 39),Z6989,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z776,Z3774,Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),Z6202,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2962,Z7285,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u108 Z3092 108),Z7701,(R u65 Z69 65)⟩,⟨Z1148,(R (R (R (R Z4950 u12 12) u20 20) u76 76) u84 84),Z1148,Z1148⟩,⟨Z1831,Z5528,Z1831,Z1831⟩,⟨(R u49 Z2528 49),Z6540,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3335,Z300,Z300⟩,⟨Z1321,(R (R Z5028 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u39 Z1983 39),Z5799,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2714 113),Z6801,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z528,Z3595,Z528,Z528⟩,⟨(R (R Z1438 u12 12) u20 20),Z5209,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2180,Z6054,Z2180,Z2180⟩,⟨Z2841,Z7083,Z2841,Z2841⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z3842,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z5359 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),Z6276,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2987,Z7366,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3183,Z7760,(R u65 Z117 65)⟩,⟨Z1186,(R (R Z4967 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u108 Z1859 108),Z5634,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3422,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1349,(R (R Z5054 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u39 Z2038 39),Z5868,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2759,Z6843,Z2759,Z2759⟩⟩,⟨⟨Z564,Z3647,Z564,Z564⟩,⟨(R u29 Z1473 29),Z5244,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2221 108),Z6107,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2863,Z7109,Z2863,Z2863⟩⟩,⟨⟨Z980,Z3879,Z980,Z980⟩,⟨(R u64 Z1624 64),(R (R Z5379 u20 20) u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2364 109),Z6402,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3009,Z7523,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3263,Z7846,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1209 8),(R (R Z4988 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1936,Z5721,Z1936,Z1936⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3488,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1374,(R (R Z5082 u20 20) u84 84),Z1374,Z1374⟩,⟨(R (R Z2081 u72 72) u103 103),Z5964,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2779,Z6876,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z708 80),Z3733,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),Z5311,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2280 108),Z6150,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z2892 u128 128),Z7146,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z4916 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1737 u33 33),(R (R Z5406 u20 20) u84 84),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2420 109),Z6444,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3032,Z7569,Z3032,Z3032⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3038,Z7599,(R u1 Z5 1)⟩,⟨Z1111,(R (R (R (R Z4921 u12 12) u20 20) u76 76) u84 84),Z1111,Z1111⟩,⟨Z1756,(R (R Z5411 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u64 Z2449 64),Z6456,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3269 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1217 8),(R (R Z4995 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1946,Z5736,Z1946,Z1946⟩,⟨Z2628,Z6683,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3498,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5112,Z1389,Z1389⟩,⟨(R u45 Z2096 45),Z5980,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2784,Z6903,Z2784,Z2784⟩⟩,⟨⟨Z724,Z3756,Z724,Z724⟩,⟨(R u29 Z1501 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6160,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨(R u113 Z2928 113),Z7165,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3061,Z7657,(R u1 Z42 1)⟩,⟨Z1135,(R (R (R (R Z4938 u12 12) u20 20) u76 76) u84 84),Z1135,Z1135⟩,⟨(R (R Z1814 u97 97) u103 103),Z5479,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2508 113),Z6496,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,(R u64 Z3285 64),Z283,Z283⟩,⟨(R u93 Z1287 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z5774,Z1968,Z1968⟩,⟨Z2671,Z6743,Z2671,Z2671⟩⟩,⟨⟨Z502,Z3566,Z502,Z502⟩,⟨Z1409,(R (R Z5193 u20 20) u84 84),Z1409,Z1409⟩,⟨(R Z2157 u44 44),Z6016,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2820,Z7022,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3799,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2320 109),Z6224,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2970,Z7324,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3105,Z7710,(R u1 Z90 1)⟩,⟨Z1169,(R (R Z4955 u12 12) u76 76),Z1169,Z1169⟩,⟨Z1847,Z5552,Z1847,Z1847⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3355,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1335,(R (R Z5041 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u39 Z1996 39),Z5814,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2734,Z6820,Z2734,Z2734⟩⟩,⟨⟨Z551,Z3617,Z551,Z551⟩,⟨Z1452,Z5224,Z1452,Z1452⟩,⟨Z2206,Z6070,Z2206,Z2206⟩,⟨Z2846,Z7089,Z2846,Z2846⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z3852,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2337 45),Z6354,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2992,Z7390,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3208 u128 128),Z7774,(R u65 Z128 65)⟩,⟨Z1194,(R (R Z4973 u12 12) u76 76),Z1194,Z1194⟩,⟨Z1867,Z5652,Z1867,Z1867⟩,⟨(R u49 Z2587 49),Z6612,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3452,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1356,Z5059,Z1356,Z1356⟩,⟨(R u8 Z2046 8),Z5874,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2768,Z6853,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3675,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),Z5265,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,Z6122,Z2231,Z2231⟩,⟨Z2873,Z7122,Z2873,Z2873⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z3889,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u80 Z1646 80),(R (R Z5385 u20 20) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2385 45),Z6414,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3018,Z7535,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3046,Z7618,(R u65 Z21 65)⟩,⟨Z1118,(R (R Z4925 u12 12) u76 76),Z1118,Z1118⟩,⟨(R Z1760 u97 97),(R (R Z5415 u20 20) u84 84),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6462,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨(R u65 Z239 65),(R u64 Z3273 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1231,(R (R Z5000 u12 12) u76 76),Z1231,Z1231⟩,⟨Z1951,Z5743,Z1951,Z1951⟩,⟨Z2645,Z6704,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z452 65),Z3506,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5146,Z1393,Z1393⟩,⟨(R u109 Z2121 109),Z5988,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2789,Z6950,Z2789,Z2789⟩⟩,⟨⟨(R Z748 u16 16),Z3762,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5323 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),Z6182,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2946,Z7245,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3070 64),Z7676,(R u65 Z62 65)⟩,⟨Z1140,(R (R (R (R Z4942 u12 12) u20 20) u76 76) u84 84),Z1140,Z1140⟩,⟨Z1819,Z5498,Z1819,Z1819⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6516,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z293,Z3319,Z293,Z293⟩,⟨(R Z1304 u81 81),(R (R Z5019 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1972,Z5779,Z1972,Z1972⟩,⟨(R Z2678 u84 84),Z6756,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3581,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,(R (R Z5198 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u108 Z2165 108),Z6024,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2834 u103 103),Z7050,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3814,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1552,(R (R Z5349 u20 20) u84 84),Z1552,Z1552⟩,⟨(R u109 Z2324 109),Z6248,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2976,Z7335,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u45 (R u29 Z3125 29) 45),Z7735,(R u1 Z100 1)⟩,⟨Z1177,(R (R Z4960 u12 12) u76 76),Z1177,Z1177⟩,⟨Z1851,Z5586,Z1851,Z1851⟩,⟨(R u113 Z2554 113),Z6572,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3393,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1342,(R (R Z5046 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u39 Z2001 39),Z5851,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2749,Z6831,Z2749,Z2749⟩⟩,⟨⟨Z557,Z3633,Z557,Z557⟩,⟨(R (R Z1463 u76 76) u84 84),Z5233,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R Z2211 u44 44),Z6084,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2852,Z7093,Z2852,Z2852⟩⟩,⟨⟨Z954,Z3857,Z954,Z954⟩,⟨(R u93 Z1590 93),(R (R Z5371 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),Z6368,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2996,Z7501,Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z141,Z3237,Z7803,Z141⟩,⟨Z1198,(R (R Z4978 u12 12) u76 76),Z1198,Z1198⟩,⟨(R u109 Z1905 109),Z5669,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),Z6622,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3458,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1360,Z5070,Z1360,Z1360⟩,⟨Z2067,Z5910,Z2067,Z2067⟩,⟨Z2772,Z6859,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3684,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5283,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2269 108),Z6136,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2882,Z7128,Z2882,Z2882⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1723,(R (R Z5389 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u45 Z2395 45),Z6426,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3023,Z7541,Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3050,Z7635,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1122,(R (R Z4930 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨(R u49 Z2491 49),Z6474,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z251 8),(R u64 Z3277 64),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1249 u84 84),(R (R Z5005 u12 12) u76 76),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1957,Z5747,Z1957,Z1957⟩,⟨(R Z2652 u20 20),Z6723,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z469,Z3533,Z469,Z469⟩,⟨Z1400,Z5163,Z1400,Z1400⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨(R u39 Z2797 39),Z6977,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u80 Z758 80),Z3767,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),Z6192,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2953,Z7266,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u108 Z3086 108),Z7691,(R u65 Z66 65)⟩,⟨Z1145,(R (R (R (R Z4947 u12 12) u20 20) u76 76) u84 84),Z1145,Z1145⟩,⟨Z1825,Z5506,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6534,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3327,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1315,(R (R Z5025 u12 12) u76 76),Z1315,Z1315⟩,⟨Z1976,Z5785,Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z6770,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z510,Z3589,Z510,Z510⟩,⟨Z1426,(R (R Z5205 u20 20) u84 84),Z1426,Z1426⟩,⟨(R u108 Z2176 108),Z6040,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2838 u103 103),Z7060,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z901,Z3825,Z901,Z901⟩,⟨(R u29 Z1556 29),(R (R Z5353 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,Z6262,Z2329,Z2329⟩,⟨Z2984,Z7348,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u109 (R u93 Z3151 93) 109),Z7743,(R u1 Z104 1)⟩,⟨Z1181,(R (R Z4964 u12 12) u76 76),Z1181,Z1181⟩,⟨(R u108 Z1855 108),Z5606,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2558 113),Z6584,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3401,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1346,(R (R Z5051 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u39 Z2033 39),Z5865,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2756,Z6839,Z2756,Z2756⟩⟩,⟨⟨(R Z561 u76 76),Z3641,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1470 29),Z5240,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2218 108),Z6094,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u64 Z2857 64),Z7099,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z3874,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),Z6372,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3000,Z7514,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z3259 u128 128),Z7810,(R (R Z189 u72 72) u76 76)⟩,⟨Z1203,(R (R Z4982 u12 12) u76 76),Z1203,Z1203⟩,⟨Z1925,Z5705,Z1925,Z1925⟩,⟨(R u113 Z2605 113),Z6662,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3464,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1368,(R (R Z5076 u20 20) u84 84),Z1368,Z1368⟩,⟨(R (R Z2078 u72 72) u103 103),Z5958,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2776,Z6872,Z2776,Z2776⟩⟩,⟨⟨(R Z694 u16 16),Z3715,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5308,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2274 108),Z6140,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2889,Z7141,Z2889,Z2889⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1734 u33 33),(R (R Z5402 u20 20) u84 84),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2409 109),Z6434,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3029,Z7552,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3054,Z7643,(R u1 Z38 1)⟩,⟨Z1131,(R (R Z4934 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1799,Z5453,Z1799,Z1799⟩,⟨(R u49 Z2499 49),Z6482,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z263 8),(R u64 Z3281 64),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5009 u12 12) u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1963,Z5751,Z1963,Z1963⟩,⟨Z2660,Z6738,Z2660,Z2660⟩⟩,⟨⟨(R Z485 u12 12),Z3542,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1404,Z5189,Z1404,Z1404⟩,⟨Z2153,Z6008,Z2153,Z2153⟩,⟨Z2809,Z6990,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z806 80),Z3793,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1529 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2316 109),Z6204,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2965,Z7311,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3093,Z7703,(R u65 Z70 65)⟩,⟨Z1154,(R (R (R (R Z4951 u12 12) u20 20) u76 76) u84 84),Z1154,Z1154⟩,⟨Z1834,Z5531,Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z6548,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3337,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1322,(R (R Z5037 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u39 Z1984 39),Z5800,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2719 113),Z6809,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z3613,Z531,Z531⟩,⟨(R (R Z1439 u12 12) u20 20),Z5213,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2182,Z6056,Z2182,Z2182⟩,⟨(R u64 Z2842 64),Z7084,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z926,Z3843,Z926,Z926⟩,⟨(R u29 Z1566 29),(R (R Z5360 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),Z6280,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2988,Z7368,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3201,Z7761,(R u65 Z118 65)⟩,⟨Z1187,(R (R Z4968 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1860,Z5637,Z1860,Z1860⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3427,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1351,(R (R Z5055 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5869,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2760,Z6845,Z2760,Z2760⟩⟩,⟨⟨Z618,Z3649,Z618,Z618⟩,⟨(R u29 Z1474 29),Z5245,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2222 108),Z6114,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2867,Z7110,Z2867,Z2867⟩⟩,⟨⟨Z982,Z3881,Z982,Z982⟩,⟨(R Z1627 u16 16),(R (R Z5380 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2365 109),Z6404,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3011,Z7526,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R u64 Z3265 64),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1210,(R (R Z4989 u12 12) u76 76),Z1210,Z1210⟩,⟨Z1937,Z5722,Z1937,Z1937⟩,⟨(R u113 Z2615 113),Z6676,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z3489,Z406,Z406⟩,⟨Z1380,(R (R Z5083 u20 20) u84 84),Z1380,Z1380⟩,⟨(R Z2082 u72 72),Z5966,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2780,Z6887,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z711 80),Z3735,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1497 93),Z5312,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2282 108),Z6152,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2893,Z7147,Z2893,Z2893⟩⟩,⟨⟨Z1095,(R (R Z4917 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1749,(R (R Z5407 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u109 Z2421 109),Z6450,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3033,Z7570,Z3033,Z3033⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3042,Z7601,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1114,(R (R Z4922 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1757,(R (R Z5412 u20 20) u84 84),Z1757,Z1757⟩,⟨(R (R Z2457 u16 16) u44 44),Z6457,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u65 Z227 65),(R u64 Z3270 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1221 8),(R (R Z4996 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1947,Z5737,Z1947,Z1947⟩,⟨Z2639,Z6684,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3500,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z5123,Z1390,Z1390⟩,⟨(R u109 Z2110 109),Z5982,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6909,Z2785,Z2785⟩⟩,⟨⟨(R Z745 u16 16),Z3758,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5320 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6162,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u113 Z2933 113),Z7206,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3063 64),Z7661,(R u1 Z43 1)⟩,⟨Z1136,(R (R (R (R Z4939 u12 12) u20 20) u76 76) u84 84),Z1136,Z1136⟩,⟨(R Z1815 u97 97),Z5480,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,(R u64 Z3286 64),Z290,Z290⟩,⟨(R u93 Z1292 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5776,Z1969,Z1969⟩,⟨Z2675,Z6745,Z2675,Z2675⟩⟩,⟨⟨Z503,Z3572,Z503,Z503⟩,⟨Z1410,(R (R Z5194 u20 20) u84 84),Z1410,Z1410⟩,⟨(R Z2158 u44 44),Z6018,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2822,Z7029,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3800,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5343 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2321 109),Z6228,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2972,Z7332,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 (R u29 Z3115 29) 45),Z7725,(R u1 Z91 1)⟩,⟨Z1170,(R (R Z4956 u12 12) u76 76),Z1170,Z1170⟩,⟨Z1848,Z5558,Z1848,Z1848⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3357,Z314,Z314⟩,⟨Z1336,(R (R Z5043 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u39 Z1998 39),Z5815,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2736,Z6821,Z2736,Z2736⟩⟩,⟨⟨Z554,Z3618,Z554,Z554⟩,⟨(R (R Z1460 u76 76) u84 84),Z5225,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2207,Z6072,Z2207,Z2207⟩,⟨Z2847,Z7090,Z2847,Z2847⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z3854,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z6360,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2993,Z7492,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3209,Z7782,(R u65 Z129 65)⟩,⟨Z1195,(R (R Z4975 u12 12) u76 76),Z1195,Z1195⟩,⟨Z1871,Z5657,Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6614,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3454,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1357,Z5060,Z1357,Z1357⟩,⟨(R u8 Z2048 8),Z5883,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2769,Z6854,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3677,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5274,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2233,Z6130,Z2233,Z2233⟩,⟨Z2876,Z7124,Z2876,Z2876⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4904 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u80 Z1649 80),(R (R Z5386 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2386 45),Z6416,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3020,Z7536,Z3020,Z3020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3047,Z7625,(R u65 Z24 65)⟩,⟨Z1119,(R (R Z4926 u12 12) u76 76),Z1119,Z1119⟩,⟨(R Z1761 u97 97),(R (R Z5416 u20 20) u84 84),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u80 Z2476 80),Z6464,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z244,(R u64 Z3274 64),Z244,Z244⟩,⟨Z1236,(R (R Z5001 u12 12) u76 76),Z1236,Z1236⟩,⟨Z1953,Z5744,Z1953,Z1953⟩,⟨Z2649,Z6713,Z2649,Z2649⟩⟩,⟨⟨Z455,Z3527,Z455,Z455⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R u109 Z2122 109),Z5990,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2791,Z6951,Z2791,Z2791⟩⟩,⟨⟨Z750,Z3763,Z750,Z750⟩,⟨(R u29 Z1506 29),(R (R Z5324 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2303 45),Z6184,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2947,Z7252,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3080,Z7680,(R u65 Z63 65)⟩,⟨Z1142,(R (R (R (R Z4943 u12 12) u20 20) u76 76) u84 84),Z1142,Z1142⟩,⟨Z1821,Z5503,Z1821,Z1821⟩,⟨Z2522,Z6520,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u72 72),Z3320,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,(R (R Z5020 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1973,Z5780,Z1973,Z1973⟩,⟨(R Z2679 u84 84),Z6758,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z507 u76 76),Z3582,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1414,(R (R Z5199 u20 20) u84 84),Z1414,Z1414⟩,⟨Z2171,Z6030,Z2171,Z2171⟩,⟨Z2835,Z7054,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3816,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1553,(R (R Z5350 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6252,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2978,Z7341,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u109 (R u93 Z3141 93) 109),Z7736,(R u1 Z101 1)⟩,⟨Z1178,(R (R Z4961 u12 12) u76 76),Z1178,Z1178⟩,⟨(R u108 Z1852 108),Z5601,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2555 113),Z6578,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3395,Z340,Z340⟩,⟨Z1343,(R (R Z5047 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u39 Z2002 39),Z5852,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2750,Z6833,Z2750,Z2750⟩⟩,⟨⟨Z558,Z3635,Z558,Z558⟩,⟨(R (R Z1464 u76 76) u84 84),Z5235,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R Z2212 u44 44),Z6086,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2853,Z7095,Z2853,Z2853⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z3861,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2358 109),Z6369,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2997,Z7503,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3254,Z7806,(R u8 Z148 8)⟩,⟨Z1199,(R (R Z4979 u12 12) u76 76),Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z5694,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z6624,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3460,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1362,Z5071,Z1362,Z1362⟩,⟨Z2068,Z5942,Z2068,Z2068⟩,⟨Z2773,Z6860,Z2773,Z2773⟩⟩,⟨⟨Z671,Z3688,Z671,Z671⟩,⟨(R u93 Z1490 93),Z5295,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2270 108),Z6137,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2885,Z7129,Z2885,Z2885⟩⟩,⟨⟨(R u29 Z1062 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1729,(R (R Z5399 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6428,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3024,Z7542,Z3024,Z3024⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3051,Z7638,Z35⟩,⟨Z1124,(R (R Z4931 u12 12) u76 76),Z1124,Z1124⟩,⟨(R u39 Z1770 39),Z5439,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2492 49),Z6476,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z260 8),(R u64 Z3278 64),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5006 u12 12) u76 76),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1960,Z5748,Z1960,Z1960⟩,⟨(R Z2653 u20 20),Z6726,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z478,Z3536,Z478,Z478⟩,⟨Z1401,Z5164,Z1401,Z1401⟩,⟨Z2144,Z5998,Z2144,Z2144⟩,⟨(R u39 Z2801 39),Z6984,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u80 Z759 80),Z3769,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1510 29),(R (R Z5331 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2313 109),Z6196,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2958,Z7267,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3087,Z7697,(R u65 Z67 65)⟩,⟨Z1146,(R (R (R (R Z4948 u12 12) u20 20) u76 76) u84 84),Z1146,Z1146⟩,⟨Z1828,Z5507,Z1828,Z1828⟩,⟨(R u49 Z2526 49),Z6536,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z298,Z3328,Z298,Z298⟩,⟨Z1316,(R (R Z5026 u12 12) u76 76),Z1316,Z1316⟩,⟨(R u39 Z1978 39),Z5786,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2708 113),Z6774,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3591,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5206 u20 20) u84 84),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u108 Z2177 108),Z6046,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2839 u103 103),Z7066,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z3829,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1557 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z6264,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2985,Z7349,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3158,Z7745,(R u65 Z115 65)⟩,⟨Z1182,(R (R Z4965 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1856,Z5618,Z1856,Z1856⟩,⟨Z2574,Z6586,Z2574,Z2574⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3413,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,(R (R Z5052 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5866,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2757,Z6840,Z2757,Z2757⟩⟩,⟨⟨(R Z562 u76 76),Z3642,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1471 29),Z5241,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2219 108),Z6096,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u64 Z2858 64),Z7107,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z962 u17 17),Z3875,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1595 93),(R (R Z5377 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2362 109),Z6382,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3005,Z7517,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z3260 u128 128),Z7835,(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1204 8),(R (R Z4985 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1930,Z5706,Z1930,Z1930⟩,⟨(R u113 Z2612 113),Z6664,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3465,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1369,(R (R Z5078 u20 20) u84 84),Z1369,Z1369⟩,⟨(R (R Z2079 u72 72) u103 103),Z5960,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2777,Z6874,Z2777,Z2777⟩⟩,⟨⟨(R Z695 u16 16),Z3716,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5309,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2276 108),Z6146,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z2890 u128 128),Z7142,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1735 u33 33),(R (R Z5403 u20 20) u84 84),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2411 109),Z6436,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3030,Z7559,Z3030,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3056,Z7644,(R u1 Z39 1)⟩,⟨Z1132,(R (R Z4935 u12 12) u76 76),Z1132,Z1132⟩,⟨Z1811,Z5474,Z1811,Z1811⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6484,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z267,(R u64 Z3282 64),Z267,Z267⟩,⟨(R u29 Z1255 29),(R (R Z5010 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1965,Z5752,Z1965,Z1965⟩,⟨Z2662,Z6739,Z2662,Z2662⟩⟩,⟨⟨Z491,Z3543,Z491,Z491⟩,⟨Z1406,Z5190,Z1406,Z1406⟩,⟨Z2154,Z6010,Z2154,Z2154⟩,⟨Z2815,Z7004,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z807 80),Z3794,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1530 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2967,Z7312,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u108 Z3094 108),Z7706,(R u65 Z71 65)⟩,⟨Z1155,(R (R Z4952 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1837,Z5538,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6550,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3339,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1323,(R (R Z5038 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u39 Z1987 39),Z5801,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2720 113),Z6813,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3614,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1440,Z5219,Z1440,Z1440⟩,⟨Z2187,Z6060,Z2187,Z2187⟩,⟨Z2843,Z7085,Z2843,Z2843⟩⟩,⟨⟨Z927,Z3847,Z927,Z927⟩,⟨(R u29 Z1567 29),(R (R Z5361 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z6284,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2989,Z7372,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3205 u128 128),Z7770,(R u65 Z125 65)⟩,⟨Z1190,(R (R Z4969 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u108 Z1861 108),Z5647,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2578 49),Z6606,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3428,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1353,(R (R Z5056 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5870,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2762,Z6848,Z2762,Z2762⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3651,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),Z5256,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2223 108),Z6116,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2869,Z7114,Z2869,Z2869⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z3882,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u80 Z1638 80),(R (R Z5381 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2382,Z6408,Z2382,Z2382⟩,⟨Z3012,Z7531,Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z194,(R u64 Z3266 64),Z194,Z194⟩,⟨(R u8 Z1211 8),(R (R Z4990 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1940,Z5723,Z1940,Z1940⟩,⟨(R u113 Z2616 113),Z6680,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3493,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,(R (R Z5085 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨Z2781,Z6889,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z712 80),Z3737,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1498 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 Z2285 108),Z6154,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u49 Z2895 49),Z7148,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1102,(R (R Z4918 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1750,(R (R Z5408 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u109 Z2424 109),Z6451,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3034,Z7579,Z3034,Z3034⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3043,Z7603,(R u65 Z19 65)⟩,⟨Z1116,(R (R Z4923 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1758,(R (R Z5413 u20 20) u84 84),Z1758,Z1758⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6458,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3271 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1223 u20 20),(R (R Z4998 u12 12) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1948,Z5740,Z1948,Z1948⟩,⟨Z2640,Z6692,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z446 65),Z3503,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z5144,Z1391,Z1391⟩,⟨(R u109 Z2115 109),Z5984,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,Z6947,Z2786,Z2786⟩⟩,⟨⟨(R Z746 u16 16),Z3759,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6164,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u113 Z2934 113),Z7207,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3065 64),Z7662,(R u1 Z44 1)⟩,⟨Z1137,(R (R (R (R Z4940 u12 12) u20 20) u76 76) u84 84),Z1137,Z1137⟩,⟨(R (R Z1817 u97 97) u103 103),Z5492,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2512 113),Z6504,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3317,Z291,Z291⟩,⟨(R u93 Z1293 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1970,Z5777,Z1970,Z1970⟩,⟨(R Z2676 u84 84),Z6753,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z504,Z3574,Z504,Z504⟩,⟨Z1411,(R (R Z5196 u20 20) u84 84),Z1411,Z1411⟩,⟨(R Z2159 u44 44),Z6020,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2828,Z7039,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3811,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),Z6244,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2973,Z7333,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u45 (R u29 Z3121 29) 45),Z7728,(R u1 Z92 1)⟩,⟨Z1172,(R (R Z4957 u12 12) u76 76),Z1172,Z1172⟩,⟨(R u108 Z1849 108),Z5570,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2552 113),Z6564,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3359,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1337,(R (R Z5044 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u39 Z1999 39),Z5847,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2742,Z6829,Z2742,Z2742⟩⟩,⟨⟨Z555,Z3620,Z555,Z555⟩,⟨(R Z1461 u84 84),Z5231,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨(R u64 Z2849 64),Z7091,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z934 u81 81),Z3855,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1582 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2339 45),Z6362,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2994,Z7493,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3211,Z7785,(R u65 Z130 65)⟩,⟨Z1196,(R (R Z4976 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5660,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2589 49),Z6616,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3455,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1358,Z5061,Z1358,Z1358⟩,⟨(R u8 Z2049 8),Z5902,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2770,Z6857,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3680,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5278,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z6132,Z2235,Z2235⟩,⟨Z2878,Z7125,Z2878,Z2878⟩⟩,⟨⟨Z1042,(R (R (R (R Z4905 u12 12) u20 20) u76 76) u84 84),Z1042,Z1042⟩,⟨(R Z1654 u128 128),(R (R Z5387 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6418,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3021,Z7537,Z3021,Z3021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3048,Z7633,(R u65 Z25 65)⟩,⟨Z1120,(R (R Z4927 u12 12) u76 76),Z1120,Z1120⟩,⟨(R Z1762 u97 97),(R (R Z5417 u20 20) u84 84),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6470,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨Z247,(R u64 Z3275 64),Z247,Z247⟩,⟨Z1242,(R (R Z5002 u12 12) u76 76),Z1242,Z1242⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨(R Z2650 u20 20),Z6719,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z459,Z3528,Z459,Z459⟩,⟨Z1395,Z5158,Z1395,Z1395⟩,⟨(R u109 Z2128 109),Z5992,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u39 Z2795 39),Z6971,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u80 Z755 80),Z3764,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R (R Z5328 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),Z6186,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2949,Z7257,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u108 Z3081 108),Z7688,(R u65 Z64 65)⟩,⟨Z1143,(R (R (R (R Z4945 u12 12) u20 20) u76 76) u84 84),Z1143,Z1143⟩,⟨Z1822,Z5504,Z1822,Z1822⟩,⟨(R u49 Z2523 49),Z6524,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3324,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1309,(R (R Z5022 u12 12) u76 76),Z1309,Z1309⟩,⟨Z1974,Z5783,Z1974,Z1974⟩,⟨(R Z2680 u84 84),Z6766,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3585,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1417,(R (R Z5203 u20 20) u84 84),Z1417,Z1417⟩,⟨(R u108 Z2174 108),Z6032,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2836 u103 103),Z7056,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z883,Z3818,Z883,Z883⟩,⟨(R u29 Z1554 29),(R (R Z5351 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6256,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2979,Z7343,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u109 (R u93 Z3147 93) 109),Z7738,(R u1 Z102 1)⟩,⟨Z1179,(R (R Z4962 u12 12) u76 76),Z1179,Z1179⟩,⟨(R u108 Z1853 108),Z5604,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2556 113),Z6580,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3397,Z343,Z343⟩,⟨Z1344,(R (R Z5049 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2030,Z5863,Z2030,Z2030⟩,⟨Z2754,Z6836,Z2754,Z2754⟩⟩,⟨⟨(R Z559 u76 76),Z3637,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5236,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2215,Z6088,Z2215,Z2215⟩,⟨(R u64 Z2854 64),Z7097,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z3866,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2359 109),Z6370,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z2998,Z7504,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3255,Z7808,(R (R Z165 u12 12) u20 20)⟩,⟨Z1200,(R (R Z4980 u12 12) u76 76),Z1200,Z1200⟩,⟨(R (R Z1920 u97 97) u103 103),Z5697,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3462,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1364,Z5072,Z1364,Z1364⟩,⟨Z2070,Z5954,Z2070,Z2070⟩,⟨Z2774,Z6861,Z2774,Z2774⟩⟩,⟨⟨(R Z692 u16 16),Z3708,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),Z5296,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2271 108),Z6138,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2887 u128 128),Z7137,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1730,(R (R Z5400 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6430,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3026,Z7543,Z3026,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3052,Z7640,(R u1 Z36 1)⟩,⟨Z1127,(R (R Z4932 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u39 Z1783 39),Z5445,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2495 49),Z6478,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z261 8),(R u64 Z3279 64),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1251 u72 72),(R (R Z5007 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1961,Z5749,Z1961,Z1961⟩,⟨(R Z2654 u20 20),Z6736,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z480 u12 12),Z3538,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1402,Z5176,Z1402,Z1402⟩,⟨Z2145,Z6000,Z2145,Z2145⟩,⟨(R u39 Z2803 39),Z6987,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z767,Z3773,Z767,Z767⟩,⟨(R u93 Z1527 93),(R (R Z5333 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),Z6200,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2959,Z7278,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u108 Z3088 108),Z7699,(R u65 Z68 65)⟩,⟨Z1147,(R (R (R (R Z4949 u12 12) u20 20) u76 76) u84 84),Z1147,Z1147⟩,⟨Z1830,Z5508,Z1830,Z1830⟩,⟨(R u49 Z2527 49),Z6538,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3333,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1319,(R (R Z5027 u12 12) u76 76),Z1319,Z1319⟩,⟨(R u39 Z1982 39),Z5787,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u113 Z2713 113),Z6798,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3594,Z512,Z512⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5207 u20 20) u84 84),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u108 Z2178 108),Z6052,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2840,Z7082,Z2840,Z2840⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z3830,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5358 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6272,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2986,Z7357,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3169 64),Z7754,(R u65 Z116 65)⟩,⟨Z1184,(R (R Z4966 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u108 Z1858 108),Z5621,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3417,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1348,(R (R Z5053 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5867,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2758,Z6842,Z2758,Z2758⟩⟩,⟨⟨(R Z563 u76 76),Z3644,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1472 29),Z5243,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2220 108),Z6106,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2859,Z7108,Z2859,Z2859⟩⟩,⟨⟨Z979,Z3877,Z979,Z979⟩,⟨Z1606,(R (R Z5378 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z6392,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3006,Z7522,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3261 u128 128),Z7844,(R (R Z191 u76 76) u84 84)⟩,⟨Z1205,(R (R Z4987 u12 12) u76 76),Z1205,Z1205⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨(R u113 Z2613 113),Z6668,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3467,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1370,(R (R Z5081 u20 20) u84 84),Z1370,Z1370⟩,⟨(R (R Z2080 u72 72) u103 103),Z5962,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2778,Z6875,Z2778,Z2778⟩⟩,⟨⟨Z696,Z3719,Z696,Z696⟩,⟨(R u93 Z1495 93),Z5310,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2279 108),Z6148,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z2891 u128 128),Z7143,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1736 u33 33),(R (R Z5405 u20 20) u84 84),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2412 109),Z6440,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3031,Z7567,Z3031,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u64 Z3057 64),Z7652,(R u1 Z40 1)⟩,⟨Z1133,(R (R Z4936 u12 12) u76 76),Z1133,Z1133⟩,⟨(R (R Z1812 u97 97) u103 103),Z5477,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2506 113),Z6486,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,(R u64 Z3283 64),Z281,Z281⟩,⟨(R u93 Z1281 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z5757,Z1966,Z1966⟩,⟨Z2665,Z6740,Z2665,Z2665⟩⟩,⟨⟨Z492,Z3547,Z492,Z492⟩,⟨Z1407,Z5191,Z1407,Z1407⟩,⟨Z2155,Z6012,Z2155,Z2155⟩,⟨Z2817,Z7011,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z813 80),Z3795,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1531 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2968,Z7320,Z2968,Z2968⟩⟩⟩,⟨⟨⟨Z88,(R u108 Z3098 108),Z7708,Z88⟩,⟨Z1158,(R (R Z4953 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1845,Z5539,Z1845,Z1845⟩,⟨(R u49 Z2532 49),Z6552,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3351,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1327,(R (R Z5039 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u39 Z1989 39),Z5811,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2726 113),Z6818,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3615,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1443,Z5220,Z1443,Z1443⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨Z2844,Z7086,Z2844,Z2844⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z3848,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5362 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2335 45),Z6286,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2990,Z7375,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3206 u128 128),Z7771,(R u65 Z126 65)⟩,⟨Z1191,(R (R Z4970 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u108 Z1862 108),Z5650,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2579 49),Z6608,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3430,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1354,(R (R Z5057 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u8 Z2043 8),Z5871,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2763,Z6850,Z2763,Z2763⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3671,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5259,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2224 108),Z6118,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2870,Z7119,Z2870,Z2870⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z3884,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1643,(R (R Z5383 u20 20) u84 84),Z1643,Z1643⟩,⟨(R u45 Z2383 45),Z6410,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3015,Z7533,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u64 Z3267 64),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1215 8),(R (R Z4991 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1941,Z5724,Z1941,Z1941⟩,⟨(R u113 Z2617 113),Z6681,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z429,Z3495,Z429,Z429⟩,⟨Z1384,Z5093,Z1384,Z1384⟩,⟨(R u45 Z2084 45),Z5974,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z6890,Z2782,Z2782⟩⟩,⟨⟨Z715,Z3738,Z715,Z715⟩,⟨(R u93 Z1499 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6156,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u113 Z2921 113),Z7150,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1107,(R (R Z4919 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1751,(R (R Z5409 u20 20) u84 84),Z1751,Z1751⟩,⟨(R Z2433 u103 103),Z6452,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3035,Z7592,Z3035,Z3035⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39510 ok39510)
