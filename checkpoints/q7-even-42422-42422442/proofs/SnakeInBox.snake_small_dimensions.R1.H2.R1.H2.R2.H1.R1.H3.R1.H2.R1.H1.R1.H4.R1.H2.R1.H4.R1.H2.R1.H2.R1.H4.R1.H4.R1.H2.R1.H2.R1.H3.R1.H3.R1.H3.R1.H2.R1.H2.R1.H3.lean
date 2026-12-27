import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s21464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962102112284) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 900814488306286620) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726246480931749908) (lf 117654187327566) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372058511608756486326) (lf 7674593222366639472676) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 40133315338245) (lf 1135001672419401772) (lf 40133315338245) (lf 40133315338245)) (node (lf 516147) (lf 954857684640038942) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 85222083723284) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 1107999869354557520) (lf 3416479) (lf 3416479))) (node (node (lf 1220629) (lf 138546787237955) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 7674485122781442850828) (lf 7047274535) (lf 7047274535)) (lf 3211577)) (node (node (lf 10846928735012479320070) (lf 1116988373152940048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114947140) (lf 1116988373153202222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944145) (lf 8560181040999756775438) (lf 7449944145) (lf 7449944145)) (lf 3359091))) (node (node (node (lf 1335443) (lf 138551552344092) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 819754091852234780) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1144052852273938528) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437736) (lf 1071953479478394918) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 9597722763) (lf 1135002771931029550) (lf 9597722763) (lf 9597722763)) (node (lf 1466523) (lf 954862082686615582) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 936839992360697894) (lf 17114587351) (lf 17114587351)) (node (lf 3408145) (lf 9003074065242245660740) (lf 3408145) (lf 3408145))) (node (node (lf 12282159251) (lf 1135043456478969976) (lf 12282159251) (lf 12282159251)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 792716007318929422) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 15637815433) (lf 1144014369366392848) (lf 15637815433) (lf 15637815433)) (node (lf 8707854107422429315212) (lf 9372062977818008420398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 112434528969722038816768052) (lf 7674593213570546450452) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 117653516083230) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 109957605818396) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 1062934733338279944) (lf 66526963769429) (lf 66526963769429)) (node (lf 1139548161054703804) (lf 8560226090190170095654) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 112711552835717) (lf 963877534855512118) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564735) (lf 1135019264605519902) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 138004279984232) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 1269899) (lf 6442680336) (lf 1269899) (lf 1269899)) (node (lf 57730333745221) (lf 1135001672419639340) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389500973) (lf 792724803412082702) (lf 8389500973) (lf 8389500973)) (lf 3359063)) (node (node (lf 1417261) (lf 136347495546896) (lf 1417261) (lf 1417261)) (node (lf 53331750412305) (lf 9372062981116543303732) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298276040563618513108) (lf 7231871356900223533078) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 109955994902544))) (node (node (node (lf 2617434119) (lf 900827139401121836) (lf 2617434119) (lf 2617434119)) (node (lf 100617327796375) (lf 1135023662652096540) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 738675560569667598) (lf 2056413) (lf 2056413)) (node (lf 1040481) (lf 107763951403076) (lf 1040481) (lf 1040481))) (node (node (lf 95667109314694) (lf 112155421147203) (lf 95667109314694) (lf 95667109314694)) (node (lf 565315) (lf 136347495694366) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1099008061853302892) (lf 7852564517) (lf 7852564517)) (lf 3244331)) (node (node (lf 1351843) (lf 810742494416699408) (lf 1351843) (lf 1351843)) (node (lf 936859236700815496) (lf 7822239238048180518958) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 1071953477867782158) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 8707709976289488486540) (lf 1144052852273938448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 9298276015816687157320) (lf 5839167571) (lf 5839167571)) (node (lf 113039213253971785714155574) (lf 1098975076168925206) (lf 113039213253971785714155574) (lf 113039213253971785714155574)) (lf 136350381572112)))) (node (node (node (node (lf 548871) (lf 5235040284) (lf 548871) (lf 548871)) (node (lf 8781505959783715651750) (lf 94564442800156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470204565) (lf 139646433230926) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440295513) (lf 1062946280089419812) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1188989884648439812) (lf 1144021519279570988) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 417835) (lf 1135001672419213342) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 138000521674774) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 1108013063494090856) (lf 3547567) (lf 3547567))) (node (node (lf 10182981046450943836164) (lf 963886881576763476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8412670170696942895236) (lf 810742497369554988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1098975075497836556) (lf 7986798663) (lf 7986798663)) (lf 3391803)) (node (node (lf 15503581351) (lf 918833285130780688) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114897932) (lf 954858784957300782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860241) (lf 936826793724870670) (lf 860241) (lf 860241)) (lf 3309941))) (node (node (node (lf 872488965) (lf 94568939094046) (lf 872488965) (lf 872488965)) (node (lf 8929043885775664726162) (lf 963869282075574300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068439) (lf 698136016694919176) (lf 135804653068439) (lf 135804653068439)) (node (lf 1024123) (lf 7305793449980110340134) (lf 1024123) (lf 1024123))) (node (node (lf 15944059559947) (lf 1144021519413788718) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094074925) (lf 1135006070465789982) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 1130533259983028262) (lf 843877) (lf 843877)) (node (lf 3358995) (lf 8707800060372300988486) (lf 3358995) (lf 3358995))) (node (node (lf 14429905047) (lf 1144050653250650179) (lf 14429905047) (lf 14429905047)) (node (lf 48933166964805) (lf 94564443078700) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 7674521152677973508110) (lf 136904835915977) (lf 136904835915977)) (lf 3342663)) (node (node (lf 127554490237064) (lf 963880277192015888) (lf 127554490237064) (lf 127554490237064)) (node (lf 43435743043599) (lf 9297978767246163886132) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641320629) (lf 1044931880506163220) (lf 136905641320629) (lf 136905641320629)) (lf 3244417))) (node (node (node (lf 13221601413) (lf 136347495456798) (lf 13221601413) (lf 13221601413)) (node (lf 1098977826827436180) (lf 963882476215304220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900407449987481672) (lf 698136016963354636) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2089087) (lf 9076734924254977064998) (lf 2089087) (lf 2089087))) (node (node (lf 112161729912964) (lf 1135007172595253302) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243487) (lf 6443089950) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 135251742646390) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 10478164980977407000588) (lf 94560953024528) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852041) (lf 9372080991117006307372) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639757) (lf 7674593210272011567118) (lf 139104127639757) (lf 139104127639757)) (lf 3539287)) (node (node (lf 11068532865973856059428) (lf 1117009263874179088) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53331750395921) (lf 963870381587415094) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298262528114529304756) (lf 8560036930209727168534) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 112161125400592))) (node (node (node (lf 10134560903) (lf 954857689941966892) (lf 10134560903) (lf 10134560903)) (node (lf 1107989974220161190) (lf 1144031961552699420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 138000521609230) (lf 1826971) (lf 1826971)) (node (lf 991329) (lf 1107993272284790852) (lf 991329) (lf 991329))) (node (node (lf 9346855575561) (lf 1117004865827602499) (lf 9346855575561) (lf 9346855575561)) (node (lf 1614019) (lf 1144050653250650142) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1130538762238869612) (lf 15638241477) (lf 15638241477)) (lf 3506477)) (node (node (lf 1351717) (lf 954857684640038928) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9297978763947629002798) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 936826793187803150) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 34637770711055) (lf 100059182252060) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 7896161338824648720460) (lf 14295916691) (lf 14295916691)) (node (lf 140204444672231) (lf 1044917583901818902) (lf 140204444672231) (lf 140204444672231)) (lf 138551552344080)))) (node (node (node (node (lf 1335429) (lf 117653516083228) (lf 1335429) (lf 1335429)) (node (lf 11879702701) (lf 810743593928343580) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1144030862041153620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131097) (lf 9076861023945032040484) (lf 8121131097) (lf 8121131097))) (node (node (lf 13490004103) (lf 963877534318641198) (lf 13490004103) (lf 13490004103)) (node (lf 1548467) (lf 954858784151683102) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 882795697320525860) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 108857557303352) (lf 3260681) (lf 3260681))) (node (node (lf 12147925125) (lf 1117010363385823299) (lf 12147925125) (lf 12147925125)) (node (lf 56630687948871) (lf 7527091331768779194412) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040927463) (lf 792714907807285262) (lf 16040927463) (lf 16040927463)) (lf 3350935)) (node (node (lf 11879637157) (lf 1135006070465789968) (lf 11879637157) (lf 11879637157)) (node (lf 114912724033677) (lf 963865984212058158) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 1098956382189322254) (lf 16577896691) (lf 16577896691)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 107214463729694) (lf 1409392645) (lf 1409392645)) (node (lf 31339638464533) (lf 1144013269854748700) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 747682759421771784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089211) (lf 8781532975879558823974) (lf 2089211) (lf 2089211))) (node (node (lf 24740957921293) (lf 963869282075697204) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107757) (lf 963880277192015902) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 138001864065092) (lf 843843) (lf 843843)) (node (lf 3277079) (lf 1044949469739286608) (lf 3277079) (lf 3277079))) (node (node (lf 1237129) (lf 1144052856904466556) (lf 1237129) (lf 1237129)) (node (lf 57729796874311) (lf 9150539918246993887276) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 8781325797102559870990) (lf 16712016073) (lf 16712016073)) (lf 3539277)) (node (node (lf 3154485291) (lf 963882476215304208) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 954862082686828596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 7674737328758622568468) (lf 139104933028069) (lf 139104933028069)) (lf 10938990608))) (node (node (node (lf 7231862348606289805445) (lf 138551552344094) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339772698647) (lf 1144026463994478620) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 96767426265100) (lf 778323) (lf 778323)) (node (lf 1148555360443678910) (lf 114361021104184) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 43432789811215) (lf 109964249645128) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564847) (lf 963886874261880862) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 127553751547960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 52228882882575) (lf 112155286552592) (lf 52228882882575) (lf 52228882882575)) (node (lf 128106595147973) (lf 7896017207143898185774) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 8781397854696597929998) (lf 139104127590573) (lf 139104127590573)) (lf 3293529)) (node (node (lf 103915728511141) (lf 1117010363385823248) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416017) (lf 1144014369366736950) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 96767090032662) (lf 69827109511255) (lf 69827109511255)) (lf 116559171977232))) (node (node (node (lf 11208351879) (lf 94568939520044) (lf 11208351879) (lf 11208351879)) (node (lf 9076653868811560468630) (lf 1135043453861691420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 936833944174329870) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 1062958375522631750) (lf 3195139) (lf 3195139))) (node (node (lf 1224988445433233416) (lf 116553870327875) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 46734412161093) (lf 7822203208151649861676) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901)) (lf 3506479)) (node (node (lf 12148121765) (lf 1135001672419213328) (lf 12148121765) (lf 12148121765)) (node (lf 15772262603) (lf 9371846805035894243374) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 1107963581578018830) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3260777)) (node (node (lf 11142328850567594852366) (lf 116553869934620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369477) (lf 963882476886474828) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775440055) (lf 8560181045397803286550) (lf 136905775440055) (lf 136905775440055)) (lf 10938990620)))) (node (node (node (node (lf 1597575) (lf 136347495456796) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 95663954444316) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1135024762163822678) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121032761) (lf 936845490657034278) (lf 8121032761) (lf 8121032761))) (node (node (lf 13490004101) (lf 1116988376039227438) (lf 13490004101) (lf 13490004101)) (node (lf 1564851) (lf 1135002771930857502) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 91269867438118) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 8560181070686570725444) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 138549404860512) (lf 1237015) (lf 1237015)) (node (lf 118210990497927) (lf 900814489917128748) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 666610816082149390) (lf 16577847527) (lf 16577847527)) (lf 3227973)) (node (node (lf 15637733513) (lf 100060793061392) (lf 15637733513) (lf 15637733513)) (node (lf 130305886822541) (lf 1116988373153349678) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415221) (lf 792716007721582612) (lf 68727329415221) (lf 68727329415221)) (lf 3391869))) (node (node (node (lf 4630683653) (lf 10939383838) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337364) (lf 1135007169977434140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 891797947497889800) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566573) (lf 8707755006783841157158) (lf 8389566573) (lf 8389566573))) (node (node (lf 81000833945388945089052676) (lf 1135014320561684532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2072765) (lf 954875276826345502) (lf 2072765) (lf 2072765)) (node (lf 1990885) (lf 138002669371472) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 9076870070726705397868) (lf 3473693) (lf 3473693))) (node (node (lf 237595) (lf 98959536390160) (lf 237595) (lf 237595)) (node (lf 57729259986953) (lf 9150548925446248644652) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 7305649321597894688782) (lf 16040943787) (lf 16040943787)) (lf 3457359)) (node (node (lf 11745468587) (lf 1144026463994478608) (lf 11745468587) (lf 11745468587)) (node (lf 5436465229) (lf 9371900851529957670964) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 792723704437309462) (lf 136905641074869) (lf 136905641074869)) (lf 107214061027344))) (node (node (node (lf 2617319431) (lf 783720904101576748) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 136347495546908) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 1071941932861472780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040509) (lf 130853695766584) (lf 1040509) (lf 1040509))) (node (node (lf 81605370723237347941498886) (lf 1135017068199903304) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 17114325167) (lf 1144030862041055262) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 1062963871671484496) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 10551960982613777399822) (lf 136347495153680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035269) (lf 9371756733043346669614) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 891809492772634638) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490139)) (node (node (lf 130304812884133) (lf 138546787385360) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712332) (lf 9371864833728054919240) (lf 1712332) (lf 1712332)) (node (lf 65428660084791) (lf 96767090294806) (lf 65428660084791) (lf 65428660084791)) (lf 117660831105040))) (node (node (node (lf 13356032135) (lf 1116987273641484332) (lf 13356032135) (lf 13356032135)) (node (lf 171531867463732) (lf 810742494416699422) (lf 171531867463732) (lf 171531867463732)) (node (lf 8389402717) (lf 698140415546802196) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 1044949474571255888) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 136350381572174) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115941660810297348) (lf 9297942734051098345516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 891787498916200456) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 8412526040113556504708) (lf 918829986595848208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 9298077843139431333934) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976937) (lf 8781532962685419290638) (lf 7449976937) (lf 7449976937)) (lf 3285391)) (node (node (lf 97318524477583) (lf 138546786844700) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610133) (lf 9298276018015710412876) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 8707800033984021921814) (lf 140204310323383) (lf 140204310323383)) (lf 95668450738204))))) (node (node (node (node (node (lf 90119) (lf 109964249595932) (lf 90119) (lf 90119)) (node (lf 105015105872015) (lf 94563234840604) (lf 105015105872015) (lf 105015105872015)) (node (lf 117112149942421) (lf 1135024762163740750) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 96768029556772) (lf 2039929) (lf 2039929))) (node (node (lf 1188959098322862084) (lf 1135014320024813612) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 516139) (lf 963864884028997662) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 1062934734143586324) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 127555160834136) (lf 3449251) (lf 3449251))) (node (node (lf 29139004465171) (lf 138551552344142) (lf 29139004465171) (lf 29139004465171)) (node (lf 117111747289221) (lf 810742496161595436) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 792714907673067532) (lf 7986864231) (lf 7986864231)) (lf 3277113)) (node (node (lf 10847144907794593103878) (lf 1135002771930857488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344237589254090412032012) (lf 1135002771931119662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909393) (lf 8707754993589701623822) (lf 909393) (lf 909393)) (lf 3391859))) (node (node (node (lf 1597587) (lf 139648916504604) (lf 1597587) (lf 1597587)) (node (lf 16308936883) (lf 918833285130780700) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 9372081032898448162936) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712122612) (lf 1107982276497424422) (lf 16712122612) (lf 16712122612))) (node (node (lf 13624270987) (lf 1135014320159031342) (lf 13624270987) (lf 13624270987)) (node (lf 1400987) (lf 963869282075574302) (lf 1400987) (lf 1400987)) (node (lf 6510338137) (lf 1130517866820010022) (lf 6510338137) (lf 6510338137)) (node (lf 3457297) (lf 9076861041537218084932) (lf 3457297) (lf 3457297))) (node (node (lf 14429642899) (lf 1135043453861691459) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575395639430) (lf 918828888426643500) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 675618013189423118) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 96768164659336) (lf 918844280247222288) (lf 96768164659336) (lf 96768164659336)) (node (lf 61028331806791) (lf 9372080992216517935150) (lf 61028331806791) (lf 61028331806791)) (node (lf 112434676557187076642734132) (lf 96766955814932) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 117660831105054) (lf 13221568645) (lf 13221568645)) (node (lf 846776247694688404) (lf 1135017065582231580) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691792317210438565960) (lf 1071941932593037320) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1139548161054572732) (lf 8707800042780114944038) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 94567463469188) (lf 100066497658934) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228309039) (lf 1144026463994478622) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 129754184507500) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 33537050976269) (lf 136347495137296) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166948361) (lf 1144008871808598060) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 747675607227482126) (lf 7315497005) (lf 7315497005)) (lf 3408215)) (node (node (lf 24741897609229) (lf 138546787237904) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465169) (lf 9372080995515052818484) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618513076) (lf 7305658333195195957270) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 109962102112272))) (node (node (node (lf 4764917767) (lf 918828892922937388) (lf 4764917767) (lf 4764917767)) (node (lf 105015642742935) (lf 1144030862041055260) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 747682759824424974) (lf 1810587) (lf 1810587)) (node (lf 1024121) (lf 1044942877501489220) (lf 1024121) (lf 1024121))) (node (node (lf 11678113930) (lf 963882476215304259) (lf 11678113930) (lf 11678113930)) (node (lf 581699) (lf 138546787385374) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1108015258624950299) (lf 6778560549) (lf 6778560549)) (lf 3375405)) (node (node (lf 1368227) (lf 819749693805658128) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 7896026214343152943150) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927759) (lf 1107982274886811662) (lf 7449927759) (lf 7449927759)) (lf 3473761)) (node (node (lf 8707709974640019669132) (lf 94560953024540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7718232147) (lf 9372081006510169096264) (lf 7718232147) (lf 7718232147)) (node (lf 140204444672243) (lf 1107982275423682582) (lf 140204444672243) (lf 140204444672243)) (lf 136352529055760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086867484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651726) (lf 1116987273641295900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364932) (lf 1135043453861691470) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440295481) (lf 1098975077108449316) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1188989885118226438) (lf 810743601377476654) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1007659) (lf 1144008871808172062) (lf 1007659) (lf 1007659)) (node (lf 16980353237) (lf 1062934734277804054) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 1108015262517346412) (lf 3383707) (lf 3383707))) (node (node (lf 10182981059645083369476) (lf 1117009263874179139) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412670172895966150788) (lf 9150395803058917769260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 7674728317161321299980) (lf 7986798631) (lf 7986798631)) (lf 3440955)) (node (node (lf 12282290311) (lf 98961281417232) (lf 12282290311) (lf 12282290311)) (node (lf 114912724082885) (lf 9150539919346505515054) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385143260479568) (lf 8560226076996030562318) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3162487))) (node (node (node (lf 1409359877) (lf 95668450738206) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 98962489376796) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 698139315229851656) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 7674728331454972461094) (lf 1040507) (lf 1040507))) (node (node (lf 42334217674763) (lf 819754099167117364) (lf 42334217674763) (lf 42334217674763)) (node (lf 4094074909) (lf 1144013269854748702) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1130534359494672422) (lf 942181) (lf 942181)) (node (lf 3424531) (lf 8781587036667273412678) (lf 3424531) (lf 3424531))) (node (node (lf 963870385950048390) (lf 1144050657881211000) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 1135001672419491884) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016103) (lf 675618015336906766) (lf 16712016103) (lf 16712016103)) (lf 3391821)) (node (node (lf 127555161342088) (lf 109957605818384) (lf 127555161342088) (lf 127555161342088)) (node (lf 61028197523471) (lf 7822338320538517733428) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 1062946279015677972) (lf 139104664576213) (lf 139104664576213)) (lf 10938974224))) (node (node (node (lf 11074183301) (lf 136352529055774) (lf 11074183301) (lf 11074183301)) (node (lf 1098981675319459988) (lf 112156629106716) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 778333) (lf 698139315498287116) (lf 778333) (lf 778333)) (node (lf 8523800687) (lf 9076861025044543668262) (lf 8523800687) (lf 8523800687))) (node (node (lf 1171471) (lf 1135014320695902262) (lf 1171471) (lf 1171471)) (node (lf 8523341871) (lf 136347495546910) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 138005219508342) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 95660598870032) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729796874249) (lf 6715425586424339398702) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639725) (lf 747675609374965774) (lf 139104127639725) (lf 139104127639725)) (lf 3211609)) (node (node (lf 11068532857727317475340) (lf 1135023662652096528) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448785) (lf 100062001217590) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040562678857908) (lf 8707610882799672016918) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 112163272884240))) (node (node (node (lf 11208302727) (lf 954870334929666092) (lf 11208302727) (lf 11208302727)) (node (lf 1107989974220161174) (lf 136347495694364) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 85221681070094) (lf 1728715) (lf 1728715)) (node (lf 1729451534465302624) (lf 936857585956028486) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 44531361898509) (lf 1135019269370642508) (lf 44531361898509) (lf 44531361898509)) (node (lf 1630403) (lf 1144052852273938462) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 792710509358055432) (lf 15638241445) (lf 15638241445)) (lf 3359023)) (node (node (lf 55528894341157) (lf 963864884028997648) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 9371765740242601426990) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485231) (lf 78071231610894) (lf 140203773485231) (lf 140203773485231)) (lf 3424615)) (node (node (lf 61026049777679) (lf 109955994861596) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 954875277631717452) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672215) (lf 7305793441184017317910) (lf 140204444672215) (lf 140204444672215)) (lf 139648916504592)))) (node (node (node (node (lf 1597573) (lf 117660831105052) (lf 1597573) (lf 1597573)) (node (lf 1450159) (lf 819750793317302300) (lf 1450159) (lf 1450159)) (node (lf 1098999269653250196) (lf 9298276022413756923988) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131065) (lf 96768163774502) (lf 8121131065) (lf 8121131065))) (node (node (lf 13490004103) (lf 95663954444323) (lf 13490004103) (lf 13490004103)) (node (lf 1548459) (lf 963865983540641822) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 1062939682415673380) (lf 6510338127) (lf 6510338127)) (node (lf 3293449) (lf 1108015258624950328) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 1135024762163740739) (lf 14295408773) (lf 14295408773)) (node (lf 98531217785703672605851654) (lf 819749696624312364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 7231790287708884205582) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 15637733541) (lf 1144013269854748688) (lf 15637733541) (lf 15637733541)) (node (lf 130306960662733) (lf 9150548926545760272430) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662515) (lf 9076861011850404134926) (lf 16443662515) (lf 16443662515)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 100066497314846) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864357) (lf 918834384642424860) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 96767426232328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 7674737338654227218470) (lf 2056435) (lf 2056435))) (node (node (lf 42333143965709) (lf 963877534721294388) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107741) (lf 1135017065582231582) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 108863463579718) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 9076861048134287851600) (lf 3375389) (lf 3375389))) (node (node (lf 1220745) (lf 2013495312) (lf 1220745) (lf 1220745)) (node (lf 44535120453641) (lf 9298113870836938735660) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 9076473702282449567758) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359055)) (node (node (lf 3154468875) (lf 112156629106704) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929432590) (lf 963869282075787316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028053) (lf 891794095985967124) (lf 139104933028053) (lf 139104933028053)) (lf 13086474256))) (node (node (node (lf 1105927) (lf 139648916504606) (lf 1105927) (lf 1105927)) (node (lf 65424767508519) (lf 116553870327836) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 85221546852364) (lf 778315) (lf 778315)) (node (lf 1148555360443547838) (lf 11811881016) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 43433863553039) (lf 954873085252239432) (lf 43433863553039) (lf 43433863553039)) (node (lf 2089151) (lf 116554675683358) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 129752774836280) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 10551816850382935736334) (lf 116553869934608) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 110514274869385) (lf 810743596881182766) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 9076545759876487626766) (lf 130307497500845) (lf 130307497500845)) (lf 3359067)) (node (node (lf 97318390243469) (lf 1135024762163740688) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223377) (lf 9298276005921082507318) (lf 6510223377) (lf 6510223377)) (node (lf 69827109511223) (lf 882802294054748182) (lf 69827109511223) (lf 69827109511223)) (lf 116553870237712))) (node (node (node (lf 13355835527) (lf 94564442988588) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136309) (lf 1144050653250650140) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 936826796073680910) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 1071965574777389126) (lf 3219847) (lf 3219847))) (node (node (lf 1225023080250851340) (lf 116561319460942) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 55531042086981) (lf 7895990184446622285868) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845)) (lf 3375413)) (node (node (lf 11611185285) (lf 1144008871808172048) (lf 11611185285) (lf 11611185285)) (node (lf 13758980235) (lf 7896125293534955274286) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 7305793436785970806798) (lf 131407344877742) (lf 131407344877742)) (lf 3309929)) (node (node (lf 11142328850567594819598) (lf 117653515780124) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 9150548943038434689100) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310421719) (lf 8707754997987748134934) (lf 140204310421719) (lf 140204310421719)) (lf 4496539676)))) (node (node (node (node (lf 1204363) (lf 136352529055772) (lf 1204363) (lf 1204363)) (node (lf 3557187603) (lf 1116988373152940060) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 1144031961552781398) (lf 48934106488855) (lf 48934106488855)) (node (lf 8120901689) (lf 96768164036646) (lf 8120901689) (lf 8120901689))) (node (node (lf 1646729) (lf 1116988373153112110) (lf 1646729) (lf 1646729)) (node (lf 1564843) (lf 1144009971319816222) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1130511269750145062) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 936856480538820676) (lf 3162383) (lf 3162383))) (node (node (lf 30238650327059) (lf 138551552344160) (lf 30238650327059) (lf 30238650327059)) (node (lf 1035945575462789314) (lf 9150485875051465343020) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 8559955861018387841038) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 11879620745) (lf 963870381587218448) (lf 11879620745) (lf 11879620745)) (node (lf 8707854109071898132676) (lf 1135002771931267118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329300533) (lf 7305649324896429572116) (lf 68727329300533) (lf 68727329300533)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 5235040286) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025196665124454420) (lf 109956397858844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348809) (lf 936833943771676680) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 8781541983078813581350) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 81000834017446539126980612) (lf 1144013272338382900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058221) (lf 963882476215304222) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 11812429912) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 9076897092324469669996) (lf 3490077) (lf 3490077))) (node (node (lf 253979) (lf 109955994845200) (lf 253979) (lf 253979)) (node (lf 48933703852101) (lf 9298122878036193493036) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 7674584203072756809742) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539279)) (node (node (lf 11611234443) (lf 116553870327824) (lf 11611234443) (lf 11611234443)) (node (lf 44535523155985) (lf 1135006070466150452) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461525) (lf 7305649325995941199894) (lf 139104664461525) (lf 139104664461525)) (lf 98966985670672))) (node (node (node (lf 4764803079) (lf 810742501865848876) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 138546787237916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 1130534357749841932) (lf 1827037) (lf 1827037)) (node (lf 8523849825) (lf 135251742343224) (lf 8523849825) (lf 8523849825))) (node (node (lf 81605370723245044522893318) (lf 1135017070347386952) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1564849) (lf 1117010363385823262) (lf 1564849) (lf 1564849)) (node (lf 7315693637) (lf 129752774836312) (lf 7315693637) (lf 7315693637)) (lf 3260711)) (node (node (lf 303139) (lf 138546786844688) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 7379517380278345973806) (lf 114912455598217) (lf 114912455598217)) (node (lf 1067481769849749676) (lf 936845489046421518) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539291)) (node (node (lf 6936768500368374268044) (lf 139646433230864) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712328) (lf 954873077803106376) (lf 1712328) (lf 1712328)) (node (lf 65427854778423) (lf 1044931880640380950) (lf 65427854778423) (lf 65427854778423)) (lf 10939531280))) (node (node (node (lf 7305658333200028598407) (lf 1116999921515298860) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516157) (lf 900814488306286622) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 747682760227078164) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 1062963873080770640) (lf 3293443) (lf 3293443))) (node (node (lf 82814444134824463330082835) (lf 136347495546947) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97926681115943859833552900) (lf 9371729710346070769708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 936823495189987336) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 1368103) (lf 954858784151683088) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9371864819434403758126) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 9076680867865308987406) (lf 909421) (lf 909421)) (lf 3375473)) (node (node (lf 131403519221927) (lf 139646432690204) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 9372062994310682837068) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 1044917583902081046) (lf 140204310192311) (lf 140204310192311)) (lf 98966985670684))))) (node (node (node (node (node (lf 155655) (lf 112163272884252) (lf 155655) (lf 155655)) (node (lf 131403384938639) (lf 954857684640038940) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 136347495694414) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147497) (lf 891809494249029668) (lf 8121147497) (lf 8121147497))) (node (node (lf 9740205138888510980100) (lf 1144008874291871788) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 516123) (lf 94564442800158) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 738675561106538518) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 130853695766616) (lf 3482023) (lf 3482023))) (node (node (lf 46731190509587) (lf 139651063988302) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412670172896167502018) (lf 7822230229749414133804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 96766418944012) (lf 7449927751) (lf 7449927751)) (lf 3309881)) (node (node (lf 10847144912192639614982) (lf 1144009971319816208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827885064449117683724) (lf 1144009971320078382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893033) (lf 8781541969884674048014) (lf 893033) (lf 893033)) (lf 3506547))) (node (node (node (lf 7158066364012550996100) (lf 139646432993308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 98961281417244) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 129752774959212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712122600) (lf 891803990382542886) (lf 16712122600) (lf 16712122600))) (node (node (lf 7453250302387237781643) (lf 1144009973803499566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056363) (lf 98962489376798) (lf 2056363) (lf 2056363)) (node (lf 6510288977) (lf 1130531060959739942) (lf 6510288977) (lf 6510288977)) (node (lf 3490065) (lf 936857580050448454) (lf 3490065) (lf 3490065))) (node (node (lf 12282159239) (lf 1135043458626453624) (lf 12282159239) (lf 12282159239)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7231799294908138962958) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 127555161342116) (lf 109956397858832) (lf 127555161342116) (lf 127555161342116)) (node (lf 44535523106831) (lf 819754093462863924) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104933028083) (lf 891809493175287828) (lf 139104933028083) (lf 139104933028083)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 10939531294) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675319574692) (lf 1144024264971190300) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12691900403601495457864) (lf 1098963530357309448) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1139548160517701820) (lf 8781587019075087368230) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 112159649513604) (lf 1116992774085738550) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228309023) (lf 116553870327838) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 130853696135278) (lf 1892515) (lf 1892515)) (lf 3473695)) (node (node (lf 51129237020685) (lf 138546786828304) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259970569) (lf 9298276000423524368428) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 7231871352502177021966) (lf 68726792233005) (lf 68726792233005)) (lf 3424599)) (node (node (lf 59926403915789) (lf 139646433083408) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 9150485880549023481910) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298276040563618382004) (lf 7674593214670058078230) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 109955995164688))) (node (node (node (lf 4765048839) (lf 918841537910636588) (lf 4765048839) (lf 4765048839)) (node (lf 135801968320663) (lf 117654187327516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1130494775464869902) (lf 1827027) (lf 1827027)) (node (lf 8389599329) (lf 1062957276011003972) (lf 8389599329) (lf 8389599329))) (node (node (lf 11678113926) (lf 963882483530252364) (lf 11678113926) (lf 11678113926)) (node (lf 614467) (lf 139646433230878) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1108015261108060268) (lf 15906709733) (lf 15906709733)) (lf 3391789)) (node (node (lf 1400995) (lf 900814488306286608) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747592) (lf 819750796135940142) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735119) (lf 882783596854050830) (lf 8523735119) (lf 8523735119)) (lf 3514795)) (node (node (lf 1433647) (lf 95660598870044) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1117004865827618892) (lf 14430150867) (lf 14430150867)) (node (lf 136905775538391) (lf 891795194289520662) (lf 136905775538391) (lf 136905775538391)) (lf 138549404860432)))) (node (node (node (node (lf 1106053) (lf 116553870237724) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 1135001672419213340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990909030104334484) (lf 1144052852273938510) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440164409) (lf 7674737337554715590692) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1188989885118226436) (lf 954858789453594670) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 94905178124558540946620442) (lf 810743593928343582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 747687708499165220) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 1108016362028974190) (lf 3178761) (lf 3178761))) (node (node (lf 12147925139) (lf 1135023667417153620) (lf 12147925139) (lf 12147925139)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 9076861010750892507148) (lf 6912794663) (lf 6912794663)) (lf 3473723)) (node (node (lf 15503646887) (lf 98962489376784) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301381) (lf 9298113871936450363438) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986913395) (lf 8781587005880947834894) (lf 7986913395) (lf 7986913395)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 107214061027358) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579221) (lf 1116991671687872540) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 698140414741495816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007731) (lf 8560172046994641551398) (lf 1007731) (lf 1007731))) (node (node (lf 15944059559941) (lf 98961281540148) (lf 15944059559941) (lf 15944059559941)) (node (lf 8389107765) (lf 963870381587218462) (lf 8389107765) (lf 8389107765)) (node (lf 827427) (lf 11812429880) (lf 827427) (lf 827427)) (node (lf 3195157) (lf 1044943972181147718) (lf 3195157) (lf 3195157))) (node (node (lf 1237141) (lf 1144052854756982908) (lf 1237141) (lf 1237141)) (node (lf 40136939708425) (lf 7896161321232462676012) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 8559964868217642598414) (lf 136904835899593) (lf 136904835899593)) (lf 3440973)) (node (node (lf 127555161325704) (lf 1135017065582231568) (lf 127555161325704) (lf 127555161325704)) (node (lf 100949364644900102929465414) (lf 918833286473154612) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664576181) (lf 1071953478270435348) (lf 139104664576181) (lf 139104664576181)) (lf 4496523280))) (node (node (node (lf 13221666949) (lf 138549404860446) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 1117004865827602460) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 738675560435449868) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 107763951239224) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 17043571204107) (lf 1144014371850010678) (lf 17043571204107) (lf 17043571204107)) (node (lf 8523341855) (lf 138546787237918) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 107762541953080) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 98959536406544) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57730333745161) (lf 810743595673223214) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307900154029) (lf 8560036925811680657422) (lf 130307900154029) (lf 130307900154029)) (lf 3227993)) (node (node (lf 11068532865973856059404) (lf 1144030862041055248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223433) (lf 9371909859828724056118) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 8781397859094644441110) (lf 2023543) (lf 2023543)) (lf 10939383824))) (node (node (node (lf 13355786375) (lf 963864884029186092) (lf 13355786375) (lf 13355786375)) (node (lf 1107986125593821334) (lf 138546787385372) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 882790748645785614) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 108863463030854) (lf 3162371) (lf 3162371))) (node (node (lf 44531361898505) (lf 1144026463994478659) (lf 44531361898505) (lf 44531361898505)) (node (lf 1728707) (lf 6641611587432091074604) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 792711608869699592) (lf 16443613413) (lf 16443613413)) (lf 3408175)) (node (node (lf 10773348923200854310916) (lf 94564442800144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181295691) (lf 7896107279136445759534) (lf 7181295691) (lf 7181295691)) (node (lf 140203773452463) (lf 1044913185855307790) (lf 140203773452463) (lf 140203773452463)) (lf 3178857)) (node (node (lf 11142112669538808283150) (lf 112155286552604) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 9150539935839179931724) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672183) (lf 7674737329858134196246) (lf 140204444672183) (lf 140204444672183)) (lf 139646432993296)))) (node (node (node (node (lf 1138823) (lf 6442999836) (lf 1138823) (lf 1138823)) (node (lf 1450157) (lf 954858784151683100) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 9372062998708729348180) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 882802295128490022) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1122437) (lf 95668451147822) (lf 1122437) (lf 1122437)) (node (lf 1548443) (lf 95663954444318) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 96768164585510) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217))) (node (node (lf 14295670933) (lf 1135024766928781398) (lf 14295670933) (lf 14295670933)) (node (lf 98531217821732469624815622) (lf 9297978762848117375020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 7305577264003856629774) (lf 15638257863) (lf 15638257863)) (lf 3178821)) (node (node (lf 11879637129) (lf 900819985864507408) (lf 11879637129) (lf 11879637129)) (node (lf 130306155323533) (lf 9298122879135705120814) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 9076870019049658892302) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 109962102112286) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864341) (lf 100060793061404) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 85221278416904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 891803991590617126) (lf 2056427) (lf 2056427))) (node (node (lf 42334217707533) (lf 1116991671687995444) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548469) (lf 1144024264971190302) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 138001998282822) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 1108015258624950360) (lf 3391773) (lf 3391773))) (node (node (lf 10067542152) (lf 94560953008144) (lf 10067542152) (lf 10067542152)) (node (lf 57730333745223) (lf 9371900847131911159852) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 792723703900438542) (lf 16040960235) (lf 16040960235)) (lf 3408207)) (node (node (lf 7181033515) (lf 1117004865827602448) (lf 7181033515) (lf 7181033515)) (node (lf 1712209) (lf 1144013269854961716) (lf 1712209) (lf 1712209)) (node (lf 139104933028021) (lf 9076861015148939018260) (lf 139104933028021) (lf 139104933028021)) (lf 94568939094032))) (node (node (node (lf 1006706695) (lf 139646432993310) (lf 1006706695) (lf 1006706695)) (node (lf 65424767508503) (lf 117653516173340) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007711) (lf 936833944040112140) (lf 1007711) (lf 1007711)) (node (lf 1148555359906676926) (lf 127555160834104) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 43433863667727) (lf 963880284506996808) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292335) (lf 1117009263874179102) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1062957274601717828) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 10551960965571011592206) (lf 117653515780112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035271) (lf 9150395804158429397038) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 96766553161742) (lf 139104127393965) (lf 139104127393965)) (lf 3391835)) (node (node (lf 130304007577765) (lf 1144031961552699408) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027423944) (lf 9372062982216054931510) (lf 14027423944) (lf 14027423944)) (node (lf 66528440279095) (lf 891809493309505558) (lf 66528440279095) (lf 66528440279095)) (lf 116561319460880))) (node (node (node (lf 11208417415) (lf 107213927219244) (lf 11208417415) (lf 11208417415)) (node (lf 1405189058262908980) (lf 1144052852273938460) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510321749) (lf 85221681332238) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 1107994371796418630) (lf 3227907) (lf 3227907))) (node (node (lf 1225023080250851336) (lf 117653516173379) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97926090784102505085681668) (lf 783720899605282860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 882780299661443080) (lf 16443547813) (lf 16443547813)) (lf 3391797)) (node (node (lf 12148056197) (lf 810743593928343568) (lf 12148056197) (lf 12148056197)) (node (lf 1053954476615417994) (lf 918829987938271278) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663150) (lf 882783598196326414) (lf 139654017663150) (lf 139654017663150)) (lf 3342697)) (node (node (lf 97318524510375) (lf 6442696732) (lf 97318524510375) (lf 97318524510375)) (node (lf 64327403610181) (lf 9371909871923351961676) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421687) (lf 8781541974282720559126) (lf 140204310421687) (lf 140204310421687)) (lf 13086474268)))) (node (node (node (node (lf 1335435) (lf 138549404860444) (lf 1335435) (lf 1335435)) (node (lf 3691405331) (lf 1135002771930857500) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 9372081014206750490710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 1044931881714122790) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1006739467) (lf 1116999921649516590) (lf 1006739467) (lf 1006739467)) (node (lf 1564827) (lf 918833285130780702) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 891803996086911014) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 8560226106682844512324) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 139648916504672) (lf 47832447049751) (lf 47832447049751)) (node (lf 963880284776317062) (lf 9298059827641410191404) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 6051207674188580175886) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 15637815461) (lf 100062001020944) (lf 15637815461) (lf 15637815461)) (node (lf 8117504253868195217548) (lf 1144009971320225838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329169461) (lf 792724803814735892) (lf 68727329169461) (lf 68727329169461)) (lf 3441021))) (node (node (node (lf 9463472261) (lf 116553870237726) (lf 9463472261) (lf 9463472261)) (node (lf 134702322573477) (lf 954873077803057180) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526963769431) (lf 85221278679048) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664527069) (lf 9002902911963730853926) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 81000834017453136196747268) (lf 1144013269854871604) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16980091061) (lf 112156629106718) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 16845766744) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 221203) (lf 5234720784) (lf 221203) (lf 221203)) (node (lf 57729796874309) (lf 9371909854331165917228) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 738668410120208398) (lf 1941613) (lf 1941613)) (lf 3424597)) (node (node (lf 15772000427) (lf 117653516173328) (lf 15772000427) (lf 15772000427)) (node (lf 44535523123217) (lf 1144013269855109172) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664461493) (lf 792724803948953622) (lf 139104664461493) (lf 139104664461493)) (lf 107214463729680))) (node (node (node (lf 2617368583) (lf 819749701120606252) (lf 2617368583) (lf 2617368583)) (node (lf 93696104703966975552176150) (lf 116554675683356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 1107970729880502284) (lf 1810643) (lf 1810643)) (node (lf 1040505) (lf 891820490170613828) (lf 1040505) (lf 1040505))) (node (node (lf 95667109314694) (lf 1144024269602144328) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548465) (lf 1135024762163740702) (lf 1548465) (lf 1548465)) (node (lf 7315693605) (lf 1062977065811017832) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 319523) (lf 139646432690192) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 7527091332868290822190) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930401964) (lf 96766553423886) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3318163)) (node (node (lf 8707709976289488486564) (lf 1135043453861691408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027423944) (lf 1135017065582428232) (lf 14027423944) (lf 14027423944)) (node (lf 113039213253971786519461942) (lf 1062946279149895702) (lf 113039213253971786519461942) (lf 113039213253971786519461942)) (lf 6442999824))) (node (node (node (lf 1122313) (lf 1135001672419213347) (lf 1122313) (lf 1122313)) (node (lf 499755) (lf 918828887084204062) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 96767426330644) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 1071971072335528016) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 136352529055822) (lf 12013707411) (lf 12013707411)) (node (lf 117111747322053) (lf 6715425585324827770924) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 9076861008551869251592) (lf 7986815079) (lf 7986815079)) (lf 3506487)) (node (node (lf 30239724199943) (lf 963865983540641808) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928820162573) (lf 963865983540903982) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976913) (lf 7674737325460087685134) (lf 7449976913) (lf 7449976913)) (lf 3457393)) (node (node (lf 105015240155279) (lf 783720896249823260) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762089264516544363790356) (lf 9372081008709192351820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372063017957968363702) (lf 9076861016248450646038) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 100066497314844))))) (node (node (node (node (node (lf 286727) (lf 10939383836) (lf 286727) (lf 286727)) (node (lf 7010555477762724118670) (lf 963864884028997660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510330671253) (lf 138546787385422) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147481) (lf 936845490522816548) (lf 8121147481) (lf 8121147481))) (node (node (lf 9740205138888510980100) (lf 1144008871808360492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1007679) (lf 1116987273641295902) (lf 1007679) (lf 1007679)) (node (lf 8389369885) (lf 96767426347030) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 135251742343256) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 963886874261880899) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412634141899923931268) (lf 7896017206044386557996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 936845488912203788) (lf 7449927719) (lf 7449927719)) (lf 3359035)) (node (node (lf 12282355879) (lf 900818886352863248) (lf 12282355879) (lf 12282355879)) (node (lf 100344827939109294114947084) (lf 7896161322331974303790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893009) (lf 9076689875064563744782) (lf 893009) (lf 893009)) (lf 3277173))) (node (node (node (lf 1089541) (lf 139651063988252) (lf 1089541) (lf 1089541)) (node (lf 16308953267) (lf 954862082686615580) (lf 16308953267) (lf 16308953267)) (node (lf 122609976533143) (lf 698134917183275016) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712106216) (lf 936839987327336486) (lf 16712106216) (lf 16712106216))) (node (node (lf 1155085) (lf 1144009971319988270) (lf 1155085) (lf 1155085)) (node (lf 9224227824150015983770) (lf 1116991671687872542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 1062940781927301158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522833) (lf 8560226107782356140102) (lf 3522833) (lf 3522833))) (node (node (lf 14429642887) (lf 1144050655733727352) (lf 14429642887) (lf 14429642887)) (node (lf 44535120453701) (lf 9371864818334892130348) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004680) (lf 7305586271203111387150) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293511)) (node (node (lf 1044931881714614408) (lf 954873077803057168) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 61028331806735) (lf 7896026217641687826484) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641320661) (lf 936845489449074708) (lf 136905641320661) (lf 136905641320661)) (lf 3211649))) (node (node (node (lf 11074117765) (lf 136350381572126) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319574676) (lf 954875276826345500) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12691900407449987498056) (lf 1107970729612066824) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9335178535360133824700) (lf 9002947947960004640806) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 112161729912970) (lf 1116992771199623222) (lf 112161729912970) (lf 112161729912970)) (node (lf 8523341879) (lf 117653516173342) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 134152231018612) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 10478020865789331144716) (lf 139646432673808) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57730333810761) (lf 9372062976718496792620) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824868412175078228012) (lf 7305658328797149446158) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490135)) (node (node (lf 11068316684945203691532) (lf 116554675683344) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6510223437) (lf 954863182198456374) (lf 6510223437) (lf 6510223437)) (node (lf 9150688575524852891828) (lf 747680007421476886) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 109964249595920))) (node (node (node (lf 9597689991) (lf 94568939372588) (lf 9597689991) (lf 9597689991)) (node (lf 855784546461073558) (lf 1135024762163740700) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827019) (lf 96767426281486) (lf 1827019) (lf 1827019)) (node (lf 1024097) (lf 1071964475265761348) (lf 1024097) (lf 1024097))) (node (node (lf 95667109314694) (lf 112163273048140) (lf 95667109314694) (lf 95667109314694)) (node (lf 680003) (lf 1135043453861691422) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1108015258960576620) (lf 16443580645) (lf 16443580645)) (lf 3457325)) (node (node (lf 1466531) (lf 94563234840592) (lf 1466531) (lf 1466531)) (node (lf 1044949476249731208) (lf 9150404811357684154414) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 891790796243009550) (lf 8523735087) (lf 8523735087)) (lf 3162467)) (node (node (lf 25841409253391) (lf 98959536406556) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 1144026463994495052) (lf 16309199059) (lf 16309199059)) (node (lf 136905775538359) (lf 82469278122006) (lf 136905775538359) (lf 136905775538359)) (lf 138546787147792)))) (node (node (node (node (lf 1138821) (lf 116561319460892) (lf 1138821) (lf 1138821)) (node (lf 11879702701) (lf 1144008871808172060) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364884) (lf 1117009263874277460) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131113) (lf 891802892078989348) (lf 8121131113) (lf 8121131113))) (node (node (lf 1122439) (lf 954870335063883822) (lf 1122439) (lf 1122439)) (node (lf 1564861) (lf 95662746484766) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 96768030367780) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 936857579513495608) (lf 3211529) (lf 3211529))) (node (node (lf 14295408787) (lf 1144030862041055299) (lf 14295408787) (lf 14295408787)) (node (lf 47834058006599) (lf 9371756731943835041836) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118569510) (lf 6124985643284297842702) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3506491)) (node (node (lf 8486322024707295297670) (lf 1116991671687872528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 9371900848231422787630) (lf 130306155323589) (lf 130306155323589)) (node (lf 111830139851395719213236274) (lf 9076734911060837531662) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3277175))) (node (node (node (lf 4630585349) (lf 98966985670686) (lf 4630585349) (lf 4630585349)) (node (lf 29140480991253) (lf 1135006070465789980) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 738675560167014408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072827) (lf 8707745999584586399782) (lf 2072827) (lf 2072827))) (node (node (lf 24740152582149) (lf 107214463942708) (lf 24740152582149) (lf 24740152582149)) (node (lf 4094009373) (lf 100062001020958) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 107763951951940) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 9076861042636729712710) (lf 3277077) (lf 3277077))) (node (node (lf 10134659209) (lf 1144052852273938499) (lf 10134659209) (lf 10134659209)) (node (lf 48933703852103) (lf 954857685445673004) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712016101) (lf 8707538820807587446798) (lf 16712016101) (lf 16712016101)) (lf 3457357)) (node (node (lf 1400875) (lf 112155421147152) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9150503893848021368884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706483601589) (lf 1107982275289464852) (lf 134706483601589) (lf 134706483601589)) (lf 13086457872))) (node (node (node (lf 13221798021) (lf 138546787147806) (lf 13221798021) (lf 13221798021)) (node (lf 65425170178103) (lf 1135019264605519900) (lf 65425170178103) (lf 65425170178103)) (node (lf 1007709) (lf 747682759690207244) (lf 1007709) (lf 1007709)) (node (lf 1148555360443678942) (lf 108863462883384) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 25840603766799) (lf 109962102161480) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564855) (lf 139646433083422) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 10402594872) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 34636696838159) (lf 109955994861584) (lf 34636696838159) (lf 34636696838159)) (node (lf 114912455614661) (lf 7822230230848925761582) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 8707610878401625505806) (lf 139104127590605) (lf 139104127590605)) (lf 3277145)) (node (node (lf 11068532865973856010252) (lf 117654187327504) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750363153) (lf 1135007169977778230) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528440377399) (lf 9002758787979561713686) (lf 66528440377399) (lf 66528440377399)) (lf 13086867472))) (node (node (node (lf 10134610055) (lf 94564442800163) (lf 10134610055) (lf 10134610055)) (node (lf 1107989974220062870) (lf 139646433230876) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 936826793187565582) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 1044943977013116998) (lf 3187075) (lf 3187075))) (node (node (lf 44531361882121) (lf 1144026468625399884) (lf 44531361882121) (lf 44531361882121)) (node (lf 1613893) (lf 6715398563727063498796) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 936845488643768328) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 10773348927598900822020) (lf 1116987273641295888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302214667) (lf 9298059828740921819182) (lf 5302214667) (lf 5302214667)) (node (lf 139654017663206) (lf 1098956382189060110) (lf 139654017663206) (lf 139654017663206)) (lf 3211625)) (node (node (lf 11142328842320922066958) (lf 5234737180) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1744981) (lf 9371900864724097204300) (lf 1744981) (lf 1744981)) (node (lf 136905775440087) (lf 891795195497594902) (lf 136905775440087) (lf 136905775440087)) (lf 139651063988240)))) (node (node (node (node (lf 1335431) (lf 136350381572124) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 963865983540641820) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 9372081013107238862932) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121032793) (lf 891809494383247398) (lf 8121032793) (lf 8121032793))) (node (node (lf 13490004101) (lf 95663954616366) (lf 13490004101) (lf 13490004101)) (node (lf 2056381) (lf 1116988373152940062) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 138000521805862) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 891820484265033796) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 1144031961552699459) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 98531217821735768159698950) (lf 7822320301741961707564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 7674512145478718750734) (lf 15638257831) (lf 15638257831)) (lf 3195205)) (node (node (lf 15637815463) (lf 918834384642424848) (lf 15637815463) (lf 15637815463)) (node (lf 130306960629957) (lf 9371909855430677545006) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 6124994653782087483412) (lf 2007157) (lf 2007157)) (lf 3375485))) (node (node (node (lf 2483200005) (lf 109964249595934) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337380) (lf 100062001020956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 882790748243132424) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 8560181054193896308774) (lf 2072701) (lf 2072701))) (node (node (lf 42334217805837) (lf 1135006073083625524) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548461) (lf 112155421147166) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 114361021718608) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 9076861061328427384936) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 95660598853648) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 963864884700430380) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 7231862345302922264590) (lf 15906726059) (lf 15906726059)) (lf 3440975)) (node (node (lf 90068884478223274941366282) (lf 1135019264605519888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412365) (lf 9298113875234985246772) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641205973) (lf 6125057705276382412822) (lf 136905641205973) (lf 136905641205973)) (lf 95668450738192))) (node (node (node (lf 1543577607) (lf 139651063988254) (lf 1543577607) (lf 1543577607)) (node (lf 30239992635415) (lf 6443089948) (lf 30239992635415) (lf 30239992635415)) (node (lf 680011) (lf 1062934733606715404) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 129754184122424) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 81604190059559036492267526) (lf 1117002671837872200) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 17114325175) (lf 1135023662652096542) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1062958374113345606) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 10551960982613777399830) (lf 6442696720) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614601) (lf 9297969756748374245422) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598604) (lf 882802293517877262) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473755)) (node (node (lf 130304007577741) (lf 136347495694352) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027423944) (lf 7822338331533634011208) (lf 14027423944) (lf 14027423944)) (node (lf 66528440148023) (lf 936845489583292438) (lf 66528440148023) (lf 66528440148023)) (lf 117653516083216))) (node (node (node (lf 13355901063) (lf 1116987276527599660) (lf 13355901063) (lf 13355901063)) (node (lf 171531867463734) (lf 783720896249823262) (lf 171531867463734) (lf 171531867463734)) (node (lf 6510321741) (lf 1062934733740933134) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 114361021169744) (lf 3252619) (lf 3252619))) (node (node (lf 1225023080250834952) (lf 117660831105102) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97926681079912863791333380) (lf 9150368781461153497132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 7674737322161552801800) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 99517413499013) (lf 819750793317302288) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 9150503890549486485550) (lf 1679437) (lf 1679437)) (node (lf 139654017630382) (lf 8560172033800502018062) (lf 139654017630382) (lf 139654017630382)) (lf 3244397)) (node (node (lf 97318524510351) (lf 136347495153692) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 1144026463994642508) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 9076689879462610255894) (lf 140204310323415) (lf 140204310323415)) (lf 94568939094044)))) (node (node (node (node (lf 1597579) (lf 138546787147804) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 1144009971319816220) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 1144050653250650208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554793) (lf 1062946280223637542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5033287691) (lf 1135002774548742190) (lf 5033287691) (lf 5033287691)) (node (lf 1466539) (lf 98961281417246) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 1130512369261789222) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 1044942872669519940) (lf 3375377) (lf 3375377))) (node (node (lf 10256777031044682629126) (lf 139651063988320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1035937878814244998) (lf 7822338316140471222316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 6124994650483552600078) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 15637717129) (lf 1135007169977434128) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898132620) (lf 9298276001523035996206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 112434676557187077582389332) (lf 7305658332095684329492) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 116561319460894) (lf 10000343173) (lf 10000343173)) (node (lf 134702859460773) (lf 963880277192015900) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287332425) (lf 1044920334828765192) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548161054703836) (lf 936839987864404006) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 112711552835723) (lf 100060793167926) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980091053) (lf 1117004865827602462) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 127555161251944) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 1269907) (lf 116553869918224) (lf 1269907) (lf 1269907)) (node (lf 44535120437257) (lf 1116987273641721900) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501029) (lf 8560027918612425900046) (lf 8389501029) (lf 8389501029)) (lf 3539285)) (node (node (lf 15772016811) (lf 6443089936) (lf 15772016811) (lf 15772016811)) (node (lf 6510223439) (lf 9298276004821570879540) (lf 6510223439) (lf 6510223439)) (node (lf 139104664330421) (lf 747680005273993238) (lf 139104664330421) (lf 139104664330421)) (lf 100066497314832))) (node (node (node (lf 4764852231) (lf 900814494413422636) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730988573316399126) (lf 1117009263874179100) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 698139315632504846) (lf 1810635) (lf 1810635)) (node (lf 8523817057) (lf 936856486444400708) (lf 8523817057) (lf 8523817057))) (node (node (lf 9597698182) (lf 112161125417036) (lf 9597698182) (lf 9597698182)) (node (lf 12752224432) (lf 1144031961552699422) (lf 12752224432) (lf 12752224432)) (node (lf 7852564549) (lf 1071986464089030764) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 352291) (lf 783720896249823248) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 819750794927980590) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 1044931880103510030) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3375457)) (node (node (lf 8707655931444491223180) (lf 1144050653250650128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1144024264971386952) (lf 1728595) (lf 1728595)) (node (lf 113038991888536552793096246) (lf 1071953478404653078) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 13087014928))) (node (node (node (lf 40133315338247) (lf 1135001675037114412) (lf 40133315338247) (lf 40133315338247)) (node (lf 1007677) (lf 94563234840606) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 138000521658388) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 1098992670099800144) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 138549404860494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 7379508371979579588652) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 792711609138135052) (lf 7047274567) (lf 7047274567)) (lf 3178809)) (node (node (lf 56628540203047) (lf 95663954444304) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 95663954706478) (lf 59928551661581) (lf 59928551661581)) (node (lf 909417) (lf 891790797451083790) (lf 909417) (lf 909417)) (lf 3482023)) (node (node (lf 131403519221903) (lf 810742494416699420) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632852) (lf 1135023662652096590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150697582724241866934) (lf 7305658340891777351716) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 100060054863900))))))
set_option maxRecDepth 524288 in
private def p21464 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1413d805700b61e9c0a586b30d161d0421184470cd61d343c687a88f4f0de416282c7050609ec077807f00ae016c02a8009000600044fd8ab50d161b8c33587a70ce63b7e34b8717017a0bdc27181c8956b114c55a45db9dea3b7a287c28108a6115c1bc836d02d6176c26f84db00fe113416282c705820a1c13d80ef00ae016402d80550a1e18ec3cb868b0df21ccc12e83b30b9a1584773450f86f205ac03f850f08913b1631786448893002400084491dde0bd23a1c7950e2d176e03f805700b2016c004800105ee1c5c339874b0bb6111a287c16b058e143c33987a70cd5176e3a185db0bb21d9a287c3f707ea0de422982c1050203bc03f805700b2016c02a800900021a5c38b82f709b63c1c34586f90e6609741d985cd0a1d3aa63af8df98f461d025ecc23b1d8a1d0255ac7330e823bfc2b083b28b470b142d184a113e5211e35a87608f070ecc3bdc6850e711b963cd86e48ed70a1c13d807f00ae016c39987370d161a0c3cb87450c76108c1fa8ef28e87097442384228b3f1a0c3a2450f8ac2194455a416b86da0de422b8453089a0da416282c3058e0b04142828304f603bc03f80a700ae016c02a8009000600043348ee90d161acc37186f30cce05ac2cf824f0e86143c1fa82f51de61c5c38c84230ce619dc3a287010d321a0c13c80bd0e6e08cc1d9857b03911d0e177807f00ae016c02a844b029604041fb8ef308461d1434187370766158477b86310caa116c23283a1081a2ae2287c2ef13f61d0c31882ef05820a1c140805700b2016c02a80530ca619542b0851907661cd439b86810d061e0c3a2876b0b1e108c3bd83d917b2161426d850f0ecd2f667548df90f0f0bac21583228ef73bd453885eb14cd167e140807f00ae016400480010ef60fd426f82f51de61c6c33c87870b3e12bc2ec8f0104ba211e3a387650df91dee177828104f601fc02b805900b601540048007000a000478182c5058e0a1413d814b13f6168c3a1c45b074227b22d1c63105820a0432986550b9a158412e83b30df61e4439b416b889a3ba434586670dc61acc03f845308ae0de41b68669050a0a0c140827b00ae01640048003000214f40b583f509be0bd477987190e3619dc33c86990f0e167c2d184af0bb23c043a386870dfa097411a82330296072405e416b9dd21a2c33386f30d6601fc077845308ae0de433482ef058a0b1c1608287050a0a0413d805700b60154004800500023c14318877b049e05ac08083f705ea3bcc38d84230cf21d14357868302121cdc22583b30ac2195422d8465081a2b5c55c8555150105ae1b6837908ae114c22680ef00fe015c02d80550012000c000814b108e10dc21182f50e861d1438b87190d021a0c33986770f061cdc38086990b1e0ecc13c80bd0ac608ec0b58766908f0de44f689f30c62128432986550bd617cc2fb853515ce212c423854f09a11dee07783790d661b8c379853d0ef60a0413d807f00b6015403e8009000e00140008bd905ea1c6438d871d0cee19e433e86990d5e1b4477e8f078de61b8c3598379089a0a14141828104f6000c000814b047202f477d81c897b314f41bc844d05de0a14141828104f60024001800107ee10dc0a582391df6072405e86990cee1c6417b84d70b1615845ec4f0584f6016c02a89fb08963b8c5614f0387ee0bd438d871d0cf219f435786d11dfb042c08482370896138c0b64ee981de1134229845706f219a402b805b00aa1be439987410766158477486850d72199c77f8efc9e0301fc02b805b07ea137c77987670bb2108a77fc45708a60b1416182c10c62194432a85cd0942108c56e8a930572084c16f4efd858a0b1c142827b00fe015c02d8ab5049e108c77983f7029627ea55ac2c5058e0a0403f805700b209742e68ab49df70024003800109c60bdc0b78ef98e3a1d743684ee980fe0de4077845308ae0db4334805500b61ccc1d985630ac21e043a0836905de0b1416182c705820a1c141828104f6029c02b807d0dce3ba412784231de60fd42c7876709c62f6426d81c90cce3bdc318865508b612841d08aba9def3b7c5618ef5891a0e8276fcba31692084c15b8ede97b30b04141827b0a7a199c0e48bd90c6219542508add1506155455d4bd99dc60f645fd8bd90a620d9a779c00900020bd4778c4451ddf1c5c776c7950e953bae142828104f608ec0a586f70f221ada3b3c009000e000417b84b30ece1c52774c0ef08a6015402d873307661be4140805700b209742e686690ac20b1416382c100fe3b9e3288ab5956a2ba4772c5310c49194631886509dc72bac2aa8a8a9dc3002400084d705ee149c353c7170f2a1dba344c14101bd112e0588ec301e6112c22686a70d120eba762c7a30de51e7e762879e8efb1a143be473b82ca059c15346898d121cea76fc1b903c13b7634286a301e51ad63cd86b48d4b1a1c3524edb82e20aec0ed46f58f361bd276cc7c70f86009276bc54103993b5609c848702953b1e2258ec69da7269406a894e9da313cc1844ecf8d9615de3c986d48aeb15d425f857681c7038c00a80e48ddf1dfc37746eb8f461baa766c3e5081d1e663cd87989d971e8c35f46c78eca1b1a764c29104d13b1e22683b08ecf1e4c3b34ec58d0e1aea761c13901620534760c0f31d7f1ad43cd86a09d7b3af459280b312dd3af605880b71369) (ReplayFast.packedGroup 6 0xa046b6868b1a35151e1278d950a8e35c22c9c7790e9d08a62c982288b47014c3428415085610942d180b30bb611c405186f28bb731fc65e86af1981168e02986850bb61a1c23885a30147028c06f46878d0e32f2379cd5d1a22357c357c3f709ae0024002800105f21c5c38d86730cf21d2c3578445021218746d145a38b4635722edcda91caa3a0c74483f70c1a3bca2eacd2903f237122e9c2eb063d0bfe6ea82eb05fd112e0ce8dfe850307e40c881971a7d000e001807f01de175405982130896174c16882810bb5174e02b805900b6014c7358dd71c320bac2918323025a10542158da71cee3a041fb85d31de5176e02d805900ae0154109807d0cd60ae437b85db0de637546908355040a376c2bf8dde8de71bcc37bcb190cb62c72379c2ef00b2016c03e80530bb6062437985311dca1e1c1b146f38cc21afe5a086998cc62cfa345c2311df51a1e1278cca8d0b1a24633444b84260b44140805500b6015c10982d105de016403e8053089632e46ad8e6b1bae3864728820505d6148c191831f084e10ac73b83671d02195c298860d168d1a0e243847b1681158e24b849d1651112e029805b00b2015c02a82130cd60a5c15c844b1baa36f46908dd105d6148c1028563063d112e22583da8c0f006c095444b85a20bbc02b805900b6015403e8053089606243418d591c9e0d8c73686070c3614c45a3468385d60c8c213842b0ca63b945a18b470cca2d22335c2130b9f0b4416f427b84f61afa001c00301de19ac2e74681875e19de3bd86c48b9f175416880ef00fe084c2e783770cee015402d805705de016403e805304260b441ec8cb91ab639ac6eb8e1905d6148c1918427040a10ac72883671cee3a0432b85310c1a29ca2e7c0ef04261754168807f0b9e19de1408a008bab000c077807f016202d42ea866b80aa016c02b866b0276127c0a986c50d0a1ce43308a570aca0eca335c66113e91756168805700b601542e78a4513d6290409d8153092e1b0c36286830d0a1d1439c8a3b0c620ebc1d984570ac2195432884a10b9a108c51f45cf80fa016c02c805300aa015c10985db03120b442ea86071a42356c6ac82eb06aa173a303c2d1049a037c00d801f040a0f7c2508323025637522edc44b1c31175653782df0572199c53a45cf864635746af842b0b47093c6b145639bbe0d546ec8ddb0a8f187411d444b83560d5470b43df8c621952127c60909fa3b82001c0ef00fe015c02c805b00aa01f40298003049d0da60fc8d2485ff37546de8523063d0b1e0b1818e849f0b1c16282c30582093c2238a76849f0b1c16282c10a8e02cc10982c1049e0a041628213058229f453d82ff05fa0c041b48a81025a0f7c224c2b505bd0f7e4148a7902f2041c0d683591b4d093e72e82eb049d0da66eb834f1ba90b1e05880b5058a0b0c16389fb13ca0b14160824d0fea27ac4f68213049e0da46ad834f1ab10da631880df00360da47358dd71c3204ac102842b0942195a1b4c38f06b20d3c0d58e6f1ce208142bc8e72849f397470a8dd31c9a148c1278323085639a2142c73304f71e8c3af4113821e044c01240038006112c16282c3151e0b141b4400380aa016c077800308960b14161856301660a1454a8a77042a09ea142c2c50582084c224827b85de0b141608287050a09ec249847b075e1ccc39a868b0d021acc3af87550296129c22c810107ee0f7c16f82b714fa2a042bdc4890819158e16282c3058227942a3c2130502278a225c0b10895143e175832288970b1416189f513ca0b1416082130cce112a001c003058a0b0c2878a8f06d30b041b48a7e8a1f02c400182c513dd112e16f82b913f102f60b18523031d000e13d80ef00b6015400180bd08960b141608449950a111e15b821505bd110e38b87950e010da61098281856e0b7a12ec6190b1502f600182c513e9000e333845300aa03bc02d844d0006129c3af868b0e660ecc3a08379014e02f211dc4fb1dc102f62b0827b00b6015405e844b06d20b14163805700b63bfc56182ef05860b1c2ed82c5058e3b8a05ec05700b60b141638eff13f5000e05e8663000507263d1873282d716442e04003817a186c05e816b06da0de422b8453089a0a04077807f0392000c142828104f6015c02c805b00120004303825d0df21bf434586870d661d1c0a5842307ee0bd4777844284733bb435641c980ae016402d805509b6072412e86fb0d061cdc2bd83b28393173c2ea8766800702f40b5837908ae114c1b482ef058a0b0c1638283050209ec077807f014e015c02c805b00aa181c12e86f90dfa1a2c34386e30de61d1c00184230ce6168c3a5844307ea0fdc11c8efb03922fdc77185da80070a0c13d80090006000476f40bd8a1e093c03f837902d611241fa83f706da115c229844d01de002400380030002111c11d84db0a820bdc38b87190e3a19cc33b867d0e021a643688279017a05b4775423b80fe11241fa83f7050e0a0413d805700b6015431d876b0f2e1e741d9868b0d06158c3a087810dee108c2c7823a888f09ec140836d02d6143c12785470cd508ee22387670ea2138c33e823b0e0a09e22a3c07f06f211241fa83f708ae114c02b805b0012000426d82f70e2e1c6433986770e021d2c3bb8279088e151c21181c517b119ae287824f00fe0de40b5844907ee115c229844d058e)) (q (ReplayFast.packedGroup 6 0x10542158d630c1204b40848d10800f148c175805500a6038c05186850ba60c8c102834f084e10940038e67196211c437b87191cc50e2e3bc8702800f014c29182eb0646038c1018205025210ac213841500a61bdc001807f00aa04b42d184610cae0e2c0038e591d0a36b4746860b02110e2e6d48e551d063a243068108800f135c27d80071ca63a1c30585270eda19bc3c5864b0bc1001e003860903bf18943258bd4800f396c3438dae80070934077807f00ae016402d805500a6001c000800303be0e2c6f68d271bd637546e181f902c6063c25a84bf09f2148428b81911bee37c46dd8de509b2182c293876f0ce61b340b681c1038a16bc6f9438b849a015c02c805500a60e2c6eb8dc50baa02f21c5c24d00ae016402983691b820d3c2e9851b1b9a1d046e5805900ae014c37b85791b910da602b805500a6148c05e873506d2374a0efc24d01de01fc02c805b00aa014c1c581df1afa39ac71981f902c6063c28e8517032204b47558ea71c1a3a3c6d883d51d49077e1c5805900b601540ef8d4701c6016402d838b03be385c00183931c511c061748161009e00921c9c05900b601546a381ff1c760e4c71c85791c6e08f61ac83da8473016402d80551a8e07dc0fe820f00b2016c7128c9f193a01fc03e8e370352187427b8179045608e41fc8e3d047a08fc15341df8716000c126807f00b6015402980070002058c0ef818f096a12fc27c85210a2e038c6b98d591b0e36040c88d391ace136430585270ede19cc366816d038207146c185af871e156a0efc38b00b601540ef8d5900aa016c0fd8d850b43016c02a812d1a2a359c6bf807f00b601540cb81911b0234e41eac23107a9077e0fc82050402077a085c10b0b421c022c6c38f0a750f56003800109f6187426c873883bf016c1c58e4f025a36940018e5d05d239cc65a8163049a01fc053805301be028c007801b025616341ac84e90a2e0f541838309071e0f9420781931ce214ec70281df09a208c40e285af15fd163602d8e6f0af239c41c9c38f07b10e36238838d07b10e2e001824d01de016402a8053072602f41c580e31a910e2e12680bd01c635146328c6306eb0d3c18ec2eb0ba60c7425a84bf084e10941ea847107160dd4007830687ab0e341ea43938b1a000c077807f00b2015409683931c5638646a48da11c4e38fc0ff8e4519463284175824d00a6037c051800f003604ac20a84270856109472484710c1a101620283971c8615e472083510de50e5e2778397061510161f78405047208d4723439380b20154029871d072635141a7805900aa014c37b85d31a9a146c6a885791a9e1d061c783d687270bac126805303fe037c05186f70d12003c00d812b084e10941c9834f0ba612d4183838f071a11c46558ca50af232a21c9ce31193638b42388579072638ba38ec2eb1c2a32546a08c97069e037c05185d3063a003c25a8427084a0c1c184848908e11ab61a78d768b1b000c077807f00aa01f40038001025a1c742c68d5b1a2e36246b481fb032e06446c68d8b1a76187427d87408b1b014c29181f91cbe369c73b858d1cf219f61a885d28473001400082388b431e54356458d83f2081473e8e510a4614940d684f7009e187465b8cb905d6014c19180a3082a109c21584251d0211c42bc8e7b072e0c2c1f78405088a39fc3a8823509aa16342d0867d0f111c7602985230006015438e81f9032e1d1439a8d768e8b148c03f80030e3a06440fc81fb025a0154281c2eb00a6001c00085d306460d3c2158d131aea35e46b28d371af6140c30e874189b208c439cc52702de1cde38d876e8e3b014c29180550e3a355c39ac34f0ba51cce27b804f060d1c76029852305d6015410286850dee028c2e98323069e109c2128cb11cce398c23887198af239941c9c39307b11c163ae871c8dfb016402b805301de371437b8dc90c3a0bac03f83f70212151c20a8dcd0df3146c191400380060934077805700b2016c02986f90dfa37b405e8dc48dfb03bc03f805900b6014c09686fd1cd638cc7478ea502c6063c28e851703223aac3828ea68dfb03bc03f805900aa014c05e8d491c7e368471380dd003604ac20a842b0212183472446f98006093403f805700b2016c02986f90dfa37546e18163031e148428e8517032237dc6fa8df11b761c646f246fd849a000c37c805700b2015402980bd01c6347a37cc12d0df2038c37e410987ee001400081088473042c11c84448e371e5436647198c161aba382c61d0a8e1abc1fb8d9a8dfb01fc02c805b00aa014c6a38d7f1a2a359c0b1818f07ee147428b8d850a8e360237cc053017a0bac03f805900aa014c00480010dee038c6a58d0f1a8635341fb84d70c3a151c17c8d510e2e146c33983230e961054222423b80fe015c02c861d0a8e08ec35783f506fe36dc6e78dcb02c2012c27881d5048205e237bc3550de714542e946d38c3a34aa357c4fb09ae001c000823b0a4e02d43ba816d0cff19fc36940a582820292345cd510d0f0fdc2a3c0090002135c27d861d0a8d176e26b85478a4e1a9c17c4109888a3bcc3a5879501661ab4084436785de015c02c805b00fa014c00480011cd6375c70c82eb025a148c6d38e511cee174c19183f706ce105421581931d02381c30684e3088a3bbc17c4281832207ec14085471ad634643458d3c8503) (q (ReplayFast.packedGroup 6 0x93e2df864281930dac23b8382818f031c00780c8847b0f24079423b8c6212842fd8652847304ec16480d502b108a631885e30ca508162dd85ab09a1080e0dc8211041508061c2844d071107f6317848b0b66191a0fbc63105a619520ecc42103a3167c36141898cb22b92085c66314d50426246864481fb18bc32186450b2213b426840e58d1e028e00586730ce1015e03b805680ff18c42f1865308ca165202bc2eb0856147c191400789d20c12002c4d902d9000e0028057000e016c02c8dc31baa015469381f9032e37c40018df50a3a15cc29a85851be5000e0028057000e016c02c8dc31baa065c6f880030c323792001c00500ae001c02d80591b8637540cb8df109f6000a004c2d70ca1000e0028057000e016c02c8dc31baa065c6f8800300fe06446dd830b1bc9001e00280ef00ae016402a8053000e375c69485d501c9001e002805700b2015402980071b7a347c37b8dc90012373428d81ff0ae614d42c28dca8013002402c8007000a015c02986f71b92185c6e3400980b2001c002805700a6015468f80e500b2001c002805700aa347c6de81fd0012016402b80530dee37246de826f1b7e147c2e9834f1b8e370411d86fd1b2d0026029800500ae016400386f7000601fc0048dc1069e174c5e2851f0c49002602b80591b8e36fc6e48dbd00fa08ec09a4007800e148c175800500fe015c02a80530012028c05e819701fa34c469685750646174c2b985fb069e14d46998d2b1a4a34bc1bf824e81fb0024002800700a6015402b80e5014707e40fd8d308013001c00280571bbe001402b80551a42014c10280e4800f001402b8007032e00240518de90c3637ea051c6190c2e379a004c0070322065c002800300fe015c02a80091a5a347469184fb0615002602980e5000e001402b805503f200240cb8d2d0da6348a004c00703f2061c003800500fe015c02a8369032e064469686af1a39001e29182eb000a015c02c805b00aa014c69082ff0dee0c8c1a78ddb082a37646e980e5000a015c02a8d2100fe0804101861709f6322464381631dc20024357810906fe0fd46dc8d991bba3784025824109da05e40c381d9054e03f4114400581de016402d805500a6001c0028d7d1cd606247194005800e016402d80550146385c6a380051c76006e0ff80e2800b001c02c805b0146001471a861b1c490016003805900b601540518d4700a60394003805900b6028c712805900b6001c0518e170036000c03f805900b601546a3805301be016c02c812d1b3e38d40028e370896007c007805900b6110c11882811c51001600e800f00b2016c34383d51c5237fc27b837500b2016c02a8d4703ee0b5464f8c9d0456087c00282a707f2042c71e401b800e016402d80a31c4a074400d861b1c690746029805500b6016400380a301ca351a00dc00700b2016c02a80a31a8e385c03f805301be003c00d801d025a04ac6cf8e35082a04247148415047a08e2051c00700b601540298163014635640e88d8503f614740cb818f1b0209946b38d8709fa182c02d80551ab2065c6c0800300fe064469c8d670617136429387710cf21c0c13b41d1800e016c02a80a30b423562051c0a303a10a06002835909d20fbc18441d180a6038c06f801b030e04aa051c0530312028c003805b1c9e186c73640a380a6028c0c4c1f901c9028e20a8007000601fc02d812d1b4a39b40848e5d01c60804102805301be028c007823d00b639cc7368e4f1b4a39bc1ea8e0509ee39cc73784fb1c9e32d4659841502c606240e8838d085239d413b86ff0e0619bc33c878b0ee2177c255852683a30ba41f583e509a216341854009801200042ed4007800e03bc03f805900aa07441408d491c4e38fc30d8e3f025a36841b38e2705d6014c071832301be07f40ff84b5098a147c28a800f00363914720812b07aa09a4700821f06eb083c0bc43679c7e389c0968da1082a04247158425084e10546518ca105d6014c07180df014607fc0078471080a3912140c00700b2015402982811a86352c1b3860d0c3a354c6a6842b07250d9e003805500b20a046a58d43025a343c1b3837487270bac1aa851506410dd602a805918c63194175807f00a61bdc1ba83231a9a351428d868a86cf001c02a80590502352c0968d0f18c6319403f8053082a04241ba8d448503074410980e2847f087c13441d1825a001c17580ef00fe016402a80531c32384c6ce8e1b0e3a0fdc37b8e1d0c3a151c0848e21082a1be2085c4f3009e074411f8178800f001c2918280800f042c00380ef00fe015402980bd03f207ec0cb81911ad236346c58d3b025a345c1ea8d888217148c140800701de0d9c72f80551ab6148c0018053017a0814101867d05d60c8c213842b0215077e33c874f0889042e73e85791d0239dc7288e790c3a077a002c0050002042c13a4367800e03bc03f8366800f001c2918053017a0a06175805302520c8a003c0070a4606440cb81fb05020e4c03f8055025a014c2e985030d590a0629182eb00a60a04191444389c6002400083f704620be422182748b473af452680b514150a0621580070726014c37b8281025202f2140c07f00aa0a022bcc6310cad0a06096828106ee0f621c9c1f901c5001e02a8053000e31a4633839306ea355a1c9c055000e148c03f82eb00a61bdc1918d5f1aba) (ReplayFast.packedGroup 6 0xcd42808eaf00da066c7498e11006e1b2c2bb818303d61d1c75c40a183423adc0508ea30efe02843c08ea28143026c021819b1c22068475b80a11a1a00cc26c8e93032a392c13a8db506e604bc75d8dfd046601840b78ecf0d9909d674981a11d6e019c0ca8e4b1d6a18740cd8e110f0e33a46728231006e1b3c38d838b0ede09d43bc8251068e0cd46fe8eb3063a3aba3c0c78103423ada3c3c5010f0b06547254781832a066c7088e4b1d26136428087811b6a00dc38d876f0c32149a3c0c12f1d6a37f4030825103091dfe1a08eb48143019c05080e10afe3ae2070c1ff01c11de60cd8e931c22187426c85268eef14040c142f580720bd2383c9d113ae10dc4e4406380c61c1a3bac5a509a11dc616782de823f06fc26840cd8a1a0b8c02e815d01f200e405180cd023d0bd61fb82f48ed7106c4de476980c21b323b3c7090d65061626b861d03090bfe01a82fe8ecb010c27483068853094421446558d9211621b9c4090ca902961b980a48ebb19ec36e475b86f60bda21ac66d0e2910a621484350c651d6676482de85ff0dec17f47578c4e164431247538ea610a23aac4ef060d1d4e39487518dbe060a33cc0650cf1047e031811e8c1b016430646478672191a3a5c2af1d8519c6282867084cb0164132441380ca104a397c2b11dad1c6617487508e270cd438c44ad80c212b2279c2e909e500160ad8004849f18bc12740c9876e03220a5c1390295054e09d815282b304ec0ac463b8c5218ea0b7c15b02dd053609c814c828f04e40a341498272052217ac2e105e90bee17082fa82af04ec0ab4155827605520c0c15d03010c561718314830705740c1464d8c56193218bc2e3062d1c461a0874a8d931c4c36446bd8e261af234ac7110d2919ee3ae867a8e4f1d74393472b8efe1cba351c77f0d4519d63c886748dc31e6c370468b8f361a2a387c79b0e551c263d1870881f71e8c07d470d8ef21e3a0dbc78d036d1a5e3ca86968cdb1e4c336458f8f0a163a259c769096511663ad84588e171d5c22c47098ea61162370c75508b10a36387828c8d571c2c14646a98e1a0a32345c709051906de37081b681f71aa407d46758d5603ea005c675001519b6336800a8cf719ec005467d8a1a0194329c3a5062518ce032867c8bab0cdc345424b85d6092a26ec1610ba905b626e816c8853019421441098c5e042211cc49d04710e5e1748396800f0ba400340ff827e03fa2cac6330b29193e318864e8c6b18c4329417982c205e229dc6350a75190e31786428c8318bc320463f8c5e18fa183c2e9060d0c1617483048643147c190423b85ae08ea05ec07901791cce17487328d4f1404353475187220c1a3a7c29f053609a2353c3410d4d0616280815d071a06123a2c459051a1d143ac46578682195a3a6c06d0ba5036604e80d88e9700e432b47478a36174a35dc6bb051a1d163b2870e8dbf1c4436f47418a321cf629a84d08d4f00e414086a70cad0e361c685268e7301e42e9465785c2135c32b473582c606a2383c2e30e0d0fee1fd82f985c20be2390c15d03091b360ae85010d991be615e82a68ce3057437c81eb0ce11c7607480868e33135430a85de8e2f00ac044470788360c52290c5210d291c0e202808286430bac03b842b06411bfe192853284cb094c132808c8d371e4c34d46fd8f461c1c14646878a2a1a1a209c41b08251bee272808a8df314141d583128dcf131c2b9441385c6104a369c2bd0485104e28686d304a219f2208c41108ba104a358c0650d611b5615b81da86130ba418446d3886a0c52303c60701b912b625684a90d9b09440c246b18a1210d4046c15d011912be32584ae8d5f130c2628024886b10d439346ad85d61394024835107320c1a343c4e90d0d1a7602280c48d27178c268468b80b61422238c0a101c102362858470811714d42ad400181160004046468786a214ca2f0c5350ae5177635a86c087ab0f5438b44af8bc212bc2ee4685805e0fd233ec15d0a1a0612339c15d04a2061433986d48cf30b8c0ae850d030a0c5412684150bfd19ce3c9868d011519c6393843503051426171850908320c52337c6170a4d137e3468088886b1d7436e43f585c2137c1fa82f8886710cc232843489e7164427984d08caf0fdc17c465585d23b4218fc2590b95047e1718315023e0c7c39246478bbe016c3b9808904df1d74349426d84da0a64137403782b600da2e5c15d0b9519163c6869c8c1b05740c184050111172e280806103090c6e175831a863f1de4358424b80e60c7a124c24b052209222e2c35909d214ca230c46108b60b5c329455f8bda002225cc5cb097217122aec55f096e1572305c77f0dcd177e27f85268bb706c40f845d589ee05e22ddc5910b8516be16a82668b430f0c06985691b19163605a8a4a8a431c443ba416d82b600cc0e2816c831f058c290818e84070b4410145858f221bea2a3c1410189140e0b281bb004912ae02d838888e3094c0c2444b83ca15ca221c01709a110a6286831385c60c4a213c21f054d10960b1851d09a110162bb868c87f3021c36683d58f2a1a3a1c6c5770ed90e261718313070b021c1bac7210f261a321b4c7910e790bde17082f686cf1e4c390432388c611bc1ce430b82b605b217fc2e109ae0cf417b40378462136401b816e8503135c1a0852684cb09d436a87930dfd)))) (q (q (ReplayFast.packedGroup 6 0x11c60c38206888b1dec1d7423d816a033c0ac823d08271a8c362437580b20cdc286808906ea0c5201cc3f700723bc417c440789ce13a47504403808a045a1fdc50d03050f562e385c1043e1be21c5c1e500de181a13ac4d9005a1a3c346871b0aee00140b78777055206c413a43738da209bc050406180c23a2a050c79501110186050801b00c109d628080590eee09d439042778dda07c213ac219058607c437786a8805700ac38b83d50cad06a63bd870a8173140430e828081433a4c13a80a119fa364c02a80b91d4600bc1b980870d220e2c34685770d1e1d0c0d4850f1c9604b475a8dfd04da0944256899d04ee110417c43739d6a028467e8d9301da3acc0d4827501723a8c017850f1c960154044868d0aee04b47498dfd08261b347578eb706aa0f6a13ac0a119fa1e1c05cc0b91d6902ee26c802d0a020154347868d0e3615dc002816f0eee1c8410c82a903ce07a437e86e3039902e605c8d0d1b26028467e82751d6e1c0c75980ed0f1e02ea13ac0b91a1a143c72580a119fa364c1a68373017603b47458eb30722031c0e081d31c2200b413a8004817702ec39c4373817234340d4804d09a6136426a8e111d7609040bc81d31d1502ee2878e4b014233f46c980550d1a15dc1b98eb70a0202ea1b9c6910b261a341b380b91a1a06a4026850f1c96364c030851109d21c0c759878f0cfa3abc1a8837306123aec1f7831b082a184422240b9835201342878e4b1b26028467e80b91d6e14041fd83731d76135475a834d0c2a1c74290852687f7143c72580a119fa02e475b85011b260c9438e868d0aee015405dc72101763a4a1c2c4c10dcd02ee2878e4b035209440968dfc8173364c0508cfd01d200a42878e4b00aa3ad41fd8eaf0a1a0cdc05c83591d660e1432940b983523ad40508cfd07f63abc19b850f1c96143417184e91b2603a404e8029009a04040ae805519c6339c18383770e3a1a3c3468697014615dc1b380bb0172060c3198063062a0abc0f381e9043a105c33a86aa87f713a40d480610a2201341a8830908060fec23386f3063601dc21843fb835213a402683510612101c28280a707b60e7a13cc02b06861b3a0d4cdb5014233f4749850f0056364c02a866f08e23acc07680830d1e1d0c3c08e8b04f23adc0d484dd1d460bfc1fd8d0c84f3028467e802b00aa03b4041869107161a341b3868f0e360184288819d1c2208c40b7827909a6138c3018ea30ca614ca3c0cd93014233f402a8db5005611c475980ed01061a3c3a184a91d6a0d244e484dd1d6e028467e8db50056143c7258d9300aa11c475980ed01061a341b3867d1d5e0d4475a8619894a26aa26ec0a119fa36d40158e931b2601542388eb301da020c348838b0d1e1c6c33780371c22013c26e822b0f1a09e2238c66f1b6a028467e8e930056364c02a8e8b0c3203a468689d1011211c43c246199d1636d433780a119fa3a4c2878e4b0056364c02a80830d2209bc1c5877313d638443c08ea30c32067475b8501068a135c29346198c32067475b4781809e1e0426e49eb8d220e2c347871b014233f40158061046200dc0b782791d6e138c30185110b8a3a8a4e8c68f0e36028467e802b13a23844118803702de3adc27187031d4527461fd8ea30722031a1fdc68f0e361d0c0508cfd0056274426984eb07f60d1475b49d1808e1a441c581790f0308ac0ce878104f119be10a8e8a88e3028467e805508e2022407483250cde34324e4c6cf1d45194e0508cfd00aa0c941a886531d5d0fee1fd877f1c210fee26984f709ea0fec751450f8a1e3a2a39cc0a1000233f2287c50f032e3ada287c0610a3a364c0508cfd0a1e272419283390e723aba4e4c0a119fa01540c88e11005a0222287c50f03223842287c06103f6147426c8e9313923abc05e807900c2143c11d8574939309bc3b980a119fa0ce43c685de8f53131c25b85c68e3b00a402a871c8f2b000c000478d8c3a3ad23c2ceb7069a3ad2030ceb900c215fc75b470389d20d64024871889c30114061406180c23a2a26fc23309c111c6050808319f9018675c80a119fa11c40308d0d0052065c725850709be1e146c980e903d61c0c0c14785814233f43c28eaf0f461e3475944df9d72065c7258507014233f40308d0d005211c43c58d930f2a137a3d3c4e305ed1e562bb879503051e8e28a824a8f17141c01480e90f151386270816e8f3b1a54044479b89c61d6a3cac1e501c51e4e08a824686e30dc429d4471814233f402c81971c95018675c81971c96141c0508cfd00b206747088e930f261e540c1806103ca07ac6fe8d9300de11c23cac0a119fa00b436e826f01120c94337ceb506863a8c024866e8f273acc2c18eb88f2307943a9478f814233f43c6c3491d691e2e0f580870f1310140c147879d460d0c75a424b86aa092a1fdc3fb1d751e160508cfd066e3ad2282c351060d0e26282805b00520e8c07783888f03186475b477f807208c40b7406180c20944390473780760cac0b787370bbd1de608a8ecc8247048c07f47258076138c36782310e3e19fc0b746cf87ee0be2050c0a11d1519be2748718863b106c1978314814302843c241df80c6106c0ef872484eb140438d876f0cdd028675a80a1026636d40d0819b1d6e3a4c7088501006e1cdc3bc40a1864a02846c9805d026636d475a81a11d6e) (ReplayFast.packedGroup 6 0x2dc4b244cd82c2010401244ad8b4a16521fac5a50c850c16334898085df1394231846d071e0d6425683050ab6157425f82ef0b890e763ec84370fa9090614e8240871330e41958c3686ff1814623437d98720dce19a8c3c85f702dc4af408b89de022a120c6350add022e1c7808a814300a405041a780b60c520c9c241022d00e629a8424800f05b46288007197e32ec656861d007230cc014834d01421a3c13787430e361dcc0c982e905d632bc65984ff0501064e30e8193195e135c1fa80b90502069c6638c9509f213ec66484ed0b22058c39e8cc4832704fc0a087010326323c01284d902c6149c2808c948073001c01c82f582c2058c0d24039800e32fc65d8cad02da0bd417d861d027e050401282e905d632bc65984d7026604c463e8c87083600e217dc043008200fc6578c8f0e4a31f217ac34105ea0c941a08347195e32dc028c4ef00a10bd60218cae84f314d41ef41a789fa18242934193809e0134647803718f901461c78306800f3144237813f08c6050400381a7004a0ba46578051196e0e741bd8cbb196e1294473405198a2050409f8007034e00941748caf006a0bac65984c9033205b427282a3052a32ec194805103b6323c2ad84e306ee0bdc38f8695032602146194193827e05041af880310c202c476c408580b60222028c2eb19660ba46578cbb065200d4266827906be30cc028805b032632b464a80890d621a34664857706ce19e2028c2eb19660d7c619805b05d232bc65d8329006a0504028808501d2037c6334279865214cc0c9819f192a30cc03280510111069e65d8c5102c2323c01982950546076c2658163000e06640b684e504f20c942ad837705ea32dc191878f06ba32cc619805b034e03bc346808685eb0c940b08c8f06b20d546578cb309c6069c38a82f684f3058c64a8161191e0a5415181db0996139409f829d08c60a842ac85330c86187c2d985b5195a09a4664811704a631f411888aa849716cc32141a782c63254032850d027e15dc1b38063062a321c20a812b049a18ca0ccc13f02821aba028c3430d1e1a343a183670d0a1754663861f1991001e0038caf004e05b427282a3052a32ec0cc853500a230cc020803f03b6323c63e855b09c60fdc1bb82fb0e3e19fc3bf8cac80a30664288816d09ca0044009853509a232ec0038caf004e31441a180510dee32cc050805b06861a3c346874306ce1a142848cc70b223322028c07d197632bc6288cb70646092c2ad817300a1066665d8007195e009c628819918660d0c0d38cb706f6092c63e86d105e9092e1a180270096323c368879a834f001c6578cbb033230cc1a18cc5004e05b42728c5105460a54234829d034e012c0ed8c8f09c6028434787430e361a1417b82f9061605bc6638377016e0fbc115855b098e171c1ef861f1992192c2988a44834f05b40038caf197606646198343198a009c2728c5105460a7463e805101421a3c3a1827905ea12a41bb819302e63254104855b0c1a069c25f81eb1966092c63341999976001c6578c5105460a54231846d008200fc0ed8c7d081a0fdc0cc8cc505460a7464a82090f2a319c0f58af1142a02c44bd41a780ca0504196878b06f9001e0b68c5105460a5402781db008630cc0138cbb034e001c28b85150a2632546598cc908320dd20d3c04318661394192830106b20d4465b8cb30712022c6624007808630cc026846308da069c1c785c5000e1574177c5b3081d069e65d8cb701de0d2465b8619197505b60d38cc318a20bbc6578043186632ec0b68325066e0d341bf416d808630cc0278c8f004e0dcc0b642ef98a2330c0d3802709b60bbc0e28c8f0082012c6198c7d19760d0c13c86d18e3e1a54050437f940232fa177c46308de0bbc1d08c5119860dfc0d3829505460784368804b18fa0bbc231846d100a32ea368c46308de0bbc1d08c5119860dfc0d38027052a0a8c0f088651866323c1bf84db02da1b440d6870505ee0c941968a018de632ca432cc8f007e31f443282311959219614a82a110c927ae1948cda93a31a2463b49c98056336a432c2431601218e0a0805f01be30a2402c40d07ee2c7a3e5c7cb009e010c61747cb986e010464847958282039a1bec0e718cd069e14a82a303c211bc09f84630282330c62887cb191e07140d383a105d200940b184c5105232543ca816d19661b2c28680650aee060c0f280e710ce035463341a7991e071409f814110c60df41bf8cb7195e0ba40128163097a0c1c1ad8359034d1f2e6288cc3052a0a8c0f0846f027e118c0a081610e0200941d08caf06fe219440280b10f95218e09f814110c6219401249ab8bd618d23cac5d30f1f0d4c1a881a6849f122c15e824e8f1b02dc0a64787830e06aa3c2c3b708ee02dc0a684dd0eed1e0624a862b027211ec370477788ee19ba3aac5ad0b7a13423a6c4c1096a171a0e7c47b0e71072e0e7827d03951ce615780b102991c5e2f586f9894218d2373c5fb0dcd05e627581788de30b641ef40ff87da03fa376c2b91d891b9e094826a8d9b12840fb46ab8b6a0912354c69103e11a5e2f686348d231b1c378467583620732337c36b070d195e2da86428ca7045420746158b0a1b0a303c6bd0e7d164e0b882448a430f94217450f86d60ec2229c453070d13a6168820a89bb1cac35c44d38a3e1d32256c04d0ea9)) (q (ReplayFast.packedGroup 6 0x31dc04e84d7006a0b84231846f07420a8c14a8093188203a426d893b0f82078c02581771906261c083810305f2015421a4093808a010c66a846308de00f41d08c5705460a54236803f0082336c2068c8303c60fdc51e8bd7016e2c5a022c6890086335401e8c5700b23374151813f052a050463b809306560d1466b8c4105d61d1c012809903c60112049c04319aa00f40b68c57027e050476c80e91882066c0998cdb19a6324c3928c82808700f462b805919ba0a8c09f829502820ba438081e3008600943448cdb008a1d1c66b83351db22004058885e808b31dc0b18ca705460a7466f820d03d61edc3fc80b110b1010e01e8c57028204fc3808c9300b23374021804d1882320c04983030d1231dc022805501d20274019815b0e3a1f1449d89a70d1e0414051409380863104151803d052a050409f870103c6315c02c8cdd0d1231dc07484db008b0d3466d403d80b2337401e8cd70e8e15fc66f403d80b2337400d8cd90092335426b8141198602ec0228377007a030c0e081d3192600ec3d3871f0cfe0c2a01ec0bb003633640248cd509ae009c01e82f718821c7c02d879c808b02ec00d8cd9009233540a080c5007a01146208c8300b62722024c049012502ee00d8cd906720cac6208cd5007a024e1c8854680b3006c66c86f700b2335c62080930e063354196802f07ae0ddc661801b19b21c0c66a819d1926334c3d38ef90175024e00d8cd900b2310437b8cd700b6315c0b68197194e14343448c77012603a476986ae8177138c0a0830b0efe07042708c828127021c02c8c40810f0cdc66d405985460a540a0819f0342001c0ee803d0185006e09f814100b2315c00d8c7703f20ba402480870176335c1d28cc3012603e401288cf0342064207cc087198603e40d08cdc81f3021c0348c8b00d6329c00d8c770176335c1d283310852334a049c08703f203e404984ee81f30c9400d8c770176335c1d2805f010e07e41ae8cdd09fe0c4c39486df02c61f3441c8ca7019e060a05dc1f900b2315c024808706a601b40cc85d2810f016462b81f900920ba400d8c7701f2324c6128137188200b40768055063a0bfc6538cd30256021c347868d01761c6c2bb8cdd09be02343438ce10c3e339218ecc4119ae0ccc00d8c77074a330c07680f9192600b425584ff0a1a33740cb8ca685ff04fc0a0816300f200920fcc3b508c611bc1cd8cd5003631dc07c8c9300b2315c0fc8547038200f462080ed067e0154271803b07f20c2a00dc2ff0d1201c46538cc30036335c28680650d12019c620833319be0e8c3c880e285ff016462b83b5198607e40a08073041e03720fcc46f08c6050406380c300920e6a07cc05918ae011c0a08cc303a6030a030c19d19850166053806118ee0e2c02c81f9194d016618e80f9188203bc0308c77076a029c17f8cdd00b206740b6405980b205ec039806f09f90bfe07c8c4101de00a402c80870d1e1d0c18e806118ee0ed42378463014e0e7c09f81410a4a0bfc66a87010e6601cc1b2431d81f2310401480ef00c2309409b8c93063a33741a5837b194e01642c08275010d0dee0308c77014e07e60a0807102da07e406e40e783f2039a18ec06118ee029c18e8ca7032e01c4003431d99260dec66a838b0546029c14a81e306390e2e07c812b8256310218ec0f91882016401480ef00c231dc1da846f08c6029c1cf80870d1a15dc1b384db06a2335c66d850d0c660c7418a8183049a322c20a838a86f703e4620802901de0cfc3cd8cc30e3e065c34a8ca700b2021a07cc0610c9631da04cc13f02821332030c3b508de118c053839f027e05040758061188203e41d383a519be335c175851b00da10142e98cd506f602643e48024880b01b402184ef06a612f418340f980c23104075846908da03e4036806919ae322c217876b19b506461988cdc81f3018462080eb076a11bc23180a7073e03e466a837b135d03e605382a3027e0a540a084ef0e02201c46f81e3016e219a030c0eb076a11bc23180a7073e0a8c14a806101f2001c0f080790c1a335a07cccd300c200a409f812b0322065c38e8c9319ba1a3c26c87430e3605bc3cd84df006e08ac66a8ce119060134204811680c304ac38e8405013a0154653806119160574014871d0d1e1a343a1871b06ce19f466b8cc308561c842e584b119ba028c07c8c8319a6101c0ce8c92880f0ed42378463014e0e7c3cd84df19aa101c0268504885709446694061994e00a402a812b0e3a1a3c346874306ce19f466b842b0aee1c841268060885712a4280850b19ba339419083510eb63352095c34919b50186346836700aa04fc33e8cd700ee04ac2158061011a334a357c7890e39035e0ae869b0aee060c0c080d70962046c336460d874a1832339c49f02b1039e0a0807101cd192e03386888c3311a414e83de8c1b24f44b380b7135d181675e89428b8f171c30280e901d630ea302cc2701da31522e3cc29189203bc63844fd994e322c66b8cd319b21434199867289f7146c2f0442d8bd610b2103c007054611a414e846d18a213ec63380e9186601a4035806d190e081c6598cbb085e106c27e45099526034c56344fd992a321c14e82a1195a099c1288aad019e2d8a27dc06700e601c40378c3319663254643802919760dd620d837489df04fc0a082e90086009226dc9a31276) (q (ReplayFast.packedGroup 6 0x15e42e88b8480af187c61e8419188d013e61a8c2f052a0a84622824504662d3201ec19700a100ee028819700020a8c14e803b0f460d5401e8057041900f6000803b06aa30d427285150a66180c61887a31852017427d8c430a0e07ac0c186db0e1a00f403b83210726311c20a8253095d00f6618803b0f4630a400084fb188607ac02e850703061b5c38d805106aa30d428a819d185e13942998469053a0a842368c2d04ce09445098977007a0034013839309be311430f8430807b0004027803d186e309c058806280af1454272853500b215ba01dcc310a2a000402884e5187601d40308c2900ba0e9c0368c4303ca14d42b7819d00b230bc61e805706a21b5c01d8c3680eb018461d8c3100ea160c62140759852017428a800100a214d42f0819d03ca30bc61e807500af060c0c0850b188e015c61682511869016628a85330ba6016402d4075985230ec00086d70db2191401d8c370d5a171c06c8c2680770cec018c03b0e861c6c3d3806306ee0704018406d874e1784621406980ca012a033c50d00ca15dc225818280c700ec271830a80c301cc344405b8032110a02cc469053a08a2028c295053a0b7a027c35900a1012e28687528093135c17b4047869e0142022c1190269010e5e68565179101060738c28807f14740fd85e0807b0e542a3403189ca156a015c29508c615742ad84ed0c85006e28c8572800300c400d8cd9005631041ab8cd706be337466d804319aa000464984e3064a00fc3a1876f007a177a01fc031003633640158c4106ae335c1af8cdd19b6010c66a80011926138c01d8325027e0be436783ef190600fc08b822b19a6187439b402b99b600ac66b804319aa0004649803b00620c94042803100fa00ac021836319ae33540008c9309c600ec192829508c61a3c346874306ce1a1417c85d519c20fbc67284e70b22187c022402f80de1a22015c04319aa0004649803b00620c940178089005e00ac64180011926006c66c803106aa337466d804319aa138c01d815b05c20c94612813f026e1a3c3a1871b05f20bdc0b7800507de11f41f8822b0552045c201800d18ae070c05a8379016e02ac051821b0d1231dc4998041025a322a020c14f02a21d12015c01b19b200c41aa8cdd19b6010c66a8325005600be029805513a100060218cd500620c9400d8cd9005e01040258c411906012466b835519b6337438880470e3e1a540004047805e0104620800d008e315c07489d0809300bc006804702da00c4020830d008606741b1402f805e018466e40459d8a1702017c031005e026c620402f8086335426b816100620c9409f8141005e011466b82eb004a336c029802b19060224347874305f21a141f7819319c10116021807d0a4a00c418683628087006c66c808d00363364018835b1882336c0228c830086324c0a0813f0e0200a41a78cd700b60b8c1ac8cdd09fe0c94612813701121a3c346857706ce069c03183130932105c645806f00ea31dc65380e9013a0ea40ae86330306028c10e81e903ce0354499814502861d12022c0431926013c00d8cd900620d6c6208029069e335c02d8cdb06b23374192813f011209bc3b9871319c210240c9404380363364018835b188200a400d8cd900620d6c620835919ba13641a78cd719b6191c01ec61d19a500c601e8045006231dc0398067010d00c6022803d0062322c0348077010d00c60218cd5007a003400d8cd900da00c4620802d0052324c62b84f70e3100c60368093008a010c66a801b19b202040248c4118ae00c402c406d808a010c66a803d0036336403c804918ae081c0748c4100da068466b8cdb066a337203cc03d011e006c66c804319aa012462b809d0232032c03c8ca7008a00f4029846908da310403d80830d1a035c0f281eb19be146c2ba831b19b610c41a685eb0b8a3372041c03d00a6020a049c03d00da01e466b8119194e11a414e82a108da336c2178cd304ce106c128899a811b012462b4079808a00f403c806b010f335c0438c40808b00f4046807919ae0b8c03a8c8b00e231dc0228c4100863354029801b19b2012462b802901d21c7404e894f0f821a3c0c580a302362652046c0451882010c66a803d00363364653808d18ee01cc037804919ae322c62b802906ea336a046cca7008a31040218cd5007a014c00d8cd9011a322c03b8cd70a1a012462b802901d21c74255894f0d1a03542bb8182811b329c0228c410086335401e8053003633640248c57005203a438e809d0d1a3b4c06b4045807a014c234846d00ce01ac036806918ee329c66b8c8b19b610bc286841b00c62ac44d48729019e1d42021ccc3008600f4234846d008a3104033806b00da01a463b8ca719ae322c66d842f0a1a106c03189a90e46033402cc1331905011601e8045194e00bc021805301121a341b38cdb007a01d4645807919ae018c27f819719b901160178043007a014c66d8cd3008a0224645868f0d1a09bc03b87430aee0d9c3b98cd70d0a023405c8ce119ca337428985910c3e19e2022c04319b6011401e805319a609440c2819d19b90116021803d1926138c0178053001a04fc66d80890d1e1d0c38d82f90d9e05bc1f78c830456045a021c04318820d0c66d4043807a01b44f58cd6807b016466e804319aa00f41a08cda807b00f462b805919ba010c66a80450d12) (ReplayFast.packedGroup 6 0xa0632c8b9c84f319645e84271843e17b4134426f8ac20f7a0b6c0cf0132159c0b686c484af033c03b81591832123c4d541a58c2a097a035c1ad034a01ac0c742418bf615e211ec5670d5108a65cc809915c1087601787391645086e542804715a5083e765820d81322b8a103c5b9022a09220ffc5cd0ac219320fcc5ed08c2190a0f5c6e301e6161c33a41e98492091c278829904f2156a0f3c3c3180d078e043815116fd03ee07d8a9483af0f0c0eb41d987962fc205ccb37093602e20ebc08701a20572019c3cb08fa00ca0eac0e31aa9074e0bd856103e5070e04580f283833b2c0438b7e81773b2c06780bb08aa05620dbc5dd005d069e2ee8086833b0f0c3a5417582ea09220cdc101022a052c0a3848101622cba0ccc3c301e5065e2988626832704c43c34127824e0c6421941919d96062e0438c08830b117423583a08307071c0b48248817704ec76586eb01761bf204cc49f013106065a1807114dd05de3978a8482db1bbc0f94141828228620afc9f5019e28620aecedd0d89056e29e863a82a7050c18784570845054603b82391801053e542807113e9051657a8071143104de09b8b1282870ef418783ae828327d403b8a64827f0b240ac4077819e0b2403b413d8c161ae209bc071146d04d650c802f16e904ae5578bcb093a2abc04e81588103120c2a28080823f03443a540fb8ad22b2205ccb13166e02e454240ab853e0a4c15180aa81f30f0c07a40e79652034454240e18446165206cc2230b5201fa06bc47f14b9033611c82c90d5102ee0f6825702a5020e2fc8082817304740ab40ab8e76047c153409d979603445574099819e0562049c11d02a5023652e802f17d5022e0458b7f01a22a52045c0cf01a62b22043c0d1093a0562042c56d09a1020e2fa84d0810302d403dc3bb0cdd01e60de837080ef126c0ac4075823a126c0ab4073822a1042038c4870e7101be17e841080db179c2f884d080d305c40d64067859208f2032c2af0f09018e16b86e680c30edc3bb405f8576164a02ec13d01f50166316858e80af057c0db4053855e012a01dc2bd007500e61598038809f0d743b2404d85a607dc3a08634809712143c64049830e16ba023c4810e7100be242802e808707640ab404182b2104c07a403f85aa11c201ec45b08ca16e4329403b8b6a190201cc487029900d61e580f2806703cc34f86a11d961c3c229815880631554084402f81660532015c5e90d25009e2768038800b00bc61f802b09f200c461c802700a60df401980350bbe1dbc3b680050aee0d9c61d83130b020e946218c290a3a14640378c31188e0c7c6164035805e30fc000802b097e12d402884d709b230dc61781d50076156a019c031005e30fc013837d187200ac019800518761604621851906fd00ce02984f90dae1c8c18983150066310c1d585691852060c0388c30804f00c461c802f187e0dcc0178c3f0056066401a802700a200c461c803d09f2001436b87230ede0c4c18a852700661a2462183ab185100d626b84d90f9500ce28e85191862311c2eb8632800b00ac25f84b5005e30fc00087430e3600cc002855a804f30ec0188c39005e30fc1988051007a00ac0cc8035004d00f6032805f008230c201ac14107460e9462180e11851009e0138031187200ac25f84b509f200bc61f800106261c8c3a1871b000a156c1bb8049186e1f2c0268301060613640b78c2b1476041c5ed4031805600c428d8c43053a11a428f8579188e148c61882a3054201cc03b8c29041a30b413881eb04b200d2018c02b0a36310c28f8c470a4630c425f84b509f200bc61f8001187a18243448c2903d601740c186d70aee1c6c3b680050502156c61b838f006100d65b5856516bd00c62c08c3a805700ac0188c4280670e3c0194031805e15fc61f402b808600bc61f803d005600d41a78030806b00bc61f8c3709ae00ac01e8325005e30fc028800109f630f40f281fb03fe30c4614850100ba185c1c68182805700f419280010a6a00bc61f8051187200fc2f08c3103fe011c0338c29074a1b2c38a8c3b000a022c0158033986e0ddc1ca8049006a309a002c02f187e014400081c103ae07546138c2f00660012023c05103ca07ec0348c30807b013c000802f187e00f41be8747001a30f40238341186d00f6027802f187e0144000804b188a183c109821509f6022c01e404b800214d4276859100b61d1c3448c391852218c02587c7106e0344468404b89a2109441a87c318620344067804a809f30ec0178589187d00f661c80010a6a00bc61f8051186e0e2426b85df0eda019c01f8c3080770e3c018c589187500be000829508c6139401d8c39005e14d4288804f00620c94299861f187a190c194832f0aae30dc1c78c3a806300c4000802f0a2214d401d8c39007a30c4032844b009500c60008051005e14442f0820f007630e40178051000214442f081ff18520e9461d803d186201940f283fb0dae013c0ce8c2f0a6a139414a846305de156461b86430062187c37f404f805e1444021c0010a6a11a4120402f988600f401d8469053a013c1ef802f186a30f46188c3908d20a74150846d185a099c21782510836010a027cc43007630e401e8c310a1a0194000805109ca0a8c234829d185208340f5867107560fec192819d0dba1c9c18b804f00ae14cc5c08513188e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a20cec29f0091064e16b802d03260dcc072818704260b7c14882930092051401f81250262037c0d1800f02f1064e16b84870bda0dcc0c9818704261d620c9c08b033a2dfa094c07102521aca0a2c193009104a61ba818905020b54765821305be0a441498049007e0464065815503d6126c0948c1a826f2d9451b8145026d07d62a0820d0466095a0f9c1f50e9d07be0f9828303dd0ac60f081af0d150a762db85a701090a362db862684df0aac2408107029501d6162807484b7144c3004257816201c431c834e848f047424d825b0c2a055a11ec02d0cb22ef2114c5b709a1083624382b305fe00e20fdc01d00220312042c56b010907ae1668672830307ac079414f83f6157a078c0b10306198c602409d8302053c1068a37013a03c2106c2c50451053e1068ac9029e0f0c1a24229843a1b0436286b50d4601c407c8a56843b05bc03a8c0083032a145898563043a2ca2016c02d0426060210ec0d107860ce210bc4c7097e17fa0f5c69f0e96072476341e987ca078e17e857a839713b42ac41a79cae380c0e28d0483370f9424482fd08150666603818381a20f0c0ae816e830300b40bbc2b50b9d05be162808681df0af432b40ed82de28240598b2281d703ac07780e901da341a0b7c0b10b1905a61148c1e82a30b5c34b411b8ac207da06dc1b103d9035e2b48b2880c7033c031409f87862ca203dc18915c5018e11e809880bb1b1c14640558ac21aa2016c15105ee00b403182bd01ae093c32086430a7a116c239848d02ee2c8c1e580b300aa2d0c0f4810102921ae435180f3019e2a1202ac0b305ee093c59782cb150a00ce0678032805b0bdc57a80b1055e225c4498063057a035c115824f0c82190c5c4853d08e612340238b750d661ae41e586a30c161cac3a5838701ee08040e681cb00f6115c04f8055005a0bcc144816904920914080821f16ca05bc365869b0cda036c08d805c82ef0abc05881b102ee05d609e81cc80c7018c0a8ca1905ee28240d889f502be083a088c11102e9051605881b106cd05062f6826a80c7018c072814505a6035c0a881b102820dcc57180cf03a5054617b86be81cb0a745cd4063856a04e406b82f7028a0b4c031819702a20abc0d880e50282085c10f818105860b2455741819d961bf4314825715c5054638b8a85166e2c64067815109360f4459486c50ad20c3c3c1414583020a02031c0d705ee2e6c57a8145034e2a54359821f00c63b2c072828303c5050605882af05ee1acc371819b0305039605882af05ee0914123816906ba066a06bc0d70b7e03940a0819903d627d456984810116067456441eb85a606c42df82b5019e074c0f5820f94ae07b62b480cc83d71b8c35982af016205dc0e681e78a7a04220e9c2c91d961bac0ac81f1091e09ba0ccc0e5028216fc2da8355061a066406781b1055e02c40e98c110902011c3a586b30d721bac30581f10afa07320e9c0990d821ad4023865d181d0666537865d14d505de15780470119050607285bf14322e2405880470d721a8c082c08b03322dfa072c5bd0b5a16fc2da862f056a0bdc504887510e22a1457a8b3f165e033c16484810cba2d0c169856302b21b0436286c30d6a1bbc2cf810508d2128459b8b2901ca15a40668b13035e0f52082c2d307be01342b0810903e209f410e40e58bae0f8421c811d0841035e2cb82f706b2060416980e50362035c571820d029e04f40bb40d785ee165c1ac81b10302033c16480d714da0d4c15780f51d9602ec03b8bcf1832087c03140f58d3e079c07940d78592033c0d880d7043e018c1b981410cc61b1453586ef04e205ec0f640d785620b240d8859706e628dc05d85410cc61e5c535863b0b72035a072c18105a60bdc5a08a09150a1a0c06782c901ca087c0318b370cc601dc59f86c504e2157c37781d281cb0b4c17b8a850592033c09c82b30c5221bc4398663167e16e438b8b2f166e02e4594856307c21b0436283c30ad21ad437086a30ef603cc07a8ed506de0ecc0568003020a0c3c044c0e50111060617b835506ca06041ba8a6d18422b8c1078353055e033c0f5437586ca0c4c1b9c1b1016201c41b3c6b90c161cba1b2cb4106bf19645a1435d827a071a1adc64d0b9a18921accb9b14322bd40a284870566150417fc6bd05fd0d5e16982de85030a045cd40f1816203c21aac2c905962b921a9cb41016229b2106ca85016227d20d3cb9b16ca2a540a28b7f058a069a0c0c69f1d9606041068c2083031a8435a869f1d96053c04c818086a3116c206434f8d72182c0e5434d816233fa1a5c0d301e5010e2eb83e10936010a1a2cebf01ed0ce6162804086430b4418fc21105bd0c7626184c90add0c5e15d85bd0aa2190218ac65d17310c36572865d15c10c062b38a18829302cc0a442f785ee0b44180430b85663b52180c2f7059e0a6c14c82bb06020c2c0b88edb00be0774186824286271964537430d89da05c405e830d0a9a0e541cc8133035a0d8428b82c70a6616a402d430d8d3a005416381330a2e06b2070c3eb0bca16a4070430b86020bdc14c82bb02e2068c099824286030b6c17b40f981a203e217fc7a10c750be609881a285ef085415d82de81df33b467f80ef1ab503ae6768ceb01d633ba0eac08b03a90bbe3318ae081e300e475f80f08547196448f42a18ad2302214ec6631731) (ReplayFast.packedGroup 6 0x11e423d8944830311ec3a5417f82ca0772091c3ed024505f623d847708ea291a0b6c16d087a1104568416d95aa10dc56d416982c21cd20a9c16102a5057e05989e282470884091415b88f211ec23b8a4e82af11e423d847514c1054e0b181a2828f09ec0ab4143816a02c44f6413d8922107209bc26f026b177403a412b8b4e08a2025c0b70a86012a094c48b040a190a085c2190181041627284ed0c4103ee2b981f681eb03d4309861b1b2103d66b586111add016e045805b09a1003e007800d01bd016e02d801f01b903c62a885b10c8103b6162824681cf122c20540e58b721e4a04cc2cb0131035e2888624815f0ae405740c183620aa434540ad855a18ea050c52b0c49018e0b98062810f06dc043408d857e0fd2045c01d002e0372018c54b0aa2020a005c031001601ee15b821506ad018e06081da806300c40058039856e19aa018c031173a2b940678a6f005a2ef4155803917ee02cc0504039801602ec01c403180620c5400582150ace022c07185751ac100c601c800b00c628641aa89f5057e08543b88031146e292c50c80990d8e1e9424f830102da0f2c06b864d0a62094c1ee8e5080c7002c01c802d00f62a945a982c901321b0435a802d057e00c45d6802f04fa018a03dc00b007201ec54a82cd011a0aac15f813504de15540fe8b88811b0704359407b86aa0afc01880af011a1acc765809900f50236155826f011901ee15f803105562af4059802f07961ae435181c28073002c03d8c2114de2e745728355015a08540168bbd0c520adc5ce835515ca062c360803903a902b60c886b280f700b403d823d177501ee0058281015a01ec32c8a6c81af127c1ad407b842a0adc06b835500f6026436387a506aa01ec04c86c1093e18ac0ea8039179e05b42b382530c9900e63cc82ab090e3b5401c823502b5035e1aa86b31d96026403d40bb857e00c205cc173012a06b201cc139055a1ad401c8ed5014e08b415840af8916092a056c215056e1dc2054c22504d5028e19283da80b3007400880c28093123402c400b8092002c04fc2b90cd5027629e86ec8093002c0248af5150a033c0518a09013a027c5a140a3805a2c2450482ab01da2c8c050c02f07963b0204fc0d705720b24067802d16120aac09c887110ea123408486430a7a153c2cb80f10d821b1435a86f50d461bbc3bd877d04de07c40f78b2f05120a2c2d985ab167e0134594809f0ac612840eb80f90766162c12e8b3700060c3c11b82750141027657a82c9005a2c2415580990d821ad4017826f16462cbc246865d167e16cc040c2b90c8501662a785b10c7d015e24681090c8615242a787748093015c05882af00160ae40168049154a2d4c06781b100c62ef416981d300b21b8c33a40638592018a024c04901620abc00582b9013a0a0c04081cd0dd21a94082409d952a02c40eb8b7e8093028c04580b100920b2407d8ac907860602024c08b0362012404e86c10ac203ec0fb848f02b1028e045835501460a8404e40a383620d5402486c101620abc00582b90132028c10d848b0cba190c2d9816881470ae435c860b039a14f42a18109157902760d88277009302c435a8049089e1ce2025c675027a012a040c53d0a8604245ba40598a7a150c0848bac80930abc09c86b50dca1a2c0a3822f038d002e0058ae314da0d4c040809d06a629b45a08ae300b22e6c48d8919030e084c16882df05220a4c024814504d2082409885f5010a13ac0d1408198422d0402c8b9b010202760cc8bce81030b3424f821305a2061c04086c70f4a0b7c148829304d207fc1044059855e06c406782c901ea3b2c37580bb00ee07ac0ac81f1179e3064610848f0ac20b3c120400b80160164109831305b200b451589f5014628dc10c82c514121504156810b0cc61c5c52b8a65043a027424e80d10786060c08e86c10d8a1b0c03e80af0f321dec3be85850b3e02a42e686510ac20ec41d9858b089a191c26a863a8153097c0a9817b148214c40d540a38cb229bc0c382130252042a040c213059a127c0f58157019604640ce803e80b3282402bc9f51432057c0d8820e8017020434c805901022a140728b1306be0b640f2802d16120864162887310de0acc09c86290e2e158c0738b2901722cdc36086c50d6a1a2c351877b00723b5405480ad020603e400180a300161a3c02b80a106da050a02cc08101ca2bd41b2869905a62a14067802d16122c4c10c82c510e621bc1598487027218a406b871701722cdc36086c50d8e1ad43cc868b0dde00e476a81b3036a07bc056810302fe05f433d80590b36166425940598c7614fc25985d907c60162072c08101ca084c0c3835f0d3204a616785ed0eb103960408af5150a0d94072869881e308e459440e58592033c167824d10e621bc0168b09056617b438b80d70c6a2cdc24780771652027c36086c503da010435a86ef0ef606cc01c8ed503de0ecc056800302061d7431940818252062403886b90c161acc76580b101ca020417780f10255020610982d300e21ae430586b31d9602c438b808102560b1410e412b82560a0c397408180e21ae439580b1005a2a94564854103260f0c0408e571a0a39441ca8abc81cb04dc1b980e4826f0b4c03886b31d961c5c09b8373172201d454a4189831201c43598ecb04f205bc32c8c08832702c40fa41298326)) (q (ReplayFast.packedGroup 6 0xef418783b2835b06fc0d641e18bd215b40da416b89ce05aa0e1c0250c6906562fb85f3004505d624b813e82ab02c40ba81ce828f1204083823c825709541288e228253378c1298dbc812f002c3ed4091812e024400f41238c86116c23186350e7600aa08dc2bf011a03c4762854b0045009628c8ec50a6a0092089c5ed0c4903f624b8147094d004e009812881f3004c0954031802600c202bc01300ad0216009808481e7004c14e40ab802602aa041c013010500ae009802a804f004c013406d802601b2026c0130099039e009811281bf004c3aa40378026140a012c01301f9008e00984d0803f004c012401986d21cb2009c01f0032037c00987cf01f200dc10181e10442039c3dc85691b1a070c1ec4013841608840098023049a0884009802304420554079866110ad03ce11083d3006e0b2406781590d8a1a8c07982050246198405d821c802708840ff82210436065401b80f90032004c00f80bb018a037c47e83d902361684107421b8cd20882107c2470441082e01c8036824719844138023024508161028194806f0884105803708f6083a01bc20b0442092c1108037076a082c10782570cd21d2c42580d111f9083e09182208417088401b83b5041602bc1078271004619844448857104e1d2c0688904841f008c33087ee84170884102c023043507fe33486611255067e1698650806f067c1108661006d07860f087b901a220b20f0c0d501a61eca0efc2b50ee106e624984a6823706e416c84c909760adc10881e10236155a0e1c0bb0cce1fa20cac6670cd22492025c2af0095055624a849710ad046e15c82de81f30ba408d803705d6065407c83b5063a0f6411080230cce19a449288fd0176212c43d80d10302206a091c6691035046e26484c30c9215ba07bc54300c900de110803711ba008c07b40f984420c74011824a81ef088401b866911ad039e1df83d30f9d008e01b820b0032007c07b80e701f20f4c0118123106e0f6c46880df01a2362207cc0f7040a039c138820b073a1ebc07c83bf0f9d03e607387d5094e1d843b186b50efa09bc08d85b50f79008e01182d301ee0ae416f820501ce09c41e980f90d721b143b184a7086e203c0ef883e81f30f4c01180f7040a039c138877d023616d407c883f0fea011441840f981ee039c1e9877d023616d4351802305a60ae410282eb05d2055407c807d06c60d84292861f07b2194408485610a7a162a0aac271101623cc4578045886e00ce0e1826e80470b4c07b82b905be0814073820b0046004c484881310861f640198117116609bc35986b91d961a8c47b87d9108607fc068807d008a055208dc2b90c4e070432185250a7a116c08d858a80670ae426484bb01de16d401d848d03f214f4472855b118202cc10882c5006622420efc1cf00ee21ac108888e81ef03dc169820b045e245421b8491104211ec10787e9094e1d7c3b08ecb0d6a09cc0e782b51106214416f80770422228a07bc22f006e082c48a8491104211ec30182e905da243403988b9041e1fa407b857b020221440a586b30d6a3b2c0e4876100ea129c465855f0ac2240c06883b302aa0c440ef40f7845e23ac11486b90d4608bc475803711b60bac17487e9016603dc03e824084530aac1144273904209bc45c427188f611d4407426b8e561d8a134c77b0ec6129a133c25d0471097e17c826684bb09ec25342578cd221ea126c6611151092e33487e2848f19a444e424187b20d8211ec26f0c0e0ffa066c0d5019908de1dc866e846b0b4c38b421f891a03ba0a0c21f05ae0502076c21904e6175c0764233859e099a117c667044101ce2dc8072840b123c24a849709220812116c2d704e108a601787e883ff1f6407c8842833f0bac174819581360d82051c5c90c4d00de051803703fe0bac0ca832906820cec75381a11cd5065601b81ff032a0bac17481a11cba0cbc72f419585d60ba40ca8e99068e3a520cac335065e3a7201bc2e9006e028c0ff8229034208b201bc1ff05d600dc71a81951cd900de1758e9105d6067c70781ff1cda06847568131026637bc6d987691d9e00da0cfc32503fe0bac1748e97033e3ab419e83db1d4908b673b83271cc108a61148e9b06563ac2114c331064e3a7a073c5b301cd086e10d82a31235086e33086671261039e17482ed01cd07fe19281ff07b6086a112c2b9091a190a0ffc32503fd082e250820a83ff0f6c0ff422180161f7a10ec0b311dd086e17582e9043633d467c832719f5086e17582e904360ccc19f8e9684370bac1748e9b065a3a92107c3d30fd107fe0ff82eb05d2083c678832f19e5083e19d832919ed07fe1a181fe841b0fcc384420b85d60bb4216420585d60bb4421842d10ad07fe17582e906920cdc74a41fd8a6a14dc10541f5896a12fc2ad41f187ca0d4429041ef8b72189a0f6cea9094d07ae14b82de83bb1cc435e805283af187c2dd40db81aa036a0eac2d30c69073612888aa838f122420541c3908e129a0e0c2b90c8106de10f8792831311ec23a893f031219a40578942836b0b6432841ad8a920dc20cec0d503d9052e155814a829312140a440f1857e03c2049c2c50125066616282cd16d5048e09188d5086e234a091c43b087e2422086c10d0245064e24a849709222b7a09fc0cf027d06465c684371729062e56e843715ad05fe0b0817e8313) (q (ReplayFast.packedGroup 6 0x46a0bfc235122505a624b865502e9058e40a8169102205fc412823502c505fe330881482e30b8c17283bf075905a63f9881502d219844124169902a124407d87ff02d217b40b1416985a605c440a84910ca21584404816907821eb20b8c81502cb11e440f847502ca20320b4c2e305ca09a41d641678fce196c3f64165815e058e334881882c319a4494415d80161f7200cc2e105ce0b9423e838300320ff208fc2e105ca02cc242838282370b2408f410b85ce0b8c172811b01a21274143810a82a70c2c2438766803f007c00283030819046e068811a823f035408dc2e305ca127434081588217111438540fb85ce0b8c08e841f0e921b2403a40f9856a109a079c2bd0b6a07e202cc0b300b204fa074c17100d5039e24a849715b1033616982b9091a033206fc0df17be199c5f140df8cc219645ee40018002054a066c00101d1031600080fa81870004085400980020022048c0010121009600080248133000408d40138002004a04bc00101f100c6000803080af000402b408580020212041c00101e501b6000808280570004015404d800201b2011c0010099007e00080e6803b000406f4011800213ca003c0010045001600f80018002001c008801d000a0adc062817f06ae0262002c00102ca058436a80068003025c00280c30fca0f4c000821110fe207447f884d08f6047a061c667012d000610a80008133025c33386611259000600282dd0132058c16d80cd09961314008801d018608f42b880010e76057443f892d0162159c62d415d819a016e333800a8003001425e84cb0ab2004400e80c3019a1314267800100b605742a0824a82c7227c452865b1129026616e809908d207dc26584c50ae5057644f887f103a213405880cf189103363db87b5036200143f282db05ba05743f5809908d21ec41ef8561019a1f320aec65b0fb500160028213042a1edc3d887b501b61f320a9c2b900ad051e1318261054d04be240810707fd04ae297828c80430f040104043858a010a094c2cf047d045e27381d681570a6c05540798a9a01e2055c2a50155042e25081950c6903ee25082b905a603a60e181f6813305940b3863105a60a9a002c62f000a026410a8246818302cc03e409985b607ec04c408b87820d2a002c011003a030c002402181a60602002c0990426026416d862f05721cec0858097097a058c0088005026604c40d0809b018208cc010808b0c0602bc1848323076a03a407d822110b61fec10d818081f732646408cd1199a1a9c66740e98ffa02c442e408b8cd2082a010c08b02c2314c624822f0435001604582b9021214f4234848d0c86132c26280050b8e05a41c780210a6203ec26584c50ae219a41058927041e3162010c4c5097a004401081610a66180c05785b50c3e045c09480e918ea31846368c5f18d60d0c392412982c605846298c4f18ba08bc132410b8c5e132c25e800705720b6c39d84630ab61bb2033c49700cd0376155802e8183059c0b086d2813305940b082b903b6001a03ec17500b3033c0ae405187c2051a021c11d0085005e1e081b8800f001c00b807d051e059c0b08245048604b4028816300b2187c17a407d80a2005c00382cf05a60a3c26284cf02ce05842fe807d025a090a03ec16300b3016403e81291ba101f612c812b1c25016672d812b1bc5014600b8007059e0b4c466822b051e0144301821d1192196c4614051859e0b4c0d388cc802f005c00382d30cb2199c48e4017800e005c168882b105220bc0d882a9059e20cc160821905a6214c31587b1108a1fc409c86bb039d005e00382d1059e0b4c0b1801702c2007402888bb119a22940a980dd0fd6033c69a8d411aaa09446908231025e3442028c00705a2005c00e80dd02760b3c16081c500b2042c0d3805101321f8432f87da80a3086431586c10182014202cc1c5000e0b4400b801d01ba0b3c00880c30216016442e87bf00fa1ff2085c011003a030c42d87bb0ff601f6067834c80b318ac09d80070582086402c86c101321f943da80af00fa1f4202cc007059e0b0408580c1015e01620e2c00705a20074008802110b2227c44587b7038a02bc44681170ff2030c0588228838b0b4444c865f1129042e464887f021622da0d3c8c50cbe230a03ec21902760aa431581b101821bf436086b3013209bc3d54059800e0b44169888510b620a442c88690fee09bc3598ecb01321ed2028c8770cbe21c2003c1eb02ca059c00382b90481001e1258007056a054c03e805100b2069c17a85310a8220743f2891911b202c40e783cf0689069e25e84cf02c2170c0e2853d02c2069c31c86131241071668481c51c15001e0b28167000e0a9a028c051039a1cea125c87f0cce21c20e6c4cb097a156415a816102c6068c72b8e1f1c12059c099813104be36ac6ee82310399001e0088017003a030c003424782ca059c15b824180a20a9a0bfc555057e05fa11ec81d0cb2208a119c16302ce08ca0fdc011003a030c05d81fa845f312c1188c4c8453041c681422182c605841108231190a0944646422198f6094463c421d82ce058446286ab1155086e41780cf1115083e2b288f88417205c0588876840b117c29d4009810600220b9c3b90a1d025604a81730345080e2df877883ff0f341df89a4802b02d40598a0e801b005400680c4808710e402141bf8932) (ReplayFast.packedGroup 6 0x2b3c0698a9a801b085400682b701c608d42ba87711dca14c4100809b00f20f64051400d856e08540358771046a0f4c1ed80e30aea025c297852b040a01e4006808f026204cc02786f303e100361ed80e301d639dc00680df19de0b1c3798337068602541838e94812f189431380b90bde04ac04b8079060e028c098813309a607c2051c0eb035600340c7406b842a0adc3b8806b042a08d41ed83d31cee080c21f80de80d714c431280e90c4a189c05184f500d5071632081c50c4508160e880970c4506f607886250eae17bc0e88153013206f4102420d81a22e0a105c49704ba05d2051c7570145080e3338661182d080677281970a6201ac27a81d083f7198456c41f983a218920f6c0d1170904e63308bb8806711ec21f803281c303842da81390bde188a0f5c48b0405052608a81e88273054c01d40c988f604e4249802f01660dac0a4827f041a03220eecbc1182a09bc53941d989d614ca01bc6611399001601b80bf0009075e1df83c7135d05ce249817283ab14ec00341d38aa615340034037806e00120e6c5290a5a001a0e4c3c107922f9a0e2c5e502a500de01b80a4838711d423b8ab883730f041e48be4836b19a44a141a78cce19a44ee41a18cd225620cac6670cd22b9a0bfc6610cce2baa0b8c6610cce278207bc0b30305007601182b90642004c011807b023e064c00e80bb01ee05fc02c817082ff19845fa41778cd22ce20b8c661172d05861e98160809b013431141698bba05d20b3c0f10055059623b843f05e2129c1358200802300ac0da400380060042046c0f10132023404285e90369058e05a818282c30f0c600415d8ad2176a0a9c5510a96001a09ec49301a615a40b940fb825600aa011c0fb1832004c09e802315b90536155814c81830f24060413d81f63064330807b1839046e24b811a823f1984534411b89262b1a08cc0c30a11042e2ee81ce820f041c05a80b3140d041e59080b1149103ee02d801281ef0f4c0ec40898d3e1a840e986b504fa00ba008c011011102b623f859d0159030e06780d116f901c610881768063198459e402394ce2cec23d83d30e960344601401d8cc22b7a00cc49d0045004e00e89d505a600644e98013057e00c418f897c8063273c00c89d3002626f424980bb13622554011c56901aa08e433b8172802725ac00c89d30026027c4be40138026255200ec661139d006633389ce8027036c4de401180320b4c08f8031027a0044011815d1092125c08d84c1098e004c061890b0372244400e80fb0102231c036846080630044011815d00620064169819f018600242e68669109224440e288c6806304f4011815d02c600640fb819f08b6128410b86ed0062152433488e911f603dc43c40198216008c0b0815c80270ae4009401182ba19a40ae8019094a12dc25a802302c611ec17082e500220ae4009890b003a070429e85510a9e21e40ee88e8803b058c0ae847b0b2e00740e688b48023057400c84a5094612dc25a802302c611ec09c82e705c60b9449181190c52196c0a9870b125204043bd83ad0ac207dc0cf846508b612840dc840d0022103a00cc4b7096a008c09e82b90026047c4858019038200740ca88b4803312dc09e84b50572004c011811f121601c40b1855109e2153c276887911d202dc00c8101020e092445a413d827a0572038c15d00e204f6334802302ba199c49140718046057415c811f078e01c4474411f8cd2057208cc9010046057433288fa80e312342a78ec48047008c08f813d125e18a40b1815d08f604e417382e50fda0594443807102321aca0b2c16302ba11ec09c82e705ca00e442a8169114d04f608f815d0046058c17382e50cb61e040b886c10d7a059c0e788810072213c0ba88a082330464384411f8046058c0ae847b057202bc09e86b90d6e1af4395836902e2243c08f88ed091a03bc32188bd0b2e059208fc16302ba0f1c08f87ec82e3058c0ae847b02720b9c172862b092a116209ec0af0046057409e8661121d04f6011816302ba11ec17082e504de042c45e803b01de16d429e848d11da014c44380f10a960f1c1c0870f0ec204f421b862303a2245a09ec16302ba11ec2538119892e2152085c66102b9008e11a815d0cce058c169811902fe02bc483810b03ae03bc01d85b501b2116c246802309e2238c0788249078e21b408080b70031042e0ae81191082058c23d8139094a1f5c08588f482330574333816308f604e408c84a5027a02bc0d081a70216070a09ec16302ba11ec09c884f1202042c3f3411982ba04641e383bf120202bc47088f1091a065407788ac823307e40b1815d08f60b9c171813d094e17343af819f03aa07246fc856108ca116c0b8841f03d6240408c88bf03b61bb4040802704d907760ee8380827b058c0ae847b05ce0b8c0f6813c83f305742488497046a21020f5c15d11ea20ec48080fb015e070a0e2c15d09220b9c17181c483b7089c25641d7920e22c40cac15d02c609bc08386b706d206520e8c5ef0bca001a0a9c16302720b9c1728152839b059439f86bd04dd05960b182e105ce041c200416382ba05944048163094a1fcc09d810b0f59071608e807503a2108a0e1c8f5086e23c20dcc1b91222110448341b9887a10dc48541a78fae10dc3e941a1908210dc41e419585c20b9c23a83fc8237021444d88fb077e)))) (q (q (ReplayFast.packedGroup 6 0x3b2c0ba86691369011e33480468137001424b809b01d605c409f81590d821ad40e780f38cce0762075c2b503fe080410f8109036203ac0a440f18cce083204dc4a1019a015611a80050592125c0d381330d9a04fc06781b100a9008600d809b000a03c40028235043e049c32d8a8b13f625740108ace8137001404d80f192a229f44f68021156d026e0d184a1019a065204cc23502fd021e23d847513e101a608081e28057036c4dd401b803601a45a8802b151a125c333866116ae2d640578b4f1422089c21b897507a6129c3af87611d961ad403a81cf1696026457640698056006c11a866116b1017e21b809a8057006c3348b548037021c00d80f30cc200ac23d806915362e8c01d80af043e03c4070854b171e2dec5cb804d00be261421b8b6b023a0662087c43f037d03ce31b81c481130f1c0f64069805601a41e981ab08f619843a58afa8057198450f401b8cce021c044801d005608d400d8a99143a260c1e982c500ea047423d86c501fa1dec21d819116de045401e85b900de07dc5bc856102e62e0a044c667011102de162809b823a03f2044c087046a180c0e480b708f602240de809b01e61ce43598ecb00ea07cc00d40f3930602bc4bd409b95f202bc5784089810e072405b847b092e0594110801b01e602244bb401b8c620ad45b4809b02a208b400d8469028d02261f7803b01de16d410f80f30222065c0638b5d07a60e5c5ad83dd021e0222110c437058a047407e83c703da087c1114165846a2e540098af3007616d410f80b10a7a065c5b9816516d902de11a8937142e02dc0ea83d3058a047423a843701f9072611a8a9914ee2a4c4f2894b015e124423d873915220f4c0e441f3815e03cc5b041d5943a02bc50a40b7943a03cc509402b8b6a03bc091803b01e2116c14c854b016e00ac31085110c9d05961e2816481930b5c2b98650810f075405e80c90372093c3348a1b13022e2c21b8b93003a08ec2508af716ce033415782c516ee021c5c040c9892e075c127847b0cd226045c583d3094e1d7c3b086b50e1e088405d81f301922e02113c47b08ea2852111c3d31305088650d81cf15ed087642381ce843719a43338bbe842f199c51742158cc228c20e4c4370391083e1e98180841b19a45384205886e10f452f4201891a03bc04a41ff8176087c0ad41bf879e129a075c53d01d506ee5148437144d035615d80d4836f295421b8a52835b06ec05241a59656073c52d418d886e005a0b3c437094d04860d880ea81cb0efc4e140d58b7203940db86270c46088c12d40a9802e0a140df401f8912007a049c121015100962318469004a1862042c18d0e9d015e162805680ff04740d2807480af03542b480930d22176a003c2d90092059c02b829100fe02140d6800680ff169403f4167897e15b4008406d8a92153c0364025804a18d2026c5b50099054e2f0855e81af157c2f680830c45023616c808d08b61bc431a856b02cd02660a885ed0abe116c06b8098820b021437840f582a217b42af846508b615b42b580f5000e16c4082863e816f11742a581530c7a059c2ca408985e2342a029c4850a8602dc02984dd046d00d606780b3011200d20f9c66916ed07c63348bf283db0f4c4bc401b8bda1dc42af81f30a72006a023c9b517da2c940238a4c83d3265c0588b1083bb19844a341498cc205220edc6610cce3032094c3b704cd006e00d85730a3a04a2091c2bb0c6216d401d80f10a96048a0decb95170e02bc5c9409d8916027403241a3837a068a0acc66102b1056e330815a82631984098417381a205ca0ecc66114e906f6324865f0379075e3348a1a83ab19a454b41c9908e028a0e2c6610cce2e8a0dcc6690cc22e820cdc669175d05ae3348a5882bf19a4543415b8cd22d1a0acc05b169105560258a8a829319a453941418cce2ff2099c6670cd22d12098c6690cce308a093c9f9159a2a24010895a822f056c057817c816b02d40af405f8792017a087c10f016602d44fe410f85f624da00ac015128e02dc4b9410d87a607fa07fc3d303ad03e616780f8803b001400e40f58bce076a075c2af02a9028e23d84a681372da40a08b56800b0adc335800480c7018c4c24097930208e44e040958cc20252031c9c504722572002c005088e0b4c03180bb02e1025633489de80c701a43308062811f19844ae40698cc22612031c9c512ba00644dc405f878e26e2002c2b70cd60012006c0d11701001605180bb001a0adc10a808f0136038c16f829905360b041698063032a06ac24b81590d821ad404a810d00be01a40a4800502d6049a04ac0bb012a066c0f482fd021e001418c8127022e0d8a04ac4b901ea0252047c2b7042a1dc405180bb001a038c16f829905360b4c031808f01c60f6c1e980df012e06ac6778d7d066e39da047c1310266023c07f80048147003407586cd042a028c07183d9037106f63308ae8837306ac6ad41998416066407e40bd8cd202f20d5c661009d068e3348ae8831f199c5f040eb842a0adc16f82d30ae902e633480b881d315d400d86f8817b199c5cf40b98cce304a051c1c90cbe06e204bc0bd012e14540d54097835607640d140958cc20772006c2b70642003410a82b705be0a6c11a8575037a14ac078809908be07142d2863d03a901e6522843f14c501ae067820c809f013c06781ec809f) (ReplayFast.packedGroup 6 0x572007c3d3015e08d40108175001e3b2c5028a030ebe11d40c64021815e18dc113816503a9003e15483d304560b2406d81b1036e28d4007844f035900460048003057201a40158235002200bc0108a92805f02bc11a802f165a2bcc0b4826e805f08d4061820e80230f4c0578491002200bc54081ab0066165c0cb8a7a805f12441e981cf0162045435c84370d462a440458ac48023124423d80af008a004421d804115e22c5c01781eb1dc9010603b81cf026a2d82008c49108f6082c08a80b48007002411a8023092200ac16983d300b6000c02e804113f22a24566820f022a014c065818b08762b040378ab3033e07dc17e812b0bc6119423381c701c20042020c3d3046a01ac0ab8041147207a405b406b83c20b4c037819f0b9a04ac2f180ab010201ac03681b481032c54036c07f02f601b2035c20f0196084c274405d87a6124411a80d700ba27e4544818b022901760ab855f0ac217b40208a5b01a202a47728a4280830f4c0228b33003e2ffa001c02b00b6002411a802300ba02040018a0d03fa2872001c06b07a6124423d874b15f221f458a8b2b02ea0b240ce81830ad202a4360804103661ad400181030295017602d80e300ba02060938a9880bb016c11a802300d60172037c56b010603ec311406d8426082202ec5ed0abe08d408985111dca0f6c086831b1b1e362420c8d7c805701ec015809f005606243338009046a004c4ad894512e2270c0728053136e01144e580d7133e0b1403a811d0d8203f435a843b029626b408081e300de119404181f6808b1244022402b8cce002411a801300ba02bc034802b1266252c4a98949009601444a88597044900ae0578235002600ac49a893701b624f2015c02b12d204dc4b1402b80da04dc015897a80db25dc06d899880d305442f6845b0dda02840a9405d92b625c44c1802781b6270a007c13b00b9002603d800f013e00240ec80090cd200360b581f503ad0026004809f001d002600480bd001e0ae4115802700d2046c006815f07a6027408a8109087a14f40908a9680d311ec0b081190e9605da013c2d3018a1b3424580e90f5214d40e0400d88f619a41e98027041604a421b80cd08ca0032013caf71702007e068820e801b11ec0ba807704161b04598843b0d6a2c6c034814a8013003c11d80bd0456002407f800d02be027408c8180801b0f6407f80e30cd2031c0de807d001a3402004c0e305720b4c066848d0212153c2a4806d08ca020400480c901260e14013874d010a09b4092812d003e10341cc80a4817b068400782b90cd602e6182866912de036c4e040978cd2025a007c00f0072069c1e98195003a125c05e817501e23b2c3af86c10d6a069c115847b01460374137843b087a02e40aa81f30cce2fe2007c0f10266069c0ca82d30456073c3598ecb02ea02f4109866b05220a4c007814702de00fe33481be801f061c01f825f028a003c0bc41bf8cce302a0b2c105142502d6578813715dd00be09f85dd005d027605a81bf0922053435a8761013a2b2c55b843d0792028a04ec415002e10f40b68a87013a2afa094c16507a604a40de807c8253125c076843d146a04a45194165892e04fc36086b508f601dc0a680dd164a03b40b2402f855600bc03b826f163d01fe10c82c500fd06ae4f180511501041621b80b6815310ec054401183c206ac00840d98cd22a9a039c6611769011e02389f2807b0b64039820701b200f427b810483ff199c3308bc283fb036c52d41f98cd228b20fac0db1415076633489f68397199c5544051886e01420d6c491094e03f43b0811d0d6a2e9451a826f178d04a623b8128821f07640e540bf88ea043a02cc3cb00b1009614a8024806b08ac01a4029817e06b2001c029000507ce17e814b029a040405381f300de13b40c24065937201944e241f380de078c1f385c280af006c5148a2100ae28920f8c667176d07b615c8001009204242a4852903f107ae2f4800083d3298421b8a6683cf27cc21b89f0825f114409741d9886e10f45f641cb97e611045f441c98cc22aaa02ec21900ba01d20dfc47b08ee27b20dec5a30c0906160c2857a81c3084c07041b5815e28e20d5c0ab0a75066629881ee821703bc231845b043e00ec2da862f0c46189c29786fb03ee07d42ad84c70a6e03e43004077821601da0a7c14f045906463338a60831f11e423d8a0c82e710dc21e8b30828710f438340b5816a050c53e4165816607a2072c3d301c90556334818e828f19a43338bd28283299c03a8a388237124408d4115843a028a075c2b50cd503860fe81ca8133199c4ad4035803a006c00a80350132125c1e380e1140e016400940e180ce004a04cc01b002a00d4011809914922c840f8803b0a7a04840094099856a087c084853d008e004c0908176808f281c06d8a54806b0ad4010c013004627cc00e8a83009604840f38aba802b008400d8047000a00d433083c70132005403e403585a608d4002866901c200d4025896e81c306d40338a0a813319844b9804b128d011e010801b008e02640ca4047808e068c070866102aa27ea023c235000a057c334804b13ed008601080470035026e330814080ab19843348bfa808f001404d8047022203ac02a41118cc226e2075c497027e1b0435a81cf0cc22c9a02ac66114a1011e04d8005046a01540f580470d66)) (q (ReplayFast.packedGroup 6 0xb7c15c802a805f005c06d8010805b009c006402b8cb20032014c65d001500161098004804f198c007400180022672011c00112fd008600089b2803f00044e3401d8002255a00dc0011319005e000896c802b00044a04011800226fa007c00113ad003600089d8801700044ed4009800200b44ab89d700862672002c001001625fa001c00b00030014004800f043e0004001803b0a7a00341278011003a198456189fb15b202cc21b8017159d00460028009001e087c000800d0cc22b0c4fd8a8b00a62b3a007c001001a068a001c001001a023a000c00901d600240078005000603bc23980010036008c0028009000600340078001003600d410f824f086e198453180c117dd003e0048003002200140068071043e00ec29e8661001d004600480050006003410f8111078e00140048003001a000400a801b02160c5c01d854b009a0b2401a80ef08e6093c33089cd00be2682006c2d3088e00240758009000a003400181d90342057c0e7824f010e000401a8015003612440908587004100361698123046a042a001c00901d6000c0028009049e000401a80150036003405d817d002203fc1054011840a0304087400d8006000400d81751d961d7c0678009006a125c002824f07a619a4006820f02e6028a001c005002202ec07f8009000a093c008801d000600e40c48497094e1d7c76580968023002407580b8800b00440bf8009003e00440988171000a03540ab800100e2006c00e8203086e008e1e9820a803f0024008817102b203ac004801102e2000401a801b00ee03ca008c0090022007c0ca82350046199c1e989f900f6124454481150876062c0cc8ab2803f0264008c07b092e0b4c0048011046a11240118027005200f40a781570cce039400f8437094e1d7c3b08ecb0d6a01d40a081cf1629007e5ff8b33003e0642014c0270022002411a8023092e000400d8175019e1b0476586b50ebe0f4c33381a501b615a4506818f0152028c58e84370a6207bc599402780220b4c004823508920624013803d029e00a433380e48053008c33389cb020a267a013c0010036199c01389708023069c09980f107a60604068803e801300a401880010022002401580bb07a60014014802f015e02340e1801b01c62a7c08d83d915422a8c54e80d306d604f41f08c6f18e606a2004c009005200c600081c8801300bc11a802b015e00440148001154229e455183d30012279a017c02900020362015c0290002072a008c011005300a415c802b005e00c405d801d006610dc1e98001022e082c190801a806700cc014802f015e000409c403380560004017803100520f4c046801b003a02ec00280af022e082c03e81bb086e02cc5d540318056000401882150cc20f4c587818101a201ca018c029006200bc057802b000208d407a800707a600dc0198ba71766041c0c1403793fe2bf458080f7160500ce0198a251442058c5114033801206040688bb0806300ac000801b02ea1b0435a8031000208540e78661161d00c60158001003605d436086b5005200bc057823500d200c458381cf145100c61e9801b02ea3b2c3af86c10d6a125c01881cf00ad00c64ff8b05086e028a017c02f013e00a2017c02b0052125c000801b005e02ec0cd805903f100be0158001003605d436086b5005e073c0fc402f800219a4585402b80520ae400086690cc2263c4c9893906ae00ac00d8211000e262c4b08053131100ae000802b12c202ec4c58019131100ae00080db131500a600081ff00f600ac014800103fe086c11a8023042e01dc0e7801b0d663b2c1e98075001207c406b8667175100ae0008667161900a6000866713210046000894c800710540a1400180220ae433580290022000c0008149015e00ac01783d30cc211d450f89fb14a2082c0338437003a283a017c0010cc200440018149015e00ac23a8029143e27ec1e9820b00f210dc0f6811e8057000c3308a62800300a40088003005602bc0008031005e198413786b50ec211ec01983d31516001400e819302cd00ce13786b31d9611ec0ba808915f6011400e402f8006039c017803301ba1acc765813f03f500ce001866117dd00c600180310cc22a6c0258ac28063073c3598ecb02ea1984044847b0006013c3a54001802200ac05782b9000602ec0008109009212342a486430b2e00cc01b80510062074405040378006198459a403380220ae424686430b2e042429e802b015e00a409081cf0d6e1ad41b48761005e014401980bf087e04ba019c0030cc22dc40f68b96805f000c3308b8e805700a400882b9000606e4015805501ba1acc7658175034500ae0018109017614f4090815a8053004415c866b000607740018011012a02bc014826f0d663b2c33080628053000c01b4011800603cc0018171002200e40ac817f003e076a008c00302fe125c23d81710262071409f86c11d961ad43af80dd0296073c0a6826f013604040ac80a70406007400880df05fa078c0c283e707d2038c2a681d3039a00a431280910a3e0d8a00bc47700c209ac00b400989220022010c6b30d6a3b2c3b0817502da129a008c491079e10ec253400f92e601944a34009886e0452001c07b00060ae43358009000600ac11a80690022003c0238a16801f0f4c05782350922003c0f389e313ca27a404384a705861d7c37589ef01a6) (q (ReplayFast.packedGroup 3 0x2c003807b00090006003800f000200a2002c029001d000616986310026007400380010036005c1278025003e00240ef80f9000a06bc0ce8010802f001c01640018026001c00780010cc60032000c007001e00740768001057200443b8800501b6006400b80bb0041001e0038021003a008c00c80108047001c0108015004600e4005c01100a6005a003c00b046a004c169801d002a00ac0f2800700720014006801706ae11242a08293003600bc00f80d700de00040cf82090b9a05ec03f402f84de1e7c056402b8016004400e802301b601ec00b400b803a002c01580230cb2003405d802e8057002c0f2800505a2) (ReplayFast.packedGroup 0 0x600040038026800300040038015001a001425080cd0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21464 : (runProg 6 (evenMask 217) (s21464,get4 s21464 0) p21464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h56 h64 h72 h76 h80 h84 h96 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u20 := (R u84 Z989 84)
  have u92 := (R u96 (R u84 (R u76 Z1456 76) 84) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4150 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1186,(R Z5092 u78 78),Z1186,Z1186⟩,⟨Z2161,(R (R Z5823 u103 103) u112 112),Z2161,Z2161⟩,⟨Z3051,Z7493,Z3051,Z3051⟩⟩,⟨⟨Z154,Z4363,Z154,Z154⟩,⟨(R u29 Z1473 29),(R Z5215 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R Z6190 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3331,(R Z7665 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z459,(R Z4643 u103 103),Z459,Z459⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z6893,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3582⟩,⟨⟨(R Z957 u20 20),(R Z4823 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1945,(R Z5563 u103 103),Z1945,Z1945⟩,⟨(R u56 Z2846 56),Z7139,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),(R Z5115 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,(R Z5868 u112 112),Z2212,Z2212⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7574 u24 24),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4415,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1494 93),(R Z5240 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z6418,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3393,Z7760,Z3393,Z3393⟩⟩,⟨⟨(R u76 Z541 76),Z4722,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z7056 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩,⟨⟨(R u84 Z1034 84),(R Z4848 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1975,Z5585,Z1975,Z1975⟩,⟨Z2970,Z7219,Z2970,Z2970⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4231 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R (R Z5152 u78 78) u112 112),Z1353,Z1353⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨(R Z3206 u128 128),Z7606,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z292,Z4492,Z292,Z292⟩,⟨Z1553,(R Z5283 u79 79),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6472 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4763 u72 72) u78 78) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1832,(R Z5501 u112 112),Z1832,Z1832⟩,⟨(R u56 Z2749 56),(R Z7095 u24 24),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3716⟩,⟨⟨Z1095,(R (R Z4880 u72 72) u103 103),Z1095,Z1095⟩,⟨Z2039,Z5651,Z2039,Z2039⟩,⟨Z2993,Z7322,Z2993,Z2993⟩,(R Z4009 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4332,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1400,(R Z5176 u78 78),Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z6114,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (R Z7645 u24 24) u108 108),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4591 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5304 u79 79) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6678,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4800 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1866 u108 108),Z5525,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2787,(R Z7114 u24 24),Z2787,Z2787⟩,Z3759⟩,⟨⟨Z1145,(R Z4903 u72 72),Z1145,Z1145⟩,⟨(R u45 Z2084 45),Z5786,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3024,(R Z7340 u24 24),Z3024,Z3024⟩,(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4159 u78 78) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1196,(R (R Z5097 u78 78) u112 112),Z1196,Z1196⟩,⟨Z2182,(R (R Z5831 u103 103) u112 112),Z2182,Z2182⟩,⟨Z3060,(R Z7507 u24 24),Z3060,Z3060⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4368,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1477 29),(R Z5220 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R Z6248 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,(R Z7676 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R Z481 u12 12),Z4652,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1762,(R Z5438 u112 112),Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R Z6979 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3591⟩,⟨⟨(R u84 Z969 84),(R Z4829 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1950,(R Z5567 u112 112),Z1950,Z1950⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7145 u108 108),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4194 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1304,(R Z5121 u78 78),Z1304,Z1304⟩,⟨Z2234,Z5958,Z2234,Z2234⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7588,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z249,Z4420,Z249,Z249⟩,⟨(R u29 Z1505 29),(R Z5245 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6432,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3401,Z7771,Z3401,Z3401⟩⟩,⟨⟨(R u76 Z548 76),Z4727,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1820,(R (R Z5483 u103 103) u112 112),Z1820,Z1820⟩,⟨Z2662,Z7060,Z2662,Z2662⟩,Z3651⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z4862 u72 72),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1990,Z5596,Z1990,Z1990⟩,⟨Z2976,(R Z7232 u24 24),Z2976,Z2976⟩,Z3889⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4243 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1357 u92 92),(R Z5159 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2268 u12 12),Z6030,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3211,Z7610,Z3211,Z3211⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4506,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1567 29),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R Z6486 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩,⟨⟨(R Z693 u16 16),(R (R Z4769 u72 72) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1836,Z5508,Z1836,Z1836⟩,⟨Z2768,Z7099,Z2768,Z2768⟩,Z3724⟩,⟨⟨(R Z1117 u24 24),(R Z4886 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2045,(R Z5681 u103 103),Z2045,Z2045⟩,⟨Z2997,Z7326,Z2997,Z2997⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4342,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1408 u92 92),(R Z5182 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),(R Z6124 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z7650 u24 24),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z354,Z4611,Z354,Z354⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5311 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6684,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3533⟩,⟨⟨Z883,(R Z4806 u72 72),Z883,Z883⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u56 Z2797 56),(R Z7120 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3773⟩,⟨⟨Z1165,(R (R Z5061 u78 78) u79 79),Z1165,Z1165⟩,⟨(R u109 Z2116 109),Z5796,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3030,(R Z7347 u92 92),Z3030,Z3030⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4167 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1229 96),(R Z5102 u78 78),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2186 u108 108),(R Z5846 u112 112),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 Z3064 64),Z7559,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u76 Z176 76),Z4400,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1485 93),(R Z5228 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6362,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3355,(R (R Z7698 u92 92) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z499 76),Z4683,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1782,Z5445,Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R Z7041 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩,⟨⟨(R u84 Z1016 84),(R Z4836 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1963,(R Z5572 u112 112),Z1963,Z1963⟩,⟨(R u113 Z2921 113),(R Z7155 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4204 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1321,(R Z5126 u78 78),Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z5978,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7593,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z261,Z4447,Z261,Z261⟩,⟨(R u29 Z1509 29),(R Z5271 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z6456 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3427,(R Z7797 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4732,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1824,Z5491,Z1824,Z1824⟩,⟨(R u84 Z2674 84),Z7064,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3679⟩,⟨⟨(R u29 Z1044 29),(R Z4870 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2001,(R Z5625 u103 103),Z2001,Z2001⟩,⟨Z2983,Z7257,Z2983,Z2983⟩,(R (R Z3982 u72 72) u79 79)⟩⟩,⟨⟨⟨Z87,(R Z4248 u79 79),Z87,Z87⟩,⟨Z1368,(R Z5164 u78 78),Z1368,Z1368⟩,⟨(R u45 Z2302 45),(R Z6054 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3259 u128 128),(R (R Z7635 u24 24) u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z309,(R Z4560 u103 103),Z309,Z309⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5292 u79 79),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2521 113),(R Z6510 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩,⟨⟨Z742,(R (R Z4775 u72 72) u79 79),Z742,Z742⟩,⟨Z1847,Z5515,Z1847,Z1847⟩,⟨Z2778,Z7103,Z2778,Z2778⟩,Z3730⟩,⟨⟨Z1132,(R Z4891 u72 72),Z1132,Z1132⟩,⟨(R u56 Z2049 56),(R Z5701 u112 112),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3005,(R (R Z7332 u24 24) u92 92),Z3005,Z3005⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4350 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1412,(R Z5190 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6138,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R Z7655 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4623 u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1723,Z5424,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3542⟩,⟨⟨(R u84 Z920 84),(R Z4811 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 Z1905 109),Z5550,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2835 u120 120),(R Z7126 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3797⟩,⟨⟨(R Z1172 u24 24),(R (R Z5066 u78 78) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2138,(R Z5802 u112 112),Z2138,Z2138⟩,⟨Z3034,Z7364,Z3034,Z3034⟩,(R (R Z4122 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4179 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),(R (R Z5110 u78 78) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z5855 u112 112),Z2197,Z2197⟩,⟨(R u64 Z3070 64),(R Z7570 u24 24),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z183 84),Z4410,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1489 93),(R Z5233 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),(R Z6406 u92 92),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3375,Z7735,Z3375,Z3375⟩⟩,⟨⟨Z512,(R Z4702 u112 112),Z512,Z512⟩,⟨Z1800,(R Z5468 u112 112),Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R Z7046 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3635⟩,⟨⟨(R u84 Z1025 84),(R (R Z4841 u72 72) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1969,(R Z5578 u112 112),Z1969,Z1969⟩,⟨Z2953,(R Z7176 u24 24),Z2953,Z2953⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4222 u79 79) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1330,(R Z5136 u78 78),Z1330,Z1330⟩,⟨Z2245,Z5994,Z2245,Z2245⟩,⟨(R u64 Z3169 64),Z7600,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z269,Z4464,Z269,Z269⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5278 u79 79),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2508 113),(R Z6464 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,Z7844,Z3455,Z3455⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4755 u72 72) u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1828,Z5496,Z1828,Z1828⟩,⟨(R u113 Z2720 113),Z7086,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3684⟩,⟨⟨(R u93 Z1070 93),(R Z4875 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u56 Z2033 56),Z5637,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2988,(R Z7308 u24 24),Z2988,Z2988⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4314,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,(R (R Z5169 u78 78) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z6086,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R (R Z7639 u24 24) u92 92),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z323,Z4582,Z323,Z323⟩,⟨(R u93 Z1594 93),(R Z5297 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6610,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩,⟨⟨(R Z748 u16 16),(R (R Z4781 u72 72) u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1856,Z5520,Z1856,Z1856⟩,⟨(R Z2782 u120 120),(R Z7109 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3739⟩,⟨⟨Z1139,(R (R Z4896 u72 72) u112 112),Z1139,Z1139⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z5760,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3015,(R (R Z7336 u24 24) u108 108),Z3015,Z3015⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4359,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R Z5209 u79 79),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2332 45),Z6170,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3324,(R Z7661 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z408 1),(R Z4638 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1736,Z5429,Z1736,Z1736⟩,⟨Z2575,(R Z6849 u108 108),Z2575,Z2575⟩,Z3572⟩,⟨⟨Z934,(R Z4817 u72 72),Z934,Z934⟩,⟨Z1931,Z5557,Z1931,Z1931⟩,⟨(R u56 Z2841 56),Z7133,(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3823⟩,⟨⟨Z1180,(R (R Z5071 u78 78) u79 79),Z1180,Z1180⟩,⟨Z2152,Z5814,Z2152,Z2152⟩,⟨Z3043,Z7372,Z3043,Z3043⟩,(R Z4134 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4152 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1191,(R (R Z5094 u78 78) u103 103),Z1191,Z1191⟩,⟨Z2171,(R Z5826 u103 103),Z2171,Z2171⟩,⟨Z3052,(R (R Z7501 u24 24) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z4364,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u29 Z1474 29),(R Z5216 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6214,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,(R (R Z7667 u24 24) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z465,(R Z4644 u103 103),Z465,Z465⟩,⟨Z1756,(R Z5435 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2586 49),(R Z6905 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3585⟩,⟨⟨(R Z959 u20 20),(R Z4824 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1946,(R Z5564 u103 103),Z1946,Z1946⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7140,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4186 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1287 93),(R Z5118 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z5872,Z2215,Z2215⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7576 u24 24),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z4416,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1496 93),(R Z5241 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 Z2441 64),Z6420,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3395,Z7761,Z3395,Z3395⟩⟩,⟨⟨(R u76 Z542 76),Z4723,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1817 u103 103),(R Z5476 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R Z7057 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z4859 u72 72),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1983,Z5586,Z1983,Z1983⟩,⟨Z2972,(R (R Z7227 u24 24) u92 92),Z2972,Z2972⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4232 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1354 u92 92),(R Z5155 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2264 u12 12),Z6014,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3207 u128 128),Z7607,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4494 u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1564 29),(R Z5284 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z6474 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩,⟨⟨Z688,(R (R Z4765 u72 72) u78 78),Z688,Z688⟩,⟨Z1833,(R Z5502 u112 112),Z1833,Z1833⟩,⟨(R u56 Z2750 56),(R Z7096 u92 92),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3718⟩,⟨⟨Z1101,(R (R Z4881 u72 72) u103 103),Z1101,Z1101⟩,⟨(R u56 Z2040 56),Z5652,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2994,Z7323,Z2994,Z2994⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4334,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1403,(R Z5177 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z6118,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z7646 u24 24),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4599,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5305 u79 79) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6681,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4801 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1868 u108 108),Z5526,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2793 56),(R Z7116 u24 24),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3761⟩,⟨⟨Z1146,(R (R Z5058 u78 78) u79 79),Z1146,Z1146⟩,⟨(R u45 Z2095 45),Z5788,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3026,(R Z7341 u24 24),Z3026,Z3026⟩,(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4160 u78 78) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1198,(R Z5099 u78 78),Z1198,Z1198⟩,⟨(R Z2183 u108 108),(R Z5835 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3061,(R Z7509 u24 24),Z3061,Z3061⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4370,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u29 Z1481 29),(R Z5221 u79 79),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2361 109),Z6274,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3341,(R Z7680 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R Z483 u12 12),Z4663,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1763,Z5440,Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6993,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3593⟩,⟨⟨(R u84 Z970 84),(R (R Z4830 u72 72) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1951,Z5569,Z1951,Z1951⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7146,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4198 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,(R (R Z5122 u78 78) u112 112),Z1307,Z1307⟩,⟨Z2235,Z5962,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7589,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z257,Z4422,Z257,Z257⟩,⟨(R u29 Z1506 29),(R Z5246 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z6436,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3405,Z7772,Z3405,Z3405⟩⟩,⟨⟨(R Z564 u79 79),Z4728,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1821,(R Z5486 u103 103),Z1821,Z1821⟩,⟨(R u84 Z2663 84),(R Z7061 u108 108),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3672⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R (R Z4863 u72 72) u112 112),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1996,Z5618,Z1996,Z1996⟩,⟨Z2978,(R Z7233 u24 24),Z2978,Z2978⟩,(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4244 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1359 u92 92),(R (R Z5160 u78 78) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2297 45),Z6034,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3216 64),Z7625,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z300,Z4508,Z300,Z300⟩,⟨(R u29 Z1568 29),(R (R Z5289 u79 79) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R Z6488 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩,⟨⟨(R Z694 u16 16),(R (R Z4770 u72 72) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1837,Z5509,Z1837,Z1837⟩,⟨Z2769,(R Z7100 u108 108),Z2769,Z2769⟩,Z3726⟩,⟨⟨(R Z1118 u24 24),(R Z4887 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u56 Z2046 56),(R (R Z5682 u103 103) u112 112),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2998,Z7327,Z2998,Z2998⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4344,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1409 u92 92),(R (R Z5184 u78 78) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6126 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R Z3287 u32 32) 64),(R Z7652 u24 24),(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩,⟨⟨Z357,Z4616,Z357,Z357⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5312 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6719 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3536⟩,⟨⟨Z901,(R Z4807 u72 72),Z901,Z901⟩,⟨(R u45 Z1873 45),Z5531,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2828,(R (R Z7121 u92 92) u108 108),Z2828,Z2828⟩,Z3787⟩,⟨⟨Z1167,(R (R Z5063 u78 78) u79 79),Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R Z5797 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3031,Z7353,Z3031,Z3031⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4168 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u84 Z1232 84) 96),(R Z5103 u78 78),(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨(R Z2188 u108 108),Z5850,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3065 64),(R (R Z7567 u24 24) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4401 u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1486 93),(R Z5229 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),Z6382,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3357,(R Z7725 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z500 76),Z4687,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1788,(R Z5449 u112 112),Z1788,Z1788⟩,⟨(R u113 Z2603 113),Z7043,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩,⟨⟨(R u84 Z1019 84),(R Z4837 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1964,Z5574,Z1964,Z1964⟩,⟨(R u113 Z2928 113),Z7165,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4206 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1322,(R Z5129 u78 78),Z1322,Z1322⟩,⟨(R Z2239 u108 108),(R Z5982 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7597,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z262,Z4448,Z262,Z262⟩,⟨(R u29 Z1510 29),(R Z5275 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z6458 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,Z7810,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z4751 u72 72) u78 78) u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨(R Z2675 u120 120),Z7066,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3680⟩,⟨⟨(R u29 Z1056 29),(R (R Z4871 u72 72) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2002,(R Z5626 u103 103),Z2002,Z2002⟩,⟨Z2984,(R Z7258 u108 108),Z2984,Z2984⟩,(R (R Z3984 u72 72) u79 79)⟩⟩,⟨⟨⟨Z88,(R Z4250 u79 79),Z88,Z88⟩,⟨Z1369,(R (R Z5165 u78 78) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R Z6058 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7636 u24 24) u92 92) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z310,Z4564,Z310,Z310⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5293 u79 79) u112 112),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2522,(R Z6514 u92 92),Z2522,Z2522⟩,Z3496⟩,⟨⟨(R Z745 u16 16),(R (R Z4777 u72 72) u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1848,(R Z5516 u112 112),Z1848,Z1848⟩,⟨Z2779,Z7105,Z2779,Z2779⟩,Z3733⟩,⟨⟨Z1133,(R Z4892 u72 72),Z1133,Z1133⟩,⟨(R u56 Z2050 56),Z5705,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3006,(R Z7333 u24 24),Z3006,Z3006⟩,(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4351 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1417,(R Z5191 u78 78),Z1417,Z1417⟩,⟨Z2329,Z6139,Z2329,Z2329⟩,⟨Z3320,(R Z7656 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4624 u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1729,Z5425,Z1729,Z1729⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3563⟩,⟨⟨(R u84 Z921 84),(R Z4812 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 Z1906 109),Z5553,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7128,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3799⟩,⟨⟨(R Z1173 u24 24),(R (R Z5067 u78 78) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2145,Z5804,Z2145,Z2145⟩,⟨Z3037,Z7365,Z3037,Z3037⟩,(R (R Z4123 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4180 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1260 29),(R Z5112 u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2198,(R Z5856 u112 112),Z2198,Z2198⟩,⟨(R u64 Z3071 64),(R (R Z7571 u24 24) u108 108),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4411,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1490 93),(R Z5234 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6412,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3382,(R Z7741 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z524,(R Z4704 u112 112),Z524,Z524⟩,⟨(R Z1812 u103 103),Z5470,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z7047,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3637⟩,⟨⟨(R u84 Z1027 84),(R Z4843 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1971,(R Z5579 u112 112),Z1971,Z1971⟩,⟨Z2964,Z7206,Z2964,Z2964⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4223 u79 79) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1332,(R (R Z5149 u78 78) u103 103),Z1332,Z1332⟩,⟨Z2247,Z5998,Z2247,Z2247⟩,⟨Z3183,Z7601,Z3183,Z3183⟩⟩,⟨⟨Z270,Z4466,Z270,Z270⟩,⟨(R u93 Z1531 93),(R Z5279 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R (R Z6466 u24 24) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,Z7846,Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4758 u72 72) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1829,Z5497,Z1829,Z1829⟩,⟨Z2731,Z7087,Z2731,Z2731⟩,Z3688⟩,⟨⟨(R u93 Z1076 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2034,(R Z5645 u112 112),Z2034,Z2034⟩,⟨Z2989,Z7311,Z2989,Z2989⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1383,(R (R Z5170 u78 78) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z6088,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3267 64),(R (R Z7641 u24 24) u92 92),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z326,Z4584,Z326,Z326⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5300 u79 79),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u49 Z2528 49),(R Z6634 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4782 u72 72) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1857,Z5522,Z1857,Z1857⟩,⟨(R Z2783 u120 120),(R Z7110 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3741⟩,⟨⟨Z1142,(R (R Z4897 u72 72) u112 112),Z1142,Z1142⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R Z5761 u103 103),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3019,(R Z7337 u24 24),Z3019,Z3019⟩,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨Z139,Z4360,Z139,Z139⟩,⟨(R u29 Z1468 29),(R Z5212 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z6182,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,(R Z7662 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z429,(R Z4639 u103 103),Z429,Z429⟩,⟨Z1737,Z5430,Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R Z6856 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩,⟨⟨Z936,(R Z4819 u72 72),Z936,Z936⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7135,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩,Z3826⟩,⟨⟨Z1181,(R (R Z5072 u78 78) u79 79),Z1181,Z1181⟩,⟨Z2156,Z5815,Z2156,Z2156⟩,⟨Z3044,(R Z7377 u108 108),Z3044,Z3044⟩,(R Z4138 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4156 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1193,(R Z5095 u78 78),Z1193,Z1193⟩,⟨Z2179,(R (R Z5829 u103 103) u112 112),Z2179,Z2179⟩,⟨(R u64 Z3057 64),(R Z7503 u24 24),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z163 u12 12),Z4366,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1475 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),Z6238,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3335,(R (R Z7669 u24 24) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z466,(R Z4648 u103 103),Z466,Z466⟩,⟨Z1759,Z5436,Z1759,Z1759⟩,⟨(R u49 Z2587 49),(R (R Z6971 u24 24) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3586⟩,⟨⟨(R Z960 u20 20),(R Z4825 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1947,(R Z5565 u103 103),Z1947,Z1947⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7141,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4187 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1292 93),(R (R Z5119 u78 78) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,Z5935,Z2230,Z2230⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z7579 u92 92),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z244,Z4418,Z244,Z244⟩,⟨(R u93 Z1497 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2452 64),Z6428,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3397,(R Z7769 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u76 Z546 76),Z4724,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,⟨Z2628,Z7058,Z2628,Z2628⟩,Z3647⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R (R Z4860 u72 72) u103 103),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1984,(R Z5590 u103 103),Z1984,Z1984⟩,⟨Z2973,(R Z7229 u24 24),Z2973,Z2973⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4234 u79 79) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1355 u92 92),(R Z5156 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2266 u12 12),Z6018,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3208 u128 128),Z7608,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4502,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1565 29),(R (R Z5285 u79 79) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z6478 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩,⟨⟨Z689,(R (R Z4766 u72 72) u78 78),Z689,Z689⟩,⟨Z1834,Z5506,Z1834,Z1834⟩,⟨Z2754,Z7097,Z2754,Z2754⟩,Z3719⟩,⟨⟨Z1114,(R (R Z4882 u72 72) u103 103),Z1114,Z1114⟩,⟨Z2041,Z5669,Z2041,Z2041⟩,⟨Z2995,Z7324,Z2995,Z2995⟩,(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4336,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1406,(R (R Z5178 u78 78) u112 112),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6120,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3276 64),(R Z7647 u24 24),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4600,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5306 u79 79) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6682,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1869 u108 108),(R Z5527 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2795 56),(R Z7118 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3763⟩,⟨⟨Z1148,(R (R Z5059 u78 78) u79 79),Z1148,Z1148⟩,⟨(R u109 Z2110 109),(R Z5793 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3028,(R Z7344 u92 92),Z3028,Z3028⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4163 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1200,(R Z5100 u78 78),Z1200,Z1200⟩,⟨(R Z2184 u108 108),(R Z5837 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3062,Z7531,Z3062,Z3062⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4394,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u29 Z1483 29),(R Z5222 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z6350,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,(R Z7683 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z488 76),Z4668,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z7029,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3594⟩,⟨⟨(R u84 Z971 84),(R (R Z4833 u72 72) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1961,Z5570,Z1961,Z1961⟩,⟨(R u49 Z2895 49),Z7148,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4200 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1310,(R Z5124 u78 78),Z1310,Z1310⟩,⟨(R Z2236 u108 108),Z5966,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7591,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z258,(R Z4439 u103 103),Z258,Z258⟩,⟨(R u29 Z1507 29),(R Z5252 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2494 49),(R (R Z6450 u24 24) u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3413,(R Z7776 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4730,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1822,Z5488,Z1822,Z1822⟩,⟨Z2668,Z7062,Z2668,Z2668⟩,Z3674⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R Z4866 u72 72),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1998,(R Z5620 u112 112),Z1998,Z1998⟩,⟨Z2979,(R Z7234 u24 24),Z2979,Z2979⟩,(R (R Z3979 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4246 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R Z5162 u78 78),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6046,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,(R (R Z7633 u24 24) u92 92),Z3237,Z3237⟩⟩,⟨⟨Z302,Z4510,Z302,Z302⟩,⟨(R u29 Z1569 29),(R (R Z5290 u79 79) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R Z6494 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩,⟨⟨(R Z695 u16 16),(R (R Z4771 u72 72) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1838,(R Z5513 u103 103),Z1838,Z1838⟩,⟨Z2770,Z7101,Z2770,Z2770⟩,Z3727⟩,⟨⟨(R Z1119 u24 24),(R Z4888 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 Z2047 56),Z5697,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,Z7328,Z2999,Z2999⟩,(R (R Z4018 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4347,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1410 u92 92),(R (R Z5185 u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),Z6130,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,(R (R Z7653 u24 24) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z360,Z4619,Z360,Z360⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5418,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6736 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3538⟩,⟨⟨(R Z906 u20 20),(R (R Z4808 u72 72) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u45 Z1885 45),Z5545,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2831,(R Z7122 u92 92),Z2831,Z2831⟩,Z3793⟩,⟨⟨(R Z1169 u24 24),(R (R Z5064 u78 78) u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),Z5799,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3032,Z7362,Z3032,Z3032⟩,(R Z4047 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4171 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u84 Z1238 84) 96),(R Z5108 u78 78),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2189,Z5851,Z2189,Z2189⟩,⟨Z3066,(R Z7568 u24 24),Z3066,Z3066⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4402 u112 112),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1487 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R Z6402 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,Z7733,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z501 76),Z4688,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1789,Z5452,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z7044,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3632⟩,⟨⟨(R u84 Z1021 84),(R Z4839 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1966,Z5575,Z1966,Z1966⟩,⟨Z2942,Z7168,Z2942,Z2942⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4214 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1323,(R (R Z5130 u78 78) u103 103),Z1323,Z1323⟩,⟨(R Z2240 u108 108),(R Z5986 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7598 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z263,Z4459,Z263,Z263⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5276 u79 79),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2506 113),(R Z6460 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z7825 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4753 u72 72) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1826,Z5493,Z1826,Z1826⟩,⟨(R u113 Z2708 113),(R Z7083 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩,⟨⟨(R u29 Z1057 29),(R Z4873 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2030,(R Z5631 u103 103),Z2030,Z2030⟩,⟨Z2985,Z7285,Z2985,Z2985⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4251 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1370,(R (R Z5166 u78 78) u103 103),Z1370,Z1370⟩,⟨(R u45 Z2304 45),Z6070,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3261 u128 128),(R (R Z7637 u24 24) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z320,Z4568,Z320,Z320⟩,⟨(R u93 Z1590 93),(R Z5295 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6550,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R Z746 u16 16),(R (R Z4778 u72 72) u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,Z5518,Z1850,Z1850⟩,⟨Z2780,(R (R Z7107 u24 24) u92 92),Z2780,Z2780⟩,Z3735⟩,⟨⟨Z1134,(R Z4893 u72 72),Z1134,Z1134⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5706,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3008,(R Z7334 u24 24),Z3008,Z3008⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4352 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5192 u78 78),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2330 45),(R Z6142 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,(R Z7658 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4627 u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1734,(R Z5426 u112 112),Z1734,Z1734⟩,⟨(R u113 Z2557 113),(R Z6841 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩,⟨⟨(R u84 Z923 84),(R Z4813 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1920 u103 103),(R Z5554 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7130 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3800⟩,⟨⟨Z1175,(R (R (R Z5068 u78 78) u79 79) u112 112),Z1175,Z1175⟩,⟨Z2150,Z5806,Z2150,Z2150⟩,⟨Z3038,Z7366,Z3038,Z3038⟩,(R (R Z4124 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4182 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1266 29),(R Z5113 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨Z3072,(R Z7572 u24 24),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z195 1),Z4412,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1491 93),(R Z5238 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),Z6414,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3385,Z7742,Z3385,Z3385⟩⟩,⟨⟨Z531,(R Z4706 u112 112),Z531,Z531⟩,⟨(R Z1813 u103 103),Z5471,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z7054,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨(R u84 Z1028 84),(R (R Z4844 u72 72) u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1972,(R Z5580 u112 112),Z1972,Z1972⟩,⟨Z2965,(R Z7215 u24 24),Z2965,Z2965⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4227 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1342,(R Z5150 u78 78),Z1342,Z1342⟩,⟨Z2248,(R Z6002 u108 108),Z2248,Z2248⟩,⟨Z3201,Z7602,Z3201,Z3201⟩⟩,⟨⟨Z272,Z4467,Z272,Z272⟩,⟨(R u93 Z1533 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4760 u72 72) u78 78) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1830,Z5498,Z1830,Z1830⟩,⟨Z2734,(R Z7088 u108 108),Z2734,Z2734⟩,Z3710⟩,⟨⟨(R u93 Z1077 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2037,(R Z5646 u112 112),Z2037,Z2037⟩,⟨Z2990,(R Z7320 u24 24),Z2990,Z2990⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4322,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1384,(R (R Z5173 u78 78) u112 112),Z1384,Z1384⟩,⟨(R u109 Z2314 109),Z6094,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7643 u24 24),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4588,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5301 u79 79),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u49 Z2529 49),Z6654,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4783 u72 72) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1860,Z5523,Z1860,Z1860⟩,⟨(R Z2784 u120 120),(R (R Z7111 u24 24) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3756⟩,⟨⟨Z1143,(R Z4901 u72 72),Z1143,Z1143⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R Z5781 u112 112),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3022,(R Z7338 u24 24),Z3022,Z3022⟩,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨Z141,Z4361,Z141,Z141⟩,⟨(R u29 Z1470 29),(R Z5213 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),(R Z6186 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3326,(R Z7663 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z440 65),(R Z4640 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1749,Z5431,Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z6876,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3578⟩,⟨⟨Z953,(R Z4820 u72 72),Z953,Z953⟩,⟨Z1940,(R Z5560 u103 103),Z1940,Z1940⟩,⟨(R u56 Z2843 56),Z7137,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3829⟩,⟨⟨Z1182,(R Z5088 u78 78),Z1182,Z1182⟩,⟨Z2158,Z5816,Z2158,Z2158⟩,⟨Z3047,Z7390,Z3047,Z3047⟩,(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4158 u78 78) u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1195,(R Z5096 u78 78),Z1195,Z1195⟩,⟨Z2180,(R (R Z5830 u103 103) u112 112),Z2180,Z2180⟩,⟨(R u64 Z3058 64),(R Z7504 u24 24),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R Z164 u20 20),Z4367,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1476 29),(R Z5219 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2339 45),(R Z6246 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3337,(R (R Z7671 u24 24) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z478,Z4651,Z478,Z478⟩,⟨Z1761,Z5437,Z1761,Z1761⟩,⟨(R u49 Z2588 49),(R Z6974 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3589⟩,⟨⟨(R u84 Z967 84),(R Z4828 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1948,Z5566,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7143,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩,Z3847⟩⟩,⟨⟨⟨Z35,(R Z4188 u78 78),Z35,Z35⟩,⟨(R u93 Z1293 93),(R Z5120 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z7580 u92 92),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z247,Z4419,Z247,Z247⟩,⟨(R u93 Z1499 93),(R Z5244 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u16 16),Z6430,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3399,Z7770,Z3399,Z3399⟩⟩,⟨⟨(R u76 Z547 76),Z4726,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1819,Z5480,Z1819,Z1819⟩,⟨(R Z2652 u20 20),Z7059,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3649⟩,⟨⟨(R u84 Z1038 84),(R Z4861 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1987,Z5592,Z1987,Z1987⟩,⟨Z2975,(R Z7230 u24 24),Z2975,Z2975⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4242 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1356 u92 92),(R Z5158 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2267 u12 12),Z6022,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3209,Z7609,Z3209,Z3209⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4503,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1566 29),(R (R Z5286 u79 79) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R Z6482 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩,⟨⟨(R Z692 u16 16),(R (R Z4767 u72 72) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1835,Z5507,Z1835,Z1835⟩,⟨Z2759,Z7098,Z2759,Z2759⟩,Z3722⟩,⟨⟨(R Z1116 u24 24),(R (R Z4884 u72 72) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u56 Z2044 56),(R Z5680 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2996,(R Z7325 u108 108),Z2996,Z2996⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4338 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1407 u92 92),(R Z5181 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6122 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z7648 u24 24),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4604 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5310 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6683,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4805 u72 72) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1870 u108 108),Z5529,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2796 56),(R Z7119 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3765⟩,⟨⟨Z1160,(R (R Z5060 u78 78) u79 79),Z1160,Z1160⟩,⟨(R u109 Z2115 109),(R Z5795 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3029,(R (R Z7346 u92 92) u108 108),Z3029,Z3029⟩,(R Z4043 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4164 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1228 84),(R Z5101 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2185 u108 108),(R Z5844 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z3063 64),(R Z7532 u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4396,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1484 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6354 u24 24),Z2382,Z2382⟩,⟨Z3352,(R Z7697 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z489 76),Z4671,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1770,Z5442,Z1770,Z1770⟩,⟨Z2600,Z7040,Z2600,Z2600⟩,Z3595⟩,⟨⟨Z988,(R Z4835 u72 72),Z988,Z988⟩,⟨Z1962,Z5571,Z1962,Z1962⟩,⟨Z2916,Z7150,Z2916,Z2916⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4202 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1315,(R Z5125 u78 78),Z1315,Z1315⟩,⟨(R Z2237 u108 108),Z5974,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7592,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z259,(R Z4440 u103 103),Z259,Z259⟩,⟨(R u29 Z1508 29),(R (R Z5253 u79 79) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),(R Z6454 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,Z7789,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z593 76),Z4731,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1823,(R Z5489 u112 112),Z1823,Z1823⟩,⟨(R u84 Z2669 84),Z7063,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3675⟩,⟨⟨Z1042,(R (R Z4868 u72 72) u103 103),Z1042,Z1042⟩,⟨Z1999,Z5622,Z1999,Z1999⟩,⟨Z2982,(R Z7236 u24 24),Z2982,Z2982⟩,(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4247 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1367,(R Z5163 u78 78),Z1367,Z1367⟩,⟨(R u45 Z2300 45),Z6050,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3258 u128 128),(R (R Z7634 u24 24) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z308,(R Z4558 u103 103),Z308,Z308⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5291 u79 79) u103 103),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2519 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3493⟩,⟨⟨Z741,(R (R Z4774 u72 72) u79 79),Z741,Z741⟩,⟨Z1845,Z5514,Z1845,Z1845⟩,⟨Z2777,Z7102,Z2777,Z2777⟩,Z3729⟩,⟨⟨(R Z1121 u24 24),(R (R Z4889 u72 72) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2048,(R Z5700 u112 112),Z2048,Z2048⟩,⟨Z3003,Z7329,Z3003,Z3003⟩,(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4349 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1411 u92 92),(R (R Z5186 u78 78) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),Z6137,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R Z7654 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z366,Z4620,Z366,Z366⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6821 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3540⟩,⟨⟨(R Z907 u20 20),(R Z4810 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z1886 45),Z5549,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7125 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3794⟩,⟨⟨(R Z1171 u24 24),(R (R (R Z5065 u78 78) u79 79) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2136,Z5801,Z2136,Z2136⟩,⟨Z3033,(R Z7363 u108 108),Z3033,Z3033⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4178 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,(R Z5109 u78 78),Z1254,Z1254⟩,⟨Z2191,Z5852,Z2191,Z2191⟩,⟨(R u64 Z3069 64),(R Z7569 u24 24),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4403 u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1488 93),(R Z5232 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z6404 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,(R Z7734 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z510 u78 78),Z4691,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨(R u113 Z2605 113),Z7045,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩,⟨⟨(R u84 Z1022 84),(R Z4840 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1967,Z5576,Z1967,Z1967⟩,⟨Z2946,Z7175,Z2946,Z2946⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4216 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1329,(R (R Z5133 u78 78) u112 112),Z1329,Z1329⟩,⟨Z2243,Z5990,Z2243,Z2243⟩,⟨Z3158,Z7599,Z3158,Z3158⟩⟩,⟨⟨Z267,Z4462,Z267,Z267⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5277 u79 79) u103 103),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2507 113),(R Z6462 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,Z7835,Z3454,Z3454⟩⟩,⟨⟨Z618,(R (R Z4754 u72 72) u78 78),Z618,Z618⟩,⟨Z1827,(R Z5494 u112 112),Z1827,Z1827⟩,⟨(R u113 Z2714 113),Z7085,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3683⟩,⟨⟨Z1065,(R Z4874 u72 72),Z1065,Z1065⟩,⟨Z2032,Z5636,Z2032,Z2032⟩,⟨Z2986,Z7307,Z2986,Z2986⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4252 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1374,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1374,Z1374⟩,⟨(R u45 Z2306 45),Z6082,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,(R (R Z7638 u24 24) u92 92),Z3263,Z3263⟩⟩,⟨⟨Z321,Z4580,Z321,Z321⟩,⟨(R u93 Z1592 93),(R Z5296 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6582,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4779 u72 72) u79 79) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1851,Z5519,Z1851,Z1851⟩,⟨(R Z2781 u120 120),(R Z7108 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3738⟩,⟨⟨Z1137,(R (R Z4895 u72 72) u112 112),Z1137,Z1137⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5754,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3009,(R Z7335 u24 24),Z3009,Z3009⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4358,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R Z5208 u79 79),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2331 45),Z6150,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3322,(R (R Z7660 u24 24) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4628 u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1735,Z5428,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6848,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩,⟨⟨Z926,(R Z4814 u72 72),Z926,Z926⟩,⟨Z1924,Z5556,Z1924,Z1924⟩,⟨(R (R Z2838 u103 103) u120 120),Z7131,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3813⟩,⟨⟨Z1177,(R (R Z5070 u78 78) u79 79),Z1177,Z1177⟩,⟨Z2151,(R Z5810 u112 112),Z2151,Z2151⟩,⟨Z3042,Z7368,Z3042,Z3042⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4183 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R Z5114 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,(R Z5867 u112 112),Z2211,Z2211⟩,⟨Z3080,(R Z7573 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z207 1),Z4414,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1493 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),Z6416,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3392,(R Z7748 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z534 u12 12),(R Z4708 u112 112),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1814 u103 103),Z5474,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z7055,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩,⟨⟨(R u84 Z1031 84),(R Z4847 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1974,Z5584,Z1974,Z1974⟩,⟨Z2967,Z7218,Z2967,Z2967⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4228 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1351,(R Z5151 u78 78),Z1351,Z1351⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨(R Z3205 u128 128),(R Z7605 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z283,(R Z4483 u103 103),Z283,Z283⟩,⟨(R u93 Z1535 93),(R Z5282 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R Z6470 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4761 u72 72) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1831,(R Z5500 u112 112),Z1831,Z1831⟩,⟨(R u56 Z2745 56),Z7089,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3715⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4878 u72 72) u103 103) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u56 Z2038 56),Z5650,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2991,(R Z7321 u92 92),Z2991,Z2991⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4330,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1386,(R Z5175 u78 78),Z1386,Z1386⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3270 64),(R Z7644 u24 24),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4590 u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z5302 u79 79),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u49 Z2530 49),Z6674,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4799 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R Z5524 u103 103),Z1863,Z1863⟩,⟨(R Z2786 u120 120),(R Z7112 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3758⟩,⟨⟨Z1144,(R Z4902 u72 72),Z1144,Z1144⟩,⟨Z2083,(R Z5782 u112 112),Z2083,Z2083⟩,⟨Z3023,(R Z7339 u24 24),Z3023,Z3023⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨Z148,Z4362,Z148,Z148⟩,⟨(R u29 Z1472 29),(R (R Z5214 u79 79) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),(R Z6188 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,(R Z7664 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z455,(R Z4642 u103 103),Z455,Z455⟩,⟨Z1750,Z5433,Z1750,Z1750⟩,⟨(R u49 Z2578 49),(R Z6889 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3581⟩,⟨⟨Z954,(R (R Z4821 u72 72) u112 112),Z954,Z954⟩,⟨Z1943,(R (R Z5561 u103 103) u112 112),Z1943,Z1943⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7138 u108 108),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩,Z3830⟩,⟨⟨Z1184,(R Z5089 u78 78),Z1184,Z1184⟩,⟨Z2159,(R Z5821 u103 103),Z2159,Z2159⟩,⟨Z3049,Z7492,Z3049,Z3049⟩,(R Z4143 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21464 ok21464)
