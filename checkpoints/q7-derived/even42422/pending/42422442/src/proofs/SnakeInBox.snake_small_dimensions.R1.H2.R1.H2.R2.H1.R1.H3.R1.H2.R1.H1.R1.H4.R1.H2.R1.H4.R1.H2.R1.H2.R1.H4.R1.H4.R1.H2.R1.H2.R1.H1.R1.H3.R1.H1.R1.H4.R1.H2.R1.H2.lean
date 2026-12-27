import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s38079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 792716007721582612) (lf 57349)) (node (lf 100615985488007) (lf 918829986595848227) (lf 1098992666073038928) (lf 100615985488007)) (node (lf 105015642742935) (lf 6715398554930970476572) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951430) (lf 963886874261880896) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 11208417415) (lf 3522875) (lf 828759098526203926) (lf 11208417415)) (node (lf 999903581552459918) (lf 116554675683395) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 6715425577628246376478) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 882790749048438804) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112710479126669) (lf 3457393) (lf 135253889826896) (lf 112710479126669)) (node (lf 15771984011) (lf 100065222246416) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453641) (lf 963882476215304232) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 108862053744710) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 8707755006783841157158) (lf 14161207443)) (node (lf 7717953587) (lf 783709904489005080) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132676) (lf 109962840309806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007253) (lf 7305793433487435923464) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1204359) (lf 3326231) (lf 7305649324896429572116) (lf 1204359)) (node (lf 48932092846103) (lf 954862082686738484) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542185) (lf 100066027552796) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210438467608) (lf 117661971955796) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 135250937036836) (lf 79791760605869319544422404)) (node (lf 88255274378863047984037892) (lf 6346382602065745772560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 10603724830) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1107970730551590934) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3359103) (lf 8560036937906308562980) (lf 25840603750411)) (node (lf 130303739125901) (lf 5829873772398985314328) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 810742495222071340) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458493610) (lf 792711608869699592) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190675) (lf 783715955963707422) (lf 1062950678941237304) (lf 99516071190675)) (node (lf 64325524299813) (lf 918817891968090136) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912724066449) (lf 7822239241346715402292) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880279) (lf 81373255860236) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 7231952420594004721684) (lf 2483200005)) (node (lf 828746454143238280) (lf 548928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 7896125283639350624284) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1071941932593037320) (lf 1827019) (lf 1827019))) (node (node (lf 1138699) (lf 3408215) (lf 1441880) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 86871082516496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 810742494416699432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 16375832692) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206245908618) (lf 878301992559493136) (lf 8560172045895129923620) (lf 783713206245908618)) (node (lf 61026049777679) (lf 6715326495137909162008) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996939) (lf 954857684640202796) (lf 5167996939) (lf 5167996939)) (node (lf 909359) (lf 9127526408) (lf 909359) (lf 909359))) (node (node (lf 7822122132367603810436) (lf 89620801650718) (lf 130853695766616) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 963853889584152600) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 117659824472116) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 936845488912203788) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 114359276273686) (lf 1543577607)) (node (lf 85837127663780156267462668) (lf 13691805772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 86867861372958) (lf 4362575901) (lf 4362575901)) (node (lf 1810637) (lf 10403037198) (lf 1810637) (lf 1810637))) (node (node (lf 24740957888517) (lf 3473761) (lf 114362363281476) (lf 24740957888517)) (node (lf 31338833158153) (lf 94567664025616) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 918834384642424872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 1044926383417786406) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316510998665) (lf 13087473688) (lf 936845490657034278) (lf 97316510998665)) (node (lf 7010555477762724118670) (lf 83569326489624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 98967723868206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 13087014952) (lf 9003083065844430651448) (lf 47830836371463)) (node (lf 65424633258023) (lf 918820090991149084) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 12214599734) (lf 48934106587207) (lf 48934106587207)) (node (lf 3285391) (lf 114358739402766) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 11812372500) (lf 155655)) (node (lf 6715326495144419672198) (lf 954858789453594670) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 7896125307828606435400) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 1122313) (lf 3440961) (lf 828744800714293270) (lf 1122313)) (node (lf 352291) (lf 6346364587667236257808) (lf 352291) (lf 352291)) (node (lf 516127) (lf 98966650126366) (lf 516127) (lf 516127)) (node (lf 843877) (lf 1098963531162615828) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3195253) (lf 16509747288) (lf 112711552835717)) (node (lf 59926403964965) (lf 918813493921579024) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852101) (lf 786472) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 1044949473161969744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465171) (lf 918841536836894748) (lf 1044926379995103270) (lf 29139004465171)) (node (lf 12282388627) (lf 98966247473176) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 112161863598126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443416757) (lf 7674737322161552801800) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335435) (lf 3391773) (lf 9076536755975767752724) (lf 1335435)) (node (lf 48932092846089) (lf 100066497396790) (lf 48932092846089) (lf 48932092846089)) (node (lf 11511025036863824265240) (lf 900805692213428252) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761931) (lf 698134917183275016) (lf 761931) (lf 761931))) (node (node (lf 110510650499207) (lf 3342663) (lf 108862791794726) (lf 110510650499207)) (node (lf 125906229502117) (lf 702640711002193936) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 109961766567966) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1441819) (lf 1990891) (lf 1990891))) (node (node (lf 9961448981879765196806) (lf 3473791) (lf 96768029818916) (lf 9961448981879765196806)) (node (lf 103915728511117) (lf 6641530511643681980440) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 7822230229749414133804) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 6789068426640514777096) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136283283) (lf 878301993499017246) (lf 936856486444400708) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 83569326686232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027391120) (lf 12080119860) (lf 14027391120) (lf 14027391120)) (node (lf 16577650871) (lf 11812306956) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 8781478922788425629716) (lf 10000343173)) (node (lf 237595) (lf 116561319460928) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 10469769244) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 10403020812) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3211609) (lf 16376004724) (lf 9597722763)) (node (lf 127005338427527) (lf 783705503087001616) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111478853765) (lf 94564442800168) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 828752501791981604) (lf 15906709733) (lf 15906709733))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9002902910864219226148) (lf 9346855575561)) (node (lf 11142328850567594852366) (lf 86871619387416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772246155) (lf 109962706092076) (lf 15772246155) (lf 15772246155)) (node (lf 16040935598) (lf 6125057697579801018376) (lf 16040935598) (lf 16040935598))) (node (node (lf 7822230220957885309060) (lf 107214463729704) (lf 1108019660563857524) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 6715326497336932417564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 900819985864589366) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986864191) (lf 882782498684698636) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 134150485868566) (lf 2617368583)) (node (lf 990895282651873428) (lf 14227767331) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 774706001621647390) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 882790748645785614) (lf 6510338135) (lf 6510338135))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 135253084520516) (lf 81000833945388945089052676)) (node (lf 10920724715757726105608) (lf 783705504295010320) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035945575462789314) (lf 109955995140136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 891813891691561016) (lf 7986864231) (lf 7986864231))) (node (node (lf 936828446616682632) (lf 963877532842246168) (lf 1107982276497424422) (lf 936828446616682632)) (node (lf 8781505959783715618958) (lf 7379472332187444281368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 819750793988456494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 64328208916533) (lf 891809492369981448) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 87421443301523) (lf 810742495423397932) (lf 891820484265033796) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 85768349745180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 918844280247222336) (lf 65426915254343) (lf 65426915254343)) (node (lf 3350935) (lf 130851414065166) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3522833) (lf 9932832788) (lf 548883)) (node (lf 7896026205551489900678) (lf 819754091852234787) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 7379508363183486566428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 954873078608461896) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 22541666164743) (lf 3547567) (lf 101166076067876) (lf 22541666164743)) (node (lf 1400995) (lf 684626312492679184) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 819741997895434270) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 747682760361295894) (lf 843843) (lf 843843))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 135255768875116) (lf 7527046280383705464964)) (node (lf 11068532857727317475340) (lf 109960827043856) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 6715398563727063498796) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 134150821412952) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 954852741669879836) (lf 1107976775717814310) (lf 46732801155093)) (node (lf 31339638579237) (lf 819738699360550936) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388905489) (lf 116559910174766) (lf 44535388905489) (lf 44535388905489)) (node (lf 134705544077493) (lf 8560226073697495678984) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1089541) (lf 3522845) (lf 7305658332095684329492) (lf 1089541)) (node (lf 10330573028832560971784) (lf 12214362166) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416622745) (lf 963856087936139292) (lf 12416622745) (lf 12416622745)) (node (lf 778267) (lf 10402988040) (lf 778267) (lf 778267))) (node (node (lf 110511187370117) (lf 3457357) (lf 129753513033766) (lf 110511187370117)) (node (lf 1026919682631049378) (lf 711647908646338576) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042086981) (lf 918821191845249054) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 13154607172) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365063) (lf 878287698908119056) (lf 7305739405685070168100) (lf 87420906365063)) (node (lf 6936768500368374268044) (lf 7526974227183351070744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747652) (lf 7527091331768779194412) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307900154029) (lf 9076464691784659927048) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 918821190502998046) (lf 1044943977013116998) (lf 99516071190661)) (node (lf 99517816152213) (lf 112160387203096) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 109963242962996) (lf 16309199059) (lf 16309199059)) (node (lf 2023657) (lf 130851279847436) (lf 2023657) (lf 2023657)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 936830092259754004) (lf 11074117765)) (node (lf 1302683) (lf 13423108168) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 774706000279437342) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 882790748511567884) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3359067) (lf 114361557975096) (lf 13624270987)) (node (lf 1035927981061849222) (lf 918813493921382416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 963865983540641832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 1044925283906158628) (lf 16443613413) (lf 16443613413))) (node (node (lf 1224988445433233416) (lf 878287699444989976) (lf 1107975676206186532) (lf 1224988445433233416)) (node (lf 97318524477583) (lf 774702701744554008) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162635) (lf 7896125292435443646508) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449944145) (lf 738665111585325064) (lf 7449944145) (lf 7449944145))) (node (node (lf 30238650343447) (lf 109962102112296) (lf 9002902921859335503928) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 86871887822876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 963870381587300406) (lf 134704470204565) (lf 134704470204565)) (node (lf 210014103650366) (lf 81373390077966) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 7231862349700968775702) (lf 4765048839)) (node (lf 34636696838159) (lf 14362001475) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548461) (lf 7895981169550786134046) (lf 1548461) (lf 1548461)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 3342691) (lf 129755660517446) (lf 112709673787531)) (node (lf 3020251147) (lf 7895990169053459496976) (lf 3020251147) (lf 3020251147)) (node (lf 1035945575395639430) (lf 117653516058664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1098979474550980664) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248239752) (lf 89620666974236) (lf 828753596807315494) (lf 936845489248239752)) (node (lf 11879694508) (lf 7895981166252251250712) (lf 11879694508) (lf 11879694508)) (node (lf 130305886871693) (lf 7896026214343152943150) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724904574675183108148) (lf 1098975075229401096) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985504407) (lf 13087637548) (lf 1044942872669519940) (lf 100615985504407)) (node (lf 105015777091751) (lf 774704902110019612) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 109957605818432) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 6789149494732342476814) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 135249863294996) (lf 1204357)) (node (lf 31337759301653) (lf 918833285130903604) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 7896017197248293535772) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972287513) (lf 13690994764) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 40134926016521) (lf 3260741) (lf 11006574628) (lf 40134926016521)) (node (lf 29139809902597) (lf 7822104113566684741648) (lf 29139809902597) (lf 29139809902597)) (node (lf 175926223028280) (lf 7896026205547059920926) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 85222218203158) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3449251) (lf 792724804888477732) (lf 1171471)) (node (lf 97318390292621) (lf 7822338300747308433424) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 7822203208151649861676) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 1108016360619688046) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801122309) (lf 963877533110681628) (lf 891813893100847160) (lf 46732801122309)) (node (lf 33538930286629) (lf 7822239225953552613400) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510223433) (lf 954858784957300782) (lf 6510223433) (lf 6510223433)) (node (lf 7986798679) (lf 9003056017858387312648) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 9076545763175022510100) (lf 4630585349)) (node (lf 101715094446217) (lf 100062001020963) (lf 101715094446217) (lf 101715094446217)) (node (lf 499755) (lf 7896107269240841109532) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 882790748243132424) (lf 1810643) (lf 1810643))) (node (node (lf 900799099506311300) (lf 3391829) (lf 12349472824) (lf 900799099506311300)) (node (lf 1368103) (lf 6715326490739862650896) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 7896161313535881281566) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 1269848) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 783715955024183312) (lf 9002839860469435924516) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 702645111196188696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 819749696624312364) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1067481769849749676) (lf 11812274184) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 954849988058832926) (lf 1071971072335528016) (lf 117108525670533)) (node (lf 103916265447573) (lf 116558433779736) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 7822338320538517733428) (lf 1744981) (lf 1744981)) (node (lf 2007225) (lf 8781388846397831544844) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 91269531746326) (lf 13221798021)) (node (lf 10478020865789331144716) (lf 963880284506996808) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855787295240175770) (lf 86865713889310) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241755165) (lf 1098963530625744908) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888523) (lf 3318163) (lf 130854232637496) (lf 24740957888523)) (node (lf 57727112241189) (lf 6641602564839673528336) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 12080021544) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 828753601303609382) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015053) (lf 107212584779800) (lf 9076897052742051069988) (lf 97316511015053)) (node (lf 131403519221903) (lf 918817891967893528) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 11543511084) (lf 59928820162629) (lf 59928820162629)) (node (lf 202317522337872) (lf 6789149491433807593480) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 47832447000599) (lf 116559171977256) (lf 1098979471933505592) (lf 47832447000599)) (node (lf 31339772698647) (lf 774704900767809564) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 7822338321638029361206) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 91268994875406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 792724803948953622) (lf 13355786375)) (node (lf 122606218043535) (lf 786499) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 7527055295275178770462) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 10403086356) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 86321394720901) (lf 3309929) (lf 127557308317776) (lf 86321394720901)) (node (lf 11611234443) (lf 7822230214356251344912) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 954873077803057192) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 783712100156727324) (lf 9002839861568947552294) (lf 10134659219)) (node (lf 11879678096) (lf 7527055291976643887128) (lf 11879678096) (lf 11879678096)) (node (lf 130306155323533) (lf 11677466670) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662549) (lf 828737104132898824) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782161559) (lf 810743601377476654) (lf 8560226107782356140102) (lf 118209782161559)) (node (lf 135802102669479) (lf 7822194192156302082076) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 112156629106752) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293449) (lf 9076626824669780443150) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 9076473705580984451092) (lf 90117)) (node (lf 118208171532423) (lf 918829992434565166) (lf 1108019656671527000) (lf 118208171532423)) (node (lf 135802505322663) (lf 783712101364776988) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 116554675683392) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13355901063) (lf 3350935) (lf 936845489583292438) (lf 13355901063)) (node (lf 8191210140077751713934) (lf 5756068777307456864272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516151) (lf 810734798640676894) (lf 516151) (lf 516151)) (node (lf 1585320401457348688) (lf 85222083985428) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552868493) (lf 3482023) (lf 15570108504) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 7822239221555506102288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 112156629106728) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 89620667170844) (lf 8781541983078813581350) (lf 14161436819)) (node (lf 12282405043) (lf 810731500105793560) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 7822320302841473335342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007221) (lf 7674728314962298044424) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335431) (lf 3424537) (lf 738671708655091732) (lf 1335431)) (node (lf 31337759285257) (lf 954870335466537012) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 7822239228152575868956) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210304249880) (lf 14227865684) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 79791760605869320014209030) (lf 3227975) (lf 11812519974) (lf 79791760605869320014209030)) (node (lf 88255274414891845003001860) (lf 6420169578360718196752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 954849988058808350) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 11006148635) (lf 1990887) (lf 1990887))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 9002758795676143108132) (lf 9961376916589078724614)) (node (lf 103915728511141) (lf 702645107438092312) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 7379508371979579588652) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 81372987424776) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 878297595452440606) (lf 1098979475960266808) (lf 117108257235091)) (node (lf 64325524299797) (lf 10201071640) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027423944) (lf 819754094670823476) (lf 14027423944) (lf 14027423944)) (node (lf 16577880247) (lf 82472767504396) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 7305739396888977145876) (lf 4630683653)) (node (lf 101165338640520) (lf 1597504) (lf 101165338640520) (lf 101165338640520)) (node (lf 11584834534455200006170) (lf 918820092333621276) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 1098963530357309448) (lf 1826971) (lf 1826971))) (node (node (lf 1006739467) (lf 3424599) (lf 15570698344) (lf 1006739467)) (node (lf 88859811120685952352403462) (lf 7822131135164449013776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 918828887084204072) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 16509747227) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908614) (lf 918841536031588368) (lf 9076680879959936892964) (lf 783713206245908614)) (node (lf 11142112669538808283150) (lf 711652308303462424) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12175328511995280900106) (lf 963864884029161516) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040935654) (lf 127552476479496) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230220957885309074) (lf 86867861594142) (lf 134152230699096) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 711654505716105244) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 12080382004) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941725) (lf 96766419206156) (lf 1941725) (lf 1941725)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 10067050518) (lf 2617319431)) (node (lf 103914386137229) (lf 954875276826345539) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 6420241643651337650206) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 738675560569667598) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932933) (lf 3490145) (lf 13154058308) (lf 42333143932933)) (node (lf 57728185999397) (lf 7822194185559232315408) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023060679) (lf 12214255656) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 108863463579718) (lf 7986815079) (lf 7986815079))) (node (node (lf 114908697043081) (lf 954846689523687448) (lf 96768164036646) (lf 114908697043081)) (node (lf 8781505959783715651750) (lf 6641602569237720039448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 7822230230848925761582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16309182643) (lf 9002758780282980319240) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 783720904101576748) (lf 9076870042139403075640) (lf 47832447049751)) (node (lf 65424633258007) (lf 10469310492) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 7896161326730020814902) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293443) (lf 9530179598) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 101165002326036) (lf 286727)) (node (lf 7895918115861830975622) (lf 963865983540641827) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 7822203199355556839452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 918844281589432392) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 13745036271623) (lf 3473729) (lf 9076626829067826954262) (lf 13745036271623)) (node (lf 417827) (lf 6420151563962208682000) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 7822230222052832739358) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 1107970730417373204) (lf 942181) (lf 942181))) (node (node (lf 112711552966797) (lf 3277173) (lf 130857453863016) (lf 112711552966797)) (node (lf 59926403915789) (lf 9664200720) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 963886874261880872) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 127553751547992) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 10940022812) (lf 1062940778773020710) (lf 46731190509587)) (node (lf 16308953267) (lf 7822230218754297856024) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 7822338317239982850094) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547861) (lf 891787498916200456) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 3440925) (lf 792724803814735892) (lf 1335443)) (node (lf 10330428896601853558792) (lf 918834390481076278) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107974297) (lf 918820090991345692) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 698136016694919176) (lf 761883) (lf 761883))) (node (node (lf 110511187370119) (lf 3195211) (lf 114360350015526) (lf 110511187370119)) (node (lf 125905692565637) (lf 7526974222785304559632) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 112160789856286) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1441947) (lf 1925315) (lf 1925315))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 1044931881579905060) (lf 9961448981879698046982)) (node (lf 130304007577741) (lf 6715317487938654404632) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 7896017206044386557996) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 7231790284410349322248) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321931657349) (lf 89620801388574) (lf 107763951403076) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 109961363914776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912656949392) (lf 954862082686713908) (lf 114912656949392) (lf 114912656949392)) (node (lf 1112522164304265398) (lf 101164465455116) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 9002839851673342902292) (lf 11074084997)) (node (lf 253979) (lf 117653516058659) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 7896161312436369653788) (lf 1548443) (lf 1548443)) (node (lf 999920077649821850) (lf 738675560435449868) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 11476770955) (lf 3277145) (lf 16510222454) (lf 11476770955)) (node (lf 819750800901554310) (lf 810727101253877776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377247941) (lf 819750793317302312) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 882795697320525860) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898509) (lf 954870333050617872) (lf 1044925280483475492) (lf 44531361898509)) (node (lf 11142328850567594819598) (lf 7822131139562495524888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1053954476615417994) (lf 7896107278036934131756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040902830) (lf 792723703497785352) (lf 16040902830) (lf 16040902830))) (node (node (lf 1237015) (lf 100066497314856) (lf 882806687940509752) (lf 1237015)) (node (lf 9002857885867424759956) (lf 711654507326717980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 918834384642506806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 210014640652382) (lf 936825694213242892) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 135249997512726) (lf 4764852231)) (node (lf 990895282651873420) (lf 14228414548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 7527046288075924013086) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 891797947900542990) (lf 794719) (lf 794719))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 114362497499206) (lf 81000834017446539126980612)) (node (lf 10920940896786378424328) (lf 7527055287578597376016) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 963880284776317062) (lf 112155286831144) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 101165472350264) (lf 7449927751) (lf 7449927751))) (node (node (lf 7674638247921714299016) (lf 107212585041944) (lf 7231952430489609371686) (lf 7674638247921714299016)) (node (lf 8781505959233624260750) (lf 7527046284777389129752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 7527091332868290822190) (lf 114912724082885) (lf 114912724082885)) (node (lf 1675403390463279188) (lf 936845488643768328) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 100615582834835) (lf 819749701120606252) (lf 8560181070686570725444) (lf 100615582834835)) (node (lf 101717107957927) (lf 6420241642551826022428) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 13422362688) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 135249460641806) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490067) (lf 127553281785876) (lf 77978150488493595035746308)) (node (lf 7896026205551422750854) (lf 819754099167117364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 963880277863219272) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 22541129293829) (lf 3178821) (lf 107763145932836) (lf 22541129293829)) (node (lf 1466531) (lf 7379382255796850196496) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 7379517371482252951582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 828747553654112278) (lf 942147) (lf 942147))) (node (node (lf 7527046286980976582794) (lf 3277175) (lf 134156391448686) (lf 7527046286980976582794)) (node (lf 11068532865973856059404) (lf 7822320286348798918672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 783720897457799212) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 135250333057112) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004465157) (lf 954848888547205148) (lf 9003056034351061729318) (lf 29139004465157)) (node (lf 29140480991253) (lf 7379517368183718068248) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 117659421818926) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 1044909887320686600) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3359007) (lf 747678907909849108) (lf 872488965)) (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717040857240) (lf 85768349941788) (lf 101717040857240) (lf 101717040857240)) (node (lf 680011) (lf 738675560167014408) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 3490125) (lf 130853024677926) (lf 110511187435657)) (node (lf 1026915284114751620) (lf 6346391609265000529936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412128261) (lf 116558836432926) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 13288824902) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 711647910458277904) (lf 828752497295687716) (lf 96216999387271)) (node (lf 8707709976289488486564) (lf 85772107743256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936859236700815496) (lf 100067101294636) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676941) (lf 792716006916276232) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235077) (lf 10940039198) (lf 1107994371796418630) (lf 117108257235077)) (node (lf 134702322573477) (lf 7822338305145354944536) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 7822320306140008218676) (lf 14295916691) (lf 14295916691)) (node (lf 2023609) (lf 134149814779916) (lf 2023609) (lf 2023609)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 9076870022348193775636) (lf 13221601413)) (node (lf 1269907) (lf 13423370312) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 783713199668396062) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 85221547114508) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 12348751928) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 9664004112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 95663954444328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1071946881670430756) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080250851340) (lf 89620398538776) (lf 9003056033251550101540) (lf 1225023080250851340)) (node (lf 131403519221927) (lf 819738698689347608) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 918828888426643500) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315726417) (lf 8560027915313891016712) (lf 7315726417) (lf 7315726417))) (node (node (lf 47830836387863) (lf 109955995164712) (lf 8781587028970692018232) (lf 47830836387863)) (node (lf 1499191) (lf 7822131141761518780444) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 100062001102902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720439936224313406) (lf 9076464695083194810382) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 738672808166719510) (lf 9597689991)) (node (lf 10551960982613777399830) (lf 14362894422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548445) (lf 774706003769131038) (lf 1548445) (lf 1548445)) (node (lf 778271) (lf 1098963530759962638) (lf 778271) (lf 778271))) (node (node (lf 95118293049483) (lf 3539301) (lf 130855172161606) (lf 95118293049483)) (node (lf 7181017131) (lf 810727102059282448) (lf 7181017131) (lf 7181017131)) (node (lf 1646665) (lf 6442975272) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1107986673805738040) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 107212853018652) (lf 8560118003799113007142) (lf 1204243)) (node (lf 97318457409680) (lf 774702705234247704) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510062301381) (lf 819750796135940142) (lf 121510062301381) (lf 121510062301381)) (node (lf 1675403389523623988) (lf 1107982274484158472) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 118208171548823) (lf 954857684640227372) (lf 1062957271447437380) (lf 118208171548823)) (node (lf 105015777091735) (lf 7379472334386467536924) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 13690830912) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 936845489046421518) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 6125057704176870785044) (lf 1335429)) (node (lf 48929945346069) (lf 12080021539) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558569) (lf 810733701276532764) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287234073) (lf 7896161338824648720460) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 40134926082057) (lf 3293509) (lf 127554355527716) (lf 40134926082057)) (node (lf 29140078338053) (lf 7895891089861657165840) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223011896) (lf 819742000042917918) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 1044920335768289302) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204107) (lf 3187075) (lf 6789149506826970382372) (lf 17043571204107)) (node (lf 130304007577771) (lf 116557896908816) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745161) (lf 7895990184446622285868) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 76974940848136) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 89620801191966) (lf 936849889374634040) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 7896026202248525037592) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 963865984212058158) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 9076897037348888281096) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 828759098391986196) (lf 1409392645)) (node (lf 828746454143238280) (lf 100062001127478) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499739) (lf 900805693824106524) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 891797947497889800) (lf 1810635) (lf 1810635))) (node (node (lf 900803497552822404) (lf 3424597) (lf 13154779204) (lf 900803497552822404)) (node (lf 30239724216359) (lf 711647910256951312) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926090784102505085681668) (lf 954849988864278558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 15570526312) (lf 7852630117) (lf 7852630117))) (node (node (lf 6420178585566483398790) (lf 878297594512916496) (lf 9076626836764408348708) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 6346391613663047041048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249731208) (lf 900814488306450476) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 954870333990141982) (lf 1098992670099800144) (lf 117110136348821)) (node (lf 101716973625493) (lf 117657945423896) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610195) (lf 7896125296833490157620) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443580601) (lf 6789149493632830849036) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 11812388886) (lf 7231862348606289805445)) (node (lf 10478164980977407000588) (lf 13690830883) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 900806791724859422) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1107970729880502284) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957921293) (lf 3375457) (lf 134152767569976) (lf 24740957921293)) (node (lf 31338833174537) (lf 6715389541134645952528) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 963869282075574312) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 882796796832153638) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 918817891968114712) (lf 828759099599945766) (lf 97316511015049)) (node (lf 96218744414351) (lf 10200875032) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 7896161321232462676012) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317388120144) (lf 7231871349203642138632) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 30238650327059) (lf 116561319460904) (lf 1107986671322464312) (lf 30238650327059)) (node (lf 65424767508519) (lf 783712100156768284) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 918834385984782390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 11812323342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 6789149499130388987926) (lf 10134610055)) (node (lf 855771350710796430) (lf 1597536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 95668115193886) (lf 4362592287) (lf 4362592287)) (node (lf 53332555800657) (lf 738675560972320788) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95117487743109) (lf 3342697) (lf 129756331606096) (lf 95117487743109)) (node (lf 15772000427) (lf 819734301314039824) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 963880277192015912) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1071964473856475204) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 9076626837863919976486) (lf 12013707411)) (node (lf 1466419) (lf 95667712540696) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 954858784151830574) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662517) (lf 8560117987306438590472) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488019) (lf 819750800632234030) (lf 1044943972181147718) (lf 100615985488019)) (node (lf 135802102669463) (lf 7895981168451274506268) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 14227767360) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 9076897040647423164430) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 90169885884436) (lf 548869)) (node (lf 118209782210711) (lf 11678277678) (lf 9076897093423981297774) (lf 118209782210711)) (node (lf 135801968320663) (lf 7379481341585722294300) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 117654187327552) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 13356032135) (lf 3375425) (lf 96767090294806) (lf 13356032135)) (node (lf 303139) (lf 5829855753602429288464) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7379508364282998194206) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 1044920335634071572) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 3539315) (lf 15972810840) (lf 95118293049477)) (node (lf 1417261) (lf 819734303461523472) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 14227767336) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 85766403784732) (lf 9002902911963730853926) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7379508360984463310872) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 7896107279136445759534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443547861) (lf 882780299661443080) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597575) (lf 3490073) (lf 8560027921910960783380) (lf 1597575)) (node (lf 48929945329673) (lf 963877534721294388) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339638497305) (lf 7896026204447548293148) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 14362083414) (lf 778333) (lf 778333))) (node (node (lf 79791760605869320014209028) (lf 3260743) (lf 101166210285606) (lf 79791760605869320014209028)) (node (lf 88255274414894044026257412) (lf 6641530507245635469328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 963857187447767070) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 11007123492) (lf 1892547) (lf 1892547))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 828759099465728036) (lf 9961448974183116652550)) (node (lf 97318390243469) (lf 6346382606463792283672) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 7527082324569524437036) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930564993069) (lf 6124985639985762959368) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516339626131) (lf 810734798842003486) (lf 1107986675215024184) (lf 99516339626131)) (node (lf 64324987297813) (lf 954846689523925016) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912656949392) (lf 900818886352961588) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781975) (lf 90169349013516) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 828743701202665492) (lf 4630814725)) (node (lf 101165338624136) (lf 116553870213155) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564861) (lf 116558702215196) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1107970729612066824) (lf 1728715) (lf 1728715))) (node (node (lf 2885804043) (lf 3490135) (lf 15839133804) (lf 2885804043)) (node (lf 100617059360903) (lf 711647912404434960) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 11543085096) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 16510050422) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 10939924496) (lf 891802892078989348) (lf 783713206178758790)) (node (lf 11142328850567594852390) (lf 7379409281792660979736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 94564442964012) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 134149546344456) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230218758660702340) (lf 95668450738216) (lf 135251742343256) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 6346391615862070296604) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 954862083492184116) (lf 64327135043605) (lf 64327135043605)) (node (lf 1941693) (lf 8781478918390379118604) (lf 1941693) (lf 1941693)))) (node (node (node (lf 4764803079) (lf 3522861) (lf 127553416003606) (lf 4764803079)) (node (lf 846763051944411276) (lf 954875284275494988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 6641602572536254922782) (lf 4094074909) (lf 4094074909)) (node (lf 1810589) (lf 96767426281486) (lf 1810589) (lf 1810589))) (node (node (lf 42334217674757) (lf 3514795) (lf 127556503011396) (lf 42334217674757)) (node (lf 57727112224777) (lf 6641611572038928285712) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 963870381587218472) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 11812429912) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559501) (lf 954870333587488792) (lf 1044931881714122790) (lf 114910844559501)) (node (lf 8781442908838841073806) (lf 6715389545532692463640) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 7896017207143898185774) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1108019665060905138) (lf 828759097586679816) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 84023517546404981246148614) (lf 810742494416699427) (lf 9076897063737167347768) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 954848888546983964) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 954863183003811894) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 127552879132686) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3408145) (lf 108861583835156) (lf 548871)) (node (lf 7896026205551489900690) (lf 95663954444323) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 7895990175650529263644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 117661166649416) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 22541129293831) (lf 3506497) (lf 91270471270436) (lf 22541129293831)) (node (lf 1351843) (lf 6641512492847125954576) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 7896017198347805163550) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 10403102742) (lf 827427) (lf 827427))) (node (node (lf 6346382602072256233604) (lf 3309941) (lf 135255500439656) (lf 6346382602072256233604)) (node (lf 11068316684945203691532) (lf 954842291477413904) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 116554675683368) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 130849266401307) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 10469531676) (lf 1071947978161979430) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 7896017195049270280216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7896125293534955274286) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 8560181037701221892104) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3473693) (lf 6789149498030877360148) (lf 1597587)) (node (lf 10330573011789929414664) (lf 918834384642531382) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639157) (lf 10469507100) (lf 12416639157) (lf 12416639157)) (node (lf 778323) (lf 698139315229851656) (lf 778323) (lf 778323))) (node (node (lf 84122371432581) (lf 3391821) (lf 11140792358) (lf 84122371432581)) (node (lf 125906229436549) (lf 85771570872336) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 7822338308443889827870) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 12349300792) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3539327) (lf 1107982276363206692) (lf 87420906365067)) (node (lf 130304812884133) (lf 702645109048705048) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 810742497369554988) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 666607517547266056) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339658901) (lf 900806791725080606) (lf 1044942877501489220) (lf 99516339658901)) (node (lf 101716973740197) (lf 7822320290746845429784) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 963869282075672628) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 108861046964236) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 9076626827968315326484) (lf 13221568645)) (node (lf 221203) (lf 13087014976) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 954848889352650780) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 96767426265100) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3293529) (lf 107764488110136) (lf 13624254603)) (node (lf 1035927981531652258) (lf 819734300642836496) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747289221) (lf 95661806960680) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 891802896575283236) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 963877532305375248) (lf 1071946878650351652) (lf 44531361898505)) (node (lf 97318524510375) (lf 7895918115857467949080) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 112161729380396) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 6789140484234552836104) (lf 7449976937) (lf 7449976937))) (node (node (lf 17044108140563) (lf 107214597963816) (lf 9002893914660080746552) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 7379409283991684235292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 12214337590) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640652350) (lf 1062926485121859596) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 6125057705276382412822) (lf 2617434119)) (node (lf 8117414155484147122316) (lf 14227767363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548469) (lf 94568603549726) (lf 1548469) (lf 1548469)) (node (lf 6510338079) (lf 85221681332238) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720907) (lf 3260771) (lf 13288276038) (lf 86321394720907)) (node (lf 1400875) (lf 95667175669776) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 524328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1044936279022436408) (lf 7449927719) (lf 7449927719))) (node (node (lf 936845489248256140) (lf 734173611149213724) (lf 7305739406784581795878) (lf 936845489248256140)) (node (lf 97318524526737) (lf 94568200896536) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886871749) (lf 100067235512366) (lf 130305886871749) (lf 130305886871749)) (node (lf 1675403390463279156) (lf 96766150770696) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118207768879251) (lf 94562295316515) (lf 936856480538820676) (lf 118207768879251)) (node (lf 101717107957911) (lf 6641602571436743295004) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 954873077803057216) (lf 65426915254295) (lf 65426915254295)) (node (lf 3482023) (lf 738668410120208398) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 130851816718356) (lf 1106053)) (node (lf 1253401) (lf 819754092724666420) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 98966515908636) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 116561923440716) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 22541666230281) (lf 3195205) (lf 108862657576996) (lf 22541666230281)) (node (lf 1351717) (lf 7526956208386795044880) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 7527091324072197799966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 882790749182656534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 3309943) (lf 135255903092846) (lf 7527046286980775231620)) (node (lf 11068532865973856010252) (lf 900799096754339856) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333810761) (lf 7527055302971760164908) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 1071984265065775208) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190509573) (lf 954870333855924252) (lf 9076897053841562697766) (lf 46731190509573)) (node (lf 64324987412517) (lf 7527091320773662916632) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 11677728814) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896983) (lf 1098953083654438920) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 8781397857995132813332) (lf 1409359877)) (node (lf 101715094462613) (lf 954863182198366262) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 109961632350236) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 747682759421771784) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 684626317392527492) (lf 3539277) (lf 134151559610406) (lf 684626317392527492)) (node (lf 1026919682161262724) (lf 6420178585559972954128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55530505150469) (lf 117658348077086) (lf 55530505150469) (lf 55530505150469)) (node (lf 7852597349) (lf 13959913552) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 878296495001272336) (lf 8560118002699601379364) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 7822122132363240767512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 7822239236948668891180) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 90169080578056) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 10603749406) (lf 114361021169744) (lf 117110136316053)) (node (lf 134702322573461) (lf 7896125281440327368728) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 7896107282434980642868) (lf 16309215443) (lf 16309215443)) (node (lf 16577798329) (lf 135249326424076) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074183301) (lf 3375401) (lf 9076897043945958047764) (lf 11074183301)) (node (lf 1269899) (lf 954873085252239432) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 810734797835272222) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1044920335097200652) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3490139) (lf 127555697705016) (lf 1155085)) (node (lf 31338833174565) (lf 954842291477217296) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 98960341893160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1098968479434702884) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080250834952) (lf 783715955561054232) (lf 9076843009546522525732) (lf 1225023080250834952)) (node (lf 105015240155279) (lf 83567179005976) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 116559775957036) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522370664) (lf 9002749773083725561864) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 30238247673863) (lf 112161125400616) (lf 1062950674377670712) (lf 30238247673863)) (node (lf 31339772796967) (lf 7895918118056491204636) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 109963377180726) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 82472901722126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 8560027923010472411158) (lf 10134560903)) (node (lf 10551960982613777399822) (lf 786467) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 783713200876404766) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1107970730014720014) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3178857) (lf 135253218738246) (lf 112710479093899)) (node (lf 90068884478223274941366282) (lf 7527082309176361648144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 918844280247222312) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 107758045659163) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 774708756574732316) (lf 8707691956389057855526) (lf 1543675923)) (node (lf 97318457409680) (lf 783709902341521432) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323589) (lf 900815587818078254) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007283) (lf 7231952413996934955016) (lf 2007283) (lf 2007283))) (node (node (lf 100615582834823) (lf 963864884028997667) (lf 9003083072441500418116) (lf 100615582834823)) (node (lf 135802505339063) (lf 7527046286976412385308) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 954875276826345536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3211529) (lf 1044931880103510030) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 6789140490831622602772) (lf 1597573)) (node (lf 31337759301641) (lf 12080144436) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 819740898383806492) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438565960) (lf 954875277631717452) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 130852890460196) (lf 79791760533807327459983364)) (node (lf 55528894341157) (lf 5829873768000938803216) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 900806791725056030) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1071941933532561430) (lf 1876163) (lf 1876163))) (node (node (lf 17043571204103) (lf 3219847) (lf 7231871364596804927524) (lf 17043571204103)) (node (lf 95119232770189) (lf 117657408552976) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 783720899605282860) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 792710509358055432) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 774708756708950046) (lf 101166881636408) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 819738701508034584) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 7527091336166825705524) (lf 5436416017) (lf 5436416017)) (node (lf 7986667575) (lf 78074720927756) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 96766956077076) (lf 2483134469)) (node (lf 84122707067016) (lf 524323) (lf 84122707067016) (lf 84122707067016)) (node (lf 516139) (lf 112160655638556) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 85221278679048) (lf 1810587) (lf 1810587))) (node (node (lf 900803498022609030) (lf 3539285) (lf 13288996934) (lf 900803498022609030)) (node (lf 88858040197222780681601030) (lf 7379409277394614468624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 963857188119035934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 15838961772) (lf 7315693637) (lf 7315693637))) (node (node (lf 711647915559436422) (lf 878300893047848976) (lf 7305793448880598712356) (lf 711647915559436422)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 918828887084367916) (lf 1663051) (lf 1663051)) (node (lf 909419) (lf 108860778528776) (lf 909419) (lf 909419))) (node (node (lf 117110136283269) (lf 963857187447529502) (lf 127555160834136) (lf 117110136283269)) (node (lf 134702591025317) (lf 10201333784) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 918833286473154612) (lf 64327135158341) (lf 64327135158341)) (node (lf 1908921) (lf 747674509863337996) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1105927) (lf 3391789) (lf 101165136543766) (lf 1105927)) (node (lf 10478164998020038606868) (lf 13691543628) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 918821190502776862) (lf 4362575925) (lf 4362575925)) (node (lf 1810645) (lf 698139315632504846) (lf 1810645) (lf 1810645))) (node (node (lf 42333143965709) (lf 3408225) (lf 135252279214136) (lf 42333143965709)) (node (lf 57728185999399) (lf 774698305040252944) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 98962489376808) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 891803996086911014) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059465) (lf 10939990040) (lf 882802295128490022) (lf 114908697059465)) (node (lf 131403384971431) (lf 954846689523728408) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 954857685445673004) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913395) (lf 7674593206973476683784) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371475) (lf 117660831105064) (lf 8781695115361749106744) (lf 47830836371475)) (node (lf 65424767508503) (lf 819740897712603164) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 116560447045686) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 107761669537806) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 7305658333195195957270) (lf 11208351879)) (node (lf 999886538786652302) (lf 963886874261880867) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532543) (lf 7822203200455068467230) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 747682760227078164) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3285391) (lf 130855843250256) (lf 112709673787525)) (node (lf 11745452171) (lf 7379517363785671557136) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 13690830888) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 1098986071620747332) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 810737553593761820) (lf 882796792335859750) (lf 14161191059)) (node (lf 3691421747) (lf 7822203197156533583896) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 963865983540789294) (lf 121509793800333) (lf 121509793800333)) (node (lf 134706483601589) (lf 8781478916191355863048) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 95661806960675) (lf 1044949469739286608) (lf 118208171532435)) (node (lf 100617327796375) (lf 774704904257503260) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 14362001472) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 82473304375316) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 91269397528596) (lf 90119)) (node (lf 118209782145159) (lf 13087653934) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 7527055294175667142684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 112163608428616) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7305658333200028598407) (lf 3408193) (lf 1107982275423682582) (lf 7305658333200028598407)) (node (lf 319523) (lf 684626310882066448) (lf 319523) (lf 319523)) (node (lf 516143) (lf 7527082316872943042590) (lf 516143) (lf 516143)) (node (lf 1585320401323098192) (lf 1071941933398343700) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112710479093893) (lf 3178869) (lf 16375513176) (lf 112710479093893)) (node (lf 24741897609229) (lf 900799095143661584) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 14362001448) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1107994370387132486) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 918820090991370268) (lf 9076689888258703278118) (lf 1220629)) (node (lf 16308936883) (lf 7527082313574408159256) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 900815589428756526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 8560172030501967134728) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 3375389) (lf 9002749779680795328532) (lf 1204363)) (node (lf 48932092846101) (lf 100059853537315) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953443865) (lf 819740900531290140) (lf 35737953443865) (lf 35737953443865)) (node (lf 761939) (lf 963886874932985940) (lf 761939) (lf 761939))) (node (node (lf 84122371432583) (lf 3293511) (lf 107763280150566) (lf 84122371432583)) (node (lf 99517413499013) (lf 6715317483540607893520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 86867861569566) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 11141341222) (lf 1892515) (lf 1892515))) (node (node (lf 9961448981879765196810) (lf 3441023) (lf 891809494249029668) (lf 9961448981879765196810)) (node (lf 130304007577765) (lf 6420169582758764707864) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 98967589650476) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693645) (lf 792714907404632072) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670547) (lf 878300893987373086) (lf 891820490170613828) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 963853888912883736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027423888) (lf 918833285130879028) (lf 14027423888) (lf 14027423888)) (node (lf 16577781943) (lf 91268860657676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 8707691946493453205524) (lf 9463472261)) (node (lf 1269787) (lf 116559171977280) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 117658213859356) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667))) (node (node (lf 5033287691) (lf 3539287) (lf 15973351534) (lf 5033287691)) (node (lf 127005875364007) (lf 774698303698042896) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 963864884028997672) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304034852) (lf 747687708499165220) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1187857) (lf 9664225296) (lf 8560181053094384680996) (lf 1187857)) (node (lf 11142328842320922066958) (lf 7526983234382605828120) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 7527172396562072010796) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 135249057988616) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957683957892) (lf 98966985670696) (lf 1099009162774216814) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 6420178592157042720796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 963869282746941492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134156258083004) (lf 9002839847275296391180) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 130851950936086) (lf 1543626759)) (node (lf 990878240020267148) (lf 112156629106755) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 6715389548831227346974) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 828747553117241358) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3539297) (lf 130855037943876) (lf 42334217805837)) (node (lf 57728185999369) (lf 6715398548333900709904) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023044231) (lf 100062001020968) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 882806692436803640) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559497) (lf 963853888912646168) (lf 1098975077242667046) (lf 114910844559497)) (node (lf 8781505959783715651726) (lf 774702703086764056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 810743596881182766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 882802293115224072) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546408279781031942) (lf 810742501865848876) (lf 7674737355146901635140) (lf 84023517546408279781031942)) (node (lf 93694038668630720082395158) (lf 963856087935942684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232775720983) (lf 963870382258569270) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 129751902421006) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 114359142055956) (lf 286739)) (node (lf 7896026202252887867526) (lf 95668451147822) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 783712103512260636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 13422559304) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40133315338247) (lf 3522881) (lf 11812503588) (lf 40133315338247)) (node (lf 1368227) (lf 6715299469142098378768) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 810734800788160542) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 738675561106538518) (lf 942183) (lf 942183))) (node (node (lf 7526974222789667537028) (lf 3342709) (lf 130857722298476) (lf 7526974222789667537028)) (node (lf 11068532865973856059428) (lf 7527172381168909221904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 117654187327528) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282128667113555558440) (lf 130852286480472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190542357) (lf 13087506460) (lf 1098969576328855590) (lf 46731190542357)) (node (lf 1482805) (lf 810731502253277208) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 918829987938271278) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443416757) (lf 936823495189987336) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 7231871355800711905300) (lf 7158066364012550996100)) (node (lf 10330573028832560988180) (lf 12215148598) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 954848888547180572) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 698140414741495816) (lf 778315) (lf 778315))) (node (node (lf 110510650499205) (lf 3440973) (lf 127554489745446) (lf 110510650499205)) (node (lf 810742502000967812) (lf 7822122127965194256400) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 7896125284738862252062) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 13153894427) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387275) (lf 878285499884830736) (lf 7231952429390097743908) (lf 96216999387275)) (node (lf 130303739076749) (lf 7379400274593406222360) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 819749694476828716) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 9002677715489687502856) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525703317) (lf 918823944785068062) (lf 936857585956028486) (lf 117108525703317)) (node (lf 101716973740181) (lf 900803494800850968) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 98962489475124) (lf 14430150867) (lf 14430150867)) (node (lf 16577896681) (lf 114358605185036) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 9076680871163843870740) (lf 10000375941)) (node (lf 1286299) (lf 13422362659) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 963856088607408156) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 828747552983023628) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 3342681) (lf 108863999754296) (lf 11476787339)) (node (lf 1035923583015338118) (lf 900799095143464976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 11677319208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 90170356072484) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361882121) (lf 89619862126608) (lf 1098968476817227812) (lf 44531361882121)) (node (lf 105015240155303) (lf 711652310450946072) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921925) (lf 7822338316140471222316) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976913) (lf 7231862342004387381256) (lf 7449976913) (lf 7449976913))) (node (node (lf 30238247673875) (lf 10939269160) (lf 9076680890955053170744) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 7526983236581629083676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 954863182198341686) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640521278) (lf 9076897039547911536652) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4764917767) (lf 3522869) (lf 6789140491931134230550) (lf 4764917767)) (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 7822194193255813709854) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 1044920335231418382) (lf 778327) (lf 778327))) (node (node (lf 95117487743115) (lf 3309923) (lf 127556637229126) (lf 95117487743115)) (node (lf 3154485291) (lf 7822203192758487072784) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 116553870213160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1071957876786708536) (lf 7986798663) (lf 7986798663))) (node (node (lf 936845489248256136) (lf 878288799225069596) (lf 7674674288259443916838) (lf 936845489248256136)) (node (lf 97318457409680) (lf 7822194189957278826520) (lf 97318457409680) (lf 97318457409680)) (node (lf 112713566560397) (lf 7822239238048180518958) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675403390463148084) (lf 1044931879700856840) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 87421443301511) (lf 11544059948) (lf 8560226106682844512324) (lf 87421443301511)) (node (lf 135802102669491) (lf 6715389547731715719196) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 963880277192015936) (lf 65426781003799) (lf 65426781003799)) (node (lf 3514795) (lf 792724803412082702) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 134150351650836) (lf 1138821)) (node (lf 13745439023113) (lf 98960341893155) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813353) (lf 7822230220953321111580) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332377) (lf 117661435084876) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 40133852274697) (lf 3227973) (lf 114360215797796) (lf 40133852274697)) (node (lf 29140078370853) (lf 83572547584016) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 7822239229252087496734) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 891797948437413910) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582788) (lf 3342711) (lf 135256305746036) (lf 7527046286980976582788)) (node (lf 97318390292645) (lf 112159850332176) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852041) (lf 95669054717996) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 1108013062084804712) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 963856087935901724) (lf 882806693846089784) (lf 46732801187861)) (node (lf 64324987412501) (lf 100065759117336) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 7896161322331974303790) (lf 5436448785) (lf 5436448785)) (node (lf 7986896951) (lf 1107960283043397640) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 9002758786880050085908) (lf 2483101701)) (node (lf 101715094462601) (lf 954870335600754742) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 7822320292945868685340) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 828747552714588168) (lf 1827037) (lf 1827037))) (node (node (lf 7379382255801213173892) (lf 3375445) (lf 135251071254566) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 6641539514444890226704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042021381) (lf 10603986974) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047258181) (lf 720923) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 783705503086960656) (lf 8781478931584518651940) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 7895909108658213191704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044945627757707400) (lf 7896026213243641315372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906480301) (lf 91268592222216) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626117) (lf 13087522846) (lf 1044949474571255888) (lf 99516339626117)) (node (lf 103916265447589) (lf 918817893310365720) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 112162266251316) (lf 14430134419) (lf 14430134419)) (node (lf 2007273) (lf 738667310608580620) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 90170020102166) (lf 13221666949)) (node (lf 1286173) (lf 963880277192015939) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 819741997224230942) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1071941932861472780) (lf 6241820701) (lf 6241820701))) (node (node (lf 24740152582155) (lf 3539291) (lf 129754720993336) (lf 24740152582155)) (node (lf 22542605918217) (lf 6420241635954756255760) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 918833285130780712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 1107975678689460260) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 819738698689306648) (lf 9003083054849314373668) (lf 79724190736521)) (node (lf 131404458762415) (lf 900803493189976088) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551710733) (lf 117659287601196) (lf 59928551710733) (lf 59928551710733)) (node (lf 202317522370640) (lf 792724803009429512) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 47830433718279) (lf 1335336) (lf 1071957873766629432) (lf 47830433718279)) (node (lf 34638441930791) (lf 711654509474201628) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 112162400469046) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 90169483231246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 9076536757075279380502) (lf 11208302727)) (node (lf 105014031999119) (lf 1335392) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592311) (lf 7379481342685233922078) (lf 4362592311) (lf 4362592311)) (node (lf 14967029918) (lf 698140415546802196) (lf 14967029918) (lf 14967029918))) (node (node (lf 112711552835723) (lf 3211625) (lf 13959364688) (lf 112711552835723)) (node (lf 11745468587) (lf 98965710602256) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 13422362664) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 107762542116932) (lf 16577798375) (lf 16577798375))) (node (node (lf 82814444134824463330082835) (lf 774704902311346204) (lf 8781478932684030279718) (lf 82814444134824463330082835)) (node (lf 11879694480) (lf 7379481339386699038744) (lf 11879694480) (lf 11879694480)) (node (lf 114912724033677) (lf 918829986595995694) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662517) (lf 7674674271766769500168) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879239) (lf 94564442800163) (lf 936857580050448454) (lf 118207768879239)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 963882476215304256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 9002839848374808018958) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 7231862348601457147924) (lf 1138823)) (node (lf 48929945346057) (lf 954862087988478004) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772715033) (lf 7527091322972686172188) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691760790363645214744) (lf 963882476886474828) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 134151425392676) (lf 79791760605864921497911300)) (node (lf 55528357404677) (lf 702640709391581200) (lf 55528357404677) (lf 55528357404677)) (node (lf 581699) (lf 918821190502973470) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1098963531296833558) (lf 1876131) (lf 1876131))) (node (node (lf 25840603766799) (lf 3416479) (lf 747687704002871332) (lf 25840603766799)) (node (lf 130303739125925) (lf 9664462864) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 6715425585324827770924) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 78074452492296) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 878296495940796446) (lf 1044936280431722552) (lf 86321931657363)) (node (lf 64325255864341) (lf 900803493190172696) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 100067638165556) (lf 6510223377) (lf 6510223377)) (node (lf 13798700558169410289718) (lf 792711609138135052) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 1107982275289464852) (lf 4630618117)) (node (lf 101165338640532) (lf 1335360) (lf 101165338640532) (lf 101165338640532)) (node (lf 516123) (lf 7822338307344378200092) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1044920334828765192) (lf 1827027) (lf 1827027))) (node (node (lf 900803498022609028) (lf 3359063) (lf 13960085584) (lf 900803498022609028)) (node (lf 88859811084653856798556166) (lf 7526983229984559317008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 783720896249823272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 15973179502) (lf 7315693605) (lf 7315693605))) (node (node (lf 783705509597364358) (lf 819744752043212816) (lf 882795692824231972) (lf 783705509597364358)) (node (lf 34637770711055) (lf 6641539518842936737816) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181279307) (lf 11543248940) (lf 7181279307) (lf 7181279307)) (node (lf 909415) (lf 114358336749576) (lf 909415) (lf 909415))) (node (node (lf 6641530511650192507012) (lf 963877533244899358) (lf 129754184122456) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 7896161310237346398232) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 116560312827956) (lf 64327403610181) (lf 64327403610181)) (node (lf 135256306679992) (lf 828759097855115276) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1006706695) (lf 3440941) (lf 108861718052886) (lf 1006706695)) (node (lf 10478164998020038606860) (lf 13690830915) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 10603528222) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 698140415144149006) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217707533) (lf 3440993) (lf 108864805060676) (lf 42334217707533)) (node (lf 57727112241161) (lf 7527046280379342618640) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 900819985864507432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 91269867700262) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559503) (lf 10201096216) (lf 891809494383247398) (lf 114910844559503)) (node (lf 131403384938639) (lf 963853888912687128) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 963864884700430380) (lf 59928551661581) (lf 59928551661581)) (node (lf 13651122103080490516530) (lf 747672310840082440) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 30238650327047) (lf 10939531304) (lf 8781713129760258621496) (lf 30238650327047)) (node (lf 30239992635415) (lf 85766202261532) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 117659958689846) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 108861181181966) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 747680007421476886) (lf 13355835527)) (node (lf 999903581552459926) (lf 963886881576763476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 783713203023888414) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 96767426330644) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293082253) (lf 3375473) (lf 134154378182736) (lf 95118293082253)) (node (lf 15772016811) (lf 7527091316375616405520) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 954875276826345512) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1107993270875504708) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 819740897712562204) (lf 7674737338654227218470) (lf 12013723795)) (node (lf 3557187603) (lf 7895990173451506008088) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 95663954591790) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 9002839845076273135624) (lf 2007269) (lf 2007269))) (node (node (lf 118209782145171) (lf 95668450885678) (lf 1062963868517204048) (lf 118209782145171)) (node (lf 135801968418983) (lf 6641611578635998052380) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 786496) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 6051207677487115059220) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p38079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c00b8116a46312349185269a0b21a02932c65b0986160a930c24b0902074413947798f161de435850b18d06416624b856991c62394446427f84a209fa2b2c5650c5215a27f4c64f0c2a19f27f3c65d0f021f1a0e4c5f70fd620da0e1c1c30032072205fc28d00961b641de82b4817b02fc00a80bc9fcb01d405e4fe380ae13427eec027004219d409e47db8fea1f6600987db0fb13f563418fd18fa22e4e90b88da9047246441142cb801a000493241438d9e1c52046d29b0fed002e030806300ca017c0a3808b011a002c7ef905f217a42a402e8351051e050c16547038d720a820a1c14303e22d6a2ffc28f059d002e0a3806100c6017c02e84a700163a347ea905920b60d44383814309e249dc33a848d04fd023e14792688017129c0a7814700c6017c02e800b011e42fc7f090ab102e1c1c8589276811f002c046808f028e018c02f805d0e06205c5c990b30dfe17fc946851d214d2e4e02e8707258249dc93a84051fca3fa47f586e3251a1d1c28e871b1fba49847f34817902e3f641ac90b2902f0d4c1a88fe88e073f6c85190c706be49d2005c14f00c6017c02e800b217e3f84855835109d70a3c38382ce80170234045808f028e018c02f805d102e002c38184eb258249d47f24703a54642ba275c28f0e0e0d447f285231fa24ada005c817094e1c0c046808b011e051c031805f00ba3f8c0058fd90bfe050c853851d09d608140f98b928017051c02e8707001649d693b8707094e42c60a1820509e13f8e40b808d011e051c031805f1fc642c2934c3f705a13f8e1a8870700ba002e005928c9fa34a44168400b851e14747f18fdd001649d49348fd70abe3f447f38055064e1b541594817894e0234045808f00c60174851828f0e0e4a8c278928d218643042ef851d0dc242ec0059275253a205c847855f0b7e402486290c900aa1b541e282b4a5830a3c37d82cea57f033c1ad813aa53b0034000929ca57b0e2c22c52bb8cb6161a95cc7890f7d4ade25385230df213ba95ac38308114ace02b81c4a5634a9c43b48cb923623d23f0c7e11196187a955c179041d4a460fc8b568e070184031805f00ba0f4c94887031faa416482d835124ed4a461e9806300ca017c02e8fdf217a42a41a8928f851e0b2a381c14f011a023c0a3806300be017425392b121563a9c7ec90a3251e050c09f8279002e03442ff90a70a3a4a3427586970bf6134c2b9864a8bff017425381470e0642cc37f85ff09e14a3e958806300ba053c855805f1fb24a8c85790a3011a023c0a38359216642c6381928f0a3a4aac3a690b08e07017495190af094e051c2ff84f10d2e1a8438190b7252215342af800b2162423419387388bff017495190af0bfe42dc948854d0b4d4ac61e9805d051e49ba957c4a5051a016401752ad8a3e4a82955c5750b49498e955870e8013002400092628fcb1f944864e719ce2192a955d2a711ed4aa636d805909a5205e2e080090002205a931c19d24c6187a953c91d10814a962ef861ea547148c950c6f92519211e0bd845880171b8435b800b000249d438780df11f60a843f4c7e9108d206e3f4881a81a7095406952698b8249a294fc34f069a1162934c00d00021adc3709268a53b1adc934c70f24ba12fa40bc61f24d2232448e80dd102e066a932c61f24ca12fa930c55f24c14a6e47e88caa533129c275528d894e13b2942c6ff0e0e0d8a41ec4a725191fc641e86830fe2239a419d28510654a5e39d8366a52b1b5439c52938e361d0a948c6e324c14a3e7ee90bb06a2429a946c70709d94a2e38282d0a51305e4104528788de09a2942c92311b54a0e0dc81a7005d4a060d181b3005d09a632f8268a4ff196c2ea527d8e0649ee25384f0a4f3129c38384f0a4ef0a3c38382d29003244440052758dc24982939c899103323f440c5263a4c6205a437c7f110dd49c648e8894a4df1c1c16848bf924622fa936c82911b9231648f885c9187239446247eb8fd6230a92dc24f24b549ae44d88d9108949a600680010976499e30f9265912a498e48e88c8a423198c908525b8cca496a930c00d00021adc25e925f8e1e497644a891d11ed496e239826aa4b311f42438d74a4af23fc3ab525585ee0d8a929c6a30d521d0a490c6970d321d0a47fc921124623fa480c1bd099a17723f6c7ed12014946208924f88a60daa926c10704d5492e148829308b1492617b8336a48f11c439b87c6a46b11dc91a5245910e20a648f88288303060413f5243910e21ae48f886aa48312a4255864aa47f16b42fb523d870648ee17b846908b148e623581ad093148de135826708d6071291ac37d07d148ce0da8244a46309440f8827ea45f1b5c26a522d907e48ae48d88488e97484c21a47498e921a843a55229823e3f6a0a0c141003e050a913c92d11d3124c447c7f1111d1f5e3eb88e90d2948964948869920621a2433c92310cd488e0bc802e8503094414052218b5e175a90fc24b08f6125c13a921d910a486e4918832a43324ac41dc8e51075485e4918920a42b125c909c92112462212908c24f021611bc135520f88f248362308249092e036c446825f0fdf1fbc417520b8492036c12f8153093720a448f880c84d3093c0d782688933093c1344435893610d424c52098492194c230825c8d0f092c336847b04e51a1634386250d09481e20e84770931) (ReplayFast.packedGroup 6 0x134a267c4a5099d10160408404a6c702049b1538980fa4e2293bc08524ed4aa625292a8a48f198492353e78aee134a9f2c453089e10221afc35f0e914f8e0f4802ea7c3058405a5351825a00ba92ec50f24b93f9611b8fe485831b9c143928b05810cee0bc9350859f01dc1478351059d0cd619a844906754a36290928ca65b056c05a484f80da0a1c9cc884f26594cfe287933e89e3129c27853df80864cfa9eec1bf004e04329edc079267b1bfc94648cb8dc64a2c99e48498dca21244659318a6ab1b4c9aa523d891648f29ecc04d017520be417844311ca21fa9ebc38f03894e0e46e867e90a7220c429489f85ba4e0a424c287093e212444f82c109be0f4c2ef820ea7ab0fac22c525d80864a4492e933ea5b301dc05d40a585ba0294945d2d90e1d1016147840525154f4e3ec88a087f30a3c1fc870505990b4614782d1059e0fac94f531b8cc64c6a9bbc28f26ed171e2e393d191ba22e648f88b8a67f127435b933ea603018c387930127854f3e9228490a783127c9e053cd810a49e298ac17d0c95173e2e79314a79717ac70644bf893a12fa9e4c28705814e0e14386e727054f1e37284dca6bf0a1c9c0834126bd4d263729348a78b052404f526f851e49ba9e1c035044a02829e0c5eb09bd49be1fb926ea77f033432553bd80fe49ea9ddc6b526314dde3829376a6034c043fd53b9a5b602829ccc175043607922fec239273117e62fe85f8a76f196c2eb44ed8df2129c03c84ec9fab19ac7ea53b58d8217143b848039236200a43cc92310f2110a9d9c17504361704021819ca76308942e1861ea75f4e449c053ada74e02729cac5eb272920864418820a7571d7444d53a98d92028a9d3c7fb110622a426dc49f09b54e5624f82db0de64e541ec9364912b12741138894a74b127444a53a3894e1be429384eca7430a3c937539f909a04929bdc79f26f6214a9cec7a90819245611980ba8bbb012405a45d98bb218e42ee48958b82010c30f88c9119a247446c8895122a12fc345879e87eb01c41fa539b8fca1dc2467c1750b82079430f88211106233a9ccc04901754e5e3d4860689ab129426a5395a69e137a9c9c34109ba4e46092880711454e3e32f8266a71b1a643a3538b8c8a1904300481d808617040ba84bf03ca224c48d881c8d131a34344938387b20b029aac4a500a64e0a44dc8a711361e7a1dcc3b9075e11621fad35d269e029614380a487df0fbc1fa9354a7130d4496053878d4a1a9c0175385867a04fa9a7d34f114d4e0e2bf84d28bf317e432553818dd613729bfc1f90485100e032935c87ff0ffc2018458a6fb147c38a537b9106245a475c91d11d61a5244dc8d912291f963f2889a89e31ea42785379a5b60272975c0c902b204fa052c6f125d5028e38d87388003028c00080a4a6ef0fe41685375893a00e425f53738e361d1a955c23525554dc637a8746a6df20a441a536d85fe116296dd2db11294dae13181c6a6d300e49685367850e1bc41f282c0a6cb0a1c37982c0a6c71bec0475361851e0b429afc8a7269e0afa9aec49f0dde17a426f535b86a64b029acc75d0f3d4d5e47c870e92231b9c1ec891125b24d2a9aac329063211629a9d27111414d461df81c4a69f2364428534d865615fc088534b8d661c3a9a4c7fb110622a426e53478e1e4d1696388f4a6870ca41319312a5a3127436085bf097d1f163e284588c13129c29092d08c0f181c31f8608907b021441e53418b5e181299fc5c1097d48be252922ea67b0f94488533b8dde17c426f5339a632019499bc8f90ff30284207c8d90ff11036206844d081d4cd6023815726054a76142929c92230a1c996484d909a201e4888806a667006400a8208a6630054105532f850e0b6c15f92df01414cb6373806d058113a625384e8909f213c40fc8fd103d0f4603f84ec879b0f4422383cca657092c33584890f9e4864139526f810a49ba994c1f30cea1812993c1af0cbe175a108c047016a007c088420d8422008410653259e463d141d28f34a6470a3402882aea64311ec3369268a63f4c7c80890d30432418a98fd31f201608847fe531f844e086c82e531d82f206fa98dc02701ea48da430c90310c121964488864a6331b9438753178db60ada98ac5cd0c954c4e064810c85a7123424782d2a623122c203530f82f2082a986c59f0b2e3862985c0df18854c0644188fa90bb4c0442e530991ea246c44f84dc85430a1401e830b05414c1e0bc81c4a60b06ec1e5530381920442980c91f1249060612881810c954be60d392f8a5ff19d410752fd925a2206221889111014bee1f4892710e7246443952f98cbe1262135c24f04d54bde064810ea5eb16c43b252f392122282978c76b11ee242648e8908a5df032409e52ed85220be401752d780ca4b5a975c3db05814ba637984dd893e13723a2c3570e894b9e24f807109bd242e47e890aa5cb0e0c22c52e380ae0702970c28f0e021ac296fd22b0fe54b7604f884190824b6e48e87f4a5b348ac47a52d7893e137404f92d5913e246c3f952d38b3e2b4a45dc91911754b4602684d4a59f0a1493582a4a59b11e424952cb91ba1a02964c461092912f624e84bca58f246c44f52c5a11e430c16c90a2a5870a1415052b7893a1adc28584bca53b0e6c35c804105454a4635b850f0e1d49d60bc81c0822f09fc24787488227)) (q (ReplayFast.packedGroup 6 0x427a091c07511e24cec84a849f25d22284451880700d20a1c7d280c3024609bc105930f02e64cb4802489f889209aa427c91d046e08e403484f3212a40149f0905725d2229440f939907ca1ecc85043f5a136029448e84f3212a424497482dd258e0fd447a90a111da1eb484f40a5a11a02947eb419b80da227a052c0a5213201e484b884f033623c499d909b00d23e9406192b7007e156c44988971006200409280eb067a0c141b848cb877e174a33ccb1d152e184458f419b923a08dc11c909b00d20a1c10a849d09e6425c33c80d520ae3a8c8028043112217040ba889311321f5440c929b018e066a33cc4f3212e415c7d286792009213e48e852121250296052909a8cf3010c061855b19c9029642780a483374ecc0cd86230c3e1194329825f0cf2178c43e8826909f0b7484840a5923a148403c84f3212e029442788f11196452c89f8fb70dce4512465c07911e2424c465909a99cb12740ba85c10faa224c25d48cb80d201e4373929111ee23d4938922b256e0afc1a08fb90dfe49ea427c91d0a4201e427982370472213c8a5913f20e6232c93e9150909f01a4279927d109e45048aa907527ea40941f288ce909f1b9c42786b724ba0b047ff83e52051213e8389143203e0f942f6884e814b42640528ce491971adc4654ce59a122d6c3088d06814b247403c927d00d2148427980a5227645548a186e7280249749a182332051029629084f327ce029420683e50bda33929f3c6f100d21484279823327ce0f6c8499401213550260bd8410a80f224ca02d2c725d14d1e37284dd0d6e4d1aa01c6b70e1d500635b82c0a7ff49c447b9290a7fb0f4c10753fb835206129fcc6b50e1d4ade01f92b6a6b30f949ac53f78d8212fa9fad14b0bda455247dcb5719f6074c62d480b901623ea9f9c44508211f763ee8124a7e3013436684d2a28f1b9c3799146a7df123c13d53ed873e36c29f5c8a5253618829f4c48d04f54f9e897901d226a497489953bb9b26078c6b6507780ee02e23eec8070fb941be32d85d50c8a160a836c0772469029683a906f20e241dc83686b700d2029289ec42f081924769dd891d227a38349f0d095213217ac82b53df8ba248ba9ddc0792531493603c891a923b247403c924c923b247448d924da49a425a48ed097277601e448e53bba12e4a6448e539f8a8e034a9cacecd0c9549462459250a6870f641ed9076a417156c25e513da41601d49a18019041e082c246913d008e01349cf538d8d921c52905d13d2686011c9c69096a27b01d489e891b268601349059096a27b4e5403a93430032083c105848d212e0134023913d273f425c14086370c82160c70390930ab63e929cad09726860134023913d271b02b4588933b9fae052c7d2513d80ea4a6499d91470a1644f29a1c075268602ec11b9090a6bf4ba49a79364a687425c9a18075253242647eb924d212a01ac70685e921421bdc05c8405028e423497488a3211e201c0b08fa50186049419e8341213a4e34472534380ea4a6448e9099212a426c7068cf70bd20b74850840521194ade2ad92b6a67713fc27a914087870f0c2e95339807617042ad84baa65f1b4c269532d80761f62926d09909fa425291bc0ed005d45162ad803f0d6e497c95b484d824a213415f491d923a451427f914aa46b0d4c38085fea417482c8a284f5227d482e28484fd2279248e1a0939f0585247e40c8012923b145427e914689df1c1c277491b8df213ba40ec21b1039233e10d88ce9233018c99749138a0e4ce2488c24f246d2416233920a814b1b9c05249038dd64d7a480c071272923f616e891091e712949f348f1808e4f82477c073265923b628193ba91cb1bd438a468980da1a22471c1592685236624f933a8e070a1438148d78cb6240212ec24904b909d6125827491ab198c92642a5850a0a92151c2850545097e124825e84c3092413042598492096212dc24904b512e624e84b88977127425d44c1893a1302469c415246909ce125827285870a1c16142bd850e0af226fc49f09bd0afe14382be89c3127c27048918a1e4f7a418c89110612046448881090f7239443d417791ca05da459c8e511c5220e47288b2904b239441247e791061f9a405c88310151fee44187fa8fc723643f148cd91b22332453c8d9114d202646c88089163240c45848579206215a407c903101d21b648c886c90b3247c42c47df923e1f7a456c91f115921f6491887c90e3248c43848d191fa244a2a1c91d0a851ffe48e87fe8fab246c3ea475f920a1d7a363c8f30d8d1a564788694915723bc34a487f91da1a5231ac8d70c6921f6468863490f7235431a485991a618d22a1c8ab0a85110e43f8442902721f422147df90f6110a17ac85905e905de409817680271f7c00947dd8fba004a3eac7d500251f8e3f180128fcf1f9c009538f849e4e3a9c0c06b27014d9603893648807141420143d1894e0f42169c28f05a54c5e146931685431afc15052e980e24ba294ec2e325393f8e2528fe2811f020404752bf80fa4afa0c2c25303090c0e1488302859b0a3c166454b8952152a132c24f04c9099e127826684db093c13642b7851a0ada15ac28d05690ac614682b085670a3415944d1894a134226bc4a509ad13be25384ee871b0a4c1c642af851a0aba13ec25104f90a0e128828284f7094413d44d3894a) (q (ReplayFast.packedGroup 6 0xe9aa7ac74129e7122433987d0a34346843e091a2a9e306b413254ef8b26495aa76c6d5056553ae1fb808125114a5e08c9296a9d321e442d830ea9cf1e0c1e4485f88c60df420b8297074e217c18a54e58daa0ac2a71c5670c5e19f2a70c297061e11041d454df8db21b543e354dd85de0c4aa6dc47304d1217e436885ea9b31ecc30354d7830e1722a6ac2c52621534e3f188aaa9a311f43e748c388424b322fbc8c30bed03be07d80eea99f108424954cd8e821f42077c0ef005d532e1c183caa9931b4c26a54c78f26072c20654c5836a175aa61c873106d530638082cca97f16cc0c254bd85ae459245ec831117952ee36a82b4a97316bc30154b781fe496aa5ac0ff04c952ce0da83caa96301f401754af8e82495aa56c3bb00aa0ad2a55c103066d495e92b87d0a93f1e741be949ea953063412e54a7879e114c19954a58b5e174aa51c62f0acd52860dd8498a93f4bf43e9549d8f3a1f3aa4dc4630caa039ca4cc19704c1525e09a8366a92b248447248c3918624aaa49c0ff04d552462e98057265d523e02a82aea91b072c3c9840aa9171b3c158548981064a62a43c0630a0a1bcc05092d509bd5216119930ea4cf089c2e0804324ce12faa41c6cf2903012c159547fa49a149c0fc80baa49b149c926547d844650cc4208000a8f70114a29926b25a1488e03d9222857f1bcc15f547982f60e32a3bc17d037d51d635c80370fea1fcc953922b0e060a8c89d846305de51d2005c0a100160002a3ac6e700c644ec9e4837d08fe0d244348812a67b01fc99e53b9807208a49dc92d0a67f00d49e192db267d4fde2e293f6a8e71b9c387536b809e4dac0e3924b246d15f6029857d09a551c601a8511282151be02882b2a8db1b64158537d8d9a4df2a2fc6db28bd51ae42082a2a8b30154a2c51418d8a45023b0c76107194dae027936aa7fb1b6c02c93fca8d3015436c83c50569230646085f2a8cf1b6c02c84d6a8cb00e405053c58066017c9e2546382f20eec0e25461877a0ad2a2fc05909a951761a892eaa6af103c9ab48f38d9a14a4479545b80b250029efc05727bd23ce02988f2a87b1b34a1e54598d9e0eec15a5457810a4ab2a29c39d28a5515636284bca88b1be4a2254538d860a8a905c6c5241551462948714a89f1514390544d8df21c52a25c38308154ac69588428a8931bb415f5447881a0f6466f52df8dda018c0a68341013e4b7c15f54458a460f42a21c08128015106a1f82d10d2e0ad415983ad062e4a7c22c83f1251d50fe19183b7055d50f628f84d2a8770c5c22c435586aa0ddaa1cc033029250da26ec6eb00ca00cc0a7943509b950de02f9381286b4b5404e47fd8ffa03aaa19c04307360a8aa18c06d07b24f22a17c6d90569505e02284f9282e0a8a996d32d11ed50b61c1848b081550ae31b8604a8531a5c159542788d24922a12c1030b09508e0da9220a84307b40c2541f83d64bb2a0ec075046e02eaa0dc04b00ee5002a0cc6cf0565505e953941591ee4c62a09c0450d8a50441cd889d0fd20a8aa08c5c1097d503e3c485d8a81b08cc05a540b80ea02e2a00c6fb0d9e4ff69b085ff056a48f415953f58db60ad29f5c52f0e294f9e026852b01714f8636d82b2a7af0c9415953d384364f0682b85eb0fc31f84452538582ea030c01d9384a73301d411b80b4a70b127c9e99056a6b3012c1575263a53a1ae4931491f808612740ba891f27654d463f388a909c1248e3768922a67301dc05a532da54e0a8a984c0790a4e02e293ec07927454556026852d0171451e209823ea28b01cc05a5143835a11ac3318498a283011425f82a30b724f5a89dc6e705be0afa2c5c06305be4f0a2c2c5850c76162a84ad22b21264d9401393fc99cb010c67250938de601c49159385057d41d60bc9351261d41ce246840aa0e31b94984505780de4f027ebc75d25a21e7c46888988007000c7eb4fb988b23ede19086798e3e19e248ec68110b22372311c383078d04a61c592f4824f0bfc35840078252001c09343f5a6a64e02001c003213102962e884d68007000c1fa84d9123a3edc052909700ee13cc847933b246a23c484e821527022294311929b200a08cc9f0859f0c41000e48e80a507ea136484b8fb7095a14c40018fb90bd23892001c0770df64d841e985ff067a13cc0018fb98f624282001c06b0dde4d742f488a111462294938880711a204943cf80030d16164c25e4fb79f6e2474849852d21353ede0528077212e1d4484e9235211d19e6065830287eb4254052807724f102968478fd7211a029433c83f499cb170425d4679a132425c48e828700d213cc97488a5253633947dc88a10ffe49c424f852720ae19e405781611f4a3edc061803f0ab603a43ec84bb04ae05cc2dc81c0a0af4cec02388f1004201d482b93e10b3e188430e8221043616e42df9091200a07141df909e8cf324746728fb90cf13ffe19582109f7313cc84c92e9114a4a6c45092711f71188e452929b114249c402185c10c46165425d4fb9842a3ffc11990570bd6187c2df8fb89fff401402192d11f731edc84f4fb7a00a4ce47d24ce58a5a424a427c38f08650fd648e80a50a4e4252052d099014a3f5a091d35d0bd24faa052d08d014a451c1fa9097123a13cc4278123123a13cc84a93e120ae4ba445288d119c93a8e414920899cb1ecc3dc90a126b2) (ReplayFast.packedGroup 6 0xb647194e6b85c60b9c7194e5f9c7e0b847684e4d84aa09441a8813a91e30cac08648cf8daa0cbc15940039d56397c001807504a60944467828f080a1bec836958f1d8a4d849c68ebf1d621ba41e984f30a4e393475c8eb3041652142f48215274a39e2001ce5f1d5623c40018e6b119f233c7534e6b9cfa0124129844b049e114431e84550c8e0a3c03b86fb2b1e4d8420587af0792174c0e348f18006397c74688cf1d4e0a3c03b86fb2b1e4e34293823f11e1233e0018ead05aa233a72fc0031d5a3aec17188cf9d4a39f475540038c86191c0018215047208dc72f8e6b051e4ddcac786051cf6233c27795571d1a3acc75c8e791d623b140379582919f0a3cac782370472094c12a84f301624e1c0179361094e0f4c7468eb31cf201bc7588eb90bd6233a73dc6fb085e4d82735c7bd1cd5397e001823700e601dc03c8e5f1cd73aac73f8e7d1d49397e32186470c06115c22884552b0e1ed41b584111cbe3a9c73d8e6b1e0e3c14780834107ca17b46b84e7b9d7e094473d8e6d1cea17ac1f28dde9cf70d049dd8c7a9cbf190c22b845106d6191c3018e991cbe3a4474b8e9d1d4217a41a08d9280073aac73e800304a609447468075041608241fd83f71d4a39ec73f4e7d80963b6a73dc6430c8e393473286009c9b190c32385270c01000e00180471d560124025804d1c9a192431e8583089611543238e491d4a3ac473c8eb50ab61f041e785db2b4a3b02726c1671c9a02f2732c6c92899393629288f18c86191c0e586030c7a17547598e651d71000e0e586490c7a393473d8eab11de39f405d88f1016a3b7400185831dbe1ce41b687bd270e17fc7664edf84a60954aca40038c86191c296958f0a42180c14780029dbb094c12a86ab0d5a00ba73ece7d017a13cc75588ef1c9a01dc73d845708a23b34ac3836b06e60cac75a807900ee4e4c724814b1cc139f603c80771d5623bc73d8e4d02c239f4766ce7f1d49000e0018e7f9d4e0b6475d4e7d828e561c75c8eb51d6613f49c94e7b9db63aaa726ce4d02ce3aaa732ce792ada3ac2726d5610396190c31e8647017a02d4279852f0a4a017403980770c06232c2ea8e7d1cf61b5476d82b3065e393477c8e851e0655b47854e4d850e1b9c7328e4d1dca3b8c9c28e7e9cf7191c31e85d50c86072c3018e7b1dba3b34ab68ecf05b23c2a766cf0305b23b3276ececb05b23be273dce8505b239ea76dc32729d939f6323863d0baa190c0e586031dbe3b7476d8e7d2adb17ac2e0821b177d518636c94608ba31744ab655af81b6278a916d22d258556b6027810c82c7058c02380b8a6fb1bfc9be55ab84a609541478085005d4b7696e92c2ab530b9c10e8000ab3f0d44acf55a785ae027aad2c3a50b8a36e2ad1d3630df6190c323808526ee181493d484d86821bb442655a18ce609d2acfc25504a201f40a2559da43a12529c9ce611c923acc75f8ea701861bac035939289d70214275559b910e1242accc86111153c5676982e51e2956260c78d90ab0f008c01286f52b0d4b8638d870108a21154364958925c21e8c20549018a0a2402acbc21f0bd6521aacac69d0d3e00baab0c6d3009a14acab05557aaae3ac2935d26b0979564e37d938cab23012411f53718e364dc2ac7c25304aa1294026802eab1b4d8c74e44bba4e21f640c584baab171dd43b25589851e561aaa6d54d1d91561e36484550c8e1c6c35887bb0f6a1d92ac2c6f926f9560e2e087e0ab034fdc9b48e82aaff1bac96b554b88961154a45954b00aa0f2aabec44b08aa1beca45954b26c21e0c02a957b885a0f2aabcc0370066392a3c6c0550f1955de2ef84de929b2534305894aaaeb063462555738a36144c77b5403881e23e4a0146fd8dfa4a4aab8c0572639137e03284deaadf094c1278055038155b61e281c6aad71c6c970556987ee084c93786009197094c127863d0c8e070446581beaacf1b4cab055658dc61c3aab1c2a7066155862ba84d2aabb0194170955caabf0b6caaec22901414e1e1298255270d556e37d8714aab31e042eb5555aaaa0a82aabceb309f23aeaaaac845081e002aaa9c6cd0e293b563db8ed4aaa3554402c804d1c65554671c804b1d954cce1fb9332aa9f19b4a8c554d84523b3aaa5c25304aa0acc146869d005d552623d8494aa8f1edc3e347e18bd21f849ae53fd8e0e02149fe5545877a0ac2aa1c0e704bd1b4636986d10ba5550633a87a9040a1812a9fc47707ce12544398888aa7b197c068864aaa77194ca54540f837a503aa9cd25b009e53faa9bc1fd040600baa86c66b0492194c42c478d878a54323bdc77b0f1a1ac2a9ac09502a954ce2468675040a09faa98c53b0a661be493d552f891a07c413d552d8cea07cc13e552b8cea07cc13f5529891a080413d55278ca6545c9368680aa4b194ca8b9523a4da1a0aa90c8330d09204634281531022239aa8fc6d727be1354a8ec10704d9546e32286410c09546613a831590661a02188c31508720c42a8bc46701b6097aa8ad1ef1f2213ec8fc55138b5a18342e554ff8cca53faa88c1ad0799543e22f94dcaa1b1b6415b550b8cca48e22a7c6330a9e17221b4c5a302dd0d961b4844f06c954260d7938ea9e311aca78550783ee090aa82c88f0c69540e49387ceaa03040492d54ff88e61262a7ec10104cd53ee38282cca9f316dc0c254f7852e)))) (q (q (ReplayFast.packedGroup 6 0x91c11187f910890fee362947c848f1b14a194115822a2a340c78aa4822b065c0c88a82811b1adc25e400380063aaa012c051119d000e75e808d048e000c0128ea505ae3a9a012c0031db6015401287bd07f5009636483270f060ac2001c2470806009408a8003010a568c77782e11d223b4a08ac0250806091c3c987b50f5e112c76d8327002a552a001c403004a3c140019593022a3c3c324959f0c7a190c3238e7109e6091c20295791da61144170821f2b1a3bba012c6fb246a0d4c012808125c20b32228c05f1cae3c640a4943526b9101636486fb2b2613ccacf86490c8618f43238edb064e015448f801505624d6c9b0842d1ce23c3c7828f191d0e3bec777805f0452560a201c4031db6005474844038df6564cacf8247080610143da8451010a13c49d0445189e6000c32486430c7a191c08a845105c2398caa684548807100cac984f32b3e091c00186490c8618f432387b11cc6017c4788115272a392c0a480c30e824eba478ced70dd23b3c27986fb094e021428f927b2b563b2c2ef80311fae3b523d8c64308061becac984f3048e191c12882e1006e1ec425380852742147c93d95ab0bbe18140fc93331de63bac77386e91fae1edc77847b1848e0b84ac984f32b3e000c12986430c8e094430081150f6202049b1820b1cce3ba4727821528711ec60019593022a091c17084f32b3e1ef42284115849e095419587b102ca14cc029857f02291ec6127832b11e2044c02985790a65100eac984f30df6567c12383d327424d84166801501020d4c76d840308961ec47898ed71cea3a84783821f006e50e4a1b8e5b028e23c222ad3952872392a228ce931cce3ba47758e4f043e50e2225ced31e320b843da8eee88070f4c37d9361002a3b6cac984f3048e000c37d83d326c2020402e801527421e742018e8f05c21ef474944038c86191c30182530896093c22a83dd08061ef4775821f0fc21edc5dd85b90792071c12044038f7a3ba2123c7bd048e1becac984f30006567c71e86430c8e100c7178081080a4d6c9b08e451c820f4c37484510bbe1804253851f2b5638e40188fd70f6e390a228ce2b0df649ec71d85e926b639043748e3b00d64d7445288d10f3e1edc3ae8e428807000c71b82470df638f4225864308aa191c0e5840307a6105c1ee93a126c2391471d8603002a1ebc2f58edb07923702201c1cb048e000c71e86430c8e100c9d08e3b0c0617ac6ef44038396114422a87b10815091e0018e3d08a218f422a86471c6a091c71784031c5a086c4cb8e371cfe101c12082d507b23b6c48f95510baa17045cc49979c5e38b471e821b1c6a190c22884550c8e1ed430284111c8a0f942f6823d1735100e00182471c5e38d471e864308a2115432388cb1cfe1ed430284111c8a0f942f68dde848f000c71a8403048e39fc465c0551db5091e0018e3d04a609443da9459046a391471986f1132e0f4c4de8e391196091c02280150416177c3dd8fd71c8526f6129824f00ae10b40df49978c86191c1289289041a020c30044038006100c48f87bd1cfd247e02c8eda8807000c7168e3d1c72091c20187bb1cfe3b6c00a87af1c6e38d4129845108aa09442048e4504260f6c37885df1129100e12380031c7a38b42e080431c861b04968889912160fec3da8e450eba1daa1fdc0030896115473f83cb04e30c9ca454247800638f427984f71cca38ea046cebd0006094c1288e5f08060a5436a8edb064e0154aa2801500620ac41c7808d048e554471f8e3d1c5a390c35b850f2822170444c88192536242c9d993b51c5e1d7472283fb0412084c10a92a4848f3aec16f8ea6811b3af420186d5064e0ac41c78e5f2a8a3b6c02c80550bb200c400a8051052a000c32186471d1a567c9bb860514fa09c40468e6f1cda39747398e692ae6091c9b442719d363a5473b8e991d423a7c35b94710b821d749cd408d80be02347858ef71ca63a0c78895730292085c9bc9580811b02342f68f171dfe3a2c35b9471048f49cc9d9408d848e093c128808d05120a2c4fa8997137a119c13894e8811b247c745808d1cb5247e02f85d904a2247c7428e891d02391cab986e326d216fc7eb849d0186227465c81db0fcd247e0468e551cb23944ab993690eba3ac2046c21f00be0524061891f1df23bf4ab993b1011a027253ec6430c8e181401895511c7a38b47148e2f1c56391424e93b30b8205d406180670bda205453e87d48807000c71880031cf639ac201801500fa3ab47268147029223c472a4e4d9cbe000c73d8e8d1d2e39ac7858403010a3c0c282807d1d5a3b4401b821f286e3a7478a44039cbe000c73d8e8d1d2e39ac76880371e16087c03086430c8e4ddc78b86051c9a100c3f9809d09e614142778f0288074b1c20192791e0539360018e7b1cd6093c0a38e4d1d5a05240a68e551e120cac2bc81129d1b094c321864704a2020420295689cd70b947524e5f80063ae47358e5f1d1939ae71b8e6b1c7d3ae636a8edb064e0154158844b08aa1e0c1e54e91864e55f273fce911c6638d416a8e3691e3093c12a88f09cf739fc73d8e3e9d67013c0b44eb18fca4ed2756ce6f05ca398a74ec70106a64dca74bce9b05ca3a3a748ce9105c20b6c7634e919db20b5c7644e8d9dda0b947644e5f85ce397a73fce7f1dc20b5c7684e7f85be0b947634e7b9c6a) (q (ReplayFast.packedGroup 6 0x3a4a4f0c48f247525ae4b5842713c156363d4820508153ba632f8ee8ab0f19cc9305583a9f649dc94780810c0d482e5eb867324155606a998bc0aafb2e045ce8b611e223f5c7288b4f24ee4a3c5e082030c0d54d602483c6975f2ebc213841d19cd2ebe5ce841b16c1026604a8099175d3576a858431189254d4abc847d092e221c3c18d5d1ab155ee3c98e56aaf3118422f8bfcaae720a478355358f06491cab9847d092e221c4149534aae71184624556f8e8255b63a490c6aad34f3c12c53f1984e11849f855438b2e1d043ab4ec78f1206d41e64ebf88d23b1c1e34d5d81b6117c2368829118a550c6ae8ebeaacf1c8c189555fab32543aaaec0031c922fa406e8d02aab74ed453e555781b63ea2aaac2950791554639987c69abb061c0da825d04b2195c06d8d5caa9b169c98690d0aa97165c2d390d0aa87198432e95429c9711b468e80db1c9609646cc81870f1e3afe3e383cd0e463afaaa2c78f1d99550e2308f0f14fa392c6a9553d88c229f2a9acc4914fa3862a8fc07300f608f2a75c2fd08b153a69d08606a99b07dc2728606a98b4864139548d9cae523413954b18c7219142c454a9852a0f32a50c2932585524ea7992972b41522e03e85fea90b0bec22c42a988d20aa43c383c89e2319cc78843e187c20d12a3ece4711d14f8e0f793e2a8e301cc05c52a582164a92a2ec46908b20f1c15392eca8ab07a4a5f545182823f6aa26c5af264d50ce2428274a82f094c1c2923aa6ef04e49bb5411854e06c41e653f790c220b29f8cc2714fa376a9f0cc0f05762fa29ebc75d1d613c0614080c91e014eee0d281b7005d4ed69228496a767487424b530588d64c129d7d21d04e94e9623c847b18fd4e6e2a38f00a72b0f2c1e4956f08b14e4e04085fea70f378420d8d0888af114c2248457024d4de6229844907914dde09b802ea6e71a7c34e845308920bf41e583c900aa4da60d0802ea69f14e42ba8536a69b09fc0c0820ea68f2e746f381d319354cfe1c387649d633ac473f533387920f2c98dc05505652096117882511194c5e69c841d16e54b8623481bb0cbe09b419783cca5870e140174ed38cb6130c76985d2a54b198c1365289804a0f3a93cc1a5005d49ce1dc85d6a0e70d8c8398366a47f43e484b82d92155049e925812708b1482e59c926117ad450623d8477193544ee02894189e2f11e478b507380fa4d827fac26b0932013c9814fefa48a10d27ebc2bb21453c667d490bf02963f6a78bc4771ae53c560a78fa89e270e1c22c4f11823e09d2787cc4d14fa3872785cec7079d3c2622c924b05f61ac2782c1411e093bb62348eec9e0b3f6c7828d949e0f340c53e8be89e0b047c65b4f03ab3a4982780c27f050201ec09f4eff88d20eb4a1d4efd80a6135a77dc027041d3be62bc85a69def198c1358579217d3bce79c90a31de301dc9474eef88820d12776c3331dd70eb422c487f8ee2242c43f4ee9837609b2773c3ad0671397632f8e5c9dcb0beca274ee388f609d2770c48d08b13b7e0e5823e9dbb0bec3904ed9891e0daa76bc05127ad27d623589f49dab078c33882729da719142c04ed1836a1762767c4c50db93b3626185d89d97109c21a4ec98d621e9c16384089d8f114c19c4ec1866a0ce417b83769d7f0a5418847a78f461e9c3584ebd8112055275dc38320e53ae623584989d5b037ca9a49978082265a753c52f2ab51ed637987b4909b01a44264629849e54f22a7c6290a9d3a96031955e9d431414aae4e9f807a555274ec50f267d3a6e03593ae9d331b14a0b4e9789f24d1a74ac017263539663c48e589c9b1b5c7264e93890e533271ac6691c690b4e04282d29d231ad4ab246438d86190a747c4652951002e019800a8b17146c2c544dd8a021372746c6cd28a13a2e01e920a9d13010ca08424d80a64d320bbc24d02ed0bd614482f48a8712842a14e8788ce39a272bc6731cad39462418e509d0b01f4a2e4e83808a515215fc071057d3a0628893689cff010c9fb4e7b846a53aa73bc075290939d6237949293eb197ca5048e3809e238a46cc06f11b1235612788d48ec31b544fa43b5876a1d82052c6d7014939ce25395aa9ce301649f04e6f8a5a4fc2277c08509dd39b602c93169cd719442c986829cd31964aa14e678cb2125492295429cc74aa49aa83309cbf09aca9c81109cbb126413580c92505396e0dc826c9cb30e0c0dd957a9caf12243e74e5588da394e0da878f07953946337949c9c9f117c2484e4d899e198ca8f4e4b8cae545a723c6732436485c13983dd0f9d29f632c8a7c9c8b19ac3404e4381fe53c23e6c8db0d0118c633486530d0107260e4827287c3485c3e887cd0c620f8443c4e41883610d271fc46b04d138f633881d304e538ee30886849c731a0471bcb930f9d38d6305923e9c6711f4a574e2f8f125312716c5690d0538ae0f8848d080d38a61b18367019252c2552c66304d529f606e825e93eb014419782b68af715b42bd864a85a71c1c93d867505a609fa4dec0370d72244a4cbc5c3074a06723b0c17b0ec1240e031913a91e349c49539140814b015c05248cf8a5a13b2422c0450d8a12fa3fcc07502f208cc10747b5a0ae4d3ca1847b19e423fd416f8fee8f5f1c6c37f87428c870e9415144f187b20b0222ac0711205114602286c52585112e37d84f32719101629495668807) (ReplayFast.packedGroup 6 0x357a725c31d028e35fc68e846101b60dd47d481130cc2392caa1c8872951392e18e8d1d08ce20a44628e4aa97b4fdc18943e1890e219c1f054a988fa125a104c07b041144ae233882710b60964895830c976f119c1e483cb052a061c5db53f185de0c32905c37b2aaa0c325dbcbb704b144ae0c394a8a1ab19d41414fd7812a08aa7b0c37b070621e423f8dd29e9315647414349890e1d041a44f0f812a334a783c65b0b013bb633a820505051fbe3f7892a8fb71f6c0504bb7a7ee0c32526d48b081520367ac8f4905c63d82386d5b91e76429416f90d48c3b107485c43af901e055218ec147063a104c30e8f07149a1c8c39b832b06ee557491e84310f0620343868187075e48ec2478435110a221c90d882927e2482c230825d14fa18945db926119611c3630e831d1e0e312418e81470c3a3c1c52683770e461cdc195955d247a10c43c1880d08c23bb44428887242e20a49f8870d14fa19742eb8e510b5e387a776c61d063a3c1c52687370656104c2188783086a20360a38cf3175230cc6fc80950b2e196406e81551e363bb47d7880d017a14ac2ec8829030e5762783c46929fe0efcaea4ef3a1ee43fc2df90e0949b1874526831d082611a40a384310f0610b47f392470f8e1ef431b863d0c9a3bb4af2848f050211f42d3930d1dfe0d4491f8f069ddb33cc5d48c331c0637e404a818f0b2e0374aec849b02a92936ae1861c921b195c526470d88c2578c32b8f0e8c3b0c74234838f0c3a1994a7f921113ea496c1df87c721921cd47eb461d9de60bdcae7831d08260e3c77687350e6e3aac91e87832192550c895861d086a2fa444384612ae5187620984350f661ef444390cb21864304414875d0d6a1c349f8876d0f3a2434466861ca25711a41c785b91fae5532776cef305ee573c18e841308d23bb4199848f09160ef492395e529793bce18e8469071e44ac39a87371de653fc4fa925b077e3f5c864554d88d2577c19895dd21753f5e1828321065e577c84790bb0d860114152884312161dcc2df90c09de7573c89587372a860c742168f1708261e0c8648723071e1ecc3de84352196430c8608885110e222c444875d0d6a486c90b88290fda208c3b6957d27e23f5c48680950f3a1c344668ef30c3a0f942e1822aaa87051c6798ba9186637e404a80dd1e723ea47cf80472b5552f6ae7831d08d2051c6798ba91866025479c94bd248e1f1c6fc865d01ba380c7d4818f1f3e011caed9008a97b0efc3c79009031e380a895d0c5063a051c3c192470f7a430c3a98ebc9faf334caa18d029e973d2c89594bd1edd3d2e7a582df05ca4462783d2472baa2fa42308491248a3c1a18ec31d2b8a573c7eb81470f06491caa655e59fce1f1c3268435110a221c90d882927e2482caf1c4611e1e097453e818f176d5756332925b06561f1a7ebd5d5175e3f5c67955d58f060bdc234838309160f249ca83271fcd3f5e5d495d519e611a491e863d1fae000aae7cd5d1bfd571618e95c3828e0ddaae0c65708c229360c7825c863b0c7452695359d5648f27ebc7230f061f1a526c147063a2934a9a95c11fae33cc5d495c31ba5570617b95cf00e601dc1b055359aba1e0c9238df9028e51462cb8ebd8b4e42fa526c31d089a123c2458a4d1d7a3f5e5d790b89d7b051c6798ba91ba654d46534a4d863a123c23a844d08d23574a858e551c06329c61986730cae1e0c92383cb1bf2061c06e825b104e20b490d880f04e6072c6ae950b1866037412185971d7925ae0fa94d4863b11a4a288a4d21723aac6ae896b1fae492c1c1878308b2521415483c9079657043d382a7063a3f9c205925b24e90ece22983b3066557062348459063e0f22a28c47521723f5c24694512b8a57042138cd32b3e3182ae0d5c1170157166bf959f194d514685c8fd7091a051c6ae8d7f194e047ca284fd79fae35745d74fd799e635fc6e995c51fad5786947915a9ddb11a477683330c7a0ef43e34f4b9e960b647ab55df89ae519c0298330abbb0ef41dd90c90b8a4022aedc0210381576606e825aaa6b02540e8841f20ba54d479d55d78c8203cc06955d5883e374aae9c5b50f421ddc99f41c98b5a0722a62c4890ce65314a7955cf88d23e7cae755d189f23e228e0c4892381573eab180b4ab9b0e0c20355cb895e47b2ae4c27f00f60a02ae3c469036e0414132541f816a3e7c0248264a43318fc13f4ff3a1463f6c1a090c69f3f011c05a4f219e423e7c0a78ff29e3b3c8478e814b1ed5293690c84691afe29340a38cf321723aacae2838308b2507c20587050bfe01f4a948fdb023e329aa0fd0b92b8a0e0c04085ff0df6430c17182e7211e3ce4153941f2a69571615c82cd1de61bec17390c2a43335fc526814719e63f5c85c8eab2146374c16d8383080e3ce403a953503d64862a45c7052915570e04a841f1e755706acf8b4eab7f19c42448e5103c65312adec4852b3d56eeadd82e105b64232addcf3705aa3cd2adcd5b905ba0b6c7a155b9a15e0b9c79b55b787621162a9ac46900ea02d41539534ab6b11a415381b7078d56ce15d841f1eb156c603a820ea8bb020491a521988d21164a2e81b125d9470617b836124aa046439d92192b4146fe03b9360a37b47048de874d237d56ae00f810eab4b13cc38755a380920f32acfc7411e22486690c94f2ab2b1c8c3ad558f8cde))) (q (ReplayFast.packedGroup 6 0x5247ed4bfd802e2ff2b2fc3c72b61597602580b48277009c010813aacb7063c6e2549988ca5262b20d4ff033e5904a9754998cae5262b2cc24904962f5ab2bc65d0ba5591633181ab2c8959569138e50aca707dc0398242a54b11bc9524e5b8cbe11bc0828e5a8fa7120c3e94f11890e3c42b0ac18d2c29594633a9340ac9f122c1a5546da8da53949918e6d291e579ab26c0d524b5592e14b908eac9311741d540d785e2035c189564780aa0cc2b22c10704cd590e22e845f1a595906a9c9376ac7f0cac1ba539b8c824e6a2c8c59102a958f617784630fbd58ee3a48708ac7353fca9c81c4ac6f23143ef8395061d58d62118fef1d1d56aead58bbcac671054ace562988e21162aedc65b0b1258a42c347858f0a576ab18c029004604eab17c027004204fab16c4cd00b558ae9b78e8eac53130c2d4486d88ca06344368e8eac4f013c0df562588e21cdc18e9246ac471cdc7f35621830e0e9aaeec4892bb90ea61be83a8aa9b11f4aa652fb89061f4c3ce81d925f554fe1be84152a7d587e35386ad0e8558760138019021d586e90d921728dd1f4e33787d2aab71184aad56198f02491a248c37d082a1242b0bc82929d558560c88c4cac27108c9e78e8eac231d046ca560f83b25802b06c3890815581e90d92172b4253cc08c9606923314143798918ac170e7484b56098af6174aaf7c4492bdd581e39d836a9ddb12347764e69a9ba4fdc734434385de11e41a187df05720dec71553dd809e4f72b02c5b30b620e32b01c2b906895806241879d25f63942526d52f03e2293471555ff87121162afec6cf056957ee02582b48697486c90b948d08a651ba1a3c34b087a0d1aafcc7a903f24e742758606abef55cc3229264abb7132c36e55cf80960902a75c4650cae065c12e549388ee1252a37c48929254fd602481be9dab120476a52ff9ca2371a93cc82904b9490e02c93f490db20ac43683a68923124492183a88cf319e46d184211ba519e620b841b1b5d0f1e00c802101690c7619b833300a250ba04cc099085a0c741e3866501320e0c3c195f0878f026421683c68c3b12ac25285d2878f051c18e861d08da02641c1848b078e0de47d486790edf1e0c33095f0878f0f1c086825528dd0f1e028804f078d026604c925b2a160c740a3876e8133026418e81471aa6356406d8c489e1f0a0497f827a9aa70de47d44773829a3ce23b7c66508da0e3c3c187c7004a0de4aed908f21921ef43d986c321864304865875d0eda241c48792c70fd2354c79c803724f102660a3831d02261984ae78f2108da0e3c3c187c706f2576c01285790afe3ce43de908f0a760264787468b8ee61a2c3b7546fa9d651baafac45f061d57ce00a81c0abe311b45db87c6a62f49d498b55ad879601541e4546fab5a51baaf7c36706c601f497755ed803e005408855eb8ce6122413955e988da1e3c32e87c69c8f122472355a18912568293fc4cd037a49faaf2c48f2bc9579e32d85890c8a176a2cec59d1c1d5796a0f81392bc701d413d55dfa62e012c1e355dd892a4874ac355db975e0de485c4baf975e374c5d4841f19e5571631f8282ab870bf407a939eab730bb41b555ab83b2074465e558d8e7604641b2557d8b5e55ce261927ea9ab0804a6a41b7836e0ab615683ccaabf02041b2554da44e1f42a61c291051e0d8aa40c7ed0ea94e56a6183e6a62f0f1c36c82b28fa71e743e9530b87061e1c3bb8ec8a4d716bc32d84c30ba544ae10081fb005d3d0e409808106c13cd632d922087c7120c3398e5707c609ca78ec04f00a20f32409c36706c21c049b0461d8c3a10b44094f0f806e19842a687c7219215fc2bc86c3217642fc286926b05453a467a18f3705b23cd25fec015027d204eae7846d063a18741c7814706de1e0c864881324b63ea433c86610f8e1ecc3de87332196430c3ae86b50eda242447b8bfd22563ce25fec0bd1de213cc74894812589204e18e861d028e0dbcae7878321920e3c3d987bd2182432c861875d0d6a1db44838909258e23dc6a98f391e3a2ff428d8813012a3a426a9c0bd1f3e13cc02e807926ba42f25fecf0f170119e633c8bfd01ba354a895cf1d01b62ce404a8be89e433e7c023801f02193c765b9809519913c1678e8f21029205347e04d5daabe5572409c4871ab919e606d930a8c3b0c7478288130cca11ac0a387830f8e0dd430e950b13ea496c85c8ea901aa19e49ca8487262e0bbc6ff845f2aba44ac4435317a62e35129cac383091a4e526aec2ef17522e7422f955d0e820f84442461d902611ac33287830f8e1c8c0a3831d06ea3c141278d1d1afe357423e845f2aba2e0444388c52a9a18746b9554d87065532782c31d028e0dd4782555d88be125a75cc837104608ba46ac9f508d6093c331914311aa3a5475c527985ca0a8a75cd2791d715556246958c9c971e2432f8e4aa8df1b64a3783c6a91b19cc244921b242e523236cc3c70db20f2aaa6c48d1ec1483e3378e24a417020c1074ee187063b82895c8c524161f7a7b0c3c908b20a54176830e839319c430681c89c9706ec9104bb787921b549994813989211b43c182491c96553423380db05de44ac5db837b241e1f1c391831310c23d8423c8812a41f0bbc23382490c9a483c7b0554d828e0c7472583751a8a35742308479092e42e4442959f262e485c639958f2a66) (q (ReplayFast.packedGroup 6 0x5cd2165c5e905961f82b9ac22127815cce1e985df0ff15cc6032803504460282b97c3c703895cb60b380bcae571bec204572990a60b0ab8bc75d2e2d5c9e1e28760a8c70154a3153758d6e144c9ba5725839e1f62981c15926051ace35989128ba301642e857238e9a4442b90c033029e027ab8fc55f097951962899464a68b4d14b8c571d8f4a180225cc6bb0b7e156425c571b80d64f1a7bdc0771ef55c6635b84f926311bbe2f486ef0f3d5c5e1cf8eb0ae2b3a4417282df21193ace0248eb2ae2739142b49492a59f1d047ea491588f619b4858487783a2498420c8eb890eb1b1496747b585aa1ed2420c07500922452347d2a728a51a26420945288530f6421488750d1e48ac344468f90ee21d4484922b0d1d5c464e589cf082a271aad3c0372b4d5c3e10f85eb0c3d44ee192913aa5cf1bcc973468f8ee21a3ca18570d8dd61f5a852d5bb2122429416b8f3aae1701141525709a34616fc8cb512fa27244bc2df9132ae0f106c20e8b56ae0b4ed490457038c1618c2b41c66b2d065342b80c16701713dd67ba85bf1efd3d7616a8f5cadff19b43418b931cad5bf6322863b0ba538de3358e36adf7196c2e952cfa59e1302587c5990b3e2c3aaf9c0212be55be60e8848106293b9e23484531dcd5bde00b8015016259aa9b7ce8f26de38f2b07c37d2c1d5bd620987bea9670e0c21594b2ade71e0cb6356f18eae1fb447056ef97261a12aecc6531559513e396944e8f171ccc3c587c6a5fb0bbc97e8e92a35b119412e51a7a35a144c28391a6abab11c4aea55458cb25762a9dc1b52a8926f617289bc9d4300dc7504e95849e3a52907c66b241d51560d194549cb311ac72c46438082190aa61c4652a7551d616f9474909301c442444bb893a12ea84ac07b212938a6a618e28a93f120ca4f54e188c653829c2c06b270941d603d9074903b127440e53bb88d64eeca5083ceaddb182c65656ebadd637b430b8b9eadd7186c30a8ba4add3120c6b456d788c25b5a7e8c66b1fa21a0267cd6e90c36185c67c56e996ba18545ab56e7a3d244d4b72cf850a163e4ab71c46704bd5b860fc9396adbf20a4b5556dd8f561efab6dce5119212956b6d8a590c162952763c4311d8d5b6e307861514fd5b667438d2eadaf4f3c12f5421834250828b0cf6b05ae45827b3cf6722ba0b6c8cb56d58dae135ab69c47b1c794b2623d92c895e32bc455a5433823e50cab68c8dd0d055b3e6f696cd8c1637bab51c01f002a04327a9cf530d053bf62bf8efc96275a8c58951b18ca2193c67f51ada35a13ec8d844d19e1613427b7d1e91edd5aa623090b09edf3e14b548f929ed33dbc7b384f91ed15b2e322863b0bad5b26233825cad8f11b43e35683ad0624aa71bce370d055b163078e00ad87113422283c8ad8319ac23e90b0ad7f1a142b48434ad7b009c00c8110ad7705f40e056b98cca1f1ab5bc47d1fa95ad678e92f6a0e7114c1c190729dd311ac77453fb8b664fea861cf3921860b7c851477d870e1df2b59c51323d93b861288ee09ccf119c7334b1396262a4ab58c32f2a215abe1148b56ad5b4eec24c56ab88c2097a8f4d1e923e213ec8fd56a989f23e2a8f4c5070a2647a2b53c6510c9e37d2b52c6510c9e362ab51c61b0c2a2a62b50c0651d2d50862db9420ad3f19443278b189feb19947fa569d8d961b3c1e4569b80ae0f32b4cd699174a184470056998c2e182c5d35089a112476c1f29170ad2f194c328864f187d3c2e02c8f0a876711a41d94a658ca2193c532569588da1dec3e35693950a185c5614e398cd638e22c0c6610b015a462188244ad1f11aca5083cb07920a349dd568d98d23a1c5e554a781fa00ba9fdc38527f550861c2942095e32b9c76a8af0a5eb35dc6018a7d15d11df63be92f4a6d311a41e54f0988d23c228fbc04f26d145ce4148e86a26b47dc8fe85071f1d448623494a69fc31b4c2674efd8da63bf278fc04926d202ea78dcf1f1e363ebc0a48f3e9e37052c0a68f1a9f3b01e47bdc04b01713d4e41982729e3f3f847ce814f1e3d1dce7ed8773217d0c56336831504e53bae1db8eea9e9b19a4340480d9ea63dec7a682d905ca20327bdcf5305ce0b744064f4d9e9a0b7c88d4f539ea63dec16a82e110193dee8b982d71ef53d4e89a912105b63d4a8c4d1892d1a0b641728f5ead1b3d4416f911ea313452c7c982d723113c2e234805300ae3c2a8cfc45308920f3a78ad0bf1e2a3ce27b2cf6522b645941738f569ecb467c7b782dd1ec9467e16f82db233d5a2e2098242ad1307cc301568785aa423ab42c46b049e4b0e92592c308b15a0e4598682ad0301ec0398240954b04045524fc39f860c2c894567f8cda11ecb3ec683106609d2b3dd59d04e959e631c8184aa3319b423d9518acef109c20e8accaceb42147b68217207959ce4598684ace346747b2822520752c4e30b8b12acdf19a42f94efb803e3beaa37d21724360bdc1b6848b28dd520632f8e74a72b3a1c922955c90bb537442e8e929cd3039c3958e6890bf1cac42f4eefa90224a241cd587107221a43a082bb1dde4e52b36ce7129ca4c8c2c2566ba50209129cac48903a24e54ac35669a4ee181ab33c37d2c7959960fa82c5081956ae0d7826ca68f56ac9a344038072100a104c65f04d504ee09d82088cf319e46738cdd082a33cab31c10503560992b30cfa91e72) (ReplayFast.packedGroup 6 0x12ac33597651376193c355894d137e24c44738e5112de223c4d4824f2aba268c4cf923d092e11744d346ab8956290c53d9217243619ac355493194f612acbb289bb0c9e290c335894d137e23743058e51105215a44d4920929d6104c0c3977f134d24be22e94ce8697122c1a544abaeca12aa457c9950c162662255c8af131e29ec00e84ab0cd622bcbc9894d1486239c44788e988fa5e62457c01d14f612ac25388e921da22bc53948e9803a29ec255950b0cd6290c4978a7f144a193c23e845d129a2774473842111d124be00e8a7b0956542c3358a43125e288c23e845d13b6108424a8885242e5344bd585e9085e434a497c01d0cd6290c327860b0d02236c90b8e5129a228cc2f881f120c522be3058a6e8c3b0bdc4db44a9826a54ba016c8bb115d007653d8959126200744a886171492265200ec02d003a5d8ca7f402d9262007430e802d0cd6290c23586650f8e1c8c2cf84a90d06193c53744a98b3e19ac46d88e111ce485c3f6888f29a21d6c21a87930e165bd2016c4a9125e185c4a5401d803a24c43c48988803b00b400e9765038a53fa49ac59f2d7d24c6521896109522564498892f049e11f433589430d0a236c4739217111e3a4c90384352aba24ec4a08423126a48f449e4943928624d4bb2845f1296193c934496188fa25844f8955d12e7223445997c292c311f44ac84a9140e5dd4473888f092e11744b9824f12c210d49038427139248f44e64973886a25442138972aeeb3914342864f12865d944ca49438b1a5e744a14a078cd6167c34288db242e281c3e856578e823f42524c02d003a5dd4b2b878f037d15a63298e450ad25efa4acc257005a0074bb281c12f8e256452497c9831e185c80857c7aeca2624be057c590522374be1c59f0d095f062308653292f19ac23e92689d473a8c46e5241826a123c532c2f706da0d9a530c45d14c1295690d92170d0e2954a684a6188461252529c42d291926de24794968d3b16648728e9289f319d4bb044a989f229ec52184a914a65d94532866b0d3a26dc46d921b242e1aaa4dbca650d022626537861712c11aae25394d10f26181c0e58687136d1a763358677129a5dcc4c444a98d5618dc333867514a64904bb2869d095226244a6469daeca490434e8a6113121a0a34ec02d1cea1a74b1c5241aeca299653284a92f251aae12897732482198432e866b0d56262646e882912c2263cae08a6e8d57262453086828d3b1aac34e87392de512a62d084a8af7f11844b2440385c2100a4d1ce9313455ef62448e3d2a431844a9057bb890e52babdcc6532f695ede3358e92af6b121c96757b3a16e44541a08feaaf6303fc198576f8cd65dbabd7c18704b92436233890caf5b122471e57ab94fe394451b57a98492119c97ec48725f9281e3a08a06a2c3458484b57a7826a3bb2bc3c4831fa95d8609a9760895312a42529786af4b11ecaae57a388f2125ab78d6f10d095e862448fd0af3f5ca44544e6988ce39a2bcec4a9094a198c0858582af0f198cbc3461d8cbe1872bcdc47b2f33118424b49438b26250abcbd6d3243a55224c4c64d1312093c92049498b3e2522bcac65308c22452bc9c6530c9e2652587c593161d5e462838f829067184441996d2af1f18440e98314af1b15a424a5173a2e62372bc5d26d12195e2631b85da90ef064443b4833906619fa436c41f052e0df443649898ca619444c45689891a07c4a254ed18f123b42255c4a7095619d4b445125852e449245ed4eb117a172abc3c1010b055e1633b9772af071e4ca25578182023ba21a5c37906955dfe1c1977aaefb198c080826ca9fb198ca7e577b8f065de623683caaeef02cc1225775894a12ac32e85d4aee7093c3329240a48b491412e5771a4da1a127a6c4871fa129662cf868294ab072c3c98606929b13e452c84a7094a1a04341858d0a66253452a4a5994b229547a6576f8b2a1a0abb6c1cb0d0d5d7e33594d0a1cb2e4c33e46a594a613e627c976d0a065d7c27986a50d3a129438a90e4aedb1294baf84a721bd5d7e27c84f70a1e129cbaf90eeaed7123ca9557698c6e126227cc4a721da13cc352869d0e2a129488184f921c55d8e016801d094a12acbb181c4a3d7210c485876ca3d347a4282851b0a2247aabb3c4f70a063e1abb2c7812cad5d8e2e9865f037d21d60228874acaf129425596569ea715e41958110890319b42408f52aec3123c140575f89e61a9434e8714aba3234437745138a265742baec50909ee3e224b4c28905161f7a4b2c47d0929250e2cf8942929b259453f86170b3e25344b449658c1618444b2859f129b02cc4a64a618b2629829eac3f127a95d6e38d871f06cd5d6634b86a10e71554e37d9552aeaf01dc2fe575580be053428c809eaea70184ba952dd80ca00dc96e5753806e087417080a0aea3030c0a48e9aa34f08dcad84f69a34e3da2ba7c78f29655c7e35e971eae935d2488190f709fe43b2ba6d74d20be17b487a574d8bd617a4835574b8b26381aba4d74921f2140c87557498a2a13f487751b7a36e0b8c8cd574789ea501c7a457458a5a1b344725743808a12faba0d45f0b721f82979c75d26ba4bcc3b8573f817e5cf6a5693b6a81b01d4a0653ff867a240a968d3ff25a13e7629281671f395cee0ab8f9eae731d046c0571f807e5c7a004c2270bd200243f057378b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x43412782ef08260a4414983d306de38ac75489cf08be11e47278885243621e41c98459091a3c444cd4393851a423c131846b20120e4c4e350a386de3ea209ec13d13ad3f663c081c6827b04f40a383d31fb238ac85c4fd9828e0de2715c28f21460a34847828f258a006c01182d71e724e6405c80b52612455482d90c109e608e485e90bb00da17ac80486c5103904f60a3828f0036008c149828d082656ec05a8e2b028e006c011828d051e56ec05c80d500524cec0a3801b00460a3414795bb017200a416a82e3215e14bc855814b027a3f62ab5c28f051a5a1c851533ba11a0b7484d852f212e04f499d54238f1e508aa9bc6f9277954762cc8b10aa27167c54b55118b262ec2524c36714920d82a69c6bb25e53e068f496e72eba5d9c7c050ef8d6243bc37a8530a99f007c00a810ea94f567413954a19da24aa47635475870610ac1e546338ac618cc2e4544f88f24e529d9c47b276650ca9f1c2ff289d4b863c792e12bd1166e2cd8684a7a319442ca8914a777123c09a827aa76b184434053778cd241d29b5c5b703fa1812998c02700423f22996c6110c614c2e3298e44a60711cc33281b92a3948dea8992371c794bb630585ad0cfe4b6e9e885ca915f0bdc45752d785ee29941b688af86c249244578330a5871c8c7f3524588c24914bdf52af8bae55c42e9528da4361a1a941c47b1d733ae4139528188fa38e245ec657032e22f20e4c1d3039148de45d8836a45b0fdc778432d806e0b5c031922d27910c7e18f832d08b1488e1ee83d922d147fe84383db20f147de05880ab005d12fe01f84bea3e70324027801ca3db0a04521c44504d51a8e350842d07061a8c34b8a429fdf3fbca8b5147831a108c7f78258a2571b142e09742a1e301fc94c50ef8e361bfc358449ba2023fac0a68f4682a3054424d825ea0eb193c340500d898e041c2c14fe583d607d44a54fdf8e020d4c9ea82cc8a97014c77e84d70dae1f1a066c71d019a152a00ec01d24453f3600e96f69f970074b564fc9803a5a3a7d6c01d27753c2600e8f089e930074b4a4f1f803a5282764c01d2cd53ace00e92c29d370074b424e5d803a47da714c01d1e3d2d7600e912a95a700749f14a93803a590253fc01d2615235600e88d494f700749bb4127803a049a22bc01d08ad29ce00e8e5c94df00747144a49803a55aa521c01d1d911e9e00e87a6946f0074a9b4a33803a4a023bdc01d0ef5289600e9282944700749b540ef803a03ba491c01d20e923f600e92ec8ef300743bc46b1803a1ac2017c01d005d21362868f488e1b127cb8646498dce018c35c82e1006e19249e4870d0142106499694728e1b1ae49ab46498dce1ae4170928a8adb0cac98144e980c651d44d343bd8c8a4aa4a2f92430ada13a491981b5077a4eda274c6db0c9213a4876856d1e7a1c34954856f1f5a15ac875814f0a2e2d5c549892302e205a49c490a88e1b0894114900d295a433a324c56d2552151c2b5856f0c920164a2f92430db62134a5681b503524abc38690ed1e7a5d2451296af219d1c36954856b0ade19249fe807f0e1a05a478d8ad2909b517c954864524861e249db456d803a4aa42a3856b0ada1914a2f924300b21b6c146884d11fa02ec01793fb2842522487590f10ea643ba47ec07700ea288c03c90a920be43c4ba488fd21dd2136954856b0ade1924322945f0cb6016492188cf283643ac7d690a9124628dc039884d02963f7a426c649119e506c854856f1f5a01cc7ef80c3109a5d148794a25a1d63eb479e90ef05ce053c16f8519217a433c854944100fa05a4588492385724aa42b5856f0c8a0164a2f92430db628cc4918a2509d23cf416d90cf28b251849db44e9803a4aa42a292430db60a3437c86b12ba613a2491c65b146e017403a8a2300f201cc8758fad20be43bc7ef814b07b2030c472892321e528de71780ba9467007415c85470c8a0a3438582dd144a288c05d802f27f6508411b9489219d289638694612e79288e03c973f219d05760ae9470940f01e494649f1829a4b5a4eec0552801276e01b8061014123c60bc8233009223c24e6c415292527261b680b8923308a448c49bf883a57724ddce8b25b65c824d4c15b28e1269e03195a69347056c7f2499f8e7a23aa4ccc5e91c1926563a08d92830305f40c084450931263e23d84610ca626269da825e92df108cbcb4961831e096a4acc59f216125460618e9a929b0a5c188494b803a03c4a534949803a03e491b4943803a3acc01780ed037d25064a089431a1a184468549438c2e1834687494196ba2d843058b5e89575a6425548af803a1b54ab546ab80324cc2352c5992e9519de33b86a51f9615647e446a58aba157c8f64677a3fe3f342ad91f28957380c702860d1751129e2108434894b10aca16401d803a1aac4428a7b0956129c252864f2eca5e4cbb986a52dc219da352ca4313b6390451b44a5803a1a9435588db14f619ac25384a50d06163429980b312911aae53d8a43115e194c253801d242e5d7c3c9921b0d561a1c0e586070cd65d944a688dd11ce20a444792092f7e24f60c39146915f129c5218a7b242e5d7c3c9921b0d561a1c0e586072eca24f445789990be243b249ec4a7148629ec90b975f0f26486c35586870396181c255978492771e0ca884931850a1b1402294d28d57485c521847d14f6) (ReplayFast.packedGroup 6 0x2c8c239897b9dee3f9a4bac489028e1e04923837912da2f7449c959f085e2214b278bda92db1e0423981af1fce255676685d926aa3f624a2cb552f4a2d4249fc4c30bb206bc5ad493997b25e945ef47f19d8e39c4768474baf1a1a023a3c4710e6e52aa353c46f2f611026204950b13cd102622f846112e90a4e90e8686827b0a341478d530f7a4b12015c47b2c663b5200dc01b128900a63a594f48037006c51f4023882a0df4b24401b94ee006c92d80d508e61024011845f0052006c204848f12aa24e44f14029803610240a389ef0b3e48440158ebc804711d424b88851116223490d880f1166008c4d9859f122a1a1c0aa86850c9e087c535826912b9008e4429217091e4cea00dc98b0522008c353848f0526094422c8471027a051c00d8029021a116c53b828f0ca628fc3a38fa704be20a44438435092e0f5c517474781b627ba3a2c291051a2642356c783248d1a9e4c58a3f14ee263c51f8a7705220a3406a80dd01b61a9c3a389ae8d4f118423d866d2f2a125c0a593ae804729dc01186a713fe260c4d586530cda271c2cf87f08d4f008c53b86a708f229dc01181470d4e1ab44b6865305220a34aad8745241a26bc06a8747933a11c44c846ad828e58c414882930cda047c9d98e611fb6116c22c802b06e91a9e4bd89811341008e0a386ad0d4e0a4401182930052094449f813f0e8e27142388459091a272a4e2c147003600a41ba810d138925f6329894f88c25b0249fc25114ee0a44149897b127e253c22c493f930625ec23c814708b611c4236849706ea04f44ba897d110e3aa4b33893e939729dc329859f139624ac4598a298cd61a0a4e5c6530b3e28ac23e8a2913965e1a523c461032e5c12515c6530cd65edcb5489fe943f194c906498f931e26ca509c66b2f75283e2309704941311744ac4a038c9e1a0a4fdc45f13f3193cb6049df8cd620a44ecc8dd1cd527562328a7c939f11848a349cb8e8227fa4e2c28f218e3ea47f995af2b192556204847512aa27062cf92ce92ab11cc312864f12aa3f9c391859f2f75255652384730cca11e42cf89550c4a193cbdb97bb125a1c8c4478fe72de6125c22e8a1e92ab167c23c92ce927352dc246848f08ea111450789fb12722704335859f12b21a0c22e88e713f2223ca85920712a9270632786511412588c50149918e6e0ce24a7c59f08ea111433597bb259e1c8c329864f1fce2642015c02b129e122c1bb49818b3e5e524a7c02b14ee11144a28a3f1366006c011894f13964ac42cf80b52f2a2604908950b1456284c4a9c45d27a1253e149828d129e104c20d94e72e21253e3368435111a22cc2cf97950d0619444c5921114b91d162308497110a221c90d882904be189432989c1141e50cc4a7402b888a0a44146836d0e8a0ce407f816102061114147828d1fce00ac74889cf138a277c4ea91b10e82164cb5b402b851e006c015828d0f7a1edcb6181c7214a254c4ec558d8e8225ea3a2c74508ea52dc4c58a3f08c2125c44688b3136629dc33687371cd62972ab8c42f2bf155ae230865904b9555e3a094c4a64b182c18a474586da1ab4353874526494cee50297b714ed4c964eb848d051e28145178741057642ca958c28f051a4a72777ceef29e54a7674887bd214927ae41488dd265924fe00d8029021a260449f955713d54a0e3369260a45311849e795c0a4475684ac694f2a3ff19b432984952dae221444680d5243622cc13a8683023216340b549e788ba117c4f3509f8cd61f4284dc2ef0e820f82831c0db04b1401630b90749fb319941334f458b3229da74dce9b1e4647fc8404f2387ca488c8ad4e9ba34a488c84349c78cda50ca417c82f293525c62799470917b16b445e49539d36254c4b8828d138e427c2e19098938f0a3c79190b505ae3d124b8c9c7032e25c2791c28f074a170c4e390ad05ae3d024a9c28f051a401480390171e46254c4e38971073a0e84a75900b105210bc4e788872926272a74dce9b1fb2277cbe489709fb30a34791828f200d3c8e80282d71e453ece3de8e91ae2a3a4485782d721353e9681990370b7e40ba7d0c76707553c4624596069d37063c0c8897c9c9319c40e992829c575d3487691090be2418a4cdc1f927391f7e3c092208d5f1f7cacd469f88ca584a204c24f08e6492a1c9c39b253a089c958413d93de04f41c984091f56392471581470d4e1a7c35782931f520dbc245812724b611b41468fa5003600ac4e3839d07363ecc7ec8fa0881338ac1c981470d4e1a7c147801b0522008c3578293051a00a4086824f1336424485c836f0916049c2048e9b04c6271c80583a50f5a436a4cdc147003600a4086824f1c560e4c353869f0522008c3578293051a273c1bc908f1e2248a44cd848b024e3a6c13189c707364022914c01b0522008c014848d03e23a6c4a98423138d266e4e2814713353c460a3828f0526101c988848d138a266eb189229133538ae1c9814706f2354eab590b8872704f41c981471aa50e4e0a3801b005204341c9826308d638ac21789c7028e006c011828d016a3c443dc93249e23254c0a38f11044a428e1bc90089e230de48604e2b828e0f4c1bc8e2a8727051c00d8029021a093c353869f0d5e0a4c1e983931c563c441b74393849e0e4c353869f0d5e0a4c4e28f118916049a1c9c147003600a409e833d2146)) (q (ReplayFast.packedGroup 6 0x4e1483548e5a5d242da375d1170f8244422bec83d21e9021e04390ca828b14044f84087828a3fac36690192212021c7a388cf009a14b447290f5222a127c03586eb0aba23cc75381671f6a42dc05c803b01860a1c03a906b2e9a05d49a8455d9fd6233c87a86cd0a5a239488a910109fa15747da814b12a2554cbd9455da22a4d543a79110810f44240a29019006a089404384dd9fd61b3426e88f30a522394ac28fb5222a43d4282943889bb3fac04491010936145c2be83bd80be02743f992c725d250dc85b935b2229021e80c9109044a00d40a28feb00be0224043906b0106020487a90b70a0a0ef424d943525d10ef636688f30a5223947da94392229021e80c9109044a00d40a28089039608f4044910906aa42841ac90b7010e0b5c37c851f16ae3a3428b910086b33fac02f80890df6021474690f52e9a126c28293ac86ab005404491091fd644ec7da814906aa021c303974d0df62a6c746816886ab44ec76d84d90df2147ca1e8e8d28be0ef495d4145a032051400a807b00e601fc03e906b1e8e43d485b8217006a238c85090cb283257f48848fe10a0a0d5496a92e6828b4424762891b21424ab487a945b216e016480c8e651e8e00d4112850521963b6c89d94192bfa44447da830506460c5c1aa87f50fe61ffc96392e72e9a424c880814f09ba157488a80eb06b203040a282771d65424e0af85290b510d560318ec51d4a027486e814706aa3bfa732c4e92195246e80c891b216e27469c490ca9237246c87a851f267a511488a91010e9e3994888491ba19613a47a380410ade44040af88f31f6a246c92e82d700c6028474f87f32222424c00b840492370894884456fa19613a47a382d70ade14040a38159134e55fc7da87f5222a4a9c1ac937105424442471d0cb09d23d1c16b803700f601fc83590f52b2e4422321d2e921e915f695690f48adf432c126910d09d23d1c16b806325ae15bc28f90f50afa177c97388a910a61fec15f9721067a4bac7da457da196093488684e91e8e0b5c01b856f0a3e43d4884959720d64b5c2be901902f2018c76286430fe65c840508fb5042a3f6c471930f041e12349254643a196093488684e91e8e15bc28f90f525ae50122bed0cb049a44342748f4705ae00dc884959720d6018c0c393c3044a1fd43f99487254e177c3219095222e1eec122456f849a443486584e91e8e0b5c96b803700c61b347628acf13a2053c7da8053019215f426a84d3005e15bc2d9864b1fba246c87a90930fe602847ed910889d301cc0ad9154849b432c2748fb50192056412691b689d3046476192d91e8e14640a7875109d14b66865815b0ea244541ac837721954b5e28b9108a59f1444884525d8a0a4422478d4132211212e379807111e2212c45093c92e664b9a916d1090e1613cc874925d21ea14c40b392cf216e41b488a922d21ba0b8c8508e7d2e4548b683691150dca4b5c02490191122224c9639057270241ac7f5835124594b5e99c9399042a08e483593c10b824062967c6e505b20b7485090dd009639f405f93992222445c83585bf20ae4f04450821b24e24064b8f83bb1f6a0c949ac525d8a4a44048d890b705b2428473e91b78ea644428d8d06d20e71d4488a500d8dca5c6492e88f520324b1c683905720d53fce4dd84031f6a47cc80c4fe180f601fcba64fdb844a087c80c91f320d53f2e3d1838b08153ea62d795409f4f11ccb5c4a4384fa09ec31b8a429dcb14449dc40198032005410748d991b24d4c73f4ec180964b624f5c9eb29853aa68db90969cc3122c2238389071603bc96b4e5389160bdc1b082c508e2394c07782532bfd394e238848b05ee3aac6aed2bd25ad354e230926895ab1134218977a930711844428887243620a4343821b04b923ee4c184c10c9e194c47d8be52a022b52248c45d092113c603684f0938b10b44e249e18cc640324b7c45d12dd258632b89608a2709444f0450b8a16144a25cc5090971342e20c960e8e8b11c43a2499b885e266a3efc65d0fbd341e024940c9a0b19d49b54a7f80324cc2535c46d2e9d28ae11a946293ff13fcb8d478b8cc21e2a2b8c6c52e15115e2278456819b15c406646cf8d9e57ea398c7311dc9279e29293da93c7118cb1b49cbab924d3241cc47f107112ee02184ba892311dc24844f185ba13c24e2c48b14fd26be23c8d5c935719bca4f44d19fc213424d0c46b1f9525162269072927f1174a9f43fb85c20fea49cc4311ca523ee49c847308f613043c0924712da23ec442894514c25e945638cc103765df247dc93912da1e042398fe70c9a23ec2d785d30afe496a47dc62508f6486c13992170f02491c49c88fb11ce223c4a297a51c7a331a47dce570f02341c13781d30bda24fc342859911f524e63298be28983260c49c81470ca61944327864d1342167c2608bdf17ce1fa6a9096d2898311cc908925b29fe0de485f8ef7218a15dc3e390bb28d21af48478045098222743f482a308a2118c7f38cef12de342a4d0c9830ca6193c6828be30b5e1934239899da4b61e047f3857f0ba526463c0944c927324e4683865317c626443c0944d16b526463278d04931f11cc923873702164a94a348ec0927324e44c1c65119f924e632789391a0925d60d792a49273051c3298781248e167c4c1896d1272221490d8ed512e9260e3c0924706f2) (q (ReplayFast.packedGroup 6 0x43d4a2b90b705ae00dc884851725be4df488a40a1806e000488691090112141405082d705c2432c85b90dd27121bec9b18feb1d1a41ac24d821f06b20ef2050d1090a0a019426c8037027641acba6821f274e028209dc13b216e0104000910d2212141401b808926c6020486e82290336445c9ef852913a23fac24d83bd219504ee0208001221a4424282824d006e1b3402b8ec52b2e1bcc8358393220223cc29484050ad63ed426a91110b9e1afc150830b1d3e20fc19692dd042a48ac1e9814702920afc7f5833d04f204ea1c9c037000244341c99108849b00dc0208001221a44243668057287a134c87a85292202093485b82d70727565c379906b028a3fac03d856e849b0104000910d2212015ca1e90f5014a445c0cd90dd006e4d8c835821f21964e241ac84dc83371b0c01b8ea1073a0b84a354001808200f42798001216e0e4c87a86e50336029488b9109049a428417289bd11da08a410f88f521ba41ac963808107ee55dc955424d8082066c01e9109000242dc1c990f50dca13cc36d85cd295a519c04090dd0b725cd4835419b800242dc1c990f5007a13cc0448041098a066c880824d21421734a56807d010243747f5849b20d627fc96a95a8849b000485b839321ea1b941728037028a3fac03e85cc833700f427980410aee15d48848fb52222066c85082e51d3e085410f864920d5066e2b98577007a13142618001216e022402080570b9a52b40108081048624440e04001807a13cc02086e705be00040cd87f50fe64a9c96385d10986093428e85770aea442487a8fb52222415c150906b14564282126c03d0ba213140008041049a52b4850424da20217440cd87f32456240c19e87f5254e0b7c04480370e06093486583050ea644442bf816906e917460cd840f11f20b7c01e84f30082029488b86b528e5066e03182df007a13cc04480410336428401b89a7014208542e8851d221243d410f906b0c92029488b907111d919260bc8057098615dc2b9891124e91746880824d0935066e00086eb0081000616f803d09e6010486e864921964284146819b109e3ed41928e6d0f1a445c35a84f120d647cc000857702ca519c4fa8112800313cc044849b000208a4884419b8dce00f427980410fe6103c91588f903364fe4835911702f202943c692110ba1213e01984f30d673a948844393810a0e4a2e6d0cb0082015c76285cd05ce0b9486e9441214117362e69235222917361c990f50dca0a3c044803d09e61c2c02080571d8a442429c85cd21ba510485086b31f6a213c835821f20ae4b544ed484f851e010402b81791cf60fdc947833d14f65d447f546b3a21200f427980410aee029488b88ed137a23d47ed92c727023faa2e6c041045226f485086db1dae232c7da911100661aca1c9c03d0a3a44041429072858347cc7da4285a46a432a01ec03d08261c2c02093df0f7d00f602090dd007a1bac850403da1ba0b0485b803d1e8e213c1c9804100ae4424142906b24de39ec047808107ee1a5c95584d50cea1734b8e484f842a26f421793a121e90b0601e8f47006e0e4c02093df222e1ad403182c1042a442428d933728e50b0601e8f4700c600dc1c9804127be445c35a91090a3651cc16088f707a64a9c42782a2850b146c10f8b56807b0a141c9804100ae5d5ca0e85fd047242dc835805d00e601e405e8feb21ea432c24f972d02c244047da84ff13fe030c01e8b5711425c949af439380820e4c86e86eb21420b9416c8f472eae42da375c6db29590e4e020805705ce0b8c16e8f47214242dc76086db28be06d415a415da22a059c37540878e9a4452020d0cb010e443480c8ec5221201047a3851b02ba43d41c990dd0b16244c850805928c24ff488b90b70d6a0b7c9804913810e4434865815d21ea162c88480411e8e146c80c86b905ca244c98090b69227021c88680411e8e0b94865815d21ea0e4c86e90192212089428d926f010a08f491a8b57222a1474375c7512201162e37386e1216e445404292348727057487a8087221a44240208f470a36432c80c82e70b1642843249263072642dc37083d3222a0d4c93b458b810e443488480411e8e0b9c0ae90f50a36406476293fd216e1b9c2c5840f11f24fe49a586ea82bb406488480411e8e021c886851b00ca057486e82e726925cc20aec087221a1b9480c910900823d1c112851b006a432c762815d21420164a3091170d6a170c48993d305be41ac85b80812881057611289bc808344240ae90a1008243d4043910d0dca246c35c90cb2032274c86e8a07114e23e438782d9216e41b488a87510e9a4404ab09110940f021c88686e5009a432c82b906b283a4e64295815b220227fc7f549d385c6498a020d10902ba428480c8087221a432c026891b0a42010486e82e324c61b7c503404180f202e40b08fb502b63fac06180bb0d720104142941d20d605d403389d305b22a6e41e90b693a7274c21787d9274223dca3990b6923701348658087221a13cc281851521ea440403c970082bb44248658087221a0574281851521ea3e74880415da212432c0ae90f51f3a148448d415da19639f48888087221a05744f8c7532201246e8658e7d009a1b6c15a8ed728be4aa432d85870f125b2a0aec087221a1b9436d90cb1dae3ed402690190a56059c0ae8f7b01723fac85b8075050e) (ReplayFast.packedGroup 6 0x3a0c2a6801d216e432c0318039137621347da9111009e4ea42b6911525be3faa019c01d216e0004874802500721aca012c001259e43a200ec00121d2007480c80251e8e00dc85090cb27123fac02f803321ba4b3c2014033806e428401980251e8e007480c936301421eec83588992212445c0ba8819132d00de8658037004a3d1c9c4913b1fd605247da4037806e00cc0128f47000243a400e901900861bec86593891fd6017c03587f50fee49c4953929b0142437404e90a1028613cc291910921ea1704b87943720d6517488a409d85c2091a035c00121d24b3c04e4041810a500201bd0cb003a406400090e9004a3d1c880850d008200dc86e83fb214200cc021938922763fac7da805f0186156c04e87f524e21ffc25e80e90d1a12ea020c9d1093500de0128f4726c641ac030800121d21434019801d2032010c04e87f524e239fc0354033804a3d1c00e90190446085c86e936320d5009600090e9003a406402186fb1d8a506c03b91bf21424b0419e80251f6a27447f580c3006644042ad814b219641b488a803701d60c2c888959309e6149c4a890f4806f200444b874f1d16112c8884033800243a4297938d2222157c18590cb0a5e0004874972d27d610bc36590dd222e0e6c2e28874804b00048748ec528364284362807725821bec8df848b07a6007480c8047006e00949c4835f06b6055c537930920ee02d487a84f303d64424835806f006500de2978162804b3fac03b9101004a00dc9d190f4806f41ac033800121d23b14a0d90a10d8a1bec8df83d3003a406426c84f5221200ceba6881c804b011c00090e91d8a506c85086c50df646fc03b801d203251fc87a84f522123a2444992c721964e048369114803b1bec14780011d8a00742ef8041004a3d1c03b91bf0092493488492c109165d340bc82331a0e39dc1fe802f12460a0417e863f0c6e190422c80d304c6250c1e19274804b0104880800121d23b1404480390a1a00cc8358061006e4284a2c89dd28d2437403e9117043a126c360809d0fea49c425e85590ab644440128fb4806f00cc8358041220200dc01ec7bd21b900de00090e90a1a00e4068803c806700742ef86fb010200cc93d90f480673b1404089dd21424d8c86e86fb272600dc00090e9008244042868089051e13640328ff31fd614cc0194041803a1bec00090e901823d1c0208523221243d4ba6806526c64e4c86e80371dca00f2068d75305c21a22020d10901823d1c00090e9003a177c27790f509f61bec9c69111051e3b14ba6936301024e4c86e89dd008200dc11490a11fd63a7c16040c1803a177c297924d22122104ba640a1800243a43dd91091d02445a035c7bb222d00763de801c806744040a68119000243a42868089159e05bcac9835322221d3c88a401d93a23fac019801d1e8e437437d804109d64e4c16690f520d6087403582e102864282035c00121d213ec67d957116ad010686e80370afa1bec00090e9007213ec86583530286445438a90a127021b2c450868f222d00ce00e8f4721ba3b14279803321ea0214275910913ba00dc850800121d251ec01ec7b7222d00de76282e12142432c02a94192bfa0d3c1d8923a806700747a3806509e6437400090e92212136c45088a924e21fec7408ea1222e51a4850401d851e01dc02492c1067a007442081791a0e13cc293802f028e04bc87a80c11fd601ac9c884da803b01dc960833d0df646fc2458ec528364284884804921ba0a3c835942d081608841c4802f01820074279852f0a4e440487a806f006627447f54033800243a426d88a111462294938880725363a0c09285950c410076024828f00ee1bec8df8389005e4b04762941b2142442400090e920ee04bc730857d09b213dc3038cfb1b6a0a5c6a540019d8a010402b80011e8e007487a8033221a1b34296910927be445c01b90b70df6506c753975700ee17fc8df90a12202437405d8841094a5b841ce84fd2e9a36d201bc0410066443488480011e8e14b400e90f5057201c4379884120d65d3486584e92e8a1574bd9972d0472138486e88a907b25ca2019c0011e8e00f42959101219600cc8d890b6806700f401b88a711f200cc85086b909e60b64a39403780023d1c01e852b22024424279801d21ea1b94020905713fe41ac7f58d0702b6432a019c03d00023d1c29591010ea6444448f90ca803b00047a388cf0a4200f4886400180024434050906b003a43d404192ac803b0104000910d006e4284a2c90dd1d8a015c050906b288642dc16d8063050e05e48848229051a061c761849f0a0a04ec7f5807b23e600747da80c101a200cc00587db1232521c3fa87f30bbe17843ff922b26ca0f4c1eb83d5042605dc13c85cf28be519c294854d2202053c07480eb08ce0bbc221413b806e4284000910d1d8a010402b80a120d6510c85b86f322121414a2c90dd05b6115488a86f5219644ec7468fb5220200cc0a240a1808200048869109006e4284a2c90dd0452022476281cb0486028487a8901216e277403e8355219502860208001221a00dc85094590112072c121910921ba08a436680570a3e4ab4a2b943d27be135401090b7222e16e416d8429071e39b490881be806f000488680a121ea147ca2b90b7006e238c95040379fd6000488680a121ea1be401b8e8d220100de000910d0142)))) (q (q (ReplayFast.packedGroup 6 0x1ae305926880c3531c72b405f891e58a2027c65f144a4882022c6610f8d010e20083fd08b100e6146802f05fa23f4a1485fe803b05d403387d48017019c06187dc80030074886800121d2002c2879108801700740008045004a14ec0228f47001643d403280430139002e865801d221a162c00090e90086007488686b72516442400e910d0086000487480451e8e00e496891172196013c7f5815f00fe017c0358fb500160854114821f044a4374835901900c20efc9378179216e240c9e4833d07a604fc0a092ab002e09e42fd81c50c524c72035d0cb008a3d1c00e910d1d0a4bac9ff90b680bf00048748043003a500c886404fa21200748868043000243a40228f4700724b4488b86b700d64dd42dc9357008a3d1c021801d221a0004874805f1d3a40649e294651f6a0854114821f009e437419d906a80d7010c00e910d000243a435b925e80c75da413f4045a19600748868045222227c40218025003a4434000806321d1011673e90a100d6445483690b7003a4434373800121d2011402187c1222e4b44884406b803a443400090e9008600943a8910100c7059c2929109201a43d2021c025003a443400080632222010c7a3922d2195010e02190b7003a443476282e705ca432c86e808d2141010e00e910d05be0b647a380432141018e8658025000200748868063216e0b7c9168f4680c70074886806321420b947a3906d010d018e00e910d00c648d40434063803a443400090e91d8a007c00a807d00ee02147f58f4721ea0b9c86e943f00c60c9418b8fb51fbe01acb8f4063a87e0abc15983ad0d2e1a6494f82cd06064f52012c0251e8e018c762801d221a432c17390dd05be42dc17290a1011a44443a69115050a0d4ca60801506e20fac1f8943f2875023636a83271db60ac400b8015076e0eb4168929f0d420c0c9ea928e80c7028405f90f5000243a40128f470072007488688f9081e018c051910080c7018c7da801d221a000487480251e8e00e447b9271011a153486581650b49018e00e910d000243a40128f47007223dc938808d0a9a23e420780bf21ea4adc9e291011fd60f4438390b700c6027c0a385a4817f000487480251e8e0074b50910c81475d547f5933d20e5028600090e9003a443435b93190e1e43d400e910d0dce2a6a030c06300c242dc937906a813b007488680011d2e43a2012ccf72212009485b801d221a028485082e321ba5d5c80c90cb20da445404e90f50dca0004874889111264b1c82b938120d6268c7f540a1804a42dc8658f7b003a4434836815c813b009454d4069871253e201bc049108200bc0be8604804b009485080372222010e73e90ca806f0094850804b003a443400090e90ea6432c8808f9d02ce5cb487a80b9006e49c4b8f8fb5064a57b4b519143055d00de03888a1278d009600e910d05b2009447b8036804b009487a8079219600048748045003a443416c9271254e0234381854d060a027447a922b01424444bac804322024adc7da804702c202e2021c2b913ce0f447f580690085028600e910d05b200048748045254e1c0c938872b0119027600e910d006f000487486b728e500ce3548738804b0004874801d221a0b649a2801d221a01c49e3401d800243a400e90b7004a3d1c01980372142432c04e9019014208e405185fd017a5cb403c8161220243d47da92e926a63a2a051c01d216e00dc85090cb004a3d1c04e9019014208e4019800121d214bc293910121ea4ba4450974724e244447418e8b0a9a3ed40b08ffe8143027480c8037214200cc0128f47003a42dc00090e921ba0b5488480a10a4e43d43da884b20d5028601b90a1003a42dc86e82d5013a406401980251e8e2104a23906a813b007485b8037214200cc00090e90f7a437416a88f0806f00dc884406b87ea445201bc0251e8e49f487a9483051a00cc00e90b7000243a4035901928b251a401b91170bbe181c36085bf25ce01d40bc8d07114203bc93880a080d71edc019800121d201ac86e91170d82499c2ef809c80d700947a3927d21ea00cc00e90b7000243a405f806a814312fc7da409d804a3d1c00e90b724fa43d4019800121d200dc80c87b700d7445c01ed4071cfd00de86e801d216e00947a3927d21ea1bcca4186cf08d200cc00090e928d2445c2df973520d61fe473b93e51dc100ce0128f47000243a4279910909ee13b487a4025807a007485b800121d200e4012803310a2103c3594025804a428400090e909e613ec87a86f9028500ce00e90b7000243a401c803300d62272019c025214200048748039006e43d404e906b010644249518e812202445c05086bd222200cc1e290192196339489d855b1f69028600090e9097a3a242ac855b20324444b938fb4813b0094850801d216e0b6c031800121d20f64a1882bd0dda0cf488a937122225c7c7da913b219500de00e90b7000243a401c8037115201ae3fd86b2806f0074472403384e2432a012c01d216e0b6c031800121d200e436280250806406401987f50fe649c495392c708a20a8ca29830507220e6401b910100d65114321406ba22e1b2c182800121d23a0c2a68845258e48ac00e90b721961b14143849d1d863fac02180a322225c7c18487251f6a0594af692a321ea1bcc15f92e70fae0cfc2d688810ebd010e85b91152f66512201bc00121d2) (q (ReplayFast.packedGroup 6 0xe4c4cc90388727013416a839120a6400c8148fd300ea39c41a089c91b010e4603885e90eba0f6c1db42cb93324132012c00906760b8c05c849f0f6e1ef418486f70df61bd436f85d9004a401c14380710596413482490410eba4d74360839885971bdc16a82cb0b7e407c82786cf29060f6c19194cb05a10b2e16a80710e221bdc1c88db30d9e10943f09028804b00948168fa5207240bc79286c104520b2a012c071072616fc01283b1209a3ca49ae93531d010ec603882db084a1f8479843939e560b6c820402580e20e4c16d8f31004a3caa1c9d04d2082009636092f2801302e4004802487230f3438886fb0dea520c0258317064626a4a6583cb05a2113415d836b1b05009605c802500e21b7c2e193d306760b8c3db87bd0e221bdc37a8697072202ec1c987e1044a3cea1c9c6f7000102ee03884e91cde013426a96cb276e16cc05d87e12116478c7fc8075068245540178d8102c3058417e80d28177085405d807520b90e46038839126ba22849388e7f21990e4601e91ce804b170c19d80b90f7a1c4437b86fb004a45ec3ae839122d61b04758804f05960e3c88d82250d9e3d621c8c6fb0dee45ec2f486df0b864f4c83d8391114a4a6c9d8861f1eb2085403a93d887231bd437d91770dbe137c9c08f5909d23fc2012c0b90013002438886f700490cee17180b90f6e1ef437b86fb067645a48b3916322b60024815433b85c602e43db87bd06121c4437b86fb0dea1b7c19d903f234a47148e485c305aa0b6c9e9912d1ee6421c3679483009601d423480bb079651d422682d124aa0aec20d8d74867702e417187b70f7a1c4437b86fb0dea1b7c19d8071207646748d185c326ba0e443f088a11d360854b38927100ea39fc05d804d232d0cee17180b90f6e1ef418486f50dbe0b5416d83db05a20cec1c891290d9e520c1c19368872301c49ae88a51152234442986ef05861d743a091c686773dc47b68f270013170c1cf800885c702e43db87bd06121c4437b86fb0dbe0cec1c8807107260ec416d83db05a210344208f7105c63db21dbc89b26b90ec619d87bd21710e4e1c8833b0f7a0c2437b91a50e221bdc37d82db07263dca1c8c33b0dee1bec8b4833b01721edc3de83090e221bdc37d869722b60e441c9c841081a3a6c16843919eae01941c8916722c608a43f085b90b7e517c7b3439185c2447c114839086ab0a1c16b8f7d1efe1d74361899e867702e43de83090e221bdc37d86f90d2e0cec98d835507262104206860705a20ec484489992796422a1d8c2d526850eb61d68f7905ae44ca1d6c2d505b63d421aac69706764c6c05c835507250e6e88f82e122e10e4e3de839306110e664cf88a087271bec852439180ca0b843f091230b7216fc88e805709a90d5638886f70df61be44208607004a38342f885e920fd0cee05c87b70f7a1bdc37d86f506760d521acd1d705aa45321aac0012166441488990d900e24d743ae83db2ba22292104c02f037e071407982088677061c3db87110dee000419d836d248e57543e48c3506aa2c1c6f88de90ca65dbc936954486ab1184b828b152ab6382a19dc7b72baa1c443a092590676361c5078c04869311bc13540b98df61be485480b90df20c243de82db219d02e637c80b91e790cfe226924e81731ef418486f70df61be419f83490172103416890cf07b2417a1a7c36b047e4c7c5bb40b98f6e1ef438886f70df2210403a834f079a520c89d8317054e11a405c80bb0796056ca3a844d02fe3c7c069864127160a04109434f8e2221043db87bd0df21b3c1a791d1208644c41a9c3a51b610d3e16a914927da40821a4c3090df21bd437d87bd0f6e0cfc388916d230a460c1a4884100ea40c49f683cd290639f4153918101721d3c0b3917e86931be437b86fb230e45b483e840d07ba0b4219fc7b70f7a1c4437b86fb0df246648af91b305aa0f6c89382d10d9e520c206838308d221041e5433b8e2237aa196c13506c90c263888cf686071e7494042e7ab2a3e9a171c5e927564d72168c7111ba90b06038979f25d10afe2cf9524857b0af415f8b2f032e2eb215fc18d032230da15ecc11170a063c6d9404f874a4f5a00dc01b009d00de00d80368563006c72942a3803647ca150c01b23ed0a4600d8fe4851f006c877428d80361a8a142c01b129109e600d894a84e3006c7e6426580362682126c01b1f59091e00d8f488447006c7644217803639720cdc01b1c5105de00d8b5c82c7006c569415f80362a4a0aec01b1389055e00d88d4829f006c53d414d803629ca0a5c01b0f4d052600d8a36828b006c519414380361dea0a0c01b144903be00d80ee827b006c3bc413b80361ac2017c01b005d03ae18f82b281d301b49b3401b93ae006c09e40d184ca099c222863704fd030610d82251e6502fe22e96c0814311ac552408da4c24874903401b947e11f405f961f00360a3c148808d0e822574502836d014227bc4d9845f2aba26fc4428f11145d023651f847d003629dc33587d1125624b4459888f1cd6557452e808d13dd02fe51f80bf1316118453b866b08fa006c4c5865321623d1452889d701664ac205fc47d003652dc2048a770cd6125c44688b31cd6540452e40a38f0249aa050c28f052204d476c409d85de0d22015c45d005502360818744810f121c4e04061a42e486c339806104e5) (ReplayFast.packedGroup 6 0x44552859f128d00460088e4b0d0a239c4478a1d08fa29844af40118d0a061c46e88b914da1274251864f0b91003602b93df29923e9a002c47d030e19ac24e84a30942001400686510cfa236c46e887d115a15843918fa7014a3bd2006c95b08121a1453188e71c96223c5308a18800b061c52f86510b2a163c4af866b07ea1a4c008800d000a1a44340928107b2237c20e842710461e7c48b87fb1042027c0f3822c89a753fc4c644c594f22634a7f866b030e06bc5368409893a128c20444bf9dfa3e9a201c0ed02910f5e2d787812c123f9a1eac1872ef90ef64c68a790806297c1de89470cd2127425085950ca20f5c92d43bd87aa536c1de44bb83d607d4142444ba8aa10ec0b1827a877b0f54201844b29fe54e40cf849b097612fc4dc8443077a28d225fd4ff030e1274251849f0b9222dc45f966f136a53fc0cf953908861e7451844bba9fe067c0c39539093a128c24f8a811386172422188b7147622fc337879d0be5126e22a8a810caa299a228c43b14850ef63ce83bc8897100c225845108ab193c3288a6288a3100c22586710f9a19c412584a3094221f2225c6710496127425184a11502299ca7f8655030e172443e88b68807540420143eb84d6111421d827b23da07bc1f58162887704c421d4443aa5e0ff421dc12d005d10a60d782692c8a542422380f528aa058c01784452a3e09ea207c48f029e09ea204c64f0b9222e49654403880629e2202c42f0695100e52083d50cd2128c250847d128e25b4536864f08050f561ea895e8807256421d891c88030ff4246865f04f60a040fd8641050a06041f843fd826254a21fac4a30942092c48e43bd8cd2128c24f966f077a1fac21f950287ab0f544c643d98946128434083fd11b610ec43e43d594f20f541ec8a4114da074c0ec8405084619a4200865107ea26c4a80893512650fd60e5840307ea09ea201c66903a6076420284010ca212345169501080510164fa81cb134a28549f483f588e60fd40a6440388e63f9c4a384030e6e24d410e84230b3e1a1447088e7101e223c0aa83fb01aa3ba44f4440393ea24d42118a188803117421183fd894612843a5843f12390fd603f849f21d90f565208a790cd2127c25185f50fd6237c340865107b2231c44783d514c611f45308a210f06491caae89f287ab29e4334849f094617d43f588df0d0219441ec83f5118e223c23983fb08fa298421a84131fce0f54970873714310fee23e955c87eb127c25186690bea1fac46f88c7111e264c4c2847d1c8a19443c08987248e55744bb43f182824e3a1f5c64103010f6e23986650a963f6402b80a509ae1b4c7d343d987b229e2184c42d06110f6675b864f0cde128c250891c87af03542b188ad27050ef6251849f077900b62b1802d0b910f564f489f513e50f460a2802f099a17521e2c78f248d0f0e2f68e56877f4ca430187a507a10ef616888c0876f013403c80b6876302cc0f993290f66090a1cfc3832aa90e663918fa685630db41584393911e5e921c8c41304890d66059824086ab19d4a5c4353812a1094118434f829e0a0a1a0d5e90f1e4a2219dc47d05de117c35743238f0225547d3430987065de2175c07124da2752171c88f240d0b4625084a310b10b2e22e818d2ad10b0632d87812dfa174c78385b10e5a04ea143c8b3200908a63ac88ff29e50606142889f01a502ee0cf82848173093c0c0864a80e31944bb740658c2e43da01ec4731fe9009622f96c0801f0064a0e400986121c4437b86fb0dea1b7c3de87b70172127c171833b00120194007917123b641148eb82870eba00f48e58025079a0d4c8994025a486247ca2f838f23aa16e435d871710fd003e3de87b700ca1c4437b86fb0dea00948c6919120661d74b8b839f22fa01c489d92431ce2247ca2f8fbd0646462c2dc803b29961aec38b877105a2241c487841f0e1a206c007819c80e30f346d840258f7a1edc03286f70dea1b7c16a8025075a454481183592e2e0f6c89f84e91fda0d04160402585b61ef43db80650dee01c47cb8f2d2e2e0f6c7c2802505a101c63db87bd0e221bec37a86cf2906012c18b83231352532c1e582d1089a0aec20d836b1ae9019637b86fb231e476490182d505b60f6c8a780651f29002619d82e30172127c3db87bd06121c4437b86fb0dea1a5c36f800904520b2c8bc91e523c201c49ae88a124e20bac89c912b06aa473402684d50b724f4c05d42eb80e24d7445188070e1644ec7e382eb1efe08943f085b90b82517c8e642eb852a01c4143808900960bac4d488551fee486c1a09385018657ac09542cb80120cec17180b90f6e1ef418487110dee1bec37a82cb232a481416a82db22b23e6c89d86cf2906012c7e78317064626a41e58ffb089a0d044a8834f028e502a165c3090f7a1edc171833b001208a405c87110df61bd436f82cb2169009692180251ce10b2e2f4822700e20b541ed92e70fc2225445485b910a60b0c3a0915728be47d2114c6f70df6412c81b905505aa0b6c1ed90271e5e019616886cf2906009619194ca80130cec17180b90f6e1ef418487110dee1bec37a86970dbe002401282cb00ca40b48268f2900e20b5c80e9243123e517c1c790470b72534a032c06520720b6c798406587223c9403282e104525d0480d42cb89d239bc02684d50b724edc2d782cb2e6a))) (q (ReplayFast.packedGroup 6 0x4c3c347859f24b6035423e866b0cca11cc127821d2de627d4391869107fe162c3278617216224d422f841d1a6d0ffe245842d0706102c1ff93108d23167c294852b135e36322a5cb1d0b3e152a143c2871119152e5dd8b1d05c637f434884731aae117c349848f0d2a4c0c3c08fe70f161c8c396854b0c4a11f492b955d0e762214445888d242e1fb4459975f0eb65f0c3c9870b0c360c8c70681a70986053cb7d95c30c7e16c40a082830276020404187088a9727d42a5469593f23882349cb1d1aae11cc23e955d111622343f688b32f86185c4ca8e2125861d5a294c5291a36193c50992c31ab51a4634786910a56385a348cd5100e2239c4478435084e331a347cb710a562ed2250c5b3094114ae22f859f0ca2037c395868f1cd618bc2b388b5111e2194295468f88be237447388c5111e14ae189843d2ab90ebe0c8822e8627037c395831285c73894171852b075e2c74347859f0d121a44329864f0b4a5864625469188fa19ac858868308c2117446d88e717aa306490d9217111e0234a6895eb086a30943c981cb082650b2347c2e30a560ebc58e8ba7186232942cf86530cda5bfc341879311b6237490d882924c257aca618dd1039636b42ffc42d28590b8e29582f7075e2c74128848f2c520dec1718bc11c0a02646e38c4f08ba108c8a3818d086a03744438e1f10d63e8492342e3963a0ebc2cf8dfd0d1211c417187370cc2491c7f396f30f72070c2ff468992fa2cda2ffc54b0d1e194c60c42e3963a0ebc2958dfd0b3e0b8c2d2854b166e2ed41758b8c8b4b194c3288c4085c7167c128847d05c617fa295c52b075e2c745e08e051b3602646e38c4f08f2108caad92291c3e5864713452b963a167c1d78b1d0a56169439b8661248e1e04b7987b903861a2422e868f0c422dfa347c423126a402c30b95748d133594bdc8c188b4b14ac1d78b1d0b4a3634bdc8c408b4b11f4328955b0b4914ae1d78b1d1862194c29543af9c4a149c4c786891639087623e866b043a36ec657845d08462984a5389351116087c1d7421d8ca239ac4ac88db11c2239c22e921b101e223c646868702aa087421a468d8f06575475e46899bfa2eec2cf824f05c619ec2a5ca2911ce223c2a5843485c748f4171867b8ca2385a171ca291bbe0b8c4734649810214b2321c7350e5e04ea293ce25163a167c1bb85268c53117490784be8c4319ac25f45ff966e556c5da4063891e0bdc23785e100c6103c0a781632bae0a02031c1e9033e018a2fec46504bd17ee03a82128be7533c97745f1836608fa2c2c4c70b09178623796628ba332d49e88e168ae7158c2b945cd91ba29622e0cc251832105c5f345a5989e021c60645918e5626ba2c5cde3011a32e22bec885092d00763a48995218d0016002801c80170014005457b800a24c2009c005002515de00287e68ae70014455456f800a23aa2b6c0050d2915ae00287d68ac700143f14561800a1f622aec2f902ed156e9308c248ab3025c2c8454b884e108c66d452da82e48f4107452b810e35f2294d7b51a35149e9088ebc8a3f107478144f7a42e395c3c9921b2bd6072c20682c5291a0e2426a44f58cd62962277c383149913b690b957a89c353fc151925a897f11f490a8e9282ff05fc25f44dfa9fe067c92d9539081e03d40b144dd88f242c225fc081041d128e244824b2436485c1f188788943069cab941dfa2e639aa062c67308f6092c22e837d2a9a5524a53873d110a077c90d88792b420314092880905e9127e3c4926a800b290453c800509461284a86888711d10e2e1c5958a893b1e943d0813a89370bf40bb4455830e1f7a21fc43b0501102639a87c687eb04f493543bd88f2556a1aac1871fb10b4623780ff04d9098e2d095f683cf098c0dc81e70546053403f8354815705dc13d400d8cea0524141400594f22634002843f05a2001421f8409000a10fc05583bd093619ec006849d093e53fc92d819f09aa139486f857721d50ef621f80ab077a00360068147093a167c2d490e0877b02ac1de859f0cd6128c250868307ea236a1ded4ff03e6496ca9c952d033e032401784e529b2594a055c43f000a02ac168c3bd12bd02ae21f80050156102433589472a02115492d94ff093a540405d83db09ca3abc16886a52da102ae21f849d093e02ac00690de815711cc332849d093e53fc92d819f21be0f6c77e85770156551c29c400d88e6003472684bf1fb1136e0fb84d8815702ac26cd25b09ab03d4083802e898b0a1492d443f800a10fca6d895e887f184430d84c508e63f9c3c0865f049e29c42d78e4b0ba610fc2bd84c30cea26b221fca410cd6287421f8a5e898b11cc7f387810cbe496c26a8a711c9649ac26244d5a6aa529452b443f8ca210fc73544d389861684b7e8582898b1224125866b094612845208a1d14be29843289504887f128c25088db11ce21f4447843f14c1112e21883cc881329c43058a6c880709a4a848447088a03e4076844a87d753f408086632c8a067c1f543f590fa092c4da43d9835a5084a78828503ee029c11e40a5814a54b40d5819f08750ef630b8a6c83cf19d42d7865f049e09f48f693bf0291034623794b4814b07cca95952d01a211342228131093259e4142409f8cea10ec13e840323d900161de800514e1004621d827c800b131453c898d077a11cc2698a41000a) (q (ReplayFast.packedGroup 6 0x1c443db86430f8d0af60e18b0f0b5643dc80782bd0c2a186c59a8b8b05d62eca07bc69501ee00ba38ac6df0a61045608a8aaf1532063457c47138b262c5a366c5330d9a135a358c46f005e01f40d5826c89335c1c57e43dd8b562c3c87b43498cda59f2190cb0f0d62328a05bc0b71e7d03160fb81ed064101d603a92110e2a03147258781289a1262190c07d24b5031603a92110cd62c5c735807524221c5438983490ebe1afc1ed832108fa19ac237830511b6485c3e88759067a0bdc06281f9085e5b844cd848b07ba546c3838fcb01e6034c3218351066d1c4e03a92110e2a1c4c1a4475f8d7e032438946bf8f4a1afa389c3db064212663358b17093219de44688b31cd50c8633296f30f060b8cae987350e5e2c4c321849d0e22138c3df85370c0e0c849cc434986921c5403a92112d3e3914473888f25021e4c23e8fd107b611bc12783050b4e2c5c3ac833d05ee126406480c503f2122c95e96e113360f7438380f30c8619da062cac115ee2c0420a80c4893311f457b8a61152d0d2638a807524225a7c72288df10464a043c988db0cd6199423796f305c6574c321871309320d240c381a500fa139c3038a550396081c542822f083a2ae2389c39f1c8a239c447871308691d663a08aec8e8b5b8441e899a8e4b11f446d947d11cd1c5e55e861515850e7e216839e8e2b01d45854713acee2a3c20d8a868e1b18e4a1546958d2a00ba381c47d14c11526069951b0a921272285d5150a165e448f346ed88fa1bae24396e88dbf1c44389813a8d7f1e843d68268869f123c1a74407aca2101c7f3413d8b5e04f424e84cb2df51a5647e939e89c3138c09d44078e6a1cbc24e42099f4e1cd4397849d041204ea190c10500923f62134c6431f4d08761c48406841316d43b241d183f212920bdc45d139904fe0fb86be80fb03cc10e4079871258a203ac07900fa19b4908846f0912074403a85af0cbe27d497c8e5b069212641048fe70f020c8419585d31cc6139452a88db00e22ec444288db14c201c46db407583a201e403e92110cca496c079817b2ba61e0cb7982652baa1cd4397813b0f4a139c30384e100ea04fa0bdd4ff0cda4844127963902f609a43278651176656f40468d8b0d2a3762134d4ff2c7205ec908824f091219b413495bd0dbe236c473921b111e561c5308d9f1ac21a5624586948dbf01c435ed0051c2909a65048b8883a301e403e921129fe496c079826902820744346c6511be509a690880658b4e1bbc6fd80651745074634682690dde57ac0e595a1023212243368fd50d061cec46d92171cae2e8c6bc879303a2181c6e6808524a11a36336943304d3486c46d80711be5079e30b8dfa80f317842378269242253fc92d807907b6067c079802f0d7a1b7a09fc5a70ee501f609f859f0dda01f490881e713ea1bac23e866b12b20cbe3288caa83cf19ac90886db2d821a0c22e88e7111e10d40f384270d1a31520f3d2110d1a2cfa09fc6ed194201f60f386750cca53fc92d953901e61bcc0a4827f04fa1d2409f86a300fe01f4ae987832de61cd4397832f02765b0c3d287bd0e111bde21186170e951bce33a848f050209fc0fe814e8ddf16546f946ed8b3e178490894ff24b601e40cf80f30dbd1bae22e8c888dbf42fc36285aa8db7193c3288cac8d9f0aec1f346cb8b5e196c71746b1993e32742d586b08d8b00bca6687b30d6501e62f0925b01e653fc0cf802f03ee57543dc87ad048601e430346bf83da00ba35ec58d161e0a8435dc4e50a651ace01782a12a0d1ac630a95ca8d5f015419c469ba42e5eda0f3c46f0cbe0d240f3849881931784a9681f30c0e3414994807f0c7200bc0648348876b0124a384033876a51e47d3869b00651aa65c997b68d47008400a81c48d430124b97469585ee58a2349c2c524a11a4632c869e8cf711844c4458b88be49a22a5c45f0c2e49a2248c64f0ca2386a00ec01d1c490f8e22e847d092e221490b8e57243657ac443886b07c61da414e849087bb122c21796650a950876082802e803b007458e859f1bfa08742cf847107ba198439b8fe72de6162cb6086530c9e312a2c5c46108ba30621eec59f0b4a5b042308c4681971ccc767401d963a032c2c58dfd0b3e007433d896d07ba193c710467b8b3e19ec1eec66d08f611cc01296c12dfe1a0c22e88db11ce34ac90d888f035a1e0c139843528ea0f7469b401d963a032c00e858b1bfa167c348896d09be31c44fd8cb88d232c742c5859f0b4e0de485f43e3a42e53cc374879703b60f8c2b681990aed1a3e394829d06210f8e231921729e61ba490d87971c8e0f8c0ed83a70ba30a6c14e85728b1700744c780cb1bfa2c7403182e30b1619446dd845d0ba1162e58e847d0cd6256422e8dc08a97496c2058105071200ba293c79703b615ca173c70b0f6e0b9a171c665035a1e0c21896f32d623f6200ec52706ea00720f2c1e5103e004a065c0cb1c4904ae095873f10161c3a065cb1d05c637f4065859f043914a623e8a1e843b08743359525188d08764be8bfa81972c742cf82e31bfa152c0658bbb24b6035423e8b1d043a5574442888b111a486c40788b302aa5f0c10f86871969087692d866b08e62c746388529011a34dc10e8d5b09ef3f9c1bc8ef6843b122c30b9005126a236c20984f68197496ca7f866508e62c7472f95ed0196) (ReplayFast.packedGroup 6 0x31ea3ffc7ff2f6a193c32886250c9a2024239880b097e38cc22e87231fce36e2405d6f30e4638ca404c651100f194c61e480188c2482410c95488fff1a34bda44b1896612c42b947fb8ca22ec23fbc4392c064e723fac0e302ea002a3f9cba124c2372a009c81900251f9e328864f17651f5617787d48fc73a1c7478d208fc35b6460e47d9813e1f623eec4792ab91f663ec8d892f7230f23edc02517ed1f6632886052f6a2dec604866b0d06237441492092b82061c3ef8d908f931184a4946059be635e432897b4819b1cac719409f8cea027a05cc45f2599027e332925b2a721f24076809f029202e42db80cd1f4e1eb430247d588ce09241be882e8f931f5438987c88fab167c3e4c03106ea3af215bc2b700aa01447ec47c38f661812275d5712b050fe627583f907ee181a3ddcac915a21e9632880648e13138c38887088ecb1d047a647218e825e82384c7a50e11158e08e811b0ac517ce99793df0f8d175602680490ba901a60ff8068875b46d48d485111ed50e6e84b839b1eee0b5c8b7439b85c23d7216dc5f3075a0e6a16ac72105b617cc3b282d51eb616fc7b147659eaa16fc7a742db85c20b6c891911f0b7e4472390d12f0e420eb416b8f748e4345e48b885bf22d51c5e8688f3f05b642aa375c253108d19fe5be861516ed17ce1d68f5e880f5ed46294207858a081c9ce43bd805e01f40694321905237cc6d489d51859042628d850f1f0501d630b81910cfe0e9c43788e680cb164cbda40318f9200c458583bd05ee00c4084846900ea1ab43c1859f0fb2169c1908065284210c4a0886b321fe43dc203801f1bf616fc870946709ae1b4cb61869712420ce49b085f306d51ace33a81f3069d0efe3758dfa864304243c186ad077a0c8433a848f282e1acc21881f328220d3a190c07502121ab4b4b80310cd61a0c46d8469077a1e0c3ec86b3099e16ac21890e121a20c8472383be8dd7185c5d143dd8cba508a1dfcdcf1b9612bc6e443bd82121ab41de411f823e32821dec03116160424ae9803100ea167c1df87832d2e1c5c218957128220ef420382f90cd61bac7ea86830e76236c90b87cf0f261efc34a86df0c761f0c39043bd8b56133c1ee90ff21c216fc1de471782120efc032c03100c91b5e3c187d48a6314c402685388d6700c4b7583dc880f508421886b280631eec03a84072bb2042423495d30d5a1e0c1df87d90b4e1c4c36b90ff006219ac34188db0fb610c4a0887650e5e1f0c39a8643093a1efc34a86f914aa1c5a3b2c7832bb25bcc3b287932d051d9631b863921fe1c343df8601039650f43b290e10b7e2b0a3edc075080e5764335868311b6485c08484690f761e0c3ec95d316265a4c3b28e5714aa072c3c984e30e1a0a9632196f280630e3c18286f300620a9c84b96830d861d748f582a48fb30e0c3d4848b085a0744a2587d5879656b493a47bb8f761f523ebc47708f22b9a3eac4070b4e1c4c1bb90be8daf169c38990f689a3440c8718e9921d9133e26786d709a1101e20387c982120efc3ddc6ad02110efeae995e9077e19743ef86430d2a06f43d284e32572169c30393990a71182633a860889931324a074609aba616bcaf483bf0c86138cb8e44078f1a101a2e6c59f1425101e08486ad080e042403a85cd11ce223c46d921b0b3e2f442d389c71d6a302491e84f48b9b01d40848407073e239c44784f5984239045f142478cc2091a203c10900ea13d435696968213101c5858075080e2ab42e681090cd6028c3ef8b17030e3a8c73545cd80ea101c57b8aad16361174a7588292a85101e08480750c121eec3e48407194230b433686530faa20a42e647d593aa46b46f987cd830e55f2203c7c900ea101a3e4c0750c121eec6fd8c2d0c9e53ac41488dd09e91eee3048da88f4f194460f46098b3e042403a87a70c121eec32989810f9220a4a9e920929d632ac0c3957d19651f2646e8a288f7711745e8866d08f611c44ac93d10c9e30f4b118c448c131e9c03a87bb080e194c335847d05d61a0c34f88dd10525aac90494eb01aa061c70a860917711eee3d380750cea09443bc864d0ca2193c61e87bb18891de622e87788c1307cc3ef87370cc2491c20487ad0f724ca430382410c1252c23ddc47107ad1e9e03a8c150f1b194c23087798cd61d3623e895882130424a8e807502122ab457b83bf16222c6c30a8778821304241dfc5af0cba11c43c087df1fce491ca4841098b3e01d408485a921ee1d3433583bf0ef7194c3278c2e877f1a0c6fd88dd0c2a20a41df474d8e9a1dc6329875f8c9e31123a6c66b0d06239c44787710c2a32ccbcd8c448b0353ac6d4411f823e35e209ed6510f4a04f21dfcded185253ac6d242bd83e619d41df410980ea101c2d4859f21ee01d42d4859f057a5bac0f981092ed65a5c6f58615077b5ed46bd42bd8b3e16a487b859f0b52094403a9533057a491c39b875f0f6e1dd487d8d0521f20e341de805f85ee017a1dec7490e9a43f215ec59f057a5dac1de4109a48e1cdc330875f2a3616042c38109245d0ef6b4b877b0c2a02fc1de477bae725ada3bcd77129d50ef66dc8d63077a305a3b8d6c1017e118460844078ee207cc20347718b5e1dc4203c471080d1dc63c0865d255d1da655494eb15e51d9633686830902236c9468afa8ebf1eb4923440988e21dfc204469588e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c26488c1013e13e435e801b040f375c4df8caa803711f40db801b008506e62cc8684808719ac3258db70846010c0d3c64f1c29010e43a874a803711cc332848b049e16bc3c087df1fce0e2c0d397590da21ce422b871b03720dac162804300360a142a441ff884e108c66b41b78f52122c127846b085a0a341c195d30bfe081c9b6813b03fe057436c81b7005e0f2417e83c08d7b52dc264464b88be1174692451f88f6147a264c08b187a1af404f808b11820864655848f0cea09fc37995330062132432588b68993194c23e869f0cd64c2c802861b1c0e1e449068af509922c6a35ec08b013e212c09a8eed11821af460f841d091e435410188b5086a2234459866b200a192c61f46bd9182212c04f848f026a43541018eed011619ac45a864b116e1af245ac36d1169212e460808b187a32ac10cc4610ca619b423d884b0d021d2c10c8314918f122c17b836d08e254d437581be9183022c6f948bf9d1e369a45bc8dd11ce20a444795c12f7e10746ec484d985634f46fa866b109922d617b8812915711ec22f851e8fe7236c473921b111e1fccbd28c6b24c234c2454cb6b152a549459846d386da2994077847124a622ba1d7c419075d022e369808b115222d44554895912a2a3a45ac52b152d22ae0458ba291531b4c018808b16d915663958558914b3a1c5b3408b8da61c4c45286510cd611f434188e7111e557404588a50ca219ac34188e7111e1b4c90380311a65229e22f845d15b1229636987130da62294585807111c2203c7568cec914b00c469f408baa66022a369c08b0cea5d8404f464b8cea09442d7865d0f02192c95785d32de61b4c38e873891471c0486a81fd040611c492982aa90cb34d4ae08bee8ab3117c9ca843d10c9022e2ac808b1691227e95793408ab3022c32885590b2619b434188e7111e00c45b697a517451566045855911ce223c244889f16da55745d1489f8116156446d92171cae1e4c04f836d28de226a44ec5b52b15156633686512a221a0a19bc4610e4904ae3e090fe8117164c44e809f066e00c444f86510cd61a0c47087ed101e237445688c5067a228c06f8ead0e560c440aa85590ace054c3ab875b0d72022c2a0812a91470cdc0188c6c913f1944335868311ce223c55983fb1575227619b87130cda194434188db24364984473888f11c2203c90b83370062027c24495eb1cae072c3c9889d113e3ab4bd28cec913f34fc6998a611d9617fc660489d8ca219b434188e7111e0cdc0188ae12f4a2c2a44dd217243657ac91181cb29d1226624592e49003117c63647e3a9ae3f6219bc8970fc60cdc473888f10023b2ca5b83fb18a1224eb108fd890031f8c65041b98372069c0978133005d1f8e3368e6b0fc6239c44788011d9619b446d921b24c2338a400c7e30cda226446d47e38cda39ac3f1847b0cda0cdc04f88db11ce486c447868704ea29840e5811910021ea42ff955d1d963302400c48b049e11bc17b80ff1ab91f8e3368e6b013e0cdca5b87a9028e237446288db24360cf4af595a1039607342ff8d3f147a36a4676872b01cb2534072800a866f027c19b87e31002225c32888dd1052164c44980251789224eae092091d0e061c3ef8c6e9003277cb4647e38cda1f8c735847b0cda236c46e88e7243620a444792610d0e29840e588011126226cbd28bee91371ea444d942c8fc719b4735866d11b6237490d882924c21f842458c2d11b61f8c1c18a529137104c216954908be2fb219bc337112f19ac7354337912e226c19b847d17a2239c44788dd10521184ae09209092a061c20e87df192d0cde44b809f06da54d419b489b9942225e04f866d113639aa425c461112e212caa4882704424a3244dc66d11b62374473921b1052223c930889b08f61a1c13a880102320ac4610489b8cda236c90d92611b9a51bc46d4899a43649846e64897a412118442582272a91225623b955c912711ec5308891af4a2fb23f1c8e7111e237441488db243619443f188010d0d220e22f8bc49103159445689d890a319b4428433791ba20a419b487f90d623144f194e090ef1cac2c9886f10c6537243ac6171c2921be32888b31106538a3e5c66b21ca1f2a432ce8701ce52f2428c61710ed213e2439666909b4014936890c8f2300c46a6467f967a186c63b433799122f44a618b48855b1e440de82ac85f719fc30d86171b050aae0778643066e0cd417d88fd055604ea377c66d03bd086610c8ea28be71bbc58544d380ae17ca1dec8fd07790b2e32d84d2846f108c165400f846e003a1a0c46d068103ae36a80ea9097194c4c148478f263c8a41cc66910710fe61fc9582908b167ca8e47138b3e1c4a1e0c3c12b6d136e305937683db07b426d4841886224ea3d1c03100390e2e3d1838a876f14841db483f80e65cea020ce7300810a36245828c8687117c1a148398c9e4bb2147c71b051d20ce23d94a6905f19ac52a4821883e20e240fc6711065162e327858a8fff11e423d8c788c0b00c456f409f8c0a027c3ff8d89176232ac014842719f9207630b8c44903749b4802409f8c0a1ffc04f8d89187a188623086208c0b164c30247c9883a1f22405ce871a7d1ffe30287d98b2637ca302c6050ffe1f6440586511b11202e5bd866d0d06239c447880a9033557468b480b9d96333a404c6530ca2301a3ecc7ff0fb2) (ReplayFast.packedGroup 6 0x21d62cf8abe9057194c04f481f8036385a2fbce5103b217da408c2fd005d202e45f8c2a8fe7027c5e7455d901630b2200c1d903a632420a6c3fd080204b40a683f10282111c07c828502ee52fa2a7c8271056153c43e43c188d20944246842d0706532cad683c9290a0aa41e0814b0ab91f4e41d892b0fa51f8633493b48fb7164c48a47bb82b2496a379c5930de6077a38ecaaf1d0e2b8a379c72b2945107e23f841e8c931ef48c4455b85fa226224dc66508d61322203c1352ec20ff49dd86370c8207ec0c08264840304d49dd840103f658e20aec8dd10521eea072c383091a0944b1482f908d25214324403981ca194400d871d0936051c2ca801d2d0600943ce815d080e34cc00d80e50e3a126c0ae840700e2239c4478ecb028e00743288595004a1bcc1c1846b049e1944b418793103e10b4628848d1d764ad40fd8201007232fa203c07111ce223c76586510b2a051c00e96830f3a338c235824f00e2239c4478147003a19442ca881f0706199491e842d0f065bccada840707921234075415d81ca126c0ae807111ba20a4a9e86510b2a1f6a0aec0e50936051c03888dd105254f400d801d0ca21654b41879d1842039424d814700e22374414953d11ce223c00d801d0ca2165440f871d07061bcc7658bc30a262f6a01cd36d02ba0f24a6595ad00720f0224dc0e50ca220443088e4511ce223c23e855b09365574328861125021e7469944c98f061f84b79449b8e3a0e0c072855b10221fcc32886111c8a239c44792810f3a11f424d955d1a65126e32886111c8a239c447847d2aba0e0c32886111c8a237441492810f26027c264846d0f060c2421695ad030e55ac5e28beb1d76126c77048118ab6039400d881108fa55746ab4811911a22cc44b47f38cca1f8e3c1842d2be11eee9048677830e0c222adc0e500361eec328855b0c224a043ce8b010ca21844940879d1c8a239c447847d1fa21cec04f84c91d96332c17b836d136e315a264c6510991156e58e94b70cd619dc33586510b2639acb5b97b511b61cec3f1921b06da18743f9855b17a91fce10c97bf083a32623f1cd710f9230323ddc71d01ca194400d87e30c223914473888f0fe6093c91e94b71d961eea203c6511d96164c20347f38ca21f8c3088e4511ce223c46e882911b6485c1c184691d965edc3c1842d061256b40c3956b17b6231c54f47e3963a19ac33b87a51d9633441b6953519a115762ae8eba8e3b039438e801b028e007403888e7111e1c0c30887f312691e4606a85550fc51c76072865100361c743c886111c8a239c44788111d962b2a408c611102221d422f8d2690eb194472288e7111e11f4335874b084e55746604811a96e2044425c4611829204633586510c2211f43a587f3884e33623c8cdc10e3b19ac33b87028643117414b95f5062711041d340e58036039400e832106262c2c03888db242e394438e8dcd0f063e9c23686510036007404f87e10f2231a23f0cee1085a1c7c94a93788e3b006c072801d06420c4c585807111b6485c72888dd10521f846168309030e5512189c3210036039400e8b0b00e2236c4709217101e394469f871d1b9a006c00e8b0b0b2a01c4470880f1d5a237446286110916037c2ca837919aa118c39583132de2204417692968f23165403888e1101e3ab4328801b003a027c62c471d8b2a3ab432880871999153e45d854e86ab2b747438aa88643194400d80e5003a027c1908b0b0b2a01c446d92171ca20d546e6846f049e10b41c1923d2b6a0aa438e848d290a052c95a944b010207ec47e8ee08e3b5ed463a435581ca006c00e861106422c2c03888df1046238440785951b5233b404a835306aa03540aa46cfa60e58340e243218ca2006c072801d013e1844335868111b6237490b88291ca21b3c6169545030e0c846e683098f060c22367c65115522aec57d8e8f04a2164cbda8af3247a2ba220fc41f0d9d1c6e1b59759252517de3ce85f68de7194404346d98b4e43da264c66b0c221aa4340430f8aaa1722072c651003619ac07285931bfa184433e820791b6485c2e740e58cd61324328801b01ca0ff43ec8dfd0c2219f446d92172f6e35e49dd81fb09890396328820701c907362318425052e253418780d50882224a072c5930cd6051c3288ca514961224b7f8e6b2f6a0d243c988db11ba35f490d88c528de57ac6a181cb039a1cac67885ff01ca36b2324c42d0f060aa4ad6814b02ee512a264c6490992184433486510d02236c90b8e511b9a194433486110d02236c90b97b71af230b409a81df056234fa368d2170d7b5edc604464989920944328801b0cd630c42c981df0d065ed46a188dd1afa0db4414848f026a4eec17b8e8f06c219246d644c98036194426446059ca230822a4d5390a91173e7288dcc8a934c1ca7f44c99bfa081e650809f89125e3a045c4852f1d006e0458bb1003600c446084c90116027c23e82070b9e117c2a445cf806218146988d4f083a1af22a4c66b034e1522103c4730cca093c2d78e4b0f021f7c7f3864b0ba61b4439c871d0b9e19d41034549a4d2185c4ac8b18813f006c01884c90a92027a35ec617126915262398665036e122c127803d24b6397cb5e82fd2c724af42d78fe70da20de4524401b813e022c26488c10d7a006c27c866b0a92117c3258c6b1c961fcc8028d4e8a93)) (q (ReplayFast.packedGroup 6 0x551c36f938c91db1fd462448e9897e35ca467c8cf1b29235625f8b80875712fc60741e583160792185cdc329d6388a183c86b105209641d383ab06160c1c4f1476b920e1daa467c6731137117c25f47f588e62a940db8e188fc71ccc123459185de1f74acc95f4836f06dc6ac455787061f8a0dbc54d0006117c0db847d0aae16442ac8c27083a124c2258885189e426c27c8c0e8b2311f422f855911fa26fc6134557836e1cac22f854d000616442ab84f90eab37843aa8e248aaf496c06a8de11b2a10742ab4755883a112a2c8c1b708fa15340018553aaba221490d8cb72b0e378224dc637050506de2c8872b0a9a000c10a8473036e12340a6849b040258e4a7f925b03f61bac13d8fb70f7643120dbc55308fa11cc395955d110e23143aa83830f0610b40db83c9052a57d41778d948eab11f4aae888710d62314395854d000634240e68dc28aa711f4239824f0e56117c2a680032aba2214443921b118a154c1c18783085a3d841e4848b052a57d41778c7f2f5a366a2a9c47d2aba221c43588c5110a486c12b854d000632dc71e85531b8d16462ac8c488aaf117c4674553989e357c39581cd1a1d0ade239866529be0ada277c42b091a13ba15ec2bd2a59154631b9760898b114c228c38714910f9e0a2823c87c321ac44380b88007000c70c434781fe10ec22881ef077908a60d58266800737fc5de800304520db4369834707c2318447684212a6a323a1f0d4b718921184209836d05ee11f43aa86790fea125a1a3c6d3196e0cf4a5b814711d23122114c003296e0d1c1148c491a1210841f0938701ca370a1f0c4610cb2092463f88ed191e55c41848a6b197a061c65d958f0cde16b4492882910b209842a985571c650d1ea5b847d0452342462484610926221490b8cb7098a37846ca887110ce485c3a08e9305760f843338347088204641f381cb04f9131691886671d263652114c471028e092c114444b88fa5952001c47d0b22154426295790896124c2099387095231cc630872b125e000c4818c8e889755e44428887242e226c225976b241e38946f0879d29a1112e462882918e631845eb872b01ce19644a6831104c2323c14a81870f06112a44dc8c5105212a46398c6117ae1cac0738659129a098433b8c8e898b496ca7f950b033e131406a818711aa19e4479889b03de4eea44dcc7318c2217c64745518b220cf40a3889b0aa23122481c46d0f060e0c44c933312d64dca47fc7c1176d23a612587e0913711f492d950b01aa235433c88e91c9e226c24948e9910e23146848d5911d2370a479cd3911e6566472748f39a72339c6d188e98e56253246ad4ff033e1314053925b097710bc25d82428b230dc447485912ade2352474c26f11e6496ca8580d511d119ee32c867a8c5307cc1214591a4b6542c06a8d950b2231cc69680a50c5123a63398d95097e164444dc45d1a59213625885c88feb2214443961b105223a23f0c46108fa5efc443896911fd1d5623e946f0af915462ac846108fa33244fb849711fe221c210841b105234b469c86772ad513b6276889a88731184426422988fa19cc1148461092e12fc4428887141a486c41495eb04ea1f843fa956a845319cc23e8be9181e1d0425f94f5005210e422e89251252106c60d88690fda309c3c194b3068a55c462682dd189e19543aa82290b5a154442c49018fbe32f247fc67308c2196423e97bf2dae20cc922888501c605d490d800b04e923f6639939517ad23ce46a9579097e19cc6398e6917ad235668e88d5181d23c6176960327c923b6630841b19351b4e9dd848f026a07a40f786d291d7528421880b3246506860d081b1005d23a6ab5844d030e5dea472c3cd0f823afa471c289051621e246ace690ab235fa468c2a7005d233ea6e95990171231e5cb879d17752306595879d166d22fe5918421165122ee595841b164522de0c38320916b112417e8e5e912f0a14135484da9d610849e7433b882a0df419d480ba44e53423e9ced50e821f4a403c36d24911fce20a8b2a8fc31964b5543b387660c7236bc659248914468f791fd0a223e42313c4610ce612fa03cc2f7091601e22ffc0dd164517de29d86f90a65037e2fb80df01ba2c922fbca8301ce2a22264c74116f50c7e23e955a8087167c5754039808600e400d8e171bae07fe308866b09061e742fb86271c71010e18f866508e617fc36b804301ca1322021c039063e17fc36b86110e3e010c3f08af503fe24d23f0c611084624d458b404388fa52dc0a680428e3f00e46f946d7807237cc36b8e590612061c38f86db0fc2239c4478ecb18b91c7e308809f116a392236bc0391b6e00e44b78caa8bff00e418f801b1bee007423e85ff195e52dc0a6849b008517fe23e803900361b5c6dd8e590922386c30b97a1062a4a043a081cb0f2617fc6c646d788e619ac01c801b0e06221c44688c510d622cc80294b71c3635447f38d010e46073218fc71f0c2200e43f98251091a201c23683831dc210b4072831f109a5a5c36b97832501201e01c88070fc223744738829111e202c3818db68fe7184433588970612061c3f98653179e30ac0e984891d7222d621388fa8fe71fcc04f87e11d46327a44bc8970ca62f3c615896f1825225e3f9809f193e58d4643471f8072207a18fd5e90f1e1c7c1e4831f2529224e32e878f2be1) (q (ReplayFast.packedGroup 6 0x244193831b0e6a1cbc00183ab296e085409980e5175e189c21c848705aa0aec3c1825108e2026cb6187bd0f660ee426b96bb03824cfc0138021251e3ecc0cd8167051e19e2394d18d20fe07644ca4679a15e48fc3a890b2877304cc3c18091064e11c400183ab04a252dc0728215175e189c21c848705aa1cbc18d809b2d861ef400a8049251e3a4204dc2151e261bac1dc81c125c60054024928f101a1b7c04d42d58cf233ca04dc2d52b66026c7084185830a004232ac335224203ec32a4691ab9203ba33ccbe92452343232ad27504fd189e6bf8c0f1b323c5c91444399ba63c5c31343ab8872000c10a8baf087219541d580032cb219e419e8003028e19cc6ff808d184e1f846ed45558aaa3efa32ac003042a10e45d783ab0caa19e66538bd71962326c33c865908c2491422581871201195610a8baf0caa1a446bf882119e51a46339808c8cab374c0148d728c4f309c9148de4887304cc048843906da54d221cc09102660c240c3878308e20e0c21683c9055256b400183ab0872189c6fc8ca71afe30cc3a094f5298a249449481d3105221a432c8487039638143fb825c8c4f109c6308be90c4e334a2dec461097d10e685c8471064e0c947f390d71f56135c866855f0872310a2aac6552342465c21a85550b7a541233ccca717ae32ec312c47d245110e66fc87ff087115ce00a81be8267000c048857305ee0db40998daf1bf20eac61986590c4a0ac46e9841906fa19e44db848f0e760d8497d88a31c0919e66198ca72c56561a312cc33023204d4653962b2b4104ce2b98003075604cc23e8679083a18946de8c1b0cb21f249149245110a37140c392170fbe4bfa312c003075602442b9813306da0bdc10a862504a226dc09a848f00be0d84451817f2775189622e867908fa26fc312467988fa19e2099c09106da0bdc23882b1091604d409781331d5601e495e80ef005e0aac198804b058e495437a90c32382318233ccda3184e1a446ed462599621a445eb45739bfe000c1d5847d0ae6370c23e845d097e189434f8c488ae7363c60786911acd10e69148e1c851708540e1828b2016596c60d40038122000c35681030e6e491c3dc877f177a10e42a983348873000c5de809108e2040c39b88070e92491c3db877f0f721ab421c86790aa658448ef8fc523ba475c89b875323a6059c7be851b05ca3a7a21cc091296e491c3d6877f0f7211c40818737100e3f9c3569571241e154c19c84392c2215ca21ccd7f181e359c6698d9908fa10e22b9c4871d2648944784553a8d20ad40568244888354b4a10843a842f058c31c863704fe09f422681310876085c0c24005800a1ff21d5d4b701210e060568162848f4f8c12341e58cae119c4428887243620a4ad095eb2d56097403380e101b207921bfc3832a5e07c41fe842b025a0684aef823a864310bc526430b815a4cba183c389034652fa145c1c32c2a402a139c84f124909662c6816883af10bc9bf416d86e205b2055c48d015507462d08ed2812302446ff41b78cea0f5a048cd590fea55e40db81d104e6094404881d708fa3864330825908da0a2caae8887105257043aa867507ae388a145cc27083a112c145425988fa0c1caae88871bc2107412c8dc2860f309c60d8d0b051713e4627425984920a2a0ebc0910fea55e478b955d110a0c2c6ca4091836e386433085570fea55e40e88273064231246e18423086a11f46e181351dda3894124818d0846221c183837f070211044148e8f12d2096406c80e10c4a553439f873d1a12024443f81d70aa50c8613981b70fea074470c8661091a0944abc8d9508f25574442888710ce20a4462809d02323bb41d583212b8211b41c196f30e46388c3c7842d1ec10c860e887f51b86365423c957907561a7c31284be8123109caae88891046221c43588c504920634183823704560c841bf80d901c202442a9c7290ae509ce0e882732282154a145c18d06fa0c1a139c8cf03a21fd4abc81b704e60a2c46ac6610aad0a2e1c1847d091632c4aae8a53110909ce23e96592aba2214443921b196e09cc2118dc284e731240a3833d1b8619cc0c68237060e09d413980e105160dfc00548cf919e32da2c4ce6d29ca1622252c0b30b4205a2185d09b1bc107460e8830b196e123c252952b1779129609a84a508fa5d84333955d110a485c712949d1bc11296a978bbc861707443fa9579196e0c2c23e84a52aba221443388ed08fa557444288d508fa557444292171ca23782476d52d1b2a046404e48d59b36426c6f343ab875619bc62744a597022e7484d88850fb90c2eabc830b2462199c25f8d94861723545a7866f2b010746339847b061655744438829110a485c90d84a5119e0cf412587f52af2051c13a82730f9e25a43c98c49177a0f740e88e231bc2195c0ed825d04be11560ca800a861719cc25288cf08f6092c00187f52af2557444288872436485c414827504e61f443e7811903961cec3c98c491b860c2c30383f51bc20df420a8455060d0fd69f19251058e0fd441e44a5919e11ec00186610ce623b4aae88852436485c13981cb0f9e1e4c47984a51c4a56fc6f048f384de155c9a348ed91da233c0018bbd1b8611ec330955d1c4a2214443802b2436485c4148de104e61f443e7830b091610bc3c081cb0e761e4ca4680611f964f8c3df8447058e) (ReplayFast.packedGroup 6 0xb8c35680e52bb22bac3eb8ae70b260ba2193c22705160aec57b82e30d5a5764193846100ca2aaa193c7a30cd212fa15dc28b0f46089c15d8d610cd20b8c35680e50b3e202423e82d505d2300215dc28f08e2021c2e6864f0e463f9c6df428b844e0a2c57682bb2a1618841668aa08517089c1458d610b3e542c4be8c08862f194c04342e98f3a38da16fc8b309b50b667288bee85af11dc16ac65308c22562154c4690862094424683832d120aa4a42814a85a319ac23c845f0fba009493488850b2a182c90b8e511bb1089e1138b7b044e0b4416a8a8d0d5a1e9454a42d585a211c4113828f010e173432787231fce2e2a168c22705162a24166c66b11350a2e145828f8f0611b42e687232bd201147d39697010d089e1138aed044e00e423c828f05761e8c23887370c223f9c57c864f2cad0aee23c88a7092e1a6c442428f80721ab415d801d0c2219a423c874103fe12fc1478fd108be576472c8ada857700e433086ad08da094433a83d7051f19ac74984bf1256117c459900515c5089e01c859f044e0a3c3d184710e6e491c3568e3b1fce1d9c46e8d631052570441c8bff054f061c952428f844e35842cf828f003a38ec473888f08fa2062147c0390cc211b41288675073e0f5c23e828f111a22ccbe182918c2e3642147d55d240e3442113c59f044e1e8c3348e3b11b6485c7494227844e0a2e2cf866b010e5eec25f864f0e46116c22f8fe71a51089e01c86612de61c8c2e642258f123cd210dc6531aa5082e30d859a83d740146df41c18cb60f420cdc291060e09e20c2d3230b1105260f5960c826725349fb825e821310bc12040af815e3d548a982df2245024605480908183111c9f940af815e0b641728f62815f464c16b8f98815302a408485108153142428a85171f0d026e7c891350a063e22048d6e51f1d016e041820a809f02bc054802e8007024402787370cc2491c00182152de61e0402d8091009e491c00187b908e2040c39b88070cc258443c087492de60b441459105044e405202dd4b70385013e048847102660eac128804f05ee0db44db8135091e017c78988af06c2505c07d80ef0e020204321834f076618dcb63404f800608540488133075603945d78783296e013c32e8609030a016c0cd85d70b66026c0a481c1251e3bc404096750182400410f8f268383085481591630436089483c95b11ead026e6798be90136343a0cdcdd3184e379c230866f11d1061604881330756013c30495e90cba1e0c0728003042a11c4193805b079e11342eb96cb02cf18fc4e5405b8122000c10a8133075603945d794b7030e016c6bf8d8f0dae303a02dc091075652dc09980e5000608545d7804f0c12061c02d80031bfe481c4429217241e3a4a0a4c2bb27c235fc6cd809b88c2112a02dcdd3184e1b5c6ed404f800608540488133075603945d78783296e11c43138439090e0b5415d805b0136013ca3384d708121cd431b8333089e1952027c09108e204cc1d580e50f06000c10a8baf296e189c24382d508720aec02d809b071e013c0a4816724ee0b34a7d86fb251e3bc40408f69030a536429b96751c2618347084185a346465c840903b233223648d24167a2b6459c8ae902b0f7a1ecc8b1916522d2143c3cb8eb0829307041dd80212bc1013e048847102660eac0728783000608545d794b70c4e121c16a84390576016c04d8149079e0f3422987bd0f660cc406a804f24ee3bc47b485371876382c33d8df0809f44648b3915d2056458c8b291690a1e013a0a4c21524ea07040108385251e0f248b3915d20f21ecc0ec91631a0a16fc713409b802a03ec153928f0662456c22987bd079e01247a5405b800602441d594b7042a04cc0728baf0f0611c402d96f30c6e193404d8167064a519c0cd828f0f7a052493b8ef10a6e168c7c08c3b1c2237c40c79244829302442388003042a04cc1d594b70f06016cb7986370136059c19280e5175e189c21c848705aa0c5ca33864d03360a3c77382511dfe0a5431d8639057606140e5827701a605241dc808905d2215442b921710e2222c20f843712ca394470243b9842a42b425583b9044a3cda1dccfa5248a3132147c1332de618dc1d5977b089a0e1421f419ba8ce08545d786270872121c16a82bb030e07041dd8021251e45d48b58fbb0abe37e49228c4282cf059c93a83cf079a11341c286911dcd059e13f844f0672056413e409b8266016cb79864d0c6e18e40018091075652dc10a80e5175e189c24382d50f060944238801501f60a9c785928f0672114c2279379079e09fc3de87b3030e012400c86dd267e19243008f0909c6026c9228c4d0c3230ea04dce030c3237c202dc00301220eaca5b8215026603945d78627090e0b5421c878308e21cd41958327013623941e787bd06f611341c3864300b6135c0b392771de214dc2d18f811c1d059e0018091075652dc10a813301ca2ebc313848705aa1e0c193847101360f3c1bd8439065623943de844d0f660e1c321805b070a10ec13d8167010658ea0b3c09106560c9c099809b00060eaca5b821501ca2ebc313848705aa1e0c23883cf06f610e422683870c86016c1c2843b1e1d016e10a8015251e059c00c86750336133c02d815b0501066e3a4870882cf0aec10a827f0e9219d439484ab240e2214438841f03b2086c4ca90348137)))) (q (q (ReplayFast.packedGroup 6 0x11ec336824b101225e46058c0d180e0b7c30585ad09b60c24a8c831525023f4448e88dd030e019c0ee87950f321cf406388b91099010672186ad10120104604846108f619b412581470c4e236c46e8725243620a44b48d6f0d0e09d42df92088c4f39ac6c446098b265e522fdc6ad101231d45e38c7908c20c462c996c082bb09943f880e504ca0c4463d815d04b516feb5581950316002a16fd5bf1801057630c8147042a35e40ae85fb18120b7c2df80418f0611b421883832dc21ea44cd95ad079201043df45bf88c219b42df8d151a221c9473545bf88f65e942ac888514020a1c6b542df8f0611b402287330e5a16fa0aec47b0c320b7c0ae95bf1ade1806184854b830e283a0aec47b09b605742a545fb88f618646068d971a36282cbd28885050e07922dfc47b0862574c24e87bf02761be430381cb0d0e486c44297990c01152e30584db062a239c0f185be88d71854193c0090f7d0c46a85826484b7099421880e5062211a4018825b036a1e2449c9475070a08fc2fd923284b70c44072832708d61e8c334825b08f6152c5778aa30b37182c10d454b84b62604604425b8d5a18643d18ae91af6300c6bb84db01ba236c46e921b105218ec33b825a88d71e8c63a8ab518fa2f1c356860b08c231e4be28a7c864f0c441718264862309943f8831080b31e242189305070e392c72c8ec71da20164af4896d2eb25064b6e431181ca182418883750c3219b43c190c9064e167c2358d1317d611ecb54432795d22a8c23d8327141e170c577446b8cda1a0c473888f2f4a2ba4a928c0286230394304826506ea06b42358431062235ec3138aef0a961e0c7ec8309110a167c02285791ade391c8cd431186ea06b4218864f0622344c56b83090b3e3444b4195bf09021e4c423801d039659a2188c64f06ea06b433684310f0621047ec83091f4e0a5406a87231dfa0c4442d8863118a22cc44386810b36391cb84460998ea318c63e864f0c12009231dc7a31daa00c46008af1130235a2143c66d2436391c34382752dae49140ed82868c4f5e9468c46198ca6193c60542df8c020b7c60545bf911e166a193c47b0cda086c19389730c01152e6bd8aef1b1614ac68c426584ca358217dc4672f5e0892143c03b001509965bd80e504ca00e4356878305f60a1c60486530432152c308861b1afa127c6ba454b88da19842a596f2850f19b42df82190c020a1c60542fb807231d45e382fb08fa283c32984610cd6061c9348ecd0cfd099601c80e504ca11acbc086630d5a5bcc17d8d910c9e185c2a5c66d0d5a5be434088e7111e166c21cc383085a23fa17dcc7518fa318c23e866b0c9e152a132c66308d648444fa8e9504d60dd413296f30e5a15e42bf90c105f610e4ae984e50e2918262cf8ab48b37166c6b445bf98ea2dd46bd85bf0cda206a300d7a517d516fe5ba8d131af62434601459baf4a3442147c64f1b21039614780e51af1142632985088b131d8c1c6428f851e03946d444d189a242622c2c4731fcd157e46e84da8a1f2c2c69f85098b3e2412277c5991bd511de308861b059637ba22dcd2f121a373a21fd78b20090f7e62295271aa90cce08c800c851f039421f828f0cd60ccc47596a70fb211dcbdb892b116619f41a2c60b1bf50cce199866b09de116c35687f11bfa37ecbdb892910d2249c3f58249090e373469f879d0e82119c1778e3525fa0f7c1a244d7890e2fc41e08c2a88ef0ccc6fe443f81ca10fc14784771745133e5b38487078111de01c845b814230b2147c0e5051e2c2a220c6a92f8510fe0728ba30ca600e424387412f6a3f442cc86170c2237ac6fd849f1bf910de7288b9087af54cc6fe4291890e194cb2b42278f3a03e62c9968281cb03946b0822701f2039414886211b6e305423c80d10782349a1a3cbed1a56536c3058d2881a3034473a85e1033e18ec1a340f981ca0a4407c43c18cd61d0439594ee8523188407282272a02305207cc03917110396072822705220f041eb80f9181223ac23e8d911b26182c334821a87af00e45bd43c18666006a148c0e5044e02841488c09066611f435687f11b22364cb8188e7111e2062148c22701ca0a440508c088523039414883c108724c2c21b88dc87831e241eb83c1085a107e1c1889287af107c90481871d9a0f5c9858b7b265a186c6c244398872184430b8d9688732df43058b7e85230394148443790524824ac48b7a852354cc148930b07af239c44783d68523107c904818716f60894148441f9052221c1ebcb7b0f9235b21e8c593187906e630a81b88773186c0dc43ab8b4204c421d82790b090e7e3348bba842f07ec9fd40e5844e085c07286210cd652dc356833311d65edcb4b892b116630f42c9867d188e182c62240e5a96e188433586ad01ca00e400d8b3111822cdc32885930e8238cc3e587230c1657a459a4217842e0e7a16fc2df11190dfe22f93f0842f11b41bf950b0c422fdc199845f042d0e7e310866b0f060e7c01c83ab1f4e496c39180d50772117c42e43b98cd62dac1d9c5931c650eae3358b31164a164c066439faa020aee33582bb097d085e6238217184106a63c485b303524eda10bc28b17c503e691c94f101f203b410b4333888206c422081f3015a08f2193d5d9043649a422f8aa08577117c5fb428b8836112a113c22705161e8c15d832715ca) (q (ReplayFast.packedGroup 6 0xacc1b093cd0a650ace17b82fd05fe0acc08886df1e0a3aa45434367809a00e436b801b071e07642478251002a169c3c183cf1e3a0d9c4098f050e7648f454a8b1d15322a24395860b2de1134628091fa8407337c0ff8b5683fb123c7a1827a801b04d424790d5040607f4006849984f219fa1b1c45308920d8a1e7c453089256b21b1d69d26650136128838f03b2013491e88d482af1e3c05a40bd85aa2a62026c38f03b201349dd976101421a4427c80190c6e49d405e87b90f7a11b4b7994ed079e0e140bf91a724163a449a789412992134205ec7832de653b41e6404d809a1ab41bc404d871e076424784990f721ef43d992470cc25bcc1b1827b04fe04e4320867502ae007437a8f21228a02f4024804d09e6160c292974d0e091bd6247827f0cea1bd416990c3128243021b1c6612de61ccc396846d0002491c1c787ab06c6451405e8d07009a13cc86490bb27ae40221b1c38f03b21eac09c848f0dea1f2c93787af06c6114c3e98019255653b41e747d3aba61c2409d47cb907a16a442290c319f243da3d5c38f03b2123c14086752cbe0d9437ad34f08ab16a422a4499871e0764247846d0cc21ab4b7988ff0e5a1ccc22983870276126437d86f506c512661c781d90f06123c33096f30d5a11b447f8733098a04e41c2814f0f1e114c396838702764a1424c478facba568a24cc7831e3a1e3c2d488452e923c548688499160d1e3e330934f2de51cd6ad693168e0b1cd481e46fd8f0611b447f87bf08a60e1c37e87ab0e0a0daa388c711292a1bec1b5476380ae0f3a3aacb370ca649122b4cf6f165e15a45cf4735a356470c9eb91c48e5339445b247218c16183c5d64451856623fc9bc84508e2b044c45480df1f5d1bfe40888128df348642ed445788ce194c12e4365a79a115c1b246d78b26167c54a46cb89b618c462245099ca22b321e5c5091645050e247825126da050c1e54695908a43da284ca870a122d4222bc36124a6248437f84568d2304d4247825106da0bdc234861d02063c4c457467f85fa4e7a33dc5af24fd133e77481bb064a0f321eac3d5169510e6adf8b9084432d0c76a8b9083b3096c01481d9044210e45d186690d5a12fc3d28461166110e64fa921108721e945d944398c9e0a46305876484430764356803883b300a4334825b01ca11b40ec878308721214110867b070610b418483c9030e0a54148860b099e2e8caf48a0f0e4616445924291852219fc44d8b248cf719a433d85bd174519fe10d82908cf71f4c595429185222cb2110c485044110e63c1846d0cd219fc01c867b0872011233fcb210b7a2d0a33dc6690c2219e423c821b0cef07fc5e444cf96de226c5d24401899e2e820ecc1d9076719942ab41d984b607642428029076610044fa83d48b1756fc5ca44018c9e182c2c543d5ab7e2e621d9c25b03b2121401482219c7a20ec49597b683b319943c196f30e4611b4014825b01ca27d41d9861103b20e0c21683c9052a0f542c8822118dd0f561108ca283b3039412d83b3007210041ba83d503b10ece33483b283b319a430881d90cf219dc20e8825240d19e60ff8c908803096c072866908020ece1d9860b1695100607285df041a096c3348611210a07660ec84010cef226c6334655994624345e545a5807239ac5d9458b8cd21a0418a88e703c6223c5c897a516c90ece5a18b3b169611e42c542cd80722ed215dd2690436220a032c6530c9e2f4a014c2bb04b6039401486550cda00741d985a50cee19e421882cd00ca3102166c48508c25e5450784970b2616640c38885059a382233cc039166e18245da46778cda0ecc2d280651bed0ece3c1950b1f4e00e431d872307662ed232acca5195e19242c9865108f2542c5ea866b2d51192601c8b4c80530aec00e825b01ca32d40148dfc8bf7061c442921b1dbe1a1a110c64f0ec900a633686ad005216f444d8bfa805319b4bc0950b00521d94327889b1ab500a63368741097e00a4a62845f04422dc21eec461141e5e5424b81870d4a0f6644282cd8166486cbb682408577096c07285fb05760f64166866d00360f74b4b85bd07a25ed2235c6831cd621d21ecc3d9003611e41ee86db0cd60b34b548bd087b3164c65542cd80361d241ec82e306ea169c389874123710aee32482bb08621b2c33695d308da1e0c35680450cee1ccc396864f093a04ec23587648577192433686ad059a195433b821913ea0aea33bc89b1aa91956327864d8c2e1d92166c2cd16d91926356866b100212fa2fdc25b0bf61f6400d83dd2d4e5ed22fdc0e504b632843a4846d0f06011439187330e5a12742fd84310f7e1c2c3a08eee8bf717ec324849f0c9a194c616464d974637ac30d87648c931dec5d18dfb0c2e1c822fdc46d0f06011439995d30e5a04ec24e8e4b0bf65bac36f870907f21efa31dc039174d189e3108bd28c03166465445fb9c9619b434d88db20ea37ea2dfc59f1581115642290be84cb167c58d425b80823582021c5930085057630a8e4480830994072825b0082057216fc28711090106721846908621e0c35685fb008206d449c865d29420e1c34a83590f7e072c3c9932a8083390c3568809028e17ec6bc847b00820b7c300866d08aa39ac6c584db1b191156230847b0cda092c46d88dd0e4a486c41489691ade35c4343827524125aac0ee845485bf) (ReplayFast.packedGroup 6 0x55e473888f11ba20a41fd8bcb0caa194c17d410f8072236c46e88292c9e2d1c5908e87167503c632988fb17bd03ae17e812f0a8e03c406940af8b424992029c6970d321f8a026c5a90d29001e1c781d9091e01343c4800704a248f4075801b007202bc1b686d7021e04e41a885a700a61e8c87b852d0f6641842f6800080a7055c0298ee914fe01f2029c0530e2e3ebc5ac85ff150d043e003838f03b2013417b810f0f12123c12882810c7e18dc939410f871e0764026800701d602bc3c484cf000e0e3c0ec804d01d602bc1b687a30cd200e436b801b04a248f4247800f04f61a0c2d380192cbe3bec46d810f2476485c78d817f0e2e1422057c01b015e04d430e8251247a0bdc0fe40af8036094491e846905ee1e242478167026e04e40578eeb0662014c72d824c80a74bdc0de801900a609fc31f9788815f04e409b80af1cb63f22057c46905ee5ad4ab180ae82cf094491e835a81d71ab400340af88d20bdc247825106b604dc09c8eb2800f001c01c804d13ea003c06f8669015e10b4a8882b2815f01344fa80070072003c06f86692a22107c1b0400f8ca61944598400783521ef41c781d9091e01343c481bb05fe001c0d4842d02ce04d407580a10b7257a476d80af21324eec88191070d86003ca44868b1e8243b448482e50a0e5052057c20f0c36183c5d380af0d11083e70686111755080e93c88dc83530e3c0ec804d0f1206ec0d482ff026a123c10183630e22059ca4a938d048d059e32d84c32df65bf40b342038dfa57a20d4c65b042e13340de85db0c7e5d82075c65b099a06f400c95c50bb5001e107842d071e076402681bb05fe028409a8789091e09bc128833d08da57a43c5872d03521ecc3de8365098a235c37f877d08b203ac09d919f0592061c3358007277502be2cc8e0c800f104c0a385b90396469c9a782830afe15e47c082030f6202bc34589071006001a101c20319f50a0e9a7816b0b1a15d41568569065a183c597865305050cb63aa8ba6855b0ab434186850ca6184430d8c38855b237446f8829104608ac11791e90c2211dc9048c38841f0e3c0ec804d041e06ea10bc1350706085ca6a8499005d083e2478789026a083c23695e90f161142107c65b099a06f415683cf041e176c2d88a4885ff19ec006420f899a06f478e95e683770de402695e9071e07641078ee903760bfcbac9293128a0d0217fc1bb0645083e107801b00721b5c2d3839f0659083e026865d2bd211b43c4838f03b2123c1288557036e007410781a908b20bf43b790c10f7a184446b814f081e00bca76810d273202049629661150d083e236878b0cba57a42478385098a04e40a7820f099a06f437c41b78cba09440db40df8072006c166863b166e023e2ac8b70809b023c1c781d901be0db409a82ff009a006c247825108da1e0c44c845906ce09ec7d3817f0e350da6949836a86cf0bfc1c781d904a211b444c804d0072023c06f951106da006c1cf969706c300e400d82b30d1218ea06fc04d00721b5c2d380df0f460e3c0ec808f04a248f4182804d0072006c1cf878306c2571c7d38edb0656425c5dc8fd90c9e182c83a85ad030e236c46e8839242e22e436184370b9215c4421890b0eda1d74baf436180725a5c34188db11ce485c4478437086a253c45d40df809a00e400d839f0dae0bfc00e846d1dc22ee4327860b01be41d2196c0390e290bfe026803900360e7c047838f03b20bdc17f95110f060d9c209832d07b6496c0b28ef317710cb601c96970d0623744738829111e10d45d088a516590bfe1c781d9011e0bdc1bc42b380720a0e34180df91b6485c1598728811f0e3c0ec80df009a023c247825105ee11a478981350c3a22bc07d923d00360d843808743290a505c0bf840e83fb123c1b0870104a211b422c817f05061d0c31b975b2de5023e1c781d901be023c09a846d1dc207f2047c0df06ce01343c1801b071e0764247813506ca10b417f808f04f63e9c1ed94ff0ff21ce4364853706d1023e2168135091e0f2c34b8921065a4d8404780152be60a0c8cf863729da5bca1e5c2ff0e721544b7943678f060e3c0ec8135091e11242298bb71f4e57c439a849a86b70bdc0fe42b38cd21a0c46d9217004a10da06fc04d0072006c36b801d01be16ac15940df809a006c06f842d071e0764247835b0b4e0d9c09c91452cba01241e5919f0a6a1ef429843cb8f72037a1b3d65f27dd0d6e026801b01be0e3c0ec848f06ce04dc09c85a70f721404289801b00721b5c2d387b902320bdc1ad953128ce09348b083ca8a031404289c5350f7a14e2280d5310892114ca33876286cf037c216804d00360e3c0ec85a706ce07f400d801d0cd200e436b82f705fa0444782969f15222a24716889486cf123c00c827a81bf013401c86d70036037c2d5801d05671c848da40df809a00e436b801b071e076415981370272169c1cf8367228a3c7c2808fc925ee144c45480df1f811406b6a953086cf0e3c0ec82b302720d9c026838f03b20acc2d3813900361e0c28095308a6b4a149de4501a8ce5a6a159c38f03b2123c15985012bc602d2280c01506cf1e0c3c742b3809a00e436b801b071e076424783670b4e0acc2808361279a1b342d380390dae14d4a338ea916b5140617b82fd06c64de408894671e0a14d454393cd1ec90ace3c387772daa))) (q (ReplayFast.packedGroup 6 0x85c5fc8bf32f6a164ca9d8bf4842f0e3c0228029053e19a42ef8041000e093453585bd042d093614f838f000e011401487f104990a7e1c780450eca0102146c7dd2b320dfa141c599186909b63898ecd1089011600387f1000e542c02241e589aa09b2029c45f2641011602281e5008a014c5fb424d8c1656fc69a42219cd6354210bcd410c16350a029c0070506011469f8d3308c211ec19e82550af9012e7358d4c808b012c10b8065000e01145e98bcb08be014c305861508622f541108311179d014e02581bc808b012c10b806508ce093423e97c1051a0a7c2ac8045195a182c657404588da1e0c022872d00a619ac003847d08620fec5078885030e485cbbd8387027600243df879329a10a7e003843104421564655428d8cd61664858424d842e012c6504217842e0934622800705060cf4144c64f08f6117c336824b2aba25649908915110a221c44785932436485c343827529e625a439e873f0e9e1d446108287a42e395c033824b0946076c3cb82f1024a20142a185610ade18d425b829f0b761b1a126c217000e10c41264283886211b40b0830884ab194c4c0847b050e0a24251424d88f655742fd8a0e81b32604329847b0cda55745078885110e486c414868704ea5b8c033817501c203640ce81251006205210bcc2d042e37ea123c6df0f7d085e10b86150c16001c218866d03be37f46f98221aba61e0c2368053008a1cb409d849d064d085e23386530cda549c34088dd10525b8cb6480e1031619b434088db24362374125833d091225a40d841e5809631b20dec66b08fa0aea0d8d5eb001656820d2c56305e9068649a8aa682cf078c4194161870625ac0ab81a080f701ecaaf415784aa156a025c007009610c49dd81ef2ec218dc254848f2a5604d43c196f32be2114c37e871126c20da20a1d3bb03de07a4bb08641095204d424780ad02c6058437f40ff86f2204a025c48f000e012c8a194f1035a48e431b8281266a5a42025c00708da012c1c181f1085625ac770931105fa0b1c0d081428097001c3c1815700961c4c00e80070fe203fc30586d881ff19a4b4b868311ba20a407f8166809711b43c1804500a6001c218848f0ede0de41c284c5026e04e40a781a1079a012c12241678e3a2c6207fc6692d2e1a0c46d88dd242e20a472880fe82af10c433a81f328420d3c0d895cf079903fe6ec8c232a7a373a063c64f09b616b42e3408d86aa2c22003c08d071e0764063836d2a6a02341c781d9018e0db417b8747044a001c3c1815701fe27d435383db1f4e3f643f387230776059c1ea860b09b6236c90d8221049a3b545cb4167803619ac3248bb50c762e6c5df8b5f0496106c2aa41578036003c0ab81a5037a059c0f281e30b2612020d2c157001e2d1c5a182271681055e00d866b0c922ed431d8b9b166e0cdc73540c7811a0e3c0ec80c7247a0a34323863d07160a92063c225042e1b5c003808d0f4619a40188783048e27d4a7f925b1f4e1f9c1ea8187034a035403e87230d06182c2d6883900ba236c46e921b115a22e411085c90d8209340de81571daa59fc2b384b303ba255c063853f0aee5bfc3cc87950ad909361818b40848f1b5c334800f048e1a0c0de816711b6486c76a81e4848f2d0c5428b4105ae2c82112c039042f1ab4046420f969a183c5a2415787aa122499240df8b321a0a046c007011a037c1d9866b0072055c01c801b02ce06f473588db11ce485c44797a50e522dc20dec0390036162c1664157968e2d0c59d8651021f164c01240df800e0e3c0ec808d0072055c06f878308da0cf40de8383085a4ccc1c781d9067a001c04680df0072055c0de83830f0611b421683c92b5a122c33486d52d3a5bccaf493170c7a0ffcae6834d06ba46f4087860b0b4906f601c801b0b16059c0de81e58c122caa0abcb4716862c842ac8b3a811b1e0c236866100a601143968557011a055c0f2820f042e2dc4adf8b64842f059c23d866d2f4a221490b88c70f9d083e4fa95d302762e8c5b68b972f4a117c4428725177206e45d584e3105d07960038b4882af0234330838f03b2155c003833d1692055c0b38b97037b11ecadf801d16e2259c59b81472f4a194c16f416788722e9a0abc38f03b2001c3308557011a2d245d18157044a061c23d8a0f1665055e2ef815712ae2d945958b9903ca5e920abc47b067a055c59a8b6f12c6194c29482df2f49055e5b6864f08f619b4125833d2f4a117c442888712d225641438b32811b19842ab815713ea059c0de808d1bba19b480288e7111e5e94699408d8cda02320decdcd0cda4a0c90d88db02ff40146fd4167800e27d4650800718da001c1fd888d116619ac0b341578cc2155c0ab866d02fe06f410c808d184a2fbcb6981fda43a5e920dec1bd1ba220ac60e41bd837a56fc61841bda506486c46d932d1bf906eeadf8c2282ff055c33085570cda05fc1128187037608640468c20837737349418d3f035320d44148457185905fe336817f200a37ec10c8c2311562fe20bfc8db11ba239c90d8829111e4a0c0bf97a510c905fe22d8c1c82af19842ab800702ae06a40bf8cb5265a19da0bfc8db11ce485c447817e835319e4652417f87f631c47288c6682af19ac3308557000e055c0b3849f0c021a14341861b0ca62f320b3d0051965055e473888f02ae319c63487c91789) (q (ReplayFast.packedGroup 6 0x7060e0862b0ca60ab413c827317e1070633482ad038234ec142c60f0d3907060e081d18c1e37aa0e0c2ef08c61d0478689aa835b00f404e8d6d007a027407282ad1af102963c080b303a2130c2d085f70e660b0204ed761277603ac31f81ef03d2070201ec09d01ca00f43358d551bf6364423184be813b029404e80450223137c088403d835a027405282bb007a54b400e952f29fe061c92d82850c9e0b942ca85f31b120b446a642e58b5a182c335864f0cfa237445c85cb0ece3e9cb1f8ef9236906b604e80a5057600f4a96801d2a5e182c335864f035a24ac45987130cf90a1604e80a5050a0aee04e9645014a53fc92d819f01ea13540b182bb003a54b4039807f29b218a215dc66b0c1616b415d8b0b29fe061c92d84df0c9e0dd42cf867d11ba22e42e587671f4e15e48da42bb8c16137c072866b0c9e0a2e23e845d24d10a160228111891e0944a7f953924b6057c239811105fa00cc22c40a5850a37ec142809d051602946fe428b850a027415d8dcd0c16193c33583eb1ca224ac45987d90cf90a1604e82851aaa08a4052828b05ea365a145c2bb04520394145822905760394a7f925b030e035416f8ddc8517117417f8d6e850b027405282851aae0aec699822901ca11741458cc4850b027414282e505eb08a415d80e5014a53fc92d818701aa0b7c6ef42e5845202946c942858c160a1411480e508ba0aec1f594ff24b6061c06a82df10ee375a16fc2ef08ba10541f080b90046221c3b388c52ace3e9a142c2bb04520a1407242bb845248c41fe848d085e18dc52684470712225a142c45d05fe35b2114d761277604d431b864103de07a41428181045200ba04ec2df057602746fd85291aa9027615d809d16350b7e62282bb813a193c15d82df0cd60b94a75882911ba1a0c2cf8b0a85cb01146d442df8576193c04e866b05be53ac0cb8829248a237421092d30d050b7e02282df0a52349a15dcc2d0576039404e8aad05b319ac22e864f0e990aee327976b013a0b646168bf70cd61a0414fc8e7111e0fea13cce511839085e246829e813b0aec13c8217013a37ec1248d912a5e04646aa87dd110a221c433842f06850aee13c8217013a0aec6fd80e5059a10546ee42cdaa5611340f9952d0ca649140c394f9061208f215dc0e51bf6092415d8de31ab60cec6cb42bb9bba0ab6728921302f509e604e8c44842f0274022848f2ed6050c9dd81350952072c0f781e9042e19ac02282791b7e0aec6f18e1b1ab6380423e82ac857709446fd8653008a11f415d86830b1a05a406a8a2307225b5a15dc8db11ba485c4148e512d5634d40738dd8855b105473342798ca619ac13c81690b1a1a0c46d9217129e0a446e74217982e308c625837d2c02105c5f2409d8c9e085c07282ad29d611944138829242e221c46e809d05ea136c072864f064e11f415d8495246207c420984210cce1a0430a82cc813b085c15680e529d620a44438827242e119432782e5013a0c9ea95847503e654b424a84130cd653443c98d0504860c26056843a85cb0394a75882911ba136c44384650c9e19ac3408615013a11f424a82bb082610840f882cd848602cc67d42bb82f635c43ee8d36855b085c1568c472a660aea156c21709b6236c90b86052a5e04641664217842e4eec0f481ef2ed619ac25481350286193c15682f505ca0beca758829110e05ec6ef42e588fa166a156c66b0c9e09e425281690b1a0ab423e96a8842f4eec0f481ef2ed612a409a81430c9e0b94335804504f205a42c682170d050c0e0228c1485ff105422542fb808a370217ac2f505fe0f5c02282fb1be634fc3768dcd0faa35e217fd76b1bf90bee072976b1b590bd60228da9032e16b4305866904920bd46f98d3f0a9e526a17ac67d11ba37cc69f882929350b96623860b0cd65a5c1e8867d11b6485c30242df808a2bda16cc60b00390b5e2178fcb081a102c1af82c7088e4f8c09d877f2aa10a7e0f88243149a02b41c48442813b19ac14f952f023235e4243809c853f19ac0728d79053e54b4a95811908ea02763a087d1125221a404e429f9af219ac12497b7124a24a4495882910d222cc16b949901aa0a7c08c809d813a34fa14fc4a502da163414f42d79a82213c6e742cd8d7a24a44348c09013a2fda15dcc2d01ca0ace22e847d0d7a24b44478493084210545ee42ad8cd60a5446d829f8cfa3fa4b664295a42e0a32148ce511bf9085e61688db11ce485c447821708be11f424986050b810a362e78dfc842f0b645fd41ad9ca22c0202cc59f15c10116148864f0ca6085c1c78045005219a40728041000e0a7c15281ad1fb2210402c80d5052a0a3465142a591362f2a14fcbc500b231ba148c38f008a00a414f860b000e542c1488217086219a40728041054a3b1caf48e55052a1c8c1bd85912f522f2a152c62719450a4610b838f008a00a40728041000e1fc41488c6e842f001ca85838f008a00a43348041000e085c329864f054a0acc535889b0ef50a965fc8a6b2b7e2fba10bc217071e011401486690082001c3b2860b055a0a94535889b185d0ace1c780450052001c3f881ba855b0e3c02280290082085c1528309030e5b2441392172b1d0a9610b838f008a00a402087650c16001c3f8824d0fba221490d8ed51bb90936adf8dce842f0e3c0228029053e182c3078041000e) (ReplayFast.packedGroup 6 0x39e073816d1bf630b40228da929d6209c0c5d2172f6e35e2073c16d002a062c0738ca3185e35043778df481cf1dec0228c2d03de20b441488b111ba039c33687d90d05039e6348c9f01ce1bca0f7c1ef042d062e0b6818b1bf509c690d9217032b0f0caf5418b82da1dec0c58015185a18546508deb0b4219b430580eb0a9a0cf40a38045032a249441a88dd0d0636a451e8d3f1bfa118ca75882710625684af594f31cae072c39d873f0e7a1d443a787930c0e4f8c14384e31b9a122c2178fcb01fe59b409d86df098e1dfc39986dc832b20a42c0418b82da062c022877b002a3284336868111ba20a41388dab0bfa0cf48d68189148a236c90d81471a8203840d8418b82da1dec0228015194219b434088dd1052236c90d8271067a051ca758d21142e115cb71818b032a06c2138c16d18590956230817b04aa221212cc4212249059e20a81668337129c5f1416d83360964138816d04e635520b6c19b04b209c413984610ca611ec33697a5110a221cbca8a0f243620a42c6819303121a1c13a825f01aa05b40a3833d14d2002a139c47b148d09c60228d2708c219b410a8271097e0362138c147008a1884230865308f619b4bd28885110e283c90d882903160654343827504be286c005425997ee3114181819b0cda117412c8261897e302212cc19b029219b4327868308f60cf4bd28885110e486c90b88c510d61a1c0e58283051202cc21787d117c609043a78421116d0526473888f094e052211ac015044608a6655855918d9066e00a819b044632cca75882918da221c1fd4223802a2f4210bd4eb1a4107be74384571bea065c6d34143828623720d9c39311cd068e00a819b808a32220a4c47b2aba2f620a1c82929d60094637413d81aa17f2089c1c704a64c5207fc42f2cca122c0a4802e813b41441d29200807b15746f94015807a005404e801d0b5e07cc33a80ff008a19743c087df0b4e1c4c2e981b3034639b4359909701ca0dd48dd87c3073a466a07fc03d002a027400e865b04a219d40f985af0c064d0409e85450bf102361be84152c01005601e94db002a027438985a7022619a40a1808d2a4a3ebc06e878d1a7902360a18653002a027438985a70cd203fc87b819b0d0607c446e9061105217b4b41808c828700f461681430cba07bc61081f1246218fc21782430baa053a0f7c2ad0605005601e842900290706329847d141e5aa40c3878104d9050e0728c2d08ba11f41428496819f066c61040158286033c334809d002a066e58082bf1a65050e0678c21002b12340f8809d007a10bc00a814f06ea1e040cd40ff8cd203fc0a1859f0ca6549434188e7111e085a0a1c0ff055a2c2a07fc653008a120c3ce8e370b3e2bda067c03d0f0200f404e80ff06ea1154766818709865bf40a180e508ca02e4329865b0cd2033c0cd844508ea3f9c0e093130b0616340f4d52304b907061ba874901ca0f4c13e863f276e5bec0c384c30aea15fc50781c11e322ba20cdc5df273609fc13d863f26265becaed84c30aea21148789083236a17ac8d740cf813a050c07f83750e92039401e80b907a6177c022816303de151c31f9605019e1114227847504ee3f9c069819b0afe17640c38233141e07a442281c1075a35d2067c54704a20a0478080ce83df07bcb7d8e6d098616a442291bb2c16466a0f7c235276d050e181814307a60acc61641e989861e04b7d863f2dfa09440f781632a62066c9898277019f033c3e295da83370a04222844f1fce15e49cf414f881e068c11f4015802e00540d984cd04e2088c2d4804720dd050e01e878101ff00f41e985df017203fc0a1840f034616cc9db4143891e07a43fc814f276e18fc14040ff807a02e407f840f034608f207fc03d0172123c04e83d303de07a40b1814f05fa03fa05cc1b3099a176204ec185017234cc04e80b90286066c0c28dcc8337061423e819b0452513c6eb4229a72a35aa0cdc03d2ec218fc31b87810a96175a0a1c03d030a100c5f78143183906162548184828700f4201847d0286061460083c1183d050e20184a9184102e601e809d033602e40a181ad1a85050e0a1866b045210540bd82cd044322344598220828700f42018bf6817302740cd866b04520df401e8463017209240a1825925fa06b46be425989f237f20a1c6530492120c3358415059a0cecb6b8e67053e03546c68683026a050c12c40b9833600f420180b9035a30c205cc19b045200f4201841504c209cc05c82858da22212130c40304c109ce20181ad1819098627c8c468453039427c82fa835b16bc1d882728337066c19e80e51ca224b444781ad042f05ec69f41ad807a100c0cd847f067a03941be8e51124a58f4124846305fe027426b419b9ca224b4447819b02f635e40cd837d1ca2249c439892510521e74241803d013a5d849dd81350452050c32081cb03de234c1f48413082e0914111818705fa034c06a8ceb17be1944232826083373944496888f09060114693955d1b5106162178216813b00f4022809d0cb648c4a9783fd03e21904096819b060e06140178145015a58b204ec03d013a03941f580a5035a09cc33589951b260a1461285bd1ba10a16335837d050a350c618846304924bf2142c66b08ba1054aa642738b5e0af20d6c03d013a1d2407283eb035a07041398653184109ce33482851ba9))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf40a184f309ca187c92d84d51192233406a8173033e0b9c2b088f90d1e055414d8093006a559481241438b521d1484b8ddd05360a74293412f8cda11ec22f81218c9e2562075c1952f85039e002896d00962c6c002804b01ce00740f680d90c9e11ec336824b08be1534aae9321122a2214447858d2a3a486c90b868704ea0464baf909f11c61e4c3ac86e92a360cf4ae1874f0e7a1d444f0828701fe2c02073c00512da0364336845f00960386bd28885111a486c4598ed509b62c0c21784bf06962bba06fc47d0e95036600a800501b225b465940d9802a012c2df89fa81731114af7404baa02001201ec74118f5001605c8653009619ac00287d90079033e12d94eb1af5001605c804b000a046406786530a1d033e06780b90ca6012c0028119008a36a406c84ef1a7e568441a81a91052061c0cb96e3042e37ea06cc0cf0172194c002811909120d22067c04b01b102e6616804b800a0464067866d08f609d490d88852f4a02e4067866d000a046423d82752436221496489810096011456c8421158d033e00a8c6d009602e43298015019e221c41495171581033e00a804b0172001408c804501be11843298ab701b6545caae8fef02a220b421e8861061a0b8462a404b8172001408c80cf01c219b423d82752436236c44297a500950386336811908f609d490d88852f4a03ac336811908f609d441a88292412061c329921b110a4b2420996812cfe04bc070865310525aac06a9209030e16340228d2729d6355432d906f099a00bc2d9955881c311ec336811903fa09d2067c0b9019e09f206fc4a7002a317a067c0cf0171034ebdb825a819f005463680150cd60114644865307f6221c446882911664824b5594eb0d06061c06a8cb304c6180205cc00504460464336847b04ea486c442804503363052052c925106a23740ca868080c319b423084bf08f6194c507849703260624442888703625b7a002c00500c202940308015000a02e4114866d0ca61c4c34188db11ba239c90d8829111e1a1c90492c9039624f205cc04504462ab461e8953182902962f9866b185a194c01ec68311ba20a401e4061800a01843358c2d1a7e0afc5854061802a001403080a50172018433681c08173194c00a85bf04e502965e88bf708f6092c556859f0cd6011422f97a527662214443888d2436485c471886b11661a1c13a8c150d0a072c604806702365d7ca7987930dd217b439d873d003a20bc1fa80cf06fa10540ed87970ba258843ef4061802a01840528981008a2b844c0847b2aba221c58d961715ed029632980450b7e322433581430d050186556822317ee167c22f875f1229004e217806080171a0c2c78d48800b0014009800b03a20512002c00b1a7e0014009800b01ce051405284670ca619b4277868311ba20a422b825f030e035405c87df1bf902e633684ef0d06236c05c8174800b153406f80130016051c0a280d30cda194c34088dd105201144f68d211a2617f48d684850076553c18a81210009034e0a38013028a19b432986810eca038205cc78104aa10bc05c85d92d9616c406984cb08a6113c180814b02765cac3df40df828a004c00580df03a334fc33681df1be5037e0058d3f03ea0514009800b01ce0cf43368147014a1e0414481d101bd0a2632d8653244213bc0c3868324da115a06fc6530cda37bc07080de82eb183cadf8dc881c3236c90d95eb11ba20a4329846708ae5b8c070817483eb002c00981f5028905d60ba81b084ab1e049db41f58ca619b434088dd1052236c19e8147008a36a423285fd235a064c0c481b1a436092c0b6c48911c606c205cd2170f021f7c05c93b70b6600bc053828d029310bc0fa8240828b002c61640d9802a3282009c0151942002e005816d00260364075c4610cda12fc68b40d981ce05b400580130ca65e94bca888710525aac06a80d901d503c625f8d8881d7163435280b306e205aa06cc461042a0a2433684be80272fdc22f866d04c1002e0b680e70b72004c075800b08c211ec33690590095002e329833d08f619b40a3821501b21564bd28a0f110a221c0c98189243620a434382752d56296c00540eb8cda01140758bf517da052473540eb8cda5e9444688b31cd630f2009c16d0026039c078833d01d6085414480450566349c6ab8255028a1d1469942b38c1e02946a442898ca611ec33685b9028e0364bd29795141e2214443858d0b32061c0c98189243620a434382752d56035400595f7149d03c65fb80e7002605b41448045182a03c462341458166130c2d0957d0a6613940a240f1af4a221c435845f014a03c4141891481e3029422f87df0e8a061c610837d082a53dc0784289af4a221490d8687242e17b4baf428188c209fe3358235897e31ea0b6c16d046909f600a822882db039c00a822308fa118432980a50cd6180485840c38ca230f2009c0c301ce01140b680130ca61944609814907a21a12009c01302db00540b681ef8ca619445e7419d802a32aa061c0e703de004c329830302921a140528282802716e4336868111ce223c46e882908f60c54a8c82152f4a004c22e93208027019c022889113ca4824b55803b02ea0674061801283df039c00a81ef014a18020f7c0150d0a239c44781ef02d909ce01281bc842f035413141ef8ca60fec5e241bd802a31b20b6c0150379) (ReplayFast.packedGroup 6 0x12fc60340eb800a0db417b87470cda0f44b3f86830232239c158888f02f63082068c0eb0cd62f440688e6a81d7039c5e880eb1879039e0c180e70f4a096a073c0e7030619442c9866d1cd6239c44780052cfe046415884f48307001461e86ad1829039e00280e117a1034600280d10da6039a0b0c42b02c1031e30580c68303006c31d4175880e0802090c01f024105ce36b8bbc82bb54445de41558fce2ef2007c039001d01e6129807880bf094402f41518f4222720a2c3050009050e10a8224827f0e3c0ec4029871e00a2097c1830b1101061c780408073085401c40758c9e01d2093c46123fd04860138180806f001439b810308e2201c92386530f021ee43d6812f006e19ac2778d790d5219f4b678fe92d8900de0f9952d0c5219d4b29823f025a00da075c0eb0c9e001408184710e6e201c7f381850d7a484c09340eb800a1cdc0818471100e491c7f387b901d60614090812f81665ddc252824302f20eaa090c66b050619f409097b7125a223c0938615185205ec6ea4127985e05ec61141219816185460240eb800a1cdc0818471100e039e36888da81c31b4c07240bb8f9a46b2035cab5057e2f1a02ed21b04961224ad081a510f100b61c68126802719b4101868080170a5c1bc9128800b00140058d3e800b004c395800b000a00b433580130ca259340228b0b0b2a1a0c46e88c51b52253467640358b262202016c045000a004c00594db29fe496c0c380d501da02ec053803503ae01ac02e802d1bf501766d28ce910be372201ac015000a002c02e94ff24b602ec33680a7000a1944005803509761f6434180d9852a236a02ed4ff24b602ec05394db1946329426d88db242e12ecb6d4013801600d46f9400b801601743368e6b11ce223c06c845d01ce0172005c00b000a038400e8991001600d40098adf01b2117402e847b0cda04846a740e1802600d402e866d01b211740058adf2766345423d81671a6210142be40d9808a004c693400b800a01743368013006a0114a6d94ff24b6061c05d80d501da029c06c81f70976090c209806b01c21944075845d2a922234459800a81d70114694802d1a4503863258d4f1a62351c32786152e250366002803500ba11ec336801301b2038422e80eb02ce08840bd40eb800a004c92d94ff0176029c25d8d3281c3194492d94ff0176029c12b8045068e34ac18a81e30976347a06cc00529b6011402e847b0cda004c01a864b1a4a353c6a8864f0c161d2c2108cc280bb06f4009c01301b20172009c013002a001402e81a329fe496c0c380d508fa14ac22f8ab1052e10842498887118a21ac189830c8027017406c800529fe496c05d80a7002603b4a6d805d002a011407040df8cd6037a016c6510b1e12bc30a80eb11ba19f4317862d005903ae45688b90c650386a9c813f29fe061c328845f0486104c217847d00d61254443888d10d622cc07080eb0b1e28a2075cc9318b60df4a7b40e199160574642406ba9fe067ca9c86c480bb004c0028991008a001401a8013056e01ac02e845f034e11ec336871321610176336845f29b653fca9c925b07b603b405d813f014e090c209842f106655244428887111a231443588b300ba496c06a845f01c23764670864f017e55343a7894c81c353fc0cf81872a72117c1be83a7052e33fc36281b919e9017690b805d08be3674baf882f09460f943cd879703b6139441e82f105e642342bd90a681b3194422f87da80d700d40ce4013802600540028035028e007403580d92f4a221444688b304e25f0a06cc47d2aba2214445888d242e1fb44598e512ebe01c43c98c95085e1e043df859f05cd01ae0098147003a005422f803500d65e949e8888d1166024e26d8e1480d7051c00e866b0db6117c23e802524d21654b7640138cd6004c00e806b012600140d7845f006a11cc7f38fd90e4603544d795bf01d62bac57f97a5080a2212049c035002a024c55f406b80260074335845f01c200d4b4f8015158611f403540138026536c002404b88be1f7406c93208027012c002866b08be00d4a7f925b0176004c24887db1c2d004e22f801301d719443ed401388f6117c075864f2f4a12fcadf88851b163764162801281d706cc34097a501b309c4442404b806a005436d804b021e32ba025c035002a19ac0258093853e39aa025c6db08be11f40358cac806b00d469f8093006a19ac002804b12da167c341864f1bf5012e46d921b01b2024c01a804b000a0054022859f01d60074ad0811b023a047c0f688db242e395c3c9860729e61cf4374921b2bd62374435896d056e10146fd8da9147a3734231837d03b6391c3cb85d1074e0ea484b85c50b8616a428e913e81d7024c06c88db24363b5446d921b2b4200d402580151b9a101408f40d9802a00d46504093806a012c5854035806a25b40024035802a00d404980d918da19b42cf8a031aa903660498035002a236c473888f01b203ac723843481d7486c4e3803500960114073845d1a3e101412d40e788f6125a06cc04518ca0b646374093806a012c00a8ab315c6193c336809300b21a0a049c47b008a229c82c40678f2e174201ac0d90096001402282b701ce19b423d97a5110a486c13a811b0d0e019c44688b311161fb44078887118a485c22f896d04960854075801d025e36fc4b4975f213e20bc2cf97c30e7e)) (q (ReplayFast.packedGroup 6 0x201a059c0192a020064330838f0bbe0044068860f0c1603acb4c8b9f0f0202ca075c47d003200445998bab17721e04070c54b1d9903460088ba308fa19a4008821b166502ce16584c31d9a03f4a3b85d2815b1c0c61640ab8846037a047d501003102360088ba280f700445bd4037832e2ee200cc01100722e8c00880391762004400380391712194400c845d0fb500ce22e84be8033004401c8b49011e00dc0088007003600e409a97610c6e19040908e752776123c127847329fe05d42a48033003201ea01bc011007200dc047808d015602ca047c01100722d24008800f000e00e4056808f17062ca45c385930ab22d8c920873b2d6d023e09a80110072023c5d08181165a19a473581df11b62d9c1589217086d023e008801b007203440708b37011e207a070c01101a2038401c8bb10cd2004401c8e6b11ba239c414888f1d0e11f44978b5081c3003c01c8b31021e2c92068d2410e760044007803902ba5ada066c45d09b902b601c8011015a030e5d087a516e902b6008800f0072057426496b680ab0ab4595401986da05349dd801902ba072c1578b8900aa02b414b909702ca496a056cb5f16aa0ab45a940ab802252dc056803902aa006c92d94ff2a721eec06a80ed030e02ac068839f02ba2dec354867d0186033206cc011169102ce0088039006e004409f801b007258e492d94ff2a7252dc06a8187073e057405680d901a202cc5bf80cd819a2dc2059c03901a21d240ae80c301661c8c7d387b723790366239848d0dd63edc7d387b90f5a1b3a059c039018602ca068cb7917422e5416f8b6a8187006c01c84ab0c16117417f8b98816721bc49588630e5210dca878b7a80f705049b6807b12421ce47f3408d80225204056814d003600e492d94ff01aa061c0468b7f16e20b7c5cd408d88e60044a4080ad007219a47f38723011902b601c840116e902360ae8e3316f501565b88b67011a2d9201bc13f01ca2cfa008c00500aa0bdc1b68747002219b40618653006e1f6434188db242e001402a836d28de3734276829080ab02b402a80370022030c06c80b30b4219b432980050cc2491c20487490f6e1dd406887310a7204ec34084e302e1036605680370022030c336865301a213bc34140d191b6237490b882929e61d0406740ad800a586402a40a7ab7e372a02ac0370022030c3298489033900de002803706da0bdc3a38005006e0db4008847b0186015405980d880ab00dc008800505ee0db433680c30ca611c42d186a52cfe1a0c08c88dd056220a4b55920901aa061c403833102d6029c056881315aa52ea01bc01100aa00dc002847b0186118492387b9141e125c0c383d8806f004401b805501a2163423d80c308c2001439b9247284a1ee49ef922f015a09040e58293092d0156061846100aa0346bca80c2806f00dc00840558b26034201bc47b0cda030c329800508e23f9c39b80370d061a94059805506da0366093841307b9015606184610cda39ac0684037800a11c47f387370f02030c46d88dd11ce486c414888f0d0e482496481cb030e104c2ec824106b20c2a008c00501de0db400880fb19410046008800501c20e3c08180c308e21cdc3309247006e11f420487b90aa6283c19c818705f208fc1c08244802303c465080ef01e20044059800506da11c43a480552a5654b427581950c52113422781590e121ecc0a88d050c861abc21d4055800a03bc078836d00aa35e433580c30fb2194cbdb892b1166062a02ac00506da0614376866b08e21f6406c8fe6802300143ec836d08e219ac00882bd2a5654b42db844f08ea05640ad843b032a015419c80d98e4652bc6bc40118186194c00881130cd61f6406c867c8023001423880110b461f641b6842f24621234a9781f107fa0c8431b8159025a056c11d929908a60e24204802f1fc6015419c872f029610349c4850b1bd5004600285a301c20e3c0c281ad04a211c43c080111fce03ac18d832b2c0a05a422c812d026209dc1f340f181de0014061846106da194c23e866b2d52164c07840ef800a03bc3698ca1000a03bc17b874701de030c23080050da6194c1888caa81df03bc65080ef01f719ac0618461046903be00280ef01c20e3c08187370cc2491c19a84090f72154a077c0c3000a03bc1c780e105023282077c0c3000a03bc07d846504fe328207dc19b04b503be3a4800501de02cc07d952b2a5a18a4226844502620fe438487b302a2341415540fb81f619ac3ec80c30ca6058c0b7818b8cfa05c61a28dfc82df062c46d4163800a11c407d8fe70e4635e433587d92f7503ee05980c3000a0384232847d02c619ac07d4163818623744738829111e482424a818708265dda077c0c304ae001407785a30d4a058a008c0ad1fce19743c0932f0ba6176431f85b30ff20042077c2bd2a5a03bc2db830882c71d2487e9739132a183c87b41139bd6183c6fe40ef857a54aca968675035a065431c86450b6e11142278131022603bcb2340fb8186194c00286830b1a05bc0b8812d01aa03ec0b1968b2dad06763ec8fd50e8235e20cdc0e10c42320a0cac1f30479060e2c98e3681d719742eb84d30ba5039e22e88c281870014a5b80c281a319b407840c3985a039c06880eb08ba001406186510cda060c92387810ee1030e002836d05ee1d1c06140eb8cda117407582608307) (q (ReplayFast.packedGroup 6 0x9407280430d062374414804b020d00ce00a802501ca03b4551803d15dd005600a866b004a039404580cd006630b2066c02501ca19ac06680150d52401406981470072038c06cc61101b1038e22080cc81a700cc6fd40cd802a009407280cd0116034cbdb40a3814630a2066c0150072540400a8487004a03943ac909f125a223c3818b0a814b58bc5fe81c7047d005600a80a50cd600940728033062e30b2052c02501ca02943358032814b2e8c0088b0a812737d41758c2e810f07c489e4041802200143d18aa9007a2c3200ac66b004a03941c7801502d6029200ac015028e19ac01280e5008203c40b98bb10ca20332020c14702a2007401280e502de024c473888f0082021a049c0710125021eb538086802b0094071808f0f460052071c02501da038a00ac015152d038e335802501ca038c335802501ca00cc0b040e382d600cc54840d9803a02ee23981b680f706440b8406b8c9e038a01ec16329d500960358025002204fc644807b0cd601ac650845d084600f4aa6408ba9861a6c413407b804a0364035c06b00f6022c10c8d788117022c0358c0881170094035807b0116096c3368019017603ac0278d7908ba1c0c211888d2a9a22cc1dc973881d7096c6be845d08462654aa640bb84b625bc6bc408b851e12246c8866d04b6038c6bc407b80d601ec012406b804a01ac008813f01d6022c10c80fd1b51022e0458653002204fc00c8bbb2f6e2e24bda8599124a2eac41480ba8117194c045866d002204fc052c0a5174503ae008813f0ca603ac07e864d1b7d03f6a618827242e53d2075d7b717122ee43f794ea80d701ac01280eb004a004409f97b7182a034e49680ad911e02b2035c06b0cda0094008813f0032042406980fd0216013c0198db12f6e186c2cc96ee821700cc6e04109803202340848dfd009e1d042778deb29e6186cb774109811a03f60e9955680d701ac01240e388ba1bda035c66d002204fc03580d301c6004409f97b7125622cc0f540e38cda00ca069c66d002202960198b8880d702346fd87410c9e185cbd0404f82021684027403b979e2f242ca82e8805319b405240258cd6038c3d1803b00520094069806b18c5034e33580870ca60a945e2402581c6034c01287a30076167c09240e3807600a407180fd167a096c2cf86110d0a239c447870318e903f62cf97b7125622cc34286111691038e01280c301a5009601d859f005203f43d180e3004903f6014803b01a6167c07e80050212009663e8c630c9e009463a41098b3e021cbdb864f12562d2c4598e3a81fb167c923876701c6096c63e80fd10720a9c5e340e3810e193c65940d381a619ac01d802901c6096c63c8651009631d2071c0870b9a07bc391858481a719ac01d80290db611ac46d921701a61b6c0258e9318e9012e23e8a0880831174bd1403b8cd600a455a8e93125a223c243803b0f462accaae8aba807700a43358ab51d2624ac45984db15861e9455f80c3150a18442df8684805300ec02095bd008200a40228007009656fc3d28a6b078a2bfa025c029008219b43d28e93125622cc26d8b190d5a011201dc0e3023e194c604810b02121e8c025859f00760496239837512f5047e025866d0912038c12d8a091af1042e02580e3051e167c244825b0cda0d24504811e82130424025859f2f7a038c01d80c30216194c3c09619164e3e9c1ba84731ded042602580e30076167cbde81090216193c5be410b8912096c336978f14122dd2084c28f000a122412d866d141248449238767025a096a071d5bd0095030eb0c800480972bb457b804b0f461d043a480e2809700ec3368e930e8224aca6288b303a6136c02595d901862a5a071c373218d030e00289751635012e3368e9312561d04a6281d3124a20a412597b50eca16342f1887b0a7a030c0028a8900962a42061c6610e6e161c06a810b0bfa2ab201dc03b2b7a1224061803916f2001412d866d1aee26045048c07250e5a92061c151003a01c446d921b2bd6010c244865106923f5471b86e90f26096c01c866d0f2a17bc0718a090185038e08d811d04b6254c0a295bf00e2236c90d95eb03962374414825b1ad2041c071842f0f0206bc3df85d91cde0422071c24b0ca219b403888db04e2247429f921b2bd6077446e88b904b627f46bd84b10b92031c0cc83970746017201dc151163a00e4336824b030a2a2c49b8aeb0086122400284711cd619441a48e371faa236c46e87950f321cf490d8271117257ac0f081dd0bde24742a08125100a15842b78727096a00d406a80e300762a8c2e4812115dd06160b0866d0f4a00cc57a416196121e94574415788d210ac0ab81610706188c4b588d082eb00445c441718c9e136c2d6860b25b5027604e909682df4a1c002416ba42200120b1c8290abd054e62386532c69041e601846525e903d660e89d51b9502be06a810701ea0ccc0a9404f815e151c027415d8ece0e642b24159800a2cea0aacb2d13aa2e820a8c01b006200120a6c00516ce549c59641318ed22c32027d57d0986128402786bb028104b660180fd1af5049e41485fc8243197cad54113a646523c133410f831a00da081cdcd10a237ea07ec60b117903ee0c68191185d033e0678c0281e31c7c5d140efaa0200e2076c011016603945c480190d220112075c01116650346081873708e2) (ReplayFast.packedGroup 6 0x16bc065400b8016007433480170e0622344598e3b08461174aa6802300725864381888710d623143a78059039a4b4a011c08f002e19ac0058703111a22cc8028043006a050c01c8215002a32cc03d8b1b002a005c01c848f001619ac211845d2a9a1c0c442921729a21ba444688b3200a222c407888710d61cf42cf8ddd14d202bc1be87971fb2061c01183a70d8615ac3b54043802e19ac0058703111a22cc802801d04ca38ea01ac0170016108c22e954911161fb444292170cda20cc0e5851f0072050c10a806729a21e4c01a8075009e01a46ea87810b3210cc02140758016005c22e866d0a3e25bc6ef8017007200d4080800b08461174aa48885242e19b4a6887932a9a1cec23d8067002a59ec08c95c31066072c34983f0806b002c00b842308ba552444292170cda53443c9954d0e76019c44688b308f659ec08c88330396147c4b78039002a1e8c00e80351602082c3c0926b1ba900d6ae1826f0d2600d41bc80b907e101a602781010cc61ea49cb883d018209aa033c0170cda002c211845d2a92223445990050a3e377400b803900ce0404005842308ba552444292170cda53443c9954d0e7622344599005002a11ecb3d81191066072c4b7866324a23884417951b107a16842c1852102d1019e005801708461174aa488850cda11ec44688b3200a147c4b780390cc6050c00a87a31bba092c245834b06f2044cb0d908f05da1ee443c8395219100d690b921b0cc65684af594f31cae04640e5873b0f26570c349814100d20792005c0bf001600d40a38017007211cc03380d3036e0072033c147002e033400e8d0b1922167cbde4035801602fc0a380e30f46007400b81e7002e00e40a18147006a00542cf848f056e19ac0bf88e1101e34fc03380af06f23f0a033c4630cd605fc46f882311c21fb446e88c50b3e1d5c06b875b0dc237ec39e864f1b9a28f4241841906fa0ebc71c807503aa073c03340e38016034e00b809f9a163732005c0bf028e002c04f80cf803a033623985af002e032e01c86631339027e00580bf002e184401c859f0d0a237c4118ced06a6061c191409d88e6005c01c861124b63f9c2bc859f21ed002e05f8147002e050c01c8215002a027c005801d00f73bb409c82050cc61ea4aa093971a0a546c2da84d51fb24acca5885830e661cb427085a8801702fc00b86110cd605fc46f88230016061c1a98cec8017005c01c86110b3e050c0a3898f056e3f640058fa70af20272005c611028e1d9c03d8d41001633ba04fc0bf002e00e410a8147242200542458143049e11cc15b953929fe58e42a481870d460e24375817d26da027c00e838b0f520de4a0f86cf08220b1c95f939702761dcc41e85230f72032a04fc14706f2027c634964b18b1027e308866b0912074c04f8eb9084a130205fc017007254045854035802e040c65040258afe5bea00bc025028e005ca898035004a051c06680ce806b005c01281472a26005c01a8025028e033c4c78007017e2d8c4fd8b8a817f005c01a80bf0c9e2ee2067c017004a00d43fd80070ef22e22066c98f08e613da061c43701862e82025c439168500d65d18017804a005c0b580cd009600d423e8015000a018c2cf80cf0ca21b6c71f8c86819f00540028063011638dc3ce82e3190103360258015000a018c127923d1911012e01a808b0cd200540028063065e012a063cc9f2db6030e5c98070806b005400280631941005e0b58025006a005c26084890ca2022c0a3950b0e2602ec4978db68177221444682712ce500d6012868d002f022c01488b9115a56fc1258669006a005c2cf87792dfe5adcb3f86830f261e643ca873d023a046c46d921b04e257ac49a81dd0bde104c43e808b0cd21a0c47087ed000a0b8c6ce8a11017636843c0804385ce1efa00bc035028e005400282f7091611bc12792bd0cca542c03c96290e265adcb3f873b02320cfc16282c70d6201f43218269002e50bc19c4035811600a445c88ad2b7e122412586690086167cb7f868306923f543cc8795144e372c46d811d02361cf490d82712bd607742f7887d011619a4002846f017609340d781210f023f9c06a85d90e4612b401a40bb89621e440ae80c68087005400284890b3e0d2408c82f70916022c334868311b6581c162824b1c6e486caf585ef10fa14f433280790d62005c1de4025811e0092019c48900320044307827105962da4442955c804b2a5c002802505c62bda012c38f002a0014237808b0cca10244c78b0b055a00943c081af0242396c7f385d901e64c9c397876106564cbc2d985b102761b7c15086b1059205249628acc804b00144c7969f08ba1c4cb6040158066009407280430e06221c41494c3002a0a12055c45d0155005601980392a02030c0198039002a009400e8aed017600542cf802501ca364432780bf1af1030e01980392a0200cc3088015004a0394576859f0d0a239c44787031af100ce00a803316f6022e00280110f45010e00a8d788067033401280ed002a00cc5938a8b0f1a2dd2019c02501da033402180c30065010e00a804315d900ce066808b0065033600a80cd02de2dea066c015019a05ac5bd40cd804a03b400a96a50e26169c3a4802501ca43f43ac87791af1010e00a88090085022e00a86190cd60094072859f0d0623744148779019d010e0a3866b002a)))) (q (q (ReplayFast.packedGroup 6 0x4c329866b001e013c3c0808d13d6530c30d882911ba1a0c2c6806924d613ba034c4651bde350c1658ed319e20354391813280cf209c09e404f80220efa004c0130012013c02c878108fa194c3358a0f2d52061c13640598ca611f434f866b001e01645238a990a522dba02cc7a30c1602f2027c00900260054245866b001e002c02a865d0f020164033801d03021ea42d7804f0fbd019e308805280b3003c3358013001201543d196190c222e841758a9080ab12ac01880530c2e2c3415f8d4080a72a4415f8b668013004c0078005011611c4307842f00a60024007808b0c1611f433582d51635014e002842f0116183c2388009002a0014217808b0c1e182c03c8653091619ac0058b0d012637b433092470b3e1eb4341966511b623741388829194646b40f8818705ae090405880f68027003c00580150026004400c8055009a1e0401e845d1666186c3818423110a014c02c97a724d62f3202cc00b0022054c599403d807a30c2026c00b103a013202ac00f0c220132009c0150916003c00580130116007400d86610f52010c2d787df0f02013e93596fb255e015c9cb81bf107a5022021c00b103a010a01ec01b165a185c30d80a3185d004e007800b0c222ccc007860f0c16002c002842f188a11c4004c65d0f023f9c204872f029604a43df80090c85003e00986530cd61a0446e8829235a061ca7594c311ce223c46d9217007a003c008804f1ca205ec5d287df174d013e00a801901a219ac329868111ce223c0088b9107f62d92009c013007a003c02c866b0032002c00a80550c5600e4241837d03fe1064032804f091e04d400690d50396019c22e87032a9a24fc442873b057256e443c40678ef616bc26687812df501960058c4680ab0164335800b00aa1a02009c00f028e019c336824b002a0cf4329846500261a040c9818911b62374032812680cf003c01e804d00461c0c442800b24364a0c610403d802a0cf400781470cd600f4124865308ca1a0446d88dd105217f48d6819303120194a6188e7111e00640688011002a019c05997a7174e0fec5b8406796860fec0ac4065a43605b202cc0110016005459080b309f22cda029c781242e5d7c3c98129002a0064335954d0e764f8c23e80d1091659ec4198119039651b492882c702761e2c3998785088e1ef4a46403d807a014c0078019002a0344335800b0f0251b4011845d0e06108caa68885111a1cec90b88b327c65d7c342879302520a0c5f1875117ee1b7c14b914a809f002c5e8403d80b2014c335800f0016005401e97a7186211f4033403d8016014c01e802308ba013c622403d801e00440058065007a2f2a033c00b189601ac618405980a6002c3658055815a239a029c00f009b0044021c00b166500e60058c20804b002c0218964802f07c42f8814e801f003c33580250016005c01c86530d02236c46e88e7242e20a444794c3009a549c1758053029a05ec5b240538f463944b0c8b94809b2a440bd8a8e80730094007801700a600e402c8055003a006c3c0926b00990156685805480b3002c60e804303410156335800b16560ab40a640538016576454180ab155100e63d180532c32002c01c80550185014e0058a832c3200e200bc00b000a022c02980170ca618c446d88dd242e20a472896190ef203d200bc0530116002c2cf868511b6239c90b888f002e09e2029c08b0cd6002caec868111b6239c90b888f1ca22a9c57d84652951003e029866b0016003c02c86530d02237441494c300ce1e340a640678ca619ac34088dd1052530c473888f15120fec548405980a60164007800b004611f4be188e7111e1c0caae8b24801f014c33580250016586401c800f00ce1a0446e882900d21e340aa4069807219ac005800f0d02239c44780171521019e0058039001e00f459640598016576401e8aa880a700940298015000a194c045863111ba20a48d6818711b60bdc238848b0cba586402c82eb0f021f1c2ec842f08121cbc2eb814b0b621efc32182470df639bc95480872c0e0b6c62e4059800a0054329808b0c6223744149619235a061c46d82f708e2122c32e87811fce10bc20485d90e5e175c0a585b10f7e190c12386fb1cde2c3c2d592a9010e581c1cd8ab080a7014c0028471004a19743c08fe7085e10242cf87230e5e1a140a588e10f7e1fb4385875a80a719ac00595d905162aa2021c4230fe500d6156800b154e0b6461140258cd6002c012808b0f46014c021803480a71e8c045800b0ca61a0446e8829298646b4a7581152a4e2dba01ac00b0ef600943358681006a19ac34088df1046022c0058b2d01f60d4c5ef403591ba20a40058130804b009422e8034808700f432783df2bb100f622e800b01be108c45f403588fa002ca4b95d920b25f0a012c023007a37ea011c00b1859005e23e845d092d002e00b80ef002e00e4012800b01b2008a005c00b002e050c01a8023808611f401197c311ce223caae80170016050c6938017131e00e2027c64f0c2e4c82012c023002e00e402780530016050c239925b0b3e32243f48781003a3f9c2d7802480a7013c029809d019d014e005801702862bca027c0170072010c908800b002e050c6df8c890c9e185c0298d268087005c0a1800b1b5100d630b8dbe8047002c00b814315ed002e00b80392a0211cc00b80230016) (q (ReplayFast.packedGroup 6 0x357a033c0051c0901960028cb080c700146474061800a329a02fc005175101760028df880b300146964055800a2e3a029c0051b5d01460028b9c809f001459c404d800a34e2025c00518e501160028d44808700145b04041800a337201ec005199100ee0028c60807300146794035800a30ca019c0051a0500c60028bbc805b119c831402b800a1672013c0051891008e0028d0880070014001401b800a2c7c007c007000a008c007801d0036044433a81f3022e0dd4b0890c68037008c007801d1322001423e8cb7000a009c24b8885242e486c339801b0056004c53a8dc31c46046c08e94f30e7a0f8c2028de0805719cc7714029812202a401485110a1a47c2014c5192d65009e0029642804b00147074023801e007435f800f003a009401480c529fe496c303951b033e01f401380228053178423787a903f203fc38680f304d50096007801d0d7e003c00e80c90049009e0fb807f0c0d008e33284090042139c0428027067e008c10440278cca0bdc204846f049e494c9498269005a0d5c18e4025800a58440058007001a4e94339801b107624ac3e840238eea1f0476e813a80370014a198d94801f542c0028dc3000e003c011801b02220adc0028027000a009422e866f02ce28e469c97a5243e221408e811b2436485c13895eb1cae53cc0ee87990f2a1cf42e89098803700140118007001e018c00d8027855a326a00dc0070046006a012c005158a00ac5824023800e1174007815f085e008c15b8025000a31cc1bc825918c1009623e834b0af9008e002800f02be19940038409131e169c0058cb705ee093c245962906f60c1419e8023000a092c23e845d0cde487c98684970236425c53a8d09110a108414c88791066553438c81dd00b9008e15a805103563f6200dc00508ba19c40b38de0801f001400780170132002a00cc0050131005e0028dc2802b00147114013800a3562008c0051bc1003e0028d950016001c0078375000a5844ab6400f800a11e490896110e92169c33787d1125a223c073800506ee340c2cb91b8801b001465b400b800a2c7a003cdff000b002c007878d001e002c329847d000a001c008808b001a39443ce892d1c6e223cbdf841b25a500360028007008a004400682a91601002e0078005000e022c00980151ca224ac49688b3111e01c47208005008a002c3568be0802b00140228007001a0aa401c4013801e0014022800700220034154808b0016576455386ad0f3a03e4555400f801e008c3298005008a001c00682a9011619a42cf82070d05003e0118653000a01140038011001a0aa40458afb0d5a120c3ce8183161100360068005008a003c3568005000e004c329808b0cd2005423e82d5000a001c0088013002a022c55c8227157d00560028007011600440638aba801f001402286ad002600340078005000e022cadf80110f1a182457f400f800a001c0458653005220a424495bf008a00540088013006201a46e595450b3e10c40c38fd506925dec122873b02320e1419f80770426005a006c005000e022c0088045002a002c0078bcb153a0034356847d03de00ea007c005008a1ab400a800b000a0114003808b2b7e003c0088013183e2a9c4bf865100e2164cb7f802911b602ecb5b967f086a1e643ca88b9243609c439e811d0236104caf581cb03ba17bc00b8187036a21340dd4017800a08fc0034013800a001c022800d0029003e60e800d80f2055a002c66b002e00340098019000a0054068801b08ce10fc0078da91b7e11f4012400f802e001400786111b81006e0028d26802f00140ba8013801a004c0028af6802700143c68da8801f0034335800f08fa086a007c0051b5100360058005182900262178016800b003c00a8009000a051c00880190cc2004c00d802700f601ac3c087df0b5e174c02b800d00c1009e0078009000a004c00d80190022002c0268b330f02186c032926b1869006e00a801901a2004400586110c160ab45958b990f0200ca009c015000a00640688011001219ac007800b007a194c2328013009e1e0400d87df24d6061c27781e88037194c0088ba71ba2350c4368cf08027004430880ed00950016004800f002611f40028035003a006c02c80258a961f7a00dc0130012003c002845d004a221490b975f0f262234459866b001600d400e801b0cc21e8c02187810b5e1f7c93585d3255e015c9a08607037e3f741db80270b52211408686831e36576201ac005001618441568b2b0f1a2a3a002c005011600d43c682ad160100d6156847d0cd6002c01a8aa72c321e9c5044013801219ac00780130ca6010402a878100be1e8c00e818124d6014c30d8d3b057e2c1a02fc6111722019c5484041801e002400984650ca619ac00a80050116010432e87812c3201d402f812f0bae061c12e87132a4501d603482eb014e031a034cafb2b7e2aea020c08b0c16002c6e7804100cf120c3ce859f1c6d004e0058aa9002600f659686110079004e00580050116182c13c8c2f125658644598071185500260078015002600240a380110032034403480750f0200cc03d97a700c100ce329847d0d3e006400885df01da00cc070820e8067194c23e869f04e2019c01940618ca611f434f8061169101ee329847d0d3e00445dd407580d2004c004806b88fa00440878a0e80d30054004801901a2) (ReplayFast.packedGroup 6 0xa603e802712de074c02280db1f45008e0048019042a051c005800300f601f4013801d015600844b781d300ba03747d1402180c20c7c032400f886a001a004c0090032000c023800a8013003400c81470042002410a854929fe00dc350925b01761ef43dc8fa71df200a2004c019042a051c010953929fe016492d866508e6093c00487a90002177c00787811fce122c2e987231df21d842bf930d015e00dc05490d108b24f543ae87bd07da42ac91f807320c100860a380090f52000400c85df042a00ac2d7800f0cba1e043ef80230ba6008402b85dd037e3f7403c837927ba5982015c04d07a6006410a8147038600ac3de87b92026405c371875d0f3e245c4299009042a070c73c83d3012e0de419e848b08e20bdcb1493d507da401c03a806d0585008e32e80228057006402682150386013a011c5af0f02227a004c019091219cc004801724362214530800680170854013802b00f900269308010800b028c00b40038012000c00580051f5200740078007004600cc01790b88067104c3d98435008e00c48608001110e2224013807d009a17b44148823139e275401680b101aa00f406080328047000c0058005000e008c2098435008e0de4443802700fa586441489d500fd008e0048022805f000c048802e8047000c0058091008e010c0188023009a021a017c0670061003e005808d0e92431c1ba96190b4e4c3487e4009800a07c421780092a5e090c11f8749011a01248634005808e003c0019533012200140e1802f0106491c3dc80708107003c00180910386001485140718086402a017c003001602440e18005003a009c80880310c1a12ac18f8070801f12340f8827b2a66000c0058091001e10bc0f880a50006007409c813703e200bc1698351217a416c2f590c0805f10bc0f88093005d00fe3068657031e16b4337824903a61224bd6936f039248dc41a88370f2a20a445c88230fd625842e4822d0bea029c360803f016602d43f2876c80ef32cca75806280eb070c04c40299dfa00a2023c047013e000c0238075242202dc01b8379217210cc3d995332182000400e85ed0bd2416c85e808303f6136203ac3eb0035011e02380bf0135011e02a809b028e496c0188037008e10cc85c8075012a3cec108846f0142025a03ac031006e026c0238433028e552c0194047806200dc04d814724b6011c03a80b91e7501d641f95291f3d011e246809b028e496c018804700ee008c0a380bd018a051ca99801d091a093c07983ef00ea05dc13d95371c55031699196bd06de103c1fb929c817b051c0828378808f20fc023939904f501de018809b028e496c05e846f00ee02e479c40bd8062026c0a3925b04223ce404a9451006502de00580bf006101dea0f883f2a510136026802680e71bc405e40678846005a026c18d00f900ae028814700e61e04015801d00ce11f411b843501b6221c0268829248e342c03b402b8f0219742d787df00424abc2e980570056051c98685a721a243dc83094d9043e0edc79f402b828e49ac2d4802b00be02da039c031002a001c0398625004d030e0c3802c80eb025479c8e31064a0ca418c93d51d21014602880750832014a060c2f72c4a1cdca1340bf8032003a05ec0e907ca4dea05dcf3b21a6087c82e40b9812a008a05ac4f3097900963098024816713ec01240b1884e3f5a017c48d005d02be17b88b4815b05947a9400f828e003a050c0032bc90086010857280f71aac98e405180f6014204fc0a10121025e001837680bf025c0124029805214ec012405580060242021c0370086017a028c051082a0152042c5390109019e029809f00cd02aeb0e9626815304ac87d404fa01600de01b8427084a014a01bc03908460102002c005009e00dc02a4085810a0092053c6591172063c30685ad061e216201ac0351096014a01ac45d08ca00d204ec0db139d026e001800a81333ff4002c005002d00be0bb821d005d021e04a8086810b021404d8099013a3e2a051c421004501f600c801680f71074211807a80ef01f4a9e8076808701542108042813b026c27f8f928137021404c851509fa3e3204cc5190a2e1342042c09b226a146c28291f880d311f440540598b5e16dc0e2404d80b202140348d0b0099024eac88242812300640054087a0163cec1e393f480e700440188419002d01be02181d300750126882809321b2056c024806f221613a49c490e72166341c4d4930920ce13cc29790f30f6a17ac87e909d25ce3b6ca3488a1221e444c93884b880df056c02489710126436403790f300e642cc16e86e7010e149429090fd21ce1adc94884f111ee419c93882a3256e3ec2043c15b076901ce38382ce80df024c86c815b00e6012408c809105ba341c05a89a92166205c833821509e6522c0379105010e0002048c6e502b6026487e809d213a1ae488285030121027604990d902b601cc0248d07135251a49f39067220a13cc889973721cd02660ad8099213a232c3a9910e813313fc37286b9012302443874093809208e447740918d7201cc02486e511ea4b1c882905720ce08cc0bc9339109242ca047cfa708e63ee492d4005800a5852046c0052c21022e0029346810f00140914085800a2dca03fc0051c3101f60028c2680f700146d14077800a376a03ac0051ba501c60028e1c80d700147014069800a))) (q (ReplayFast.packedGroup 4 0x221490d800f003a3b54018801104e210bc00290d2801f0004018814708f6002402a801b004e556c03f847b08ba125c4438829028e015400d802729d6002e00a96190fbe030c009400980aa005a000c1470012002c00e800112de01f2000c01900a6051c0058009003a0004a7f8027009a5eb4244803f106a4dbc03588290cb21e04016805d248e0112005c0070002003c00194ff0032002a007c019001e10d44448823110e20a4000814700120074a7f8027009a01dc01280210f023b32007c21500a2108c00180628003000400c8036800300044118889001d000601481870032051c004801d000208ac11881d30bda179c031806108ba01a2000c147001200740c38025042a00a404a802b000201bc1174001812a022410f81470012007430682150052008c00c847324b654e4000930702f24c3c3c08fe700b6007c0408761005e433c86d90910bd2179401c8041074201a2017d53924b61994239824f028e1ef41f683f3010a4d3c01d808f015a470472f400181761ecc3de87b9000100ae0a38009003a061c01282150052022c106905d045e1ecc3de87b90c1a0006000906520d21b8c3ae802a804b017c012823080571ad497895a48053011c011c019042a070c03e8027028e002400e800b000601ec011961927ba00a4030809d0095) (q (ReplayFast.packedGroup 1 0x4018814700aa006c02a8035004e0014001847d2ab601fc24b88871052051c00b801129d60ab4005801c800b00340a38055000211ec004845d092e) (ReplayFast.packedGroup 0 0x9b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38079 : (runProg 6 (evenMask 217) (s38079,get4 s38079 0) p38079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h63 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have good : Claims4 f s38079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z7176 u24 24),(R u1 Z3 1)⟩,⟨Z555,Z4385,(R Z7800 u108 108),Z555⟩,⟨Z1403,Z5103,Z1403,Z1403⟩,⟨(R Z2236 u108 108),(R Z5732 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u65 Z128 65),Z3596,(R Z7332 u24 24),(R u65 Z128 65)⟩,⟨(R Z774 u80 80),(R Z4655 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),Z5235,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6194,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z288,Z3829,(R (R Z7466 u16 16) u80 80),Z288⟩,⟨(R u93 Z1088 93),(R (R Z4841 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1825,(R Z5384 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z6574 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4142,Z7600,(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),(R Z4974 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1971,(R (R Z5543 u39 39) u103 103),Z1971,Z1971⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6839,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,Z7206,(R u65 Z25 65)⟩,⟨Z575,Z4443,Z575,Z575⟩,⟨Z1424,(R (R Z5130 u39 39) u103 103),Z1424,Z1424⟩,⟨(R Z2267 u60 60),(R (R Z5817 u39 39) u103 103),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z165,Z3644,(R (R Z7409 u16 16) u80 80),Z165⟩,⟨Z906,Z4753,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6286,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3880,Z7495,Z314⟩,⟨Z1131,Z4904,Z1131,Z1131⟩,⟨Z1848,(R Z5432 u96 96),Z1848,Z1848⟩,⟨(R Z2731 u125 125),(R Z6736 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z488,Z4198,(R Z7638 u24 24),Z488⟩,⟨Z1325,(R Z5003 u96 96),Z1325,Z1325⟩,⟨Z2069,Z5591,Z2069,Z2069⟩,⟨(R u124 Z3028 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7238,(R u1 Z43 1)⟩,⟨(R Z615 u108 108),(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1477 29),Z5159,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6014,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z194,Z3718,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z194⟩,⟨Z960,(R (R Z4776 u39 39) u103 103),Z960,Z960⟩,⟨Z1737,(R Z5314 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4004,Z7525,(R Z350 u103 103)⟩,⟨Z1167,Z4925,Z1167,Z1167⟩,⟨(R u45 Z1880 45),(R Z5457 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z507,(R Z4234 u112 112),(R (R Z7669 u24 24) u108 108),Z507⟩,⟨Z1350,(R Z5042 u112 112),Z1350,Z1350⟩,⟨Z2151,(R (R Z5626 u39 39) u103 103),Z2151,Z2151⟩,⟨(R u128 (R u126 Z3195 126) 128),(R Z6974 u24 24),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R (R Z7299 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z696,(R (R Z4592 u39 39) u103 103),Z696,Z696⟩,⟨(R u29 Z1503 29),(R (R Z5203 u84 84) u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6110 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z264,Z3761,(R (R Z7445 u16 16) u80 80),Z264⟩,⟨Z1003,(R (R Z4805 u39 39) u103 103),Z1003,Z1003⟩,⟨(R Z1791 u39 39),(R Z5354 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z391,(R (R Z4092 u39 39) u103 103),(R Z7570 u24 24),Z391⟩,⟨Z1195,(R (R Z4947 u84 84) u112 112),Z1195,Z1195⟩,⟨Z1945,(R (R Z5513 u39 39) u103 103),Z1945,Z1945⟩,⟨(R u113 Z2928 113),Z6812,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,(R (R Z4296 u84 84) u112 112),Z7727,Z530⟩,⟨Z1375,(R Z5079 u84 84),Z1375,Z1375⟩,⟨Z2191,(R (R (R Z5682 u39 39) u103 103) u112 112),Z2191,Z2191⟩,⟨Z3324,(R (R Z7074 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R (R (R Z7190 u16 16) u24 24) u80 80),(R u1 Z9 1)⟩,⟨Z559,Z4394,Z559,Z559⟩,⟨Z1408,(R (R Z5107 u39 39) u103 103),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z5755,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z141,Z3616,(R Z7346 u108 108),Z141⟩,⟨(R u49 (R u1 Z849 1) 49),Z4736,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5239 u39 39) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),Z6222,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3843,(R (R (R Z7472 u16 16) u80 80) u108 108),Z292⟩,⟨Z1102,(R Z4850 u96 96),Z1102,Z1102⟩,⟨Z1829,(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),Z1829,Z1829⟩,⟨Z2626,Z6606,Z2626,Z2626⟩⟩,⟨⟨Z465,Z4156,(R Z7612 u108 108),Z465⟩,⟨(R u93 Z1292 93),(R (R Z4983 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R (R Z5551 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u124 Z2988 124),Z6848,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,Z7213,(R u65 Z29 65)⟩,⟨Z585,(R Z4470 u96 96),Z585,Z585⟩,⟨(R Z1437 u60 60),(R Z5138 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2299 45),Z5954,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z174,Z3651,(R (R Z7414 u16 16) u80 80),Z174⟩,⟨Z927,(R Z4757 u96 96),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5269 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3884,(R (R Z7505 u24 24) u108 108),(R Z325 u39 39)⟩,⟨Z1135,Z4908,Z1135,Z1135⟩,⟨Z1856,Z5436,Z1856,Z1856⟩,⟨(R u56 Z2747 56),Z6753,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z495,Z4208,(R Z7644 u24 24),Z495⟩,⟨Z1329,(R (R Z5007 u96 96) u112 112),Z1329,Z1329⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z5600 u39 39) u96 96) u103 103),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3035 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7244,(R u65 Z63 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4528 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R (R (R Z5167 u39 39) u103 103) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z221 65)⟩,⟨Z981,(R Z4785 u84 84),Z981,Z981⟩,⟨Z1753,(R (R Z5322 u84 84) u112 112),Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z6358,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z354,(R (R Z4020 u39 39) u103 103),Z7536,Z354⟩,⟨(R Z1172 u24 24),(R (R Z4929 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z5465 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6793,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z511,(R Z4264 u84 84),(R Z7685 u24 24),Z511⟩,⟨Z1355,Z5061,Z1355,Z1355⟩,⟨Z2158,(R Z5653 u96 96),Z2158,Z2158⟩,⟨(R u63 Z3229 63),(R Z6994 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R (R Z7304 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z720 u80 80),(R (R Z4621 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5211 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6130,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z269,Z3765,(R (R Z7451 u16 16) u80 80),Z269⟩,⟨(R Z1010 u24 24),(R Z4815 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1812 u103 103),(R (R Z5363 u84 84) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z6498,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4100,(R Z7576 u24 24),(R Z401 u80 80)⟩,⟨Z1199,Z4956,Z1199,Z1199⟩,⟨Z1950,(R Z5521 u96 96),Z1950,Z1950⟩,⟨Z2966,(R Z6820 u24 24),Z2966,Z2966⟩⟩,⟨⟨Z539,Z4319,(R Z7734 u108 108),Z539⟩,⟨Z1383,(R (R Z5083 u84 84) u112 112),Z1383,Z1383⟩,⟨Z2197,(R Z5708 u96 96),Z2197,Z2197⟩,⟨Z3328,(R (R Z7078 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3399,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u1 Z16 1)⟩,⟨Z563,Z4421,Z563,Z563⟩,⟨Z1412,Z5117,Z1412,Z1412⟩,⟨Z2249,(R Z5769 u112 112),Z2249,Z2249⟩⟩,⟨⟨Z149,Z3620,(R (R Z7400 u16 16) u80 80),Z149⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4740 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5247 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2497 49),Z6242,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z296,Z3854,(R (R Z7481 u16 16) u80 80),Z296⟩,⟨(R Z1118 u24 24),(R (R Z4860 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1833,Z5419,Z1833,Z1833⟩,⟨(R u124 Z2662 124),(R Z6642 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z475,Z4162,(R Z7616 u108 108),Z475⟩,⟨Z1309,(R Z4991 u96 96),Z1309,Z1309⟩,⟨Z2043,(R (R Z5559 u39 39) u103 103),Z2043,Z2043⟩,⟨Z2992,Z6857,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z7218,Z35⟩,⟨(R Z591 u16 16),(R (R Z4483 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1455 124),(R Z5142 u96 96),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2305 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z182,Z3675,(R (R Z7418 u16 16) u80 80),Z182⟩,⟨(R Z931 u84 84),(R Z4768 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1729,(R Z5280 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2521 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z331,Z3980,Z7513,Z331⟩,⟨Z1142,Z4912,Z1142,Z1142⟩,⟨(R Z1865 u108 108),Z5445,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2770,Z6762,Z2770,Z2770⟩⟩,⟨⟨Z499,Z4219,(R Z7654 u24 24),Z499⟩,⟨Z1341,(R (R Z5021 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2115 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z6942 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R Z7265 u108 108),(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4558 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5193 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6062,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R (R Z7436 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z986 u84 84),(R Z4790 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,(R Z5334 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z6378,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4052,(R Z7550 u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1180,(R Z4937 u84 84),Z1180,Z1180⟩,⟨Z1927,Z5475,Z1927,Z1927⟩,⟨(R u56 Z2846 56),(R Z6799 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z518,(R Z4274 u84 84),Z7702,Z518⟩,⟨Z1359,(R (R Z5065 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2182,(R Z5657 u96 96),Z2182,Z2182⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7038 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7310,(R u1 Z104 1)⟩,⟨Z741,(R (R Z4627 u39 39) u103 103),Z741,Z741⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5216,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z277,Z3774,(R (R Z7456 u16 16) u80 80),Z277⟩,⟨(R u29 Z1050 29),Z4820,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1817 u103 103),(R (R Z5367 u84 84) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z6522,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4126 u84 84),(R Z7581 u108 108),(R Z405 u80 80)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z4960,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z1960,Z5526,Z1960,Z1960⟩,⟨(R Z2970 u60 60),(R Z6826 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z544,(R (R Z4340 u39 39) u103 103),(R Z7748 u108 108),Z544⟩,⟨Z1391,(R Z5091 u96 96),Z1391,Z1391⟩,⟨Z2209,(R (R Z5712 u96 96) u112 112),Z2209,Z2209⟩,⟨Z3339,Z7096,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R (R Z7200 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z568,Z4435,Z568,Z568⟩,⟨Z1416,Z5121,Z1416,Z1416⟩,⟨Z2257,(R (R (R Z5791 u39 39) u103 103) u112 112),Z2257,Z2257⟩⟩,⟨⟨Z160,Z3637,(R (R (R Z7404 u16 16) u80 80) u108 108),Z160⟩,⟨Z897,Z4744,Z897,Z897⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5252,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6266 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3861,(R Z7489 u24 24),Z300⟩,⟨Z1124,Z4869,Z1124,Z1124⟩,⟨Z1837,Z5424,Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z6694,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z479,Z4168,(R Z7634 u24 24),Z479⟩,⟨Z1318,Z4995,Z1318,Z1318⟩,⟨(R u56 Z2047 56),(R Z5567 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 Z3016 63),Z6871,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,Z7225,(R u1 Z39 1)⟩,⟨Z605,(R Z4493 u112 112),Z605,Z605⟩,⟨(R u29 Z1470 29),Z5151,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z5990,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3708,(R (R (R Z7423 u16 16) u24 24) u80 80),(R Z190 u84 84)⟩,⟨Z936,Z4772,Z936,Z936⟩,⟨Z1733,Z5292,Z1733,Z1733⟩,⟨(R u49 Z2526 49),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3994,Z7519,Z343⟩,⟨Z1146,(R Z4916 u112 112),Z1146,Z1146⟩,⟨(R Z1869 u108 108),(R Z5449 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2783 u120 120),(R (R (R Z6781 u16 16) u24 24) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z503,Z4227,(R Z7663 u24 24),Z503⟩,⟨Z1345,(R (R Z5029 u39 39) u103 103),Z1345,Z1345⟩,⟨Z2136,Z5618,Z2136,Z2136⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6955,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R (R Z7294 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z692 u16 16),Z4568,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5197 u84 84) u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2338 45),Z6090,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z255,Z3756,(R (R Z7440 u16 16) u80 80),Z255⟩,⟨Z993,Z4800,Z993,Z993⟩,⟨Z1765,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6406,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z382,(R Z4080 u96 96),Z7564,Z382⟩,⟨Z1184,(R Z4943 u84 84),Z1184,Z1184⟩,⟨Z1936,(R (R (R Z5483 u39 39) u103 103) u112 112),Z1936,Z1936⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6807,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z522,(R Z4286 u84 84),(R Z7715 u108 108),Z522⟩,⟨Z1368,(R Z5073 u84 84),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z5673,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R (R Z7069 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R Z7320 u24 24),(R u65 Z118 65)⟩,⟨Z768,(R (R (R Z4631 u39 39) u103 103) u112 112),Z768,Z768⟩,⟨(R u29 Z1555 29),Z5226,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2440,(R (R Z6174 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z284,Z3799,(R (R Z7462 u16 16) u80 80),Z284⟩,⟨(R u93 Z1076 93),Z4831,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R Z5375 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4133,Z7585,(R u65 Z434 65)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z4970,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z1966,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1966,Z1966⟩,⟨(R u126 Z2978 126),(R Z6832 u108 108),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z548,Z4370,Z7770,Z548⟩,⟨Z1395,Z5095,Z1395,Z1395⟩,⟨Z2229,(R (R Z5720 u96 96) u112 112),Z2229,Z2229⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7186,(R u1 Z4 1)⟩,⟨Z556,Z4386,(R Z7830 u108 108),Z556⟩,⟨Z1404,(R Z5104 u96 96),Z1404,Z1404⟩,⟨(R Z2237 u108 108),(R (R Z5733 u96 96) u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u65 Z129 65),Z3613,(R Z7335 u24 24),(R u65 Z129 65)⟩,⟨Z776,Z4733,Z776,Z776⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5236 u96 96),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6206 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3830,(R (R (R Z7468 u16 16) u80 80) u108 108),Z289⟩,⟨Z1091,Z4842,Z1091,Z1091⟩,⟨Z1826,(R (R Z5385 u84 84) u112 112),Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4146 u96 96),Z7601,(R u65 Z452 65)⟩,⟨(R u93 Z1281 93),(R Z4980 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5544,Z1972,Z1972⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6840,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3434,(R Z7208 u108 108),(R u65 Z26 65)⟩,⟨Z579,Z4444,Z579,Z579⟩,⟨Z1425,Z5131,Z1425,Z1425⟩,⟨(R Z2268 u60 60),(R (R (R Z5818 u39 39) u103 103) u112 112),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z166,Z3645,(R (R (R Z7411 u16 16) u24 24) u80 80),Z166⟩,⟨Z907,Z4754,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5261 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3881,Z7498,(R Z322 u39 39)⟩,⟨Z1132,(R Z4905 u84 84),Z1132,Z1132⟩,⟨Z1850,Z5433,Z1850,Z1850⟩,⟨Z2734,(R (R Z6749 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z489,Z4200,(R Z7640 u24 24),Z489⟩,⟨Z1326,(R (R (R Z5004 u39 39) u96 96) u103 103),Z1326,Z1326⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5593 u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3029 124),(R (R Z6917 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z7239,(R u1 Z44 1)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4524 u39 39) u96 96) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5160 u112 112),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z6018,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u1 Z195 1)⟩,⟨Z962,Z4777,Z962,Z962⟩,⟨Z1749,(R Z5318 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2531 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4016,Z7529,(R Z351 u103 103)⟩,⟨(R Z1169 u24 24),(R Z4926 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1894 u39 39),(R Z5458 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6787 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z508,(R Z4235 u112 112),(R (R Z7670 u24 24) u108 108),Z508⟩,⟨Z1352,(R Z5057 u84 84),Z1352,Z1352⟩,⟨Z2152,(R (R (R Z5627 u39 39) u103 103) u112 112),Z2152,Z2152⟩,⟨(R u128 (R u126 Z3198 126) 128),(R (R Z6975 u24 24) u108 108),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z91 1)⟩,⟨Z714,Z4595,Z714,Z714⟩,⟨(R u29 Z1505 29),Z5208,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6114,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z265,Z3762,(R (R (R Z7446 u16 16) u80 80) u108 108),Z265⟩,⟨Z1004,Z4806,Z1004,Z1004⟩,⟨Z1799,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R Z6458 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z392,Z4093,(R (R Z7571 u24 24) u108 108),Z392⟩,⟨Z1196,Z4953,Z1196,Z1196⟩,⟨Z1946,Z5514,Z1946,Z1946⟩,⟨(R u113 Z2939 113),Z6815,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4314,Z7728,Z531⟩,⟨Z1376,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1376,Z1376⟩,⟨Z2193,Z5687,Z2193,Z2193⟩,⟨Z3325,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R (R Z7191 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z560,Z4397,Z560,Z560⟩,⟨Z1409,Z5108,Z1409,Z1409⟩,⟨Z2243,(R Z5756 u112 112),Z2243,Z2243⟩⟩,⟨⟨Z146,Z3617,Z7351,Z146⟩,⟨(R u49 (R u1 Z850 1) 49),Z4737,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5240,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z6226,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z293,Z3847,(R (R Z7475 u16 16) u80 80),Z293⟩,⟨Z1114,(R (R (R Z4851 u39 39) u96 96) u103 103),Z1114,Z1114⟩,⟨Z1830,(R Z5397 u84 84),Z1830,Z1830⟩,⟨Z2628,(R Z6630 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z466,(R (R Z4158 u39 39) u103 103),(R Z7613 u108 108),Z466⟩,⟨(R u93 Z1293 93),Z4984,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z5552,Z1976,Z1976⟩,⟨(R u126 Z2989 126),(R Z6849 u108 108),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R Z7215 u24 24),(R u65 Z31 65)⟩,⟨(R Z586 u16 16),Z4478,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1442,(R Z5139 u96 96),Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z5958,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z176,Z3663,(R (R Z7415 u16 16) u80 80),Z176⟩,⟨Z928,Z4759,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5277 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3885,(R Z7506 u24 24),(R Z326 u39 39)⟩,⟨Z1137,Z4909,Z1137,Z1137⟩,⟨Z1857,Z5437,Z1857,Z1857⟩,⟨(R u56 Z2750 56),Z6754,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z496,(R Z4210 u96 96),(R (R Z7645 u24 24) u108 108),Z496⟩,⟨Z1330,(R (R Z5013 u39 39) u103 103),Z1330,Z1330⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5601 u96 96),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3051 u127 127),(R (R Z6935 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,Z7245,(R u65 Z64 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4529 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5172,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6046,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u65 Z226 65)⟩,⟨(R Z983 u84 84),(R Z4786 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1755,(R Z5328 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6362,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z357,Z4024,(R Z7546 u108 108),Z357⟩,⟨(R Z1173 u24 24),Z4930,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1920 u103 103),Z5467,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6794 u24 24),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z512,(R Z4266 u84 84),(R Z7690 u108 108),Z512⟩,⟨Z1356,(R Z5062 u96 96),Z1356,Z1356⟩,⟨Z2159,(R Z5654 u96 96),Z2159,Z2159⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7009 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R (R Z7305 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z721 u80 80),(R (R Z4622 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5213,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6134,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z270,Z3767,(R (R Z7453 u16 16) u80 80),Z270⟩,⟨(R Z1015 u24 24),Z4817,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1813 u103 103),(R (R Z5364 u84 84) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6506 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z402,(R Z4104 u112 112),Z7578,Z402⟩,⟨Z1200,Z4957,Z1200,Z1200⟩,⟨Z1951,Z5523,Z1951,Z1951⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z6821 u24 24),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z541,Z4322,Z7735,Z541⟩,⟨Z1388,Z5088,Z1388,Z1388⟩,⟨Z2198,(R (R (R Z5709 u39 39) u96 96) u103 103),Z2198,Z2198⟩,⟨Z3333,(R (R Z7080 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3408,(R (R Z7196 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z564,Z4422,Z564,Z564⟩,⟨Z1413,Z5118,Z1413,Z1413⟩,⟨Z2251,(R Z5774 u112 112),Z2251,Z2251⟩⟩,⟨⟨Z153,Z3632,(R (R Z7401 u16 16) u80 80),Z153⟩,⟨(R u113 (R u65 Z876 65) 113),Z4741,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5248,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2502 49),Z6250,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z297,Z3855,(R (R Z7483 u16 16) u80 80),Z297⟩,⟨(R Z1119 u24 24),Z4861,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,(R Z5420 u96 96),Z1834,Z1834⟩,⟨(R u124 Z2668 124),(R Z6646 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z476,Z4163,Z7620,Z476⟩,⟨Z1315,Z4992,Z1315,Z1315⟩,⟨(R u56 Z2044 56),(R (R Z5560 u39 39) u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2999,(R Z6863 u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R Z7220 u108 108),(R u1 Z36 1)⟩,⟨Z593,(R (R Z4484 u39 39) u103 103),Z593,Z593⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5143 u96 96) u112 112),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 Z2306 45),Z5974,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,Z3677,(R (R Z7419 u16 16) u80 80),Z185⟩,⟨(R Z932 u84 84),Z4769,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1730,(R (R Z5285 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u49 Z2523 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3983,(R Z7515 u108 108),Z332⟩,⟨Z1143,(R (R Z4913 u39 39) u103 103),Z1143,Z1143⟩,⟨(R Z1866 u108 108),(R (R Z5446 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2777 126),(R Z6767 u24 24),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z500,(R (R Z4222 u39 39) u103 103),(R Z7658 u24 24),Z500⟩,⟨Z1342,Z5022,Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z5610,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z6943 u16 16) u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7288,(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4560 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5194 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R Z6074 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3735,(R (R (R Z7437 u16 16) u80 80) u108 108),Z244⟩,⟨Z988,(R (R (R Z4791 u39 39) u84 84) u103 103),Z988,Z988⟩,⟨Z1761,(R (R Z5335 u84 84) u112 112),Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4058 u84 84),Z7554,(R (R Z377 u16 16) u24 24)⟩,⟨Z1181,(R Z4940 u84 84),Z1181,Z1181⟩,⟨Z1928,(R Z5476 u112 112),Z1928,Z1928⟩,⟨(R u56 Z2852 56),Z6800,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z519,(R Z4275 u84 84),Z7708,Z519⟩,⟨Z1360,Z5066,Z1360,Z1360⟩,⟨(R Z2183 u108 108),(R (R Z5658 u96 96) u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7051,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7313 u108 108),(R u65 Z115 65)⟩,⟨(R Z747 u16 16),(R (R Z4628 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5217 u112 112),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6158,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z281,Z3783,(R (R Z7457 u16 16) u80 80),Z281⟩,⟨(R u29 Z1051 29),(R Z4827 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1818,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6526,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,(R Z4128 u84 84),Z7582,Z406⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4961 u112 112),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1961,(R Z5527 u112 112),Z1961,Z1961⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z6827 u24 24),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z545,Z4343,(R Z7749 u108 108),Z545⟩,⟨Z1392,Z5092,Z1392,Z1392⟩,⟨Z2210,(R (R (R Z5717 u39 39) u96 96) u103 103),Z2210,Z2210⟩,⟨Z3351,(R Z7110 u24 24),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,Z7202,(R u65 Z22 65)⟩,⟨Z569,(R (R Z4437 u39 39) u103 103),Z569,Z569⟩,⟨Z1418,(R Z5122 u112 112),Z1418,Z1418⟩,⟨Z2260,Z5796,Z2260,Z2260⟩⟩,⟨⟨Z161,Z3639,(R (R Z7405 u16 16) u80 80),Z161⟩,⟨Z900,Z4745,Z900,Z900⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5253 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6270,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z302,Z3866,Z7490,Z302⟩,⟨Z1125,(R (R Z4876 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1838,Z5425,Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z481,(R Z4190 u84 84),(R Z7635 u24 24),Z481⟩,⟨Z1321,Z4996,Z1321,Z1321⟩,⟨Z2048,(R Z5572 u112 112),Z2048,Z2048⟩,⟨(R u63 Z3017 63),Z6881,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z7227 u24 24),(R u1 Z40 1)⟩,⟨(R Z612 u80 80),(R Z4495 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5152 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z5994,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3710,(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z191 u84 84)⟩,⟨Z941,(R Z4773 u96 96),Z941,Z941⟩,⟨Z1734,(R Z5293 u112 112),Z1734,Z1734⟩,⟨(R u49 Z2527 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z347,Z3996,Z7520,Z347⟩,⟨Z1147,Z4922,Z1147,Z1147⟩,⟨(R Z1870 u108 108),(R Z5454 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,(R (R Z6782 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z504,Z4228,(R Z7664 u24 24),Z504⟩,⟨Z1347,(R (R Z5030 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2139,Z5619,Z2139,Z2139⟩,⟨(R u124 Z3093 124),Z6960,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z87,Z3527,(R (R (R Z7295 u16 16) u24 24) u80 80),Z87⟩,⟨(R Z693 u16 16),(R (R Z4589 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,(R Z5198 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6094,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z261,Z3758,(R (R Z7441 u16 16) u80 80),Z261⟩,⟨Z997,Z4801,Z997,Z997⟩,⟨(R Z1787 u39 39),(R Z5346 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),Z6410,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,Z4087,(R Z7567 u24 24),Z385⟩,⟨Z1186,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1186,Z1186⟩,⟨Z1937,Z5488,Z1937,Z1937⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6808,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z524,(R Z4288 u84 84),(R Z7716 u108 108),Z524⟩,⟨Z1369,(R Z5074 u84 84),Z1369,Z1369⟩,⟨Z2187,(R Z5675 u112 112),Z2187,Z2187⟩,⟨Z3320,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,Z7321,(R u65 Z125 65)⟩,⟨(R Z771 u80 80),(R (R (R Z4632 u39 39) u103 103) u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2446,Z6178,Z2446,Z2446⟩⟩,⟨⟨Z285,Z3800,(R (R Z7463 u16 16) u80 80),Z285⟩,⟨(R u93 Z1077 93),(R Z4838 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z5376 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4134,Z7586,(R u65 Z440 65)⟩,⟨Z1254,(R (R Z4971 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1967,(R Z5535 u96 96),Z1967,Z1967⟩,⟨(R u126 Z2979 126),Z6833,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z550,Z4374,(R Z7776 u108 108),Z550⟩,⟨Z1396,Z5096,Z1396,Z1396⟩,⟨Z2230,(R (R (R Z5725 u39 39) u96 96) u103 103),Z2230,Z2230⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R (R Z7188 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z557,(R (R Z4390 u39 39) u103 103),Z7849,Z557⟩,⟨Z1406,Z5105,Z1406,Z1406⟩,⟨(R Z2238 u108 108),(R (R Z5738 u96 96) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3614,(R (R Z7336 u24 24) u108 108),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4734,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5237,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6210,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3841,(R (R (R Z7470 u16 16) u80 80) u108 108),Z290⟩,⟨Z1095,(R Z4844 u112 112),Z1095,Z1095⟩,⟨Z1827,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,(R Z4147 u96 96),Z7602,Z455⟩,⟨(R u93 Z1286 93),Z4981,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z5545,Z1973,Z1973⟩,⟨(R u124 Z2986 124),(R Z6841 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,Z7209,(R u65 Z27 65)⟩,⟨Z580,Z4448,Z580,Z580⟩,⟨Z1427,Z5132,Z1427,Z1427⟩,⟨(R u45 Z2297 45),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z167,Z3647,(R (R Z7412 u16 16) u80 80),Z167⟩,⟨Z908,Z4755,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5262 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3882,(R Z7501 u24 24),(R Z323 u39 39)⟩,⟨Z1133,Z4906,Z1133,Z1133⟩,⟨Z1851,Z5434,Z1851,Z1851⟩,⟨Z2744,Z6751,Z2744,Z2744⟩⟩,⟨⟨Z491,Z4203,(R Z7641 u24 24),Z491⟩,⟨Z1327,(R Z5005 u96 96),Z1327,Z1327⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5598 u96 96),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3033 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R Z7241 u108 108),(R u1 Z45 1)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z4525 u96 96),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6022,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u1 Z206 1)⟩,⟨Z979,(R Z4779 u112 112),Z979,Z979⟩,⟨Z1750,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4018 u39 39) u103 103),(R Z7532 u108 108),(R Z352 u103 103)⟩,⟨(R Z1170 u24 24),Z4927,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5459 u96 96) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6790 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z509,(R Z4258 u84 84),(R (R Z7671 u24 24) u108 108),Z509⟩,⟨Z1353,Z5058,Z1353,Z1353⟩,⟨Z2156,(R Z5633 u112 112),Z2156,Z2156⟩,⟨(R u128 (R u126 Z3199 126) 128),Z6988,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3534,(R (R Z7301 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z718 u80 80),Z4596,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z5209,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6122 u24 24),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z266,Z3763,(R (R Z7447 u16 16) u80 80),Z266⟩,⟨Z1005,Z4813,Z1005,Z1005⟩,⟨Z1800,(R Z5357 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R (R Z6466 u24 24) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z395,Z4096,(R Z7572 u24 24),Z395⟩,⟨Z1197,Z4954,Z1197,Z1197⟩,⟨Z1947,Z5515,Z1947,Z1947⟩,⟨(R Z2942 u125 125),(R Z6818 u24 24),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z536,Z4317,Z7730,Z536⟩,⟨Z1380,(R Z5081 u84 84),Z1380,Z1380⟩,⟨Z2194,(R Z5688 u112 112),Z2194,Z2194⟩,⟨Z3326,(R (R Z7076 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3393,(R (R Z7193 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z561,(R Z4401 u112 112),Z561,Z561⟩,⟨Z1410,Z5109,Z1410,Z1410⟩,⟨Z2246,(R (R Z5762 u39 39) u103 103),Z2246,Z2246⟩⟩,⟨⟨Z147,Z3618,(R (R Z7398 u16 16) u80 80),Z147⟩,⟨(R u113 (R u65 Z866 65) 113),Z4738,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5241,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z294,Z3848,(R (R Z7477 u16 16) u80 80),Z294⟩,⟨(R Z1116 u24 24),(R Z4852 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,(R (R Z5398 u84 84) u112 112),Z1831,Z1831⟩,⟨(R u56 Z2647 56),(R Z6637 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z471,(R (R Z4159 u39 39) u103 103),(R Z7614 u108 108),Z471⟩,⟨Z1304,Z4985,Z1304,Z1304⟩,⟨Z2030,Z5553,Z2030,Z2030⟩,⟨(R u126 Z2990 126),Z6850,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z7216,(R u65 Z32 65)⟩,⟨(R Z587 u16 16),Z4479,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1443 124),(R (R (R Z5140 u39 39) u96 96) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2302 45),Z5962,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z178,Z3672,(R (R (R Z7416 u16 16) u80 80) u108 108),Z178⟩,⟨Z929,(R (R Z4760 u39 39) u103 103),Z929,Z929⟩,⟨Z1712,Z5278,Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3886,(R Z7510 u24 24),Z328⟩,⟨Z1139,(R Z4910 u96 96),Z1139,Z1139⟩,⟨Z1860,(R Z5438 u112 112),Z1860,Z1860⟩,⟨(R u126 Z2768 126),(R Z6757 u108 108),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z497,Z4215,(R Z7646 u24 24),Z497⟩,⟨Z1335,Z5014,Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R Z5602 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z6937 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,Z7246,(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4536 u96 96) u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5173 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z6054 u24 24),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3730,(R (R Z7434 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z984 u84 84),(R Z4787 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1756,(R (R Z5329 u84 84) u96 96),Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6366,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z4028,(R Z7548 u108 108),Z360⟩,⟨Z1175,Z4931,Z1175,Z1175⟩,⟨Z1924,(R (R Z5473 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u56 Z2841 56),Z6795,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z513,(R Z4268 u84 84),Z7694,Z513⟩,⟨Z1357,Z5063,Z1357,Z1357⟩,⟨Z2171,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2171,Z2171⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7017 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,Z7307,(R u1 Z102 1)⟩,⟨Z722,(R (R Z4623 u39 39) u103 103),Z722,Z722⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5214 u39 39) u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2386 45),(R Z6142 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z275,Z3771,(R (R (R Z7454 u16 16) u80 80) u108 108),Z275⟩,⟨Z1042,(R (R Z4818 u39 39) u103 103),Z1042,Z1042⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z6510,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4122,Z7579,(R Z403 u80 80)⟩,⟨Z1230,(R (R Z4958 u39 39) u103 103),Z1230,Z1230⟩,⟨Z1956,(R (R Z5524 u39 39) u103 103),Z1956,Z1956⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6822 u24 24) u108 108),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z542,(R Z4325 u96 96),(R Z7741 u108 108),Z542⟩,⟨Z1389,Z5089,Z1389,Z1389⟩,⟨Z2199,(R Z5710 u96 96),Z2199,Z2199⟩,⟨Z3335,(R Z7088 u108 108),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R (R Z7198 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z565,Z4423,Z565,Z565⟩,⟨Z1414,(R (R Z5119 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2253,(R (R Z5789 u39 39) u103 103),Z2253,Z2253⟩⟩,⟨⟨Z158,Z3633,(R (R Z7402 u16 16) u80 80),Z158⟩,⟨Z883,Z4742,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z5249,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6254,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3856,(R (R Z7484 u16 16) u80 80),Z298⟩,⟨(R Z1121 u24 24),(R Z4863 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1835,Z5422,Z1835,Z1835⟩,⟨(R (R Z2677 u84 84) u120 120),Z6658,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z477,Z4164,Z7630,Z477⟩,⟨Z1316,Z4993,Z1316,Z1316⟩,⟨Z2045,(R (R (R Z5561 u39 39) u103 103) u112 112),Z2045,Z2045⟩,⟨(R u63 Z3011 63),(R Z6866 u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,Z7223,(R u1 Z37 1)⟩,⟨Z594,Z4487,Z594,Z594⟩,⟨(R u29 Z1468 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5978,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z188 u84 84),Z3679,(R (R Z7420 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R Z933 u84 84),Z4770,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1731,(R (R Z5286 u39 39) u103 103),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3992,Z7516,Z334⟩,⟨Z1144,Z4914,Z1144,Z1144⟩,⟨Z1867,Z5447,Z1867,Z1867⟩,⟨(R u126 Z2778 126),(R (R Z6779 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z501,(R (R Z4223 u39 39) u103 103),(R (R Z7660 u24 24) u108 108),Z501⟩,⟨Z1343,Z5023,Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z5611,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3087 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,Z7290,(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4564,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5195 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6078,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3739,(R (R Z7438 u16 16) u80 80),Z247⟩,⟨Z991,(R Z4792 u84 84),Z991,Z991⟩,⟨Z1762,(R (R Z5341 u84 84) u96 96),Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z6390,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4066,Z7555,(R (R Z379 u16 16) u24 24)⟩,⟨Z1182,(R (R Z4941 u84 84) u96 96),Z1182,Z1182⟩,⟨Z1931,(R (R Z5481 u39 39) u103 103),Z1931,Z1931⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6803,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z520,(R Z4278 u84 84),(R Z7713 u108 108),Z520⟩,⟨Z1362,Z5067,Z1362,Z1362⟩,⟨(R Z2184 u108 108),(R (R Z5664 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3317,(R (R Z7053 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,Z7314,(R u65 Z116 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4629 u39 39) u103 103) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R Z5224 u96 96),Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6162,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3793,(R (R Z7459 u16 16) u80 80),Z282⟩,⟨Z1065,Z4829,Z1065,Z1065⟩,⟨Z1819,(R Z5373 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z6541 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4130,Z7583,(R u1 Z408 1)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z4968 u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z1962,(R Z5532 u96 96),Z1962,Z1962⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6829,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z546,Z4345,Z7763,Z546⟩,⟨Z1393,Z5093,Z1393,Z1393⟩,⟨Z2211,(R Z5718 u96 96),Z2211,Z2211⟩,⟨Z3352,(R Z7112 u24 24),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,Z7204,(R u65 Z23 65)⟩,⟨Z573,(R (R Z4439 u39 39) u103 103),Z573,Z573⟩,⟨Z1419,(R Z5127 u96 96),Z1419,Z1419⟩,⟨(R Z2263 u60 60),(R Z5797 u112 112),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z163,Z3641,(R (R Z7407 u16 16) u80 80),Z163⟩,⟨Z901,Z4751,Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5258 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6278,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z305,Z3868,Z7491,Z305⟩,⟨Z1127,(R (R Z4877 u39 39) u103 103),Z1127,Z1127⟩,⟨Z1845,(R Z5426 u112 112),Z1845,Z1845⟩,⟨(R u113 Z2713 113),(R Z6719 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z4194,(R (R Z7636 u24 24) u108 108),Z483⟩,⟨Z1322,(R Z4997 u112 112),Z1322,Z1322⟩,⟨(R u56 Z2049 56),Z5589,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u63 Z3018 63),(R (R Z6886 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R (R Z7231 u24 24) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4521 u39 39) u96 96) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R Z6002 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3715,(R (R (R Z7425 u16 16) u24 24) u80 80),(R Z192 u84 84)⟩,⟨Z957,Z4774,Z957,Z957⟩,⟨Z1735,(R Z5298 u112 112),Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4000,Z7522,(R Z348 u103 103)⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨Z1871,(R Z5455 u96 96),Z1871,Z1871⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z6784 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z505,Z4229,(R (R Z7667 u24 24) u108 108),Z505⟩,⟨Z1348,(R (R (R Z5031 u39 39) u103 103) u112 112),Z1348,Z1348⟩,⟨Z2144,(R Z5620 u112 112),Z2144,Z2144⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6964 u108 108),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R (R Z7296 u16 16) u80 80),Z88⟩,⟨(R Z694 u16 16),(R (R Z4590 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5199 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6102,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z262,Z3759,(R (R Z7442 u16 16) u80 80),Z262⟩,⟨Z998,(R Z4802 u96 96),Z998,Z998⟩,⟨(R Z1788 u39 39),(R (R Z5347 u84 84) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,Z6414,Z2574,Z2574⟩⟩,⟨⟨Z386,(R (R Z4090 u39 39) u103 103),(R Z7568 u24 24),Z386⟩,⟨Z1187,(R Z4945 u84 84),Z1187,Z1187⟩,⟨Z1940,(R Z5489 u112 112),Z1940,Z1940⟩,⟨(R u49 Z2895 49),Z6810,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z525,(R Z4292 u84 84),Z7719,Z525⟩,⟨Z1370,(R Z5076 u84 84),Z1370,Z1370⟩,⟨(R Z2188 u108 108),(R (R Z5680 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R (R Z7072 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z7323,(R u65 Z126 65)⟩,⟨(R Z772 u80 80),Z4649,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5228,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2456 u64 64),Z6182,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z286,Z3823,(R (R Z7464 u16 16) u80 80),Z286⟩,⟨(R u93 Z1082 93),Z4839,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z6558,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R Z7590 u108 108),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z4972,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R Z5536 u96 96),Z1968,Z1968⟩,⟨Z2982,Z6835,Z2982,Z2982⟩⟩,⟨⟨Z551,(R Z4377 u96 96),(R Z7797 u108 108),Z551⟩,⟨Z1400,(R Z5097 u112 112),Z1400,Z1400⟩,⟨Z2232,(R (R (R Z5726 u39 39) u96 96) u103 103),Z2232,Z2232⟩,⟨Z3372,(R (R Z7173 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R (R Z7189 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z558,(R (R Z4392 u39 39) u103 103),Z558,Z558⟩,⟨Z1407,Z5106,Z1407,Z1407⟩,⟨(R Z2239 u108 108),(R (R Z5753 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z139,Z3615,(R Z7341 u24 24),Z139⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4735 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5238,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6218,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z291,Z3842,(R (R (R Z7471 u16 16) u80 80) u108 108),Z291⟩,⟨Z1101,(R Z4849 u96 96),Z1101,Z1101⟩,⟨Z1828,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6594,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z4155,Z7603,Z459⟩,⟨(R u93 Z1287 93),Z4982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,(R Z5546 u112 112),Z1974,Z1974⟩,⟨(R u124 Z2987 124),Z6842,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,Z7212,(R u65 Z28 65)⟩,⟨Z581,(R Z4469 u96 96),Z581,Z581⟩,⟨Z1430,(R Z5133 u112 112),Z1430,Z1430⟩,⟨(R u45 Z2298 45),(R Z5838 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z172,Z3649,(R (R Z7413 u16 16) u80 80),Z172⟩,⟨Z926,Z4756,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5263 u96 96) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3883,(R Z7503 u24 24),(R Z324 u39 39)⟩,⟨Z1134,Z4907,Z1134,Z1134⟩,⟨Z1854,(R (R Z5435 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u56 Z2746 56),(R Z6752 u24 24),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z492,Z4204,(R Z7643 u24 24),Z492⟩,⟨Z1328,(R Z5006 u96 96),Z1328,Z1328⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z5599 u96 96),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3034 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,Z7243,(R u65 Z62 65)⟩,⟨Z618,(R Z4526 u96 96),Z618,Z618⟩,⟨(R u93 Z1485 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3724,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u1 Z207 1)⟩,⟨Z980,(R Z4784 u84 84),Z980,Z980⟩,⟨Z1751,(R Z5321 u84 84),Z1751,Z1751⟩,⟨Z2548,Z6350,Z2548,Z2548⟩⟩,⟨⟨Z353,(R (R Z4019 u39 39) u103 103),Z7533,Z353⟩,⟨(R Z1171 u24 24),Z4928,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1906 109),Z5464,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6791 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z510,(R Z4262 u84 84),(R Z7682 u24 24),Z510⟩,⟨Z1354,Z5059,Z1354,Z1354⟩,⟨Z2157,(R Z5638 u112 112),Z2157,Z2157⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6989,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R (R Z7303 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z719 u80 80),(R Z4603 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z5210,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6126,Z2382,Z2382⟩⟩,⟨⟨Z267,Z3764,(R (R Z7449 u16 16) u80 80),Z267⟩,⟨Z1009,Z4814,Z1009,Z1009⟩,⟨Z1811,(R (R Z5358 u84 84) u112 112),Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z6494,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z398,Z4097,(R Z7575 u24 24),Z398⟩,⟨Z1198,(R Z4955 u96 96),Z1198,Z1198⟩,⟨Z1948,(R Z5516 u112 112),Z1948,Z1948⟩,⟨Z2946,(R Z6819 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z538,Z4318,Z7733,Z538⟩,⟨Z1381,(R Z5082 u84 84),Z1381,Z1381⟩,⟨Z2196,(R Z5693 u112 112),Z2196,Z2196⟩,⟨Z3327,(R (R Z7077 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,(R (R Z7194 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z562,(R Z4402 u112 112),Z562,Z562⟩,⟨Z1411,(R Z5110 u112 112),Z1411,Z1411⟩,⟨Z2247,(R (R (R Z5763 u39 39) u103 103) u112 112),Z2247,Z2247⟩⟩,⟨⟨Z148,Z3619,(R (R (R Z7399 u16 16) u24 24) u80 80),Z148⟩,⟨(R u113 (R u65 Z872 65) 113),Z4739,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5242 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z6238,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z295,Z3849,(R (R Z7479 u16 16) u80 80),Z295⟩,⟨(R Z1117 u24 24),Z4859,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1832,(R (R Z5403 u84 84) u112 112),Z1832,Z1832⟩,⟨(R Z2652 u60 60),(R Z6638 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z472,(R (R Z4160 u39 39) u103 103),(R Z7615 u108 108),Z472⟩,⟨Z1307,(R Z4986 u112 112),Z1307,Z1307⟩,⟨Z2041,(R Z5554 u112 112),Z2041,Z2041⟩,⟨(R u126 Z2991 126),(R Z6856 u108 108),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7217,(R u65 Z34 65)⟩,⟨(R Z588 u16 16),(R (R Z4482 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1449 124),(R Z5141 u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),Z5966,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z180,Z3674,(R (R Z7417 u16 16) u80 80),Z180⟩,⟨(R Z930 u84 84),Z4761,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z5279,Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z329,Z3976,Z7512,Z329⟩,⟨Z1140,Z4911,Z1140,Z1140⟩,⟨Z1863,(R Z5443 u96 96),Z1863,Z1863⟩,⟨(R u126 Z2769 126),Z6761,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z498,Z4218,(R Z7652 u24 24),Z498⟩,⟨Z1336,(R Z5016 u112 112),Z1336,Z1336⟩,⟨(R u109 Z2110 109),(R (R Z5603 u96 96) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3080 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7255,(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4557 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5178 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6058,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3732,(R (R Z7435 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z985 u84 84),(R Z4789 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R Z6374 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z366,(R Z4030 u112 112),(R Z7549 u108 108),Z366⟩,⟨Z1179,(R Z4932 u112 112),Z1179,Z1179⟩,⟨Z1925,Z5474,Z1925,Z1925⟩,⟨(R u56 Z2843 56),Z6796,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z515,(R (R Z4270 u84 84) u96 96),Z7695,Z515⟩,⟨Z1358,Z5064,Z1358,Z1358⟩,⟨Z2180,(R Z5656 u96 96),Z2180,Z2180⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7034,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,Z7309,(R u1 Z103 1)⟩,⟨Z724,(R (R Z4624 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1534 93),Z5215,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6146,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z276,Z3773,(R (R Z7455 u16 16) u80 80),Z276⟩,⟨(R u29 Z1044 29),Z4819,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,(R (R Z5366 u84 84) u96 96),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6518,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4124,Z7580,(R Z404 u80 80)⟩,⟨(R (R Z1248 u84 84) u96 96),Z4959,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z1957,Z5525,Z1957,Z1957⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6823 u24 24),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z543,(R (R Z4338 u39 39) u103 103),Z7742,Z543⟩,⟨Z1390,Z5090,Z1390,Z1390⟩,⟨Z2205,(R Z5711 u96 96),Z2205,Z2205⟩,⟨Z3337,(R Z7095 u24 24),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R (R Z7199 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z567,(R Z4425 u96 96),Z567,Z567⟩,⟨Z1415,Z5120,Z1415,Z1415⟩,⟨Z2255,(R (R Z5790 u39 39) u103 103),Z2255,Z2255⟩⟩,⟨⟨Z159,Z3635,(R (R Z7403 u16 16) u80 80),Z159⟩,⟨Z894,(R (R Z4743 u39 39) u103 103),Z894,Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5251,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6258,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z299,Z3857,(R (R Z7486 u16 16) u80 80),Z299⟩,⟨Z1122,(R (R Z4868 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1836,(R (R Z5423 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2682 49),Z6666,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z4165,(R Z7633 u24 24),Z478⟩,⟨Z1317,(R (R Z4994 u39 39) u103 103),Z1317,Z1317⟩,⟨(R u56 Z2046 56),Z5566,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u63 Z3012 63),(R Z6867 u108 108),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,Z7224,(R u1 Z38 1)⟩,⟨Z599,Z4488,Z599,Z599⟩,⟨(R u29 Z1469 29),Z5150,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z5986,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z189,Z3707,(R (R Z7421 u16 16) u80 80),Z189⟩,⟨Z934,Z4771,Z934,Z934⟩,⟨Z1732,(R (R (R Z5287 u39 39) u103 103) u112 112),Z1732,Z1732⟩,⟨(R u49 Z2525 49),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3993,Z7518,Z340⟩,⟨Z1145,Z4915,Z1145,Z1145⟩,⟨(R Z1868 u108 108),Z5448,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2780 126),(R (R Z6780 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z502,(R (R Z4224 u39 39) u103 103),(R Z7661 u24 24),Z502⟩,⟨Z1344,(R Z5024 u112 112),Z1344,Z1344⟩,⟨(R u109 Z2122 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6952 u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R (R Z7293 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z671,Z4567,Z671,Z671⟩,⟨(R u93 Z1496 93),(R Z5196 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6086,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z250,Z3741,(R (R Z7439 u16 16) u80 80),Z250⟩,⟨Z992,Z4799,Z992,Z992⟩,⟨Z1763,(R Z5343 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6394,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z380,Z4073,Z7561,Z380⟩,⟨Z1183,(R Z4942 u84 84),Z1183,Z1183⟩,⟨Z1934,(R (R Z5482 u39 39) u103 103),Z1934,Z1934⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6806 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z521,(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7714 u108 108),Z521⟩,⟨Z1365,(R Z5068 u112 112),Z1365,Z1365⟩,⟨(R Z2185 u108 108),(R (R Z5672 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R (R Z7068 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,Z7318,(R u65 Z117 65)⟩,⟨Z767,(R (R (R Z4630 u39 39) u103 103) u112 112),Z767,Z767⟩,⟨(R u29 Z1554 29),Z5225,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),Z6170,(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩⟩,⟨⟨Z283,Z3794,(R (R (R Z7461 u16 16) u80 80) u108 108),Z283⟩,⟨(R u93 Z1070 93),(R (R Z4830 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R Z6542 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z429,Z4131,Z7584,Z429⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),Z4969,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z1963,(R Z5533 u96 96),Z1963,Z1963⟩,⟨(R u124 Z2976 124),Z6831,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z547,(R Z4349 u112 112),(R Z7769 u108 108),Z547⟩,⟨Z1394,(R (R Z5094 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2212,(R Z5719 u96 96),Z2212,Z2212⟩,⟨Z3355,Z7125,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,Z7205,(R u65 Z24 65)⟩,⟨Z574,Z4442,Z574,Z574⟩,⟨Z1421,Z5129,Z1421,Z1421⟩,⟨(R Z2266 u60 60),(R Z5802 u112 112),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z164,Z3642,(R (R Z7408 u16 16) u80 80),Z164⟩,⟨Z902,(R Z4752 u84 84),Z902,Z902⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5259 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6282,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z308,Z3875,(R Z7494 u108 108),Z308⟩,⟨Z1128,(R (R (R Z4878 u39 39) u103 103) u112 112),Z1128,Z1128⟩,⟨Z1847,Z5431,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,Z4196,(R Z7637 u24 24),Z486⟩,⟨Z1323,(R Z5002 u96 96),Z1323,Z1323⟩,⟨(R u56 Z2050 56),(R (R Z5590 u39 39) u103 103),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3023 u60 60),(R Z6889 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R Z7236 u24 24),(R u1 Z42 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4522 u39 39) u96 96) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1475 29),Z5158,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6006,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3716,(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z193 u84 84)⟩,⟨Z959,Z4775,Z959,Z959⟩,⟨Z1736,(R Z5313 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4002,(R Z7524 u108 108),(R Z349 u103 103)⟩,⟨Z1165,Z4924,Z1165,Z1165⟩,⟨(R u45 Z1879 45),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z6785 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z506,Z4232,(R (R Z7668 u24 24) u108 108),Z506⟩,⟨Z1349,Z5036,Z1349,Z1349⟩,⟨Z2150,(R (R Z5625 u39 39) u103 103),Z2150,Z2150⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6971 u24 24),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,(R (R Z7298 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z695 u16 16),(R (R Z4591 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z6106,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z263,Z3760,(R (R Z7444 u16 16) u80 80),Z263⟩,⟨Z999,Z4804,Z999,Z999⟩,⟨Z1789,(R Z5353 u84 84),Z1789,Z1789⟩,⟨Z2575,(R Z6422 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z389,(R (R Z4091 u39 39) u103 103),(R Z7569 u24 24),Z389⟩,⟨Z1193,(R Z4946 u84 84),Z1193,Z1193⟩,⟨Z1943,(R Z5494 u112 112),Z1943,Z1943⟩,⟨(R Z2916 u61 61),(R Z6811 u108 108),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z529,(R (R Z4294 u84 84) u112 112),Z7723,Z529⟩,⟨Z1374,(R (R Z5077 u84 84) u96 96),Z1374,Z1374⟩,⟨Z2189,(R (R Z5681 u39 39) u103 103),Z2189,Z2189⟩,⟨Z3323,(R (R Z7073 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7325 u108 108),(R u65 Z127 65)⟩,⟨(R Z773 u80 80),Z4652,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5230 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),(R Z6186 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z287,Z3826,(R (R Z7465 u16 16) u80 80),Z287⟩,⟨(R u93 Z1083 93),Z4840,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,(R Z5383 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6562,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4141,Z7597,(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),Z4973,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,(R (R Z5537 u96 96) u112 112),Z1969,Z1969⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6836,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z554,(R Z4378 u96 96),(R Z7798 u108 108),Z554⟩,⟨Z1401,Z5102,Z1401,Z1401⟩,⟨Z2235,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),Z2235,Z2235⟩,⟨Z3373,Z7174,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38079 ok38079)
