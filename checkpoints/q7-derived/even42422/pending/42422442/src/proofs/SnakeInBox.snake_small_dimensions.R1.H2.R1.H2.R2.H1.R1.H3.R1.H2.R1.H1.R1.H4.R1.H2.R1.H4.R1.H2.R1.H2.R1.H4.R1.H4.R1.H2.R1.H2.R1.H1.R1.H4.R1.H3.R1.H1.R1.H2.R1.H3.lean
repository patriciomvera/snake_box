import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s30205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 130855843250256) (lf 57349)) (node (lf 1302559) (lf 8265006119719660945432) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1130512367516958732) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 6124994647185017716744) (lf 1892581) (lf 1892581))) (node (node (lf 40133852274697) (lf 3408255) (lf 9445615762534310641702) (lf 40133852274697)) (node (lf 3154485291) (lf 100066161770526) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 85222217875478) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908937) (lf 8560226073697495678984) (lf 1908937) (lf 1908937))) (node (node (lf 26939175854093) (lf 1008911880586788928) (lf 8707908156658962727000) (lf 26939175854093)) (node (lf 16308953267) (lf 117659421818926) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 882796796832153638) (lf 15101206729) (lf 15101206729)) (node (lf 17114783987) (lf 1044913185855242254) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 95667175669776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543157) (lf 116561655005256) (lf 4362543157) (lf 4362543157)) (node (lf 53332287234073) (lf 1130534361507938372) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 7674728322658879438870) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3293511) (lf 747687701318516772) (lf 1335435)) (node (lf 1400995) (lf 86871887822876) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705568816) (lf 738675560569667598) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609028) (lf 900809545872900120) (lf 891820483057057840) (lf 900803498022609028)) (node (lf 103915460010125) (lf 7379508371979579588652) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013063) (lf 11007123492) (lf 119311039013063) (lf 119311039013063)) (node (lf 8523735087) (lf 91268860657676) (lf 8523735087) (lf 8523735087))) (node (node (lf 114908697059465) (lf 14228676692) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 1008905279020564532) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1107976778201088038) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001705) (lf 101165002326036) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782145159) (lf 9664299024) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 698134917183275016) (lf 499763) (lf 499763)) (node (lf 119311307448473) (lf 1153059506604736582) (lf 119311307448473) (lf 119311307448473)) (node (lf 3293453) (lf 134151425392676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 1153011673150652452) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 819740899189112860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1130533258372415502) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 7305658325498614562824) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 10940039198) (lf 1153049056546455600) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 1008900880974053420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262142083443769540) (lf 15570526312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17248919761) (lf 7305793435686459179020) (lf 17248919761) (lf 17248919761))) (node (node (lf 15944596496403) (lf 684626313297985552) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508503) (lf 109963377180726) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 138004547862576) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760913395896) (lf 7231952420594004721684) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 48932092846101) (lf 6346391613663047041048) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 1130504670667014152) (lf 1466523) (lf 1466523)) (node (lf 1126021966727823514) (lf 1130537661385048152) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3391773) (lf 14496235568) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 8781695104366632828964) (lf 2617434119)) (node (lf 3825524745) (lf 117658213859356) (lf 3825524745) (lf 3825524745)) (node (lf 127008023060679) (lf 891797948303196180) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 8560117987306438590472) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154370575) (lf 1144008874291871788) (lf 9076689904751377694788) (lf 3154370575)) (node (lf 3288719405) (lf 7822284274044454305838) (lf 3288719405) (lf 3288719405)) (node (lf 7449665551) (lf 882795697320525860) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 118756785979406) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 86871082516496) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 954868679756578880) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1130531062167699512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9408965512754617893054) (lf 738672805482364950) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828746454143238280) (lf 783709903146827800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1130538755527983112) (lf 12685058221) (lf 12685058221)) (node (lf 70925010280529) (lf 78074452492296) (lf 70925010280529) (lf 70925010280529)) (node (lf 3440943) (lf 114362363281476) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 130856380121176) (lf 286739)) (node (lf 157234323775502) (lf 7822320290746845429784) (lf 157234323775502) (lf 157234323775502)) (node (lf 12819292319) (lf 1044920335097200652) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 7674521149379438624776) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 3539327) (lf 8560262118987189125158) (lf 84122371432583)) (node (lf 11745452171) (lf 963857187447865374) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1130511268676403222) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 8707836055084459556872) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 109964249628744) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864357) (lf 7084369478396991160372) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329702032) (lf 936839992360697894) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783959) (lf 8560172033800502018062) (lf 17114783959) (lf 17114783959))) (node (node (lf 87421443301511) (lf 7084369458605781860368) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 139651399532616) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 1130517868967493702) (lf 119311441764553) (lf 119311441764553)) (node (lf 3318163) (lf 8560181045397803286550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 94568469331996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 137998239137806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 140746616209416) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 10939990040) (lf 936857579513495600) (lf 11476787339)) (node (lf 1062952877763674276) (lf 98967589650476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125705) (lf 1269808) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718439) (lf 114358605185036) (lf 17114718439) (lf 17114718439))) (node (node (lf 114358941237388) (lf 1144031966183538774) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702859460757) (lf 116560312827956) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 138001057775664) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577798329) (lf 118757188632596) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026202252887867526) (lf 123154966773776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 1130484879457419272) (lf 417835) (lf 417835)) (node (lf 15101272217) (lf 1130531063778312272) (lf 15101272217) (lf 15101272217)) (node (lf 3457297) (lf 101166210285606) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 7969876235535350530084) (lf 11074117765)) (node (lf 819750800901554310) (lf 7822284264148849655836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 1130538755930636302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 8781397851398063046664) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293082253) (lf 810742501865848876) (lf 7674728341350577111096) (lf 95118293082253)) (node (lf 96218744414351) (lf 117659287601196) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 15973179502) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130857723298000) (lf 8560262104693537964044) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46732801155093) (lf 9371630615761105649680) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 1144014369366573110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713690646) (lf 138005084799024) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2089211) (lf 8560181044298291658772) (lf 2089211) (lf 2089211))) (node (node (lf 10330573028832560988168) (lf 711652309108768792) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056347) (lf 1130512367248523272) (lf 2056347) (lf 2056347)) (node (lf 696397) (lf 1130534363923857512) (lf 696397) (lf 696397)) (node (lf 3440927) (lf 16375513136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 891803990382477350) (lf 10134560903)) (node (lf 3288637449) (lf 8264916051025648255006) (lf 3288637449) (lf 3288637449)) (node (lf 963880284776317062) (lf 972862741596012564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 8560172030501967134728) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 1008901984982138926) (lf 9076734940747651481668) (lf 96216999387271)) (node (lf 3288719377) (lf 9371810776238875213870) (lf 3288719377) (lf 3288719377)) (node (lf 1504262754050555918) (lf 1044925283906158628) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16443662517) (lf 135249460641806) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 7379472327789397770256) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 1144019866924712000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1107986673805738040) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105599) (lf 9076536757075279380502) (lf 2105599) (lf 2105599))) (node (node (lf 972878684850667656) (lf 7084360455804573614104) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 698139315498287116) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 7231763262812585050120) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 134153572876356) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 135255500439656) (lf 1204357)) (node (lf 999886538786652302) (lf 10201169944) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 1071941932861472780) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 90169080578056) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 783715955024183312) (lf 9445831935316424818726) (lf 110510650499205)) (node (lf 26941055131685) (lf 123155906297886) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 1130517865746268182) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 9076842994153359736840) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 116553870311459) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593337380) (lf 7822284277342989189172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1044926383417786406) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 7969930266636251168782) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879239) (lf 864770298393133072) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526455) (lf 17046683724) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 1130531063107223622) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 828752495148138532) (lf 4630585349)) (node (lf 125906229436549) (lf 8264925057125391384604) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441906360) (lf 1130511268139532302) (lf 140750441906360) (lf 140750441906360)) (node (lf 6778560549) (lf 7305649318299359805448) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 900827138327379996) (lf 1153030364848504880) (lf 24740957888523)) (node (lf 1062952877763625100) (lf 7896071249239915102252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455598217) (lf 13154607172) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960233) (lf 140746884644876) (lf 16040960233) (lf 16040960233))) (node (node (lf 1543675923) (lf 5756068777307456864272) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 7379562420672666271798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070630109380) (lf 138001997414448) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443580601) (lf 135249863294996) (lf 16443580601) (lf 16443580601))) (node (node (lf 13745439023113) (lf 6641530511643681980440) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 16845438984) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130534362313244752) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 130853024677926) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 8560181053094384680996) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 7822320292945868685340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276696404162) (lf 1130493676355878932) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986864231) (lf 891787497708060680) (lf 7986864231) (lf 7986864231))) (node (node (lf 774698310208405636) (lf 94563100622883) (lf 7674737348549831868472) (lf 774698310208405636)) (node (lf 131404458746023) (lf 98967723868206) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 16846340214) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 6789077437138304417806) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 7822122127965194256400) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 882806692436803640) (lf 122610110881943) (lf 122610110881943)) (node (lf 70927023792239) (lf 107762206408726) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 119307280507029) (lf 7084324427007554584600) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575917) (lf 1130522262853320712) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1130534364192292972) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 108863999754296) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3277175) (lf 1098969576328527910) (lf 11208351879)) (node (lf 7046733833) (lf 7379481342685233922078) (lf 7046733833) (lf 7046733833)) (node (lf 1646665) (lf 1071941933398343700) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7969885227341442498568) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 954862087988478004) (lf 8560226107782356140102) (lf 6420178585566483398790)) (node (lf 35737416605713) (lf 9371846805035894243374) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448785) (lf 1071946881670430756) (lf 5436448785) (lf 5436448785)) (node (lf 1103514964915290292) (lf 6789140487533087719438) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230218758660702340) (lf 94567664025616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 117660629778496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1130517868833275972) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249067201) (lf 828744798566744086) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269907) (lf 98966247473176) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 1130493675819008012) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668568) (lf 8781289765007005958152) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424567) (lf 118760544075846) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 140753461313646) (lf 1204359)) (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 698140415144149006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819))) (node (node (lf 7379382255801213173892) (lf 10939924496) (lf 1044936275599491120) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 783720898263105580) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 1071941933532561430) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 7969633027961332547596) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605750792) (lf 963886881576763476) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 99517816152213) (lf 7822320306140008218676) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610181) (lf 1071947981182058534) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372058511608756486326) (lf 7674521155976508391444) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 900799095412162576) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 123159664394326) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493385) (lf 1098987171132375110) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 114360215797796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 1044925280483147812) (lf 2483200005)) (node (lf 1026919682161262724) (lf 810733699934355484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 1130517865209397262) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 9445471630853560107016) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 878296495940796446) (lf 1071975465952673840) (lf 42334217805837)) (node (lf 61026184060943) (lf 900814488574951468) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668971721) (lf 13959913552) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927441) (lf 9076545758776975998988) (lf 16040927441) (lf 16040927441))) (node (node (lf 12013723795) (lf 6641512492847125954576) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 138003205521456) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17248755897) (lf 9445480644649884631060) (lf 17248755897) (lf 17248755897))) (node (node (lf 48929945346057) (lf 702645109854011416) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 1130494775062216712) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1153059507275825232) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 12348489776) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 8707836070477622345764) (lf 2617319431)) (node (lf 7046750245) (lf 10469605404) (lf 7046750245) (lf 7046750245)) (node (lf 1026937276495052932) (lf 137998641790996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 1152996279987863560) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 963864889196724268) (lf 9445669815625443835960) (lf 1171471)) (node (lf 1071952929991475342) (lf 8264961095818015064110) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249124497688531337228) (lf 90170355744804) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16577880275) (lf 101164599672846) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 6420178585559972954128) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505339063) (lf 7822320312737077985344) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 936849887965347896) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445881521099734106334) (lf 127553416003606) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094446217) (lf 94568200896536) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 7231754255613330292744) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 130854232637496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 7969822193439333613606) (lf 13356032135)) (node (lf 7046897673) (lf 8264952079822667284510) (lf 7046897673) (lf 7046897673)) (node (lf 40136939708425) (lf 16845553686) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 9002902895471056437256) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206245908614) (lf 12215148598) (lf 9445705852119044259910) (lf 783713206245908614)) (node (lf 12282405043) (lf 11677564974) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 91269867372582) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975162423) (lf 7969741115451901263886) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30238650343447) (lf 7379481334988652527632) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 954873077803089992) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 1130531062973005892) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248821441) (lf 1107967979624464406) (lf 17248821441) (lf 17248821441))) (node (node (lf 86321998758028) (lf 8264961083723387158552) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228243487) (lf 137998104920076) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 7305577260705321746440) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 135253218738246) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 135253889826896) (lf 155655)) (node (lf 1288063580368977934) (lf 105563317338136) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575583) (lf 936833944040112140) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 675614714117668872) (lf 1925349) (lf 1925349))) (node (node (lf 4899086345) (lf 3441023) (lf 8560181054193896308774) (lf 4899086345)) (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 137998776008726) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 9076734907762302648328) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 12886237248) (lf 9076843038133824847960) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 123156980039726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 1130511269750145062) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880279) (lf 7305793436785970806798) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301523) (lf 9371729694952907980816) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 8265105225299742343240) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691760790363645214744) (lf 1130537660042870852) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3219847) (lf 8560172038198548529174) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3342663) (lf 6789149506826970382372) (lf 1597579)) (node (lf 1466531) (lf 6420241642551826022428) (lf 1466531) (lf 1466531)) (node (lf 11806492703664571351088) (lf 747682759824424974) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047258181) (lf 130851011411976) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 900827138058944536) (lf 936856480001851440) (lf 1006739467)) (node (lf 130304812884133) (lf 810742496027377708) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 16845668388) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503584176538450182190) (lf 9395634188) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 114908697043081) (lf 1008923977362178134) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 12080218164) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 1130538757541249062) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249001689) (lf 107762072190996) (lf 17249001689) (lf 17249001689))) (node (node (lf 6715326495144419672198) (lf 1143993478645645328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 1130480481410842632) (lf 499755) (lf 499755)) (node (lf 14564368537) (lf 972891879123910736) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 135250937036836) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 100617059360903) (lf 100066027552796) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 1071941932995690510) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 7674593206973476683784) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 13087522846) (lf 1153055653616320560) (lf 95118293049483)) (node (lf 91277957880799342247591950) (lf 11543347244) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7969930299079227113608) (lf 16846225512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17248886993) (lf 7969876222341210996748) (lf 17248886993) (lf 17248886993))) (node (node (lf 46731190509587) (lf 7822104113566684741648) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633258007) (lf 9371846809433940754486) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 130852286480432) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019664322756792) (lf 7305739396888977145876) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48932092846089) (lf 6420178589958019465240) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056371) (lf 882790748243132424) (lf 2056371) (lf 2056371)) (node (lf 794709) (lf 1062977065811017832) (lf 794709) (lf 794709)) (node (lf 3473693) (lf 15570108464) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3195253) (lf 9445777891021384646692) (lf 4764917767)) (node (lf 7046897703) (lf 123155772080156) (lf 7046897703) (lf 7046897703)) (node (lf 118210990497927) (lf 1130512368053829652) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 7305793433487435923464) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 819750800632234030) (lf 9445624786226239815748) (lf 87420906365067)) (node (lf 35737416622125) (lf 7896071250339426730030) (lf 35737416622125) (lf 35737416622125)) (node (lf 183625824469062) (lf 891802896575283236) (lf 183625824469062) (lf 183625824469062)) (node (lf 1675403390463279188) (lf 127552879132686) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117110136316053) (lf 9371657637358869921808) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 963875879145537600) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1071957876786708536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105473) (lf 7305649325995941199894) (lf 2105473) (lf 2105473))) (node (node (lf 972861642219094152) (lf 95667712540696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058205) (lf 1153006725885853704) (lf 12685058205) (lf 12685058205)) (node (lf 1585337444088873040) (lf 6051171642093026263048) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3457327) (lf 118760409858116) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 135254426697816) (lf 77978150488493595035746308)) (node (lf 1288063580368977934) (lf 109961363914776) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114325175) (lf 1130531059214909452) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 7969669054559328321544) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3211649) (lf 8781623047872106397734) (lf 110510650499207)) (node (lf 15772016811) (lf 10603823134) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 891797948437413910) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 8781623031379431981064) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 954873085252239432) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 819754093328646196) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 1130517866820010022) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 7674737325460087685134) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985504407) (lf 819734302119346192) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 14227767372) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384981) (lf 972886381565771846) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 8560226081394077073430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3457359) (lf 8781397866791225835556) (lf 1089541)) (node (lf 99517413499013) (lf 9371720694350722990108) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 828747553117241358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 6125057697579801018376) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 13087473688) (lf 972886377069330480) (lf 13624270987)) (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 2056240) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 127552744914956) (lf 16040911023) (lf 16040911023))) (node (node (lf 114358941237384) (lf 15033720928) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322458773) (lf 117659824472116) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 107762541953072) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577667257) (lf 127553281785876) (lf 16577667257) (lf 16577667257))) (node (node (lf 7896026205551489900678) (lf 139647641436176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371881738282) (lf 698140414741495816) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14564270233) (lf 1062963871671484496) (lf 14564270233) (lf 14564270233)) (node (lf 3490065) (lf 114360350015526) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 8560172045895129923620) (lf 13221601413)) (node (lf 1035927981531652258) (lf 8265006121918684200988) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 10403086356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 9445480638052814864392) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049477) (lf 819749701120606252) (lf 7969876246530466807864) (lf 95118293049477)) (node (lf 131403384971431) (lf 123156845821996) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 16846274670) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140753462198480) (lf 8707836057283482812428) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 46732801187861) (lf 6420169578360718196752) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 116560447045686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 135250333057072) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 8560226080294565445652) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832560971784) (lf 86871619387416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227824150015983770) (lf 936833943771676680) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 696349) (lf 1130537662458789992) (lf 696349) (lf 696349)) (node (lf 3473695) (lf 16509747248) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3162487) (lf 936839987327270950) (lf 11208302727)) (node (lf 7046832165) (lf 94568603549726) (lf 7046832165) (lf 7046832165)) (node (lf 1035937878814244998) (lf 1130522263658627092) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 9076680864566774104072) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 11678277678) (lf 9445669822222513602628) (lf 96217938927759)) (node (lf 35737416622097) (lf 900815588086579246) (lf 35737416622097) (lf 35737416622097)) (node (lf 1712209) (lf 1130531060825522212) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 140747018862606) (lf 16443547861) (lf 16443547861))) (node (node (lf 6641530511650192507012) (lf 774698305845559312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 7896161332227578953792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 891820488761327684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067233) (lf 747680004737122326) (lf 17249067233) (lf 17249067233))) (node (node (lf 972878684850651272) (lf 7379508360984463310872) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 10403020812) (lf 4362592311) (lf 4362592311)) (node (lf 141302345441489) (lf 7305550239107557474312) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 135253084520516) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 135255768875116) (lf 1335429)) (node (lf 999903581552459926) (lf 1143997876692156440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588483047582) (lf 1130534357749841932) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990891) (lf 91268592222216) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 864780748316999696) (lf 882806686598234160) (lf 110511187370117)) (node (lf 24741897609229) (lf 9371954882630858309662) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333810761) (lf 1130522263792844822) (lf 57730333810761) (lf 57730333810761)) (node (lf 1639370194860933196) (lf 78074720927756) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10035244958226898321416) (lf 116561319460940) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93091568025198314593337364) (lf 8265006135112823734324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 8560226076996030562318) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782161559) (lf 7822284257551779889168) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 117661971955796) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1130533262130511942) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 11006246948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 882795691481890852) (lf 1409392645)) (node (lf 810742502000967812) (lf 95667980976156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1597507) (lf 891797947900542990) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 7969732104954111623176) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 10940022812) (lf 972891874627551280) (lf 24740957921293)) (node (lf 1433647) (lf 8265006130714777223212) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 16845930564) (lf 128107668906181) (lf 128107668906181)) (node (lf 17248936173) (lf 738667307924226060) (lf 17248936173) (lf 17248936173))) (node (node (lf 10134659219) (lf 5829855753602429288464) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 864791189114060854) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 972894631594852500) (lf 114359611818032) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443449529) (lf 140747421515796) (lf 16443449529) (lf 16443449529))) (node (node (lf 31337759301653) (lf 6715317487938654404632) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 738675560167014408) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1130537660848177232) (lf 2056415) (lf 2056415)) (node (lf 3326229) (lf 134151559610406) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3178861) (lf 9076689887159191650340) (lf 1105927)) (node (lf 3288653861) (lf 109961632350236) (lf 3288653861) (lf 3288653861)) (node (lf 954873085387358340) (lf 747682760227078164) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927751) (lf 936823494652854280) (lf 7449927751) (lf 7449927751))) (node (node (lf 774704907479523466) (lf 94568939356204) (lf 8560181064089500958776) (lf 774704907479523466)) (node (lf 131403384938639) (lf 7084369475098456277038) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 17181139072) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 90169483231246) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235091) (lf 8264843985735028801552) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 9371954895824997842998) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 1130511270958104632) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720445434923499582) (lf 108861718052886) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 101715094462601) (lf 774702703892070424) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575901) (lf 1044920334828765192) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 1099009161364930670) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 114361557975096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3342711) (lf 1107976775717486630) (lf 13355835527)) (node (lf 3825606665) (lf 8264925058224903012382) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453701) (lf 1130534358286712852) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 8560181037701221892104) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 711647915559436422) (lf 963869287243235380) (lf 9076734941847163109446) (lf 711647915559436422)) (node (lf 4362477585) (lf 954858784151928878) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 1130537657895387172) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 7969732108252646506510) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 9371720687753653223440) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 972885282054144068) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358772929) (lf 891795194289455126) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1269899) (lf 7084369463003828371480) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668560) (lf 81372987424776) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473719) (lf 127556637229126) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 135256305746036) (lf 1335431)) (node (lf 319523) (lf 117657945423896) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241712) (lf 1130485979371716622) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8929278100447367282850) (lf 108860778528776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 783715955561054232) (lf 1098979471933243440) (lf 900799099506311300)) (node (lf 59926403915789) (lf 8264925065921484406828) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 1130534358420930582) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833233580) (lf 81373255860236) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035389090457605734408) (lf 1008922875703066708) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702322573461) (lf 109963242962996) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 1130534359494672422) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001717) (lf 90169885884436) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985488007) (lf 7822320286348798918672) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 9371954913417183887446) (lf 12953526425) (lf 12953526425)) (node (lf 15101272277) (lf 1130537660177088582) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 118758262374436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 1071946878650023972) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 7896017197248293535772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 972862741193359374) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 747672308155727880) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 783715955963707422) (lf 1098997064119550000) (lf 81000834017446539126980612)) (node (lf 61026049810447) (lf 109962706092076) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311039013001) (lf 16846028880) (lf 119311039013001) (lf 119311039013001)) (node (lf 17248936145) (lf 828739301008605196) (lf 17248936145) (lf 17248936145))) (node (node (lf 14161207443) (lf 6715299469142098378768) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 9371810780636921724982) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 127553751547952) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 828743699055116308) (lf 15638143161) (lf 15638143161))) (node (node (lf 48932092846103) (lf 8264843990133075312664) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 85221278351368) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1044953871208480856) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 13153894448) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 8781623046772594769956) (lf 4764803079)) (node (lf 3825606695) (lf 1144000075715411996) (lf 3825606695) (lf 3825606695)) (node (lf 1630279) (lf 828747553519894548) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 963877534184423468) (lf 7674737355146901635140) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 100067235512366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449747527) (lf 137999715532836) (lf 7449747527) (lf 7449747527)) (node (lf 16577880243) (lf 107761669537806) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 6715326490739862650896) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 8265042170506912530496) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1130517868027969592) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106302) (lf 130851950936086) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119307280490633) (lf 9371720692151699734552) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 1130534357481406472) (lf 12953559221) (lf 12953559221)) (node (lf 1144037465621446814) (lf 7305541231908302716936) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3391789) (lf 135252279214136) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 8560118003799113007142) (lf 7305658333200028598407)) (node (lf 10920724719606016802824) (lf 98966650126366) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 48933703852103) (lf 738675561106538518) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908965) (lf 9076689871766028861448) (lf 1908965) (lf 1908965))) (node (node (lf 783713206178758790) (lf 900825489529700416) (lf 9076843028238220197958) (lf 783713206178758790)) (node (lf 12148170899) (lf 1144009971320061998) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 137999849750566) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975031351) (lf 8560036925811680657422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836387863) (lf 783705505100316688) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 13422395464) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 1062957274601717828) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 1153003976569258006) (lf 17248821441) (lf 17248821441))) (node (node (lf 103364630364308) (lf 100065759117336) (lf 103364630364308) (lf 103364630364308)) (node (lf 8523341871) (lf 828747552983023628) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 7674512142180183867400) (lf 942183) (lf 942183)) (node (lf 3440955) (lf 140750776959046) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 140751448047696) (lf 548871)) (node (lf 157232243326990) (lf 9371810764144247308312) (lf 157232243326990) (lf 157232243326990)) (node (lf 17114341567) (lf 1130517865075179532) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 7231799291609604079624) (lf 1990885) (lf 1990885))) (node (node (lf 4899151881) (lf 3473791) (lf 9445624769733565399078) (lf 4899151881)) (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 828747553654112278) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 9445669789237164769288) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 13087801408) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 9371954891426951331886) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 891803996086911014) (lf 14027399313) (lf 14027399313)) (node (lf 16577880247) (lf 7674728318260832927758) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834835) (lf 7822230214356251344912) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 117661166649416) (lf 3825639449) (lf 3825639449)) (node (lf 12691792317210304249880) (lf 1130538759554515012) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260675) (lf 9076680872263355498518) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3391821) (lf 7305658340891777351716) (lf 1335443)) (node (lf 1351717) (lf 774704902915325980) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 1130494775464869902) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 954852741401444376) (lf 972885277557686320) (lf 9597722763)) (node (lf 130303739076749) (lf 7822230229749414133804) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 11141341222) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718443) (lf 101164465455116) (lf 17114718443) (lf 17114718443))) (node (node (lf 79724123619464) (lf 14362632278) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 7896161325630509187124) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530389) (lf 1153012774474874918) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249001657) (lf 108861583835156) (lf 17249001657) (lf 17249001657))) (node (node (lf 7895918115861830975622) (lf 116557896908816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 698136016694919176) (lf 516147) (lf 516147)) (node (lf 15101272265) (lf 1130522267685158992) (lf 15101272265) (lf 15101272265)) (node (lf 3408145) (lf 140748495257636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 9445561718239270469668) (lf 13221568645)) (node (lf 127005875364007) (lf 9371765730346996776988) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943860034904130) (lf 1130534357884059662) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 7969741112153366380552) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321394720901) (lf 783720904101576748) (lf 1153056753127964720) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 1144008871808434220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560226109437932765320) (lf 15838961772) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1153052362330144976) (lf 8560172032700990390284) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 29139004497941) (lf 7895891089861657165840) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 963870381587398710) (lf 65424633159703) (lf 65424633159703)) (node (lf 1540279456911376406) (lf 138004682096688) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 1153056760108089528) (lf 7674674278363839266836) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10330428896601853558792) (lf 6641539518842936737816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1400987) (lf 1130511267736879112) (lf 1400987) (lf 1400987)) (node (lf 794701) (lf 1130533264412213352) (lf 794701) (lf 794701)) (node (lf 3359007) (lf 15838576688) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 9445831934216913190948) (lf 4765048839)) (node (lf 7046750217) (lf 9371954881531346681884) (lf 7046750217) (lf 7046750217)) (node (lf 127008023044231) (lf 936833944576983060) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 95668450983982) (lf 7969930296323065118788) (lf 96216999387275)) (node (lf 26941189365777) (lf 8265006131814288850990) (lf 26941189365777) (lf 26941189365777)) (node (lf 183623811121166) (lf 1130512369127571492) (lf 183623811121166) (lf 183623811121166)) (node (lf 13724904574675183108148) (lf 129751902421006) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626117) (lf 6420241635954756255760) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 1008911876090331200) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1130534360702631992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70927023611969) (lf 7969732112650693017622) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 972878684850667668) (lf 9371729699350954491928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992669) (lf 698136016963354636) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 6124958618387998687240) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506479) (lf 127556503011396) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 140751984918616) (lf 1106053)) (node (lf 105014031999119) (lf 9371846792941266337816) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 1062934733606715404) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 8559964864919107715080) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 734173610343907344) (lf 9445705834526858215462) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 116558836432926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 1130512368188047382) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 9076770936559321677832) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 13423108168) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 8264961099116549947444) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 972868789379727398) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 7969885230639977381902) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171548823) (lf 8264961079325340647440) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 14362001484) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764505) (lf 1130522267014070342) (lf 119311441764505) (lf 119311441764505)) (node (lf 3449251) (lf 8560262110191096102934) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3539279) (lf 9002758795676143108132) (lf 872488965)) (node (lf 125906229502117) (lf 6715398554930970476572) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 1130504671069667342) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 738665108900970504) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 1044943972181000240) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 864785691555921964) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013061) (lf 12349300792) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718383) (lf 129751768203276) (lf 17114718383) (lf 17114718383))) (node (node (lf 114358941221000) (lf 15033983072) (lf 114358941221000) (lf 114358941221000)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 138001863180336) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985321) (lf 130851816718356) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026205551422750854) (lf 5829873772398985314328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 1130485978969063432) (lf 1564861) (lf 1564861)) (node (lf 8265118743802991411352) (lf 1130533262801600592) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3522833) (lf 118758396592166) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 9445615761434799013924) (lf 11074183301)) (node (lf 1035923583015338118) (lf 105563585773596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 16845537300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 828737101985349640) (lf 7047274567) (lf 7047274567))) (node (node (lf 6346382602072256233604) (lf 864785697394393132) (lf 8560172056890246201400) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 139649520484396) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 16846323828) (lf 15772246155) (lf 15772246155)) (node (lf 140753462165712) (lf 9076842996352382992396) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 83418980840614172431630340) (lf 6641530507245635469328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 117659958689846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 140747891277872) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 10066722838) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 9371657641756916432920) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 1130517864806744072) (lf 1548349) (lf 1548349)) (node (lf 630813) (lf 1130538761970434152) (lf 630813) (lf 630813)) (node (lf 3490079) (lf 17180917808) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3211639) (lf 972868784883105830) (lf 13355786375)) (node (lf 3825508361) (lf 6715398556030482104350) (lf 3825508361) (lf 3825508361)) (node (lf 8486466154191170060422) (lf 1044920335634071572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 9445615746041636225032) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 819754099167117364) (lf 8560262135479863541828) (lf 96217938911371)) (node (lf 4362477613) (lf 7822320302841473335342) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 1062939682415673380) (lf 5436448841) (lf 5436448841)) (node (lf 16443547829) (lf 6125057700878335901710) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822122132367603810436) (lf 7822194185559232315408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 8265096213702441074752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1130512371275055172) (lf 1777753) (lf 1777753)) (node (lf 17249067201) (lf 7969741119849947774998) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286299) (lf 810731500911099928) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 16845471756) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564909264) (lf 7969633025762309292040) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359031) (lf 140750642741316) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 140753327095916) (lf 1597573)) (node (lf 999903581552459918) (lf 7896161310237346398232) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 1098963530625744908) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 9127198728) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 900827137522073616) (lf 891813885987192880) (lf 110511187435657)) (node (lf 26941055082509) (lf 139648580960286) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 1044920335768289302) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429720636300764741676) (lf 7231763265011608305676) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389073414974177288) (lf 1335372) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 1062940781927301158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 8560262105793049591822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615985488019) (lf 8265006115321614434320) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 123159530176596) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 1071965573368102982) (lf 119311441666201) (lf 119311441666201)) (node (lf 3383707) (lf 101166076067876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 891802890870849572) (lf 2483134469)) (node (lf 1026919682631049378) (lf 7084360458003596869660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 1130512367651176462) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8560027915313891016712) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 13087506460) (lf 1044953867785797680) (lf 42333143965709)) (node (lf 26941189316623) (lf 105564659515436) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 13288824902) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960209) (lf 7969732107153134878732) (lf 16040960209) (lf 16040960209))) (node (node (lf 12013707411) (lf 6346364587667236257808) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 7822284278442500816950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070630109332) (lf 138002668585008) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17248887001) (lf 6125057704176870785044) (lf 17248887001) (lf 17248887001))) (node (node (lf 48929945346069) (lf 7084252369413516525592) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 1130493675550572552) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1107999867945271376) (lf 1826971) (lf 1826971)) (node (lf 3162391) (lf 135251071254566) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 9445624768634053771300) (lf 1006706695)) (node (lf 3825524773) (lf 954848888547278876) (lf 3825524773) (lf 3825524773)) (node (lf 1026930679425286276) (lf 1130494775867523092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 972852292208689160) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 107213927055404) (lf 7969930289725995352120) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 819750794793762862) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 17181925504) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 91268994875406) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 85771570872336) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 891813891691561016) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720445434923434046) (lf 114359276273686) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 119307280507017) (lf 7822194189957278826520) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 1130531058946473992) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 5239505895649074839560) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 118759604551736) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 1153012772662280230) (lf 11208417415)) (node (lf 7046897713) (lf 95668115193886) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964805) (lf 1130537656821645332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908967) (lf 8707754990291166740488) (lf 1908967) (lf 1908967))) (node (node (lf 783705509597364358) (lf 12080930868) (lf 9445669823322025230406) (lf 783705509597364358)) (node (lf 1466419) (lf 963865983540887598) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 1107975678689460260) (lf 5436416017) (lf 5436416017)) (node (lf 69826975260759) (lf 747675606690611214) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957885309060) (lf 6715398548333900709904) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 9371954901322555981888) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 1130522266879852612) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105569) (lf 972859988790083606) (lf 2105569) (lf 2105569))) (node (node (lf 1279055281468375052) (lf 7379517368183718068248) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4228309023) (lf 1130494775330652172) (lf 4228309023) (lf 4228309023)) (node (lf 140752589619408) (lf 6051198663690790535176) (lf 140752589619408) (lf 140752589619408)) (node (lf 3506487) (lf 129755660517446) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 140753863966836) (lf 1597575)) (node (lf 1351843) (lf 123155503644696) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 10403037198) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 114358336749576) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 819744752580083736) (lf 1107986671322202160) (lf 900803497552822404)) (node (lf 90671650296583557193433100) (lf 95669054717996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 1130537656955863062) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 1008922877850550356) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 954862082686812212) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 1098969578946330662) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896681) (lf 91269397528596) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171532423) (lf 109960827043856) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 139652339056726) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622493337) (lf 1107994370387132486) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 1098968476816900132) (lf 4630814725)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1044920335231418382) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 6789149491433807593480) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098436) (lf 864780749256523806) (lf 1108004263508508720) (lf 81000834017453136398098436)) (node (lf 61026049777679) (lf 954857684640301100) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 14496784472) (lf 128107132035209) (lf 128107132035209)) (node (lf 17248919785) (lf 972854491231944716) (lf 17248919785) (lf 17248919785))) (node (node (lf 7748434236364146507923) (lf 7084234350616960499728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 900819986133090358) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 138004279394352) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153056760913527000) (lf 972858889278455828) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 31337759285257) (lf 85772107743256) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 137997836484616) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1130531064315183192) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 13288128560) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 9076770951952484466724) (lf 1543626759)) (node (lf 3288653833) (lf 8265096193911231774748) (lf 3288653833) (lf 3288653833)) (node (lf 5839069255) (lf 1130504671472320532) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 7305739390291907379208) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080514063) (lf 11544059948) (lf 7969885260326791331908) (lf 2080514063)) (node (lf 1071961176664227982) (lf 9371765740242601426990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436399631) (lf 828752501791981604) (lf 5436399631) (lf 5436399631)) (node (lf 16309182643) (lf 108861181181966) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525703317) (lf 7084261372214724771856) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 1130522266074546232) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099733975230) (lf 135249997512726) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119309428007061) (lf 6715398552731947221016) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 1130537656016338952) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 7969624018563054534664) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 140749837434936) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3359103) (lf 9445561719338782097446) (lf 1122313)) (node (lf 10920940896786848202760) (lf 819741998700740638) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729796874311) (lf 747682760361295894) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 9445624753240890982408) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187857) (lf 900827140743299136) (lf 8560262142076933308496) (lf 1187857)) (node (lf 16308936883) (lf 116559910174766) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 828753601303609382) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798732086116386390102) (lf 828740400520232974) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832447000599) (lf 7822203192758487072784) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 1144024264971223112) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 1130533261996294212) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 7305739397988488773654) (lf 3162371) (lf 3162371))) (node (node (lf 103364630364300) (lf 864774696439644184) (lf 103364630364300) (lf 103364630364300)) (node (lf 8523341855) (lf 882790748511567884) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 8559955857719852957704) (lf 942187) (lf 942187)) (node (lf 3522875) (lf 118761215164496) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155659) (lf 3473729) (lf 127557845188696) (lf 155659)) (node (lf 157234323775510) (lf 900803493458673688) (lf 157234323775510) (lf 157234323775510)) (node (lf 12819292335) (lf 972862741059141644) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 7305586267904576503816) (lf 1876163) (lf 1876163))) (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 7969930279830390702118) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 1130504671606538262) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 8560262102494514708488) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 109956263641123) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 139649654702126) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 1130512369261789222) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 7969876223440722624526) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 98965710602256) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 123158724870216) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509781) (lf 936857584546742342) (lf 123709622509781) (lf 123709622509781)) (node (lf 3285391) (lf 7969885235038023893014) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3359055) (lf 7969741127546529169444) (lf 1597587)) (node (lf 3557138469) (lf 7895981168451274506268) (lf 3557138469) (lf 3557138469)) (node (lf 106115624304824) (lf 85221681004558) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 135249057988616) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 954870333587488792) (lf 1153029265336860720) (lf 13624254603)) (node (lf 846771849111306380) (lf 8264952087519248678956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906183) (lf 16845684774) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 936828446616682632) (lf 14362894422) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 8265096207105371308084) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 101165472088112) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577798361) (lf 114359142055956) (lf 16577798361) (lf 16577798361))) (node (node (lf 7896026205551489900690) (lf 117657408552976) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 1130481580922486792) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 1044949473161969744) (lf 123709622395033) (lf 123709622395033)) (node (lf 3440913) (lf 11140464678) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 7305793448880598712356) (lf 10000375941)) (node (lf 127005338427527) (lf 864776895462899740) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926090784102505085681668) (lf 1107970730014720014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 8560036922513145774088) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 878297596391964716) (lf 7305793459875714990136) (lf 95117487743109)) (node (lf 91277957943850287122137102) (lf 116559775957036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262138234951729288) (lf 16846258284) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140753462198504) (lf 7969885229540465754124) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 12214435894) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1540295949653041174) (lf 134150821412912) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 1153055660596461752) (lf 7674737328758622568468) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10330573028832560988180) (lf 6715326495137909162008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056363) (lf 891797947497889800) (lf 2056363) (lf 2056363)) (node (lf 794653) (lf 1071984265065775208) (lf 794653) (lf 794653)) (node (lf 3408159) (lf 15972810800) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 828753594659766310) (lf 9597689991)) (node (lf 3825606693) (lf 139648446742556) (lf 3825606693) (lf 3825606693)) (node (lf 1035945575462789314) (lf 1130517865612050452) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 7969876220142187741192) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 954870335063883822) (lf 8560226106682844512324) (lf 87420906365063)) (node (lf 4362477615) (lf 105564793733166) (lf 4362477615) (lf 4362477615)) (node (lf 183625824469006) (lf 972867689868099620) (lf 183625824469006) (lf 183625824469006)) (node (lf 16443662549) (lf 130851414065166) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 7084324422609508073488) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 12885524544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1130537659237564472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 211114890608736) (lf 8560027923010472411158) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 7969822186296669536392) (lf 6715425574329711493144) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864795044384964764) (lf 1130481581190922252) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490649) (lf 639585917098639368) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522863) (lf 130855037943876) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 130857453863016) (lf 1138821)) (node (lf 855771350710796430) (lf 963853888912982040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 1130533258238197772) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 9076473698983914684424) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 774708755769425936) (lf 9445777892120896274470) (lf 84122371432581)) (node (lf 1417261) (lf 117658348077086) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 936833944711200790) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 9445705818034183798792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398541) (lf 13423370312) (lf 44533509398541) (lf 44533509398541)) (node (lf 93089501971846011145191444) (lf 100067638165556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 1130522264866586662) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8560181040999756775438) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834823) (lf 100065222246416) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 15033172044) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272279) (lf 1044943975603830854) (lf 15101272279) (lf 15101272279)) (node (lf 3482023) (lf 9076843001849941131286) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 9445480653445977653284) (lf 2483101701)) (node (lf 125905692565637) (lf 783712102170083356) (lf 125905692565637) (lf 125905692565637)) (node (lf 140750441922744) (lf 882790748645785614) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 6789140484234552836104) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1107994367903711280) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7822284272944942678060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 16845832248) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696983726) (lf 135249326424076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 17046986878) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 108862053597232) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580633) (lf 134150351650836) (lf 16443580633) (lf 16443580633))) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 10402988040) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1071971070926241872) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 127554489745446) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 7969885242734605287460) (lf 13221666949)) (node (lf 1035927981061849222) (lf 900805692481929244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 738675560972320788) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 882780298319101960) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 900827139401121836) (lf 9445615772429915291704) (lf 702640716170477700)) (node (lf 105015105872015) (lf 8264952088618760306734) (lf 105015105872015) (lf 105015105872015)) (node (lf 128656485138570) (lf 16510050422) (lf 128656485138570) (lf 128656485138570)) (node (lf 140753327947984) (lf 82472901722126) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 86321931657363) (lf 7379400270195359711248) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 9371909859828724056118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 140754333728816) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 101165136543766) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 6420241640352802766872) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575925) (lf 972862740790706184) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1071986464089030764) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 107764488110136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 1044926379994775590) (lf 10134610055)) (node (lf 7046897701) (lf 7084333437505344225310) (lf 7046897701) (lf 7046897701)) (node (lf 1035945575395639430) (lf 1130531059751780372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 7674737322161552801800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 864790095440904244) (lf 9445705851019532632132) (lf 96217938911367)) (node (lf 3288702993) (lf 109962840309806) (lf 3288702993) (lf 3288702993)) (node (lf 6510223437) (lf 1130533259848810532) (lf 6510223437) (lf 6510223437)) (node (lf 16443416757) (lf 738668407435853838) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309074) (lf 8264916043329066860560) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 936856485035114564) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 8560036930209727168534) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302683) (lf 8264952076524132401176) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 738675560435449868) (lf 4362592287) (lf 4362592287)) (node (lf 123709958062288) (lf 8559928836122088685576) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408183) (lf 114362497499206) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 135255903092846) (lf 1138823)) (node (lf 8191210140077751713934) (lf 8265096191712208519192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862534705) (lf 698139315632504846) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 107212048007184) (lf 972878680487821360) (lf 684626317392527492)) (node (lf 59926672416805) (lf 7084333445201925619756) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 1130531059885998102) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 7305550241306580729868) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389090457605750796) (lf 1597516) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740181) (lf 900818886621462580) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 1130533259983028262) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 82473304375316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532435) (lf 105562780467216) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 139652204838996) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 1130534361642156102) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 108862657576996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 972867685371478052) (lf 4630618117)) (node (lf 1026915284114751620) (lf 7379508363183486566428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 936833944174329870) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 9002749773083725561864) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 774708756708950046) (lf 1062968266563715120) (lf 42334217707533)) (node (lf 61026184060967) (lf 9371810775139363586092) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 16845946950) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248936169) (lf 747674507178983436) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161191059) (lf 6420151563962208682000) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 8265006136212335362102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 118757658394672) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248886969) (lf 738671705970737172) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759301641) (lf 7379400274593406222360) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 747682759421771784) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1130538760359821392) (lf 1728715) (lf 1728715)) (node (lf 3326231) (lf 140748629475366) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 8560262117887677497380) (lf 1543577607)) (node (lf 2617548809) (lf 1008892084881031196) (lf 2617548809) (lf 2617548809)) (node (lf 8412670170696942895236) (lf 85222083657748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 1044909887320358920) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907479523460) (lf 954870334929666092) (lf 8560226100085774745656) (lf 774704907479523460)) (node (lf 1071961176664260774) (lf 7896026214343152943150) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 9529851918) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 9371648630159615164432) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 900825483691229248) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164807) (lf 1130512370469748792) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720444884563640382) (lf 118757322850326) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119309428007063) (lf 7895981166252251250712) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 1130533257969762312) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 76974940848136) (lf 14967038111) (lf 14967038111)) (node (lf 3375401) (lf 127555697705016) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 7231952430489609371686) (lf 13355901063)) (node (lf 7046832137) (lf 9371729702649489375262) (lf 7046832137) (lf 7046832137)) (node (lf 57729259987013) (lf 10403102742) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 8781541966586139164680) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206245908618) (lf 864791194952532022) (lf 8560262136579375169606) (lf 783713206245908618)) (node (lf 3691421747) (lf 1008901980485681198) (lf 3691421747) (lf 3691421747)) (node (lf 6510223377) (lf 1153011674963247140) (lf 6510223377) (lf 6510223377)) (node (lf 65428660084791) (lf 6789149494732342476814) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237015) (lf 7084333429808762830864) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 139650862661696) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 1044942876092203076) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105537) (lf 1044917583901753366) (lf 2105537) (lf 2105537))) (node (node (lf 103914386137229) (lf 819738700165857304) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 85221546786828) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 666607514862911496) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 130855172161606) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 140753998184566) (lf 1204363)) (node (lf 1368227) (lf 139648178307096) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601584) (lf 16845488142) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315726437) (lf 118756383326216) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803498022609030) (lf 864780748853870616) (lf 1153022668266995760) (lf 900803498022609030)) (node (lf 130303739125925) (lf 9371729710346070769708) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 1130538756467507222) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735147) (lf 90169349013516) (lf 8523735147) (lf 8523735147))) (node (node (lf 114908697059469) (lf 14228414548) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447573) (lf 963869282075770932) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 1130537658029604902) (lf 5704818709) (lf 5704818709)) (node (lf 16577896633) (lf 9932505108) (lf 16577896633) (lf 16577896633))) (node (node (lf 118209782210711) (lf 1008885487811264528) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 139653010145376) (lf 516157) (lf 516157)) (node (lf 14564368585) (lf 1130538759688732742) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 129753378816036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 1107975676205858852) (lf 9463472261)) (node (lf 3691372583) (lf 98966515908636) (lf 3691372583) (lf 3691372583)) (node (lf 1728707) (lf 1130531059349127182) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 7231871349203642138632) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720907) (lf 1008895937332641822) (lf 1153040260453302320) (lf 86321394720907)) (node (lf 91276186993368266130636814) (lf 963864884029259820) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 16846094424) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709713) (lf 9445561705045130936332) (lf 15906709713) (lf 15906709713))) (node (node (lf 1220629) (lf 7379382255796850196496) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 7896107283534492270646) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 129752774836272) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153056760913526968) (lf 1153002877057630228) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 48929945329673) (lf 9371648634557661675544) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 828747552714588168) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1071975468972752984) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 13959299120) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 9445705833427346587684) (lf 2617368583)) (node (lf 7046832167) (lf 116558702215196) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 1130511268542185492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 7674674271766769500168) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154255887) (lf 13087637548) (lf 8560181070686570725444) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 864786791067549742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747471) (lf 1130504672546062372) (lf 7449747471) (lf 7449747471)) (node (lf 9224480056519836713138) (lf 114358739402766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 7379409277394614468624) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 9371846814931498893376) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1044936279022436408) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 140747555733526) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119309428007049) (lf 7379481339386699038744) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 1107970729612066824) (lf 12953559197) (lf 12953559197)) (node (lf 8657838161) (lf 9076428662987640897544) (lf 8657838161) (lf 8657838161)) (node (lf 3408175) (lf 108864805060676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1677860873) (lf 3383707) (lf 7969876236634862157862) (lf 1677860873)) (node (lf 1400875) (lf 8264961087021922041886) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1130494776001740822) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 7969930263337716285448) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 963875884313002048) (lf 9445705857616602398800) (lf 9346855575561)) (node (lf 12282388627) (lf 9371900848231422787630) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632368042000) (lf 1130504672680280102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13798700558169410289718) (lf 972855590743572494) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 8264925050528321617936) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 7896161336625625464904) (lf 3825655833) (lf 3825655833)) (node (lf 48933972287513) (lf 1071964473856475204) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 7674674279463350894614) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 7822284261949826400280) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 891797947766325260) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 82472499068936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 127557308317776) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p30205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490e1ee82a6907b04c428d81810b061edc3ff883ca4831c442b344578872115a91fc3bf05a91ed601d851b0262112c0c0880f10ee1ed291ec4390096115291dc31f062e0f2a91cc6850d2948de28785c0a46b183c30880288aaf155c2e047018e02186a919c05b244148c63ff8872a45f087c127522d8dc61e263c4881690d721dc43546a38ea21a8a915c35d049d48a621a8031089546460e79190a44710e491151c385160f2a408d1c31021489e0188568a447013c91152258cc24672911c4b308ad488621b86550a7a117a90fc4110bb2084a90ec52d02d921468ac881c904320842a8c8510ce515362a8854d0b81214641f88508ad310d431685190895159e2b385af0ad145c603c9170a437142c2b252198a36112a295c63f0a5646f207cc43901f1485e32a854308bd48560ea806901390dbe334806d08d90db61b683b706dd484e35787690eb94846008800d0345483e00681a488cf10ec233520d897e027a19bc07308d50cce19b83af0665482e2e785ee906f01e441b5209831a175c2b2520782ba14d237ec5ff0dfa212443c886ca40b2c54901c3cf07a22aa20d5c1ab1e4206fc7ea41ab837a070c79441a7835600640d352018e1646628ffd1ff24023e741368fd6a40309c413c8f94a3ff388470b826f1c2147f66f98e25061a38428fdc21d009208ca4f9c38506ee0e044f951f9826605aa8f2c5a523c947c628085a523e147de14082c48477190c11d43598a52170210ac3b3075a174c10a435386b20d4c1e551f5880e0d9a8f9c133034947c63ba85f4a247448c16251ef826605c28f6c777014147ae05280d0a3d344fc1e586db060544ce0f791330b81479e0ab8420a3cb1de42fa51e38802459a3fec889075620343fe51e18696477e44187f190ea1fc20fec1ed03f947762e985eea3b7029406751d98a1a1b7a8ebc81d10c721e443151d5814a03ca8e9c221050a00a28e8c401084d473e00d861aa39b10dc032845e90cb217c43251cb809e05b28e4c21f0cce186a8e3c13b0a9a14528e2c66700d609328e1c8790f31206e40d88770f2d470600c801f01e546fe14182d4860f359c1838c74a37b10e425a804508ad46ee30d874b0db217028dcc219006a189411451538432454c11451b787da106a224c435089146d643b881aa36746cc8da8faf04a63e728dac26b04be3e428d9cf931f8609647d351b180d202624a2c945127605fc49946d78e961b5a8d7c4350c46122422446d78dae17028d6d1ad021e040476f51ad9d26042475451ab826605b206bc5d908221d7a069c0d3001e035a8d4c4fb022d211e2048846a34f1d242ea87170eb946961fa8179040d468e1fc80e10411460620287490e021db43ae421383de084a3c6c5d10e921dcc218c4050ebd05d62a3878d0f9105be0b7801102e910be10e80430c820c8c11c40a188620eb4217409f8142003404f4783809e114a3c0c00b0f061e023dec68b099d11be03b846e8abf1d24380875d0b5e1b7a002c8750f7900060028001230111be21d855f0cd211ba8d0c40f0ec1467e31a8450a33b087c1ad824ea3370e4c3a2519988161d6a8cbc5270b81465618083caa3271bbc3a1483b809e05c23c3c7871076160a8c8c13303511d863a4876088d310ec234518f887208740288028a31b12748c1514d85060a9a001c003000245323d7c8790f5d217643b885c8f131e244334c43988a310c2e0518b8f9e213a8c4c64300a211528c3c83f102d45360a6914d0b051f3e43c87ce88d315542508468a30b128c8c1c65f22f11f4e28d8a088f171e2c3e947b38f161eca056c1f3015946062c1914f089545fe42f883aa2fb02ac079517b887611a28bcc43b08d545de332866d05ad45c621d9170a2eb1a7416d517389ca44863c787ca9057448441542518e920944333866b0ec145c6336846aa2df19ac127516d8266068a8b5c3e503f545a60b38157005105860a981610051459e14182daa2cb10ec2375163887619b42375161843e19b4128515f87be10b28aec8130f3f21bc3cf515583da4552413c87f104d456e0a688150f63217c3d8485790de215a8a6d14d0f5d456643c8810906f19b4127483190fe20c23c7c78f10551f6e43d87da9067211441b478d8f1a20ca8abc837108a1fd28aac3df03f9454e40b883f0fa145461ee913ca29f20448a6c87910711d6e3a4875aa29707bc0f980f2a293089c58d514785060b5a8a2c07f1c29450e1ca910ea2830dc41df82dea27f088411183caa27b0a0c156513b80ce026c00780f2a24b0fac89251398f1e1ea408b513790061f0643d87c08f57202408b87918f221eaa89ac0ef042944ce09d82128fd321ec3f45131887a10fc2e0512f8876199403b846aa25b0be4895c28307c20f2a894c3e302b610823cac7951062151a893c1fd03f20f8c0b8512585ee0d2a423c1ef0316084a07cc63f08ad03de07b801701f1202e444841b0f271e4c40547e78f261f9a3bfc77f108e17fa891d11d0ea944864308884a23f0b1488ec8850fc721843f147dd90fe1f7288dc133005144660f78214a22f142c29a511590021f1643f87c4a227221c3e6c8450f9921f643f887ca2230ebc1b4510f87b6109a886c3e10551442e20f910990fa21fc400442387ca07f20fdc1ed02ba07ea210c1ed03f50e7e211839f0841441e1be83eb0841441634783c50b81) (ReplayFast.packedGroup 6 0x8d297ec07722f546a605b80db05ca08248d492fb8f521f2a8f9c1cd23e524ce49b80e112654be631b92f7808608da42fc4ab10bd446e037911a826b04d418152f580e6471294dc52125354bce32184ad247921c60388870a5e3012411b454f8c86153a971c04d25c54bbe3218051257d467603a919c86570134320832b04714bb602584528abb15748b2468d8c86014422c428d8d1a0a32975c133064205c22a7c05108ad152e2a7854b0b814ba62968782a5cf18d4257923ca5cb0144960452f809e14ba24ec63509394b8e31b92e1864208e28c6c07923194b7e03b9182a5b7197c96d527d8c6249f296ec2f906d54b6e2518336893b127422a52d98cda093240dc81b010d0a8618e82a0a36307548d852d7897e010c90a52d58c8208e2969c2f9080e0daa968c60122f14b3e0c3813ca59b01a40e9809ca597010c03592c0a59318dc11b52c7a38a460c36452c58a36112a961c6ef0a710a861508232a583198431b92bfa45e093411c82d1046d4af63218238a5770ee415652b98c8608da95bd02b0a7e1e1e3c3881ea4d304c4051803324d14ad603481d3012d49a621b926920554ace0218232a55301b4255809aa53b01b4925527387c6108282ec13324e647ca438c2d310e13da67b4853f20b9498631192a8a057018c930438f871e109a769d02b1da54576099883aa26b19ac12650538516186a815d29d20563e5a7b1d0531ec540ae815806b22c54186201842ca05740ac769504b8dde14c2815d29d205540ee31480a3006e0a6405d915d089140ae7cc903b204a01b4815503ba26a4acc7cc904b00da137c830916504be199481d52b389563e5a958c40b07954abe30f8820a55b0ec40fe52ab8c3e19ca954c551235d4a9e1928530a54b213c33952a3880210aa950c411253f176488c502b89be4594332902aa0c3137c8b2866520c146be01b91aea53b13747cc529b8c5a112a94cd0370a8240fa94bc045252b18d422a529387be1082948c403041d41762a1905c9ed33d9429e8f68a51f0bec09e528d80d6026a945c21f0cce48bc014928985fe04f243ac8752086408c12f9030a50f14845bc50538a7e15048295135a26a3b4a942c39306d94a0e2e98210a26b4a0489a8f988a5f14bc07c528180da45ea42fc06d10bd49fe2ec821699cb338c67285c0a283101c8a0527d89a6112293dc72f0a6d412e828902504be40d2823d04b20a2122482352798cca11b2888d111085146be26991aea42f1d1c36a8744a26b13747cb504b88fa11cc8254329865214c2893c63b08a944962038368a20b02fc014487f881221ee2e9911890f31de405048778b5e14d243ac8752072096c814487584c609d481048718cce0932437c86f209e11cc824486f890e11ec823400b8f62002a430c66d08d9217e32f846c8f6b06d43da483d836a20f2425c06722f121160f6912684a3087c12848438e9a441241fc437242d08a610c8228888b10d42224447886a111a226c435089920be1ba91248483086c120445f886e117a406c40d22691eb640687ac8fff2114421479b8ffe1e6a3d0c83f0f411ea643087a88fd721d43f5478590f61e12412c87b10491fb643f87ec8ff7217c43847f990de20ba3cec8790f391df643b877c8bff212c2ff43ab8ff60eaa3c2c7f90755002e3c2800a8efb1df400552778cca119a905c587241548360ef920ca467120c919433788760cda11dc21d047547663a591d8a38f10fc8e347bd887a1ef23c1c4390f0510c63a4843088d301dc234519f8872467a211c1ed084504f60f8813c8dbf1d2c36f428d84420a323acc7490eb11d763a4875c8ebf1d243af424d843e0932125c21f0495133e21e84ce83f307b40fc41ff83da07fa11cc21d047108d610e8234846f087411b4249843e0922229c43908a5116621c84588d1f1d34347446d887611b2181c2230605145621f851484670874119421183de084210bc1ef042d083e0f7820e88ab10e422a4451887211428b7c07522dd489603a9224a34f102c8d340d78e92035a8b0c07922c1462621c9188a4eb060c014527381c600a290cc6d50e310ac6311855124310aae15583b1056149c63888742a29f127c8bc45858ad2453c2c2526f80da459290cc03b243149b60b5801f019949ae03691c58cca45e21b7c4a90876154c1b7512d8c7648f2168c40722590b2e09c81a8849f01ac10f91c50cce0b2c168824ea46301ac91547d58ffe1f52127c24f06a30d441e54181868a060240bc045096a48522a8c551102d46860d4801f01e91ede2ea91a08303060437f92310f6d45be10f836522dd49a63c0881ca4cf087c1ae866b049548ae10f922aa43310d43119218a26f44dc20c5261886e4982932c07922c5498e09b85c0889710d4225525f843e497a930c53f08bd20de10f835d106d497e1ad8836a4bb029c2e0525780e64592915c66b245521ce0ec92568aaf156c2ab486d8faa17fc3ff884a8a4b14942e048498cbe11ae21d806d08d5002632886850dfe21b443988790ffe21243db85ff0012060242ac87910a9496e31685210dc948e614c862909ae48e292cc1db24af010404e52238c6a488a92ac5d10be5488e29692228fef21fc3fb83aaa4a710143b8842ca4a304c40da924f8a3600ec0a6524d83b6010404c524b8876197c255846aa493087c41b52478e220db2922c1cd0139)) (q (ReplayFast.packedGroup 6 0xecc1e282ad1172332401581ed178618a491c84d710b228946e7d1870b9611326bdc3c511720eec31582db199235ec04881210d92460c65c84db196935ee0f981ef078a0eec31580f305b5237e290830d1549234e4698051008a2eca469cbc30086338242dc35b242118ae469862b19411e2e5d993fd04ee09343308ce88c5718ac46993fd04d209ac126866117a518ae5f588b907660f1415688d319923034022862b19c2135c54c82b711be335a315c04504d6094c31584d71aee33b4680462b84a618ac0208685005607b454c8a250d2a0ba442d896b0f16023c46f822913a605146294d1581f6310a469c8d3199133b6330824c91a707cc0f8918f1172010c1d983c5055a234c5d0825d17e6093433082771811234e0f981ef0532234c26b8a9911be03ec9fb48df953216d41dd824d0cd61d843508ac491a72f0c12e8d01049a1984463c2771aed22e61d983c5055a36ac6bd83b3078a0ab40f883bb03e6234c60688b905ae087c46f8028917330340f881f3118e22e46e782b71a2a087c014860f049922e646381f303de03ec0f881f327ee087c01484391171303667693f5181933b614a829919d94fde9fb82b9056a34629fbc5bf0b6a16ec61182b7188534fe0f981ef01f5234e1d983c5055a34fc4698bf69af70ecc1e282ad1af634fc5fb93f711a7336414d81f103e6234c26a84d71a6634ac21c8029043e182467c84550962500e12b8bbaa7ef0ecc1e282ad1b5707c40f994089af736ac1d983c5055a07c40f98d7b052e0a64a048bee9af736ac1d983c5055a35ec0f881f327ee500c46994051b864ff4a04c237043a181c014540787de1072469c1f103e6234c46a8028a80b501426a84d117f9501660184d71add500e1e281f1077607cc0f782d5118e22e401488b72806234a45cc1ef11aa22e4a01c0e1185e135c5f253f787660f141568d7b03e207cc8c793f728034fec25b93fda7fa094c1348bb6a7fb335c12e8bb2a7f74fec135825f19ad4fee67482531a214fde0f981f1087200a430484549b8704848a54dab87660f141568d7b03e207cc68a8dab005208746e14dab87660f141568d7b1a2a36ac6e1c25319d936ae30382369af707c40f9821f0052181c9fb8c0d1af608dc6764d7b887235ec14a88d509a636ac13586b91b854fde9fb829711aa4fec9fe93ff84d630229fec439052e23549fd8bfd09a21ae460153fb8872135c26a8d6f27f309ac35c8d76a7ef181c21c93f70532235426b823719c14fde11b8bee918f07c40f988c7118a00a29fac29717dd4fce282914a8f0f14f43c39220a5df19b403c92eea7e30c8c11a53ef8d5645e29f6c5d70e22067c2b248058fe220129f5c74d0d1617029f4c221043e0b529f3c0ab014a17041da81fca7cb065c0ce8028a7c70a2416d53e185de4f7e03f811aa2470a0406f9122a7bb10242eb819f04254f6e204818b041d4f662eb818d042120d6272878f10694f5e2eb818d0425448e17283fb0d42448a9eac4090336083a9e9c5b70b6215929e1c58d278543c68738e8108f243c29e8c473091639729e7c58f26e94f3620782dd8e1217543ae42d985ba0ee416c53cb82ba07e29d4c3e327514f2631f873ca78f1dbc9e2c6ad277d4f0e0ae8532a78306440f453bf881e1d7a9dec0e127771a8416253b98eea17c288fc6a1223e1d5a9dbc66b04954ed60a793b38a2604f29d8c40107be0e6c3bc842aa7330e6c9cc53a587fa1bec9d253af80e209229d6c3fd0ea94eae2e885f0a753056c0ff47e7858a1f9c2734137826e4e9e36c8514a74b05fc3ab9113041549563b99254a2eb03648ba47e58fca0b129d1c39708554e8631e8234a73f1c2c3ae47e58f9a1f929cec23f057d4e6e1d48310a7330f7c215539189d64e429cbc5d10ed617c2148c3a905220c429cac7690d5a48029c9c5a90be14e462e785f2a71f1dac2e8938d8a0e17ca9c5c24323e94e2634c93878d2e186a9c2c3f10ea54e0e1c091b6871f0ffc1c753818b364dd2123c24705ad4dfe3bb9322a6fb4c2c2a340c1818e03029bdc5a926e903060608028a6f3141c09653778c76115a9bac77526954dce0b18534a6e3108c21080470186053c014536f8fe21f229b6c63f08a94dae333824aa6d301c416d530587ca4c129b3c50f02794d9612b906ea6c7090c07482d4a6c303240ff82ad054e05649ae535f854e4d7631e8238a6b70f74995535982b60cc29abc3dd263d4d562858562a6a708fc1a45351819207fa9a7c77726894d361cd8878a697141c2fa45918b9e16442f8534982c60cc29a3c07100514d161cd80a0a6871f8c3f953418eee10b2986c129025a0a9c033930ca67f0384105533da242139a99dc3ff0722109a99cc5d3108d1ff637d82f70ff94cde1ff839108554c562069314a66b444c10453338cd2119a2a4d1570a914cc63508754a65f05fc22e917304154cb63aa882b09cd4cae202877308594ca63bc9322a64f174498b532582d21082991c39701414c862e7858f0be11ff63fe8756a63f1004216531d88020b6a98dc6fb0ea54c663bc9316a623173c98853178b3617c298ac0eb10f54c4e2ce85f0a623161c2f8530f8cc2092a3f3c7e710594c36021809ca61720cc44353098c8208d2983c4cf0b814c1606481fca21f14d4298804f224d0e261ff8389221d4c0e1c880a0a603013411952ff8c6e) (ReplayFast.packedGroup 6 0x6940d88c848efb1e742c4cba1185621c426d8d6280b300b46549235005631a49fa81430c660a3c14a80590f321e5c8ac91b50b121df435881f303e2463c6d5804d0f02136c6aa8d6b18c24fc494d8d988f0335fc0a08d6325364fc46e9477d8b7e16d42dd8ce519ba016c9fe9225245631ec41f8cf48b1309cc65440b18d6233c202ccca9246a31a49fa81430162016c02c80571a0a322c91282d384e63552058cca9052a00b491a8c1518d24fd40a1808704ba09cc0588d0519c6355491292e3191606c463040b1886e32a417682e104e6097414a81f103e6136c26e80b1231e335c678878b05a63082058cca9052a31a491a93f5028600ac3588d7f016205066788d6325c631c2058c02d078a0ecc0f683bb036206fc3c084c3016228bc52386bd0d6210a416b9225193102c60d781f103de02c40a38141088e203c3be89110b121ac40d28c988f0304fc0f68a4f028e1ac44eb8dbe828707c40f681f303de30245e98da71b1e00b460a847f086e016c9fc8811052a33a410e918f098a35dc5278907121202c4014804d18da050c3cc808704ba09cc0d781b11a22216c6af4143a2b21e040a18446902330245e98da71b1e30549fc805b08fe00b40f881ed03e609a4674821d231e13146bb8a4f15722424014804d045631b458b81450296021c4088446a7f307c40f984d31aee463c55f451f80ae06c4043879922b2147c22353f598d233043409182a7e71ca42b253ef8c660f042dd86870c361cc439486dea54f1ac4608527b9a12340466b84d3052a2ae291acc69118e330242dc85b1929458e68c8d0509c2308a5fec02d00622ff28a9c51b0f0d40ee65884791969373e134827319b9370e1c683309af735ec24184791ae535ee6b5848f1b1500be017802d17dd34ae8da853b08bd347605c896498d332a413b8bae982b04440858c02981b013c8fc445f80b6117a603c1f103da01340b64bfb8d0e4722453c25919b122962b681f10b7607cc6958be918ae14cc28d81b5114e22940144be983e207b42dd816d254e05aa40dc83f0362206a5e1c1f103de15540d24b7d84560a9a256c63b095a11525bccd37087634bc21c8d2b0b6a16ec39887291a8e14c46a585610a3214f448c4abd83e207cc91a48b9917234ba551c75116f9275e2dd927b16f1234e305869a918f1afc01548b99a661374613402b805632a22d0c44108e216848a984488da3043c269896a89ab02d455c402b998a22e41d983c5055a16ec01584d5118e0a6436889d7008a01042998aa301222af44698bc31ade5014087896a978712f41358d76957b0a6426b8abd12d62fa4080810f182e370c6324aa38b7601140208533118e0a645e184d7157a2fa46348aa3238a31825f4c51b19792f0e2dd8045008214cc14c88d31ae64fe46b79405021e2ae455e896b0afe023c4e94ba18146040405d4aa388ea2ae24ebc4d5175d1b461d983c5055a22e401584d5175e231c0228cb1008a0104021829909ae275c62786d118ca043c4b580911572094c2398c5318c2199c9f7824c8da3135c25d91c51572318423b86d118d9275e46f84bb238a2ae44eb8cb508ee330246fc9d7008a010c02088df03da28949fd88711742274c0a2814715461bbc55e4ba1811e46b44b549d7808a010c020872f11bf07b451283b3078216ec19a85371546052c55e48c7974201140218041181a2fbc1358c09118e1ae4a02872f17d22ff42dd8c070a66146c55e48c797d22fbc5fe83b3078216ec60a83350a6e237a26ac4d517d518ae0f981ef01f60b4c12e8bf289ab00ac45c83b3078a0ab431584d5118e275c13b8c3d1a7e0b4c12e8d1093af09dc4eb8d7700a22afe1348ce893af042c23c8842918f231c13b8d8e918f042c332917908e2126c46393f3053230bc26b850512d5231e0858843118d135631589d709aa09dc6d349d782160a6403e83b3078a0ab4096896a8c5709a431545a183da28942dd814b028a2af44e985a10a651b464eb8ac28c5718ac03e93fd053222e41d983c5055a07c42dd81f3231e013431b82730da24fc429b825d1a02314c68e84d70a422af24ebc6b928091b4612e8cfc8c5709cc015865b053222e41d983c5055a093436886a70c55210e26b903a8da3196c91783b3078a0ab42da85bb19ba48949158c7b19ea1cec67385650a8206e41c989d68c5700541d983c1009a18dc97f91c90c561ba4198462b878216ec91593f4805722e4009801507660f1415685bf0b6a0eec1e085bb108618ac16b8bc304d209dc1398abf005633c46e386d11ac52afe1e085bb17de30245fd86d18c6e19849159408805716fc45c85b50b76210c1e283bb0c560b5c5e1826904ee09cc6bd82db0056004c00a83b3055a1b446608abf09ae501496d8d6a957f16d42dd8abf1aa235ac92f922b22c61cec2b24abf853207b451286292472373c42c46d18da235dc314923909ae11e4468c859230e1122368c653086e0a643428661157e33746a886370c5248e426b861b10a62344368877e957f19841e085bb244a48ac55f86372813186c9fad3f10dbd2afe2da845b0b7615ac6708c7b19ea135c2a18abe9af7004c00a83c10b76014467493f519b92f0e1e283bb0c560b5c2da85bf0b76210c45c8013002a0f046bd8bc30882234c135826717a62efc9fac6610c6a48ac30d87310dbd2f0e6bd8ba10532))) (q (q (ReplayFast.packedGroup 6 0x22c36885bb096e4ddc39d853481170a94016806700da0eec1e2806b05aa02f4190842f03da16ec29b894f1332050448993f70116252c4be89370b7e16224ccc02d00d61b424a7c02d00ce01b445c4913878a0ecc986809e920f241c091802d00d61afc368490780b205dc2da85bb013e025c23884bb097a1294029806700d6158c5f485331222244c31e8237054a253c6bb8c6d1b1e241c6dd494f8436193c12f8c2717ee34dc697926918ad244e2dd85330b6a05dc2b18913129e26644838ce704b236ea4cccd8f04b2338a4a7cce104b235da489cc6d04b2313a488c5bb0a6616d40bb85631a1a34146808c53120f14fc28d81b51429239639d833091bf0f141d981ed03e6033c06980490551231e091803f013522b60f881f3043e01e401448978b3e1322017c1f103e600ba253d2250cc216d42dd8079245645e48b284a70ac9216e19085349097353412e8d249047350c12e8d189037445420e45bf8f2e16fa408c07925b11e7640184188f2f137c26e8d948f0348ac2b245bf8b7e16d42dd8c371886136c61940b1987a02c46d346d19952330412f8ca48c2b07c40f6921c8bef17dc67c82771a2117de12e82651a7516865788b5f05ce33e411f8b428a3f09cc67e41418036007432d93ee8017002c0a640bd805a32a45f58101021630740338bae812302f40488477091a362a05ecd6b1aee12046b94091817a363a02cc63b008a12c422a402d80b232a4016821d043e4fea016c02d0a3e010c04881411951147e048802d195207c40f9802904ea09ac12f85a1012e181c28f45a1812232a40f981f10052181c015802d0a0a097c1358275013a147e55e8ca1194a32b411c838b245d02f623a8dba8123330402cc8c7005700ac04880bd00b21ac46d34059805a016405e80910cce32a4015922f0a3e18f4021823904ea0e346ac45898a2e051c6038c648a3f02f4654826b1f3102f628f805901221a74016821f0efa08f405e8d6b09ba17da05ec1f303e2016410f80bd005232a4048887117d6043c2698129112d02f628f8ca9017a0164016809110e2010c1358c2109ba338a28fcca9017a0164016821f03e207cc21d8029008605061358ca0817b00ac02c802d043e1df404886b110e232a45f583c503e20ecc0f98d7709a600dc05e843b0052010c02082a719d231b414a86310b42237c55c84871b7502f661e80b189ba363a048ccb9005a016410f81f103e6024402180290876147a048cca9005a016405880bd043e1df401583c507660a9c30a81410cda1e5c2c486d1012245e22c4cd7704d633820a0c1410b12134c3688091157211cc2448d8e8b1316246b5461583e207cc01486070c2a1a6a05ec28f0f1602f43c0478b808636aa05ec5b50b761e2c05e866d0f2e0a54674827519ba497c915916522f212a42b24797a7fe2fba3c5c45b02820a5426d8cf08f03300c14a8f988c571c441b540b1878a0eec02c8661005a093416d80b10a3f32e465a84db1991117e0a38c4a828732841338cac816312ac42540598162016205ec5bf0b6a16ec5ff829519c9016602c8ca9005602f40a183bb078a0b541d98059054e07b422f88c5115a02e4472445f9952117c02c802d0efa18ac23893fb0b7e16d42dd91830a3d1df60f881f308720114014462b9952050c1e2845f07660164153802d0b7e16d42dd93fb0c5612ac28fc51f1a0918ae9fd85bf0b6a16ec8c1927b0a3f094c672414380b2050c654445f816232e426e8c1c888f26644a780b912d1050e5f9825317dd02c61e28059005632a41dd8d3f01620b5a05ed3f701631ac49fd4059997207cc0f8821d005a010c014805919522fac0f981f1043a010c014918f196216ec26984731212329412f825b198232b425f92e30a6632f4625851b1225016621d8cb4805f08740218028805b0f141dd81f303de48d49fa802d1b0e111c6d7802f05ae03ec2708c36805f48d40168bcb27ea361c0178ca9182a31a40a1805b03e207cc13482731f3235648c792e3244a48ac6b78c65191e36d423c881a805b117c0168ca918d248d49fa8143005602c402c84d317fe02f40a040b188be32a491a8c6927ea050c01585bf03e216d42dd81f3231e1ac405884db04d233c20a0c14117fd00be0f881f3005e463c5fe402d805a117e9fa8bc7088e136c5ec4447995200ac634923527ea1ac40a1402d99524fd42df81f10b6a16ec0f9802d08fe122c6b5918f016309a4672402d995248d463493f5028600b40588bfe8283136c60840bd89ba18ac5f240b18056136c95340599ad61ac42c4402d995209a4654923518d24fd40a1802b0b7e16d42dd802d19ca136c058402d995248d460a8c6927ea050c02c81f303e2463c6b5802d04ba09cc6828d55244a4b8c645851f18c1016691a81f303e2463c02c802d1952305463493f50286016c22f881d104645643ce879b174202f4043825d04e606bc26d85f7088e145c0a38c07028117de6bf85f7185d05060a08c5310e2305a22fd23500b232a460a8c6927ea050c015827308bd17de4388d0088bf117c2fb84db09ba1ac42df83c50b6a0eec2dd81f303de0b5c68a45f783e607c48c7802d244a1ac42c484db0282147c64c458989b635fa22fc05b005a097467e877d0f32021c22f88130f3e162222fc1af03e607c48c78d5103de112422385f70a2e117c603853b18b6) (ReplayFast.packedGroup 6 0x2dc9f04bd98d4e1aac30d4bcf87ea4cba5e5c3f92351053601c814c8777123c1dd4bc783da4f9a148c3d50521266637789989787142c9e148438202210a5dfc3e326b100d601a927c976700ec9624bab87ee4c6a3c5c06d0f152e6e03b8bc29707123c9134b7980764a6a2aec6650ab92d7e03491f285430124150483f80c620fa406c1ef10192d3e1ef81fa915b10ec4564b4380a24ae258bc4b7252d218603c88608477014411d4abf87fa1f1443e8abe95e3100c9eb4abf8ea6081c37981770ac92af69cd829c949f174c9894a47a31244b41534a15884207f4052916893af059c0ff499985f205a46e1475387fa1d4a4bec5d108161d724a7c3d105e210624a6c3e526e124e617d883c926f03249d4493188120be40c5838b12531c2c1b549138d5a24463b480d682eb05d4103490786f60e7a051c20925f60462019c3e303f5002e0518033001522e60bd8206914f1764208875c914b1bbc9b9484b831610241b3483d85ae0b6c0529346906b056422b48238ec61b2a3e9c40f0d5a1d6a3cbc75d0eb20fa434e933d04111c063838700874b10442ec80d70eba1aa4380434f882249fa19dc3a907d6106419d82be869b0d3c1d2834c840b45cc1024545906a15120a6c51d061a05323c5c4a5118d0a8e31e82a3046d1e2625b8848889700f4318844a8dfb01a409981cd03511b4636886fd04ee099477a46fd9e02097477d46d19bca379c12f8dee8d0737941298de28c2b3bbc77a82571bcd08660f881f3043116fe03780fa8b77019c36845a18b42362c6c384871ad516862d08d7308f635ba2d0c47508e6368a28fccb1197a11d465a44a7803a473a1ddc1bf0fa50b4e1698939028e2532169c14b029224c210cc21d009200a20a0ccc50057050401585f7043200bc0168079028200ac10c802f005a17dc03882d304ee30f46c784e109ba371c35a8da685a7050401585f7043200bc01680711a5e309c27084dd1a861ad46994219843234ec1388cd8843309dc55f402b80562eba0a0c6b100562ebc0a082191a8609cc6b14219805608640178baf028200b428f807905a601c427083ba85a70b4c69743bb985609cc61341418e52129c10c802f005a0034319823900562ebc1dd8d4b04e609746b48d21028219841c68614894f00ac10c802f175e00b403a807700de147c0a08823094e1384697825d1a09129e613825d18450f061c68399034d0eee25383c1077619841b885b50cb61d8410c8633005e00b4006823900562ebc330851f06464b8c32d8823078a0eec16b865f0b761cec33c8737072e14d49bb884b1af61d442d044a7843200bc016800d259218cc11c801d043a0f042dd85bf0646129a30ac3c5077601c416d824a8b7f18cc10c802f005a003411c801d00562ebc10e83c507760f042dd836b0a3e01c412582db0d0e186c37486de8a3f16fc28f8cf88b7f09741308d26894f1b7c9c3402f809200ba10cc02b0b1208645dd8bb304ce2efc912802b04ce2efc39b8be3175616d41dd85bb0e761ca42b28bcf17be1d742a086bf0d622f2c2f68bd90bc21d445cd4219805616242da85bb043233646e7922518f61cdc39d87290aca339c67a854119ce33dc2da86bf0d023e642f684950bc22e0a10cc26d04d2349c30a84a70e6e0862253c3c50776499c9b4922a84330eec2da86150ebe35346a1922519020864330821f0c660f042dd8d4b094e1cc432887511a5e15ac6a386df086e150c369862f0b7d1856330821f27de1cec5bc45bf8dfa24a4341861a8b134ff467c940319b10a960278614824f011c09341438f12496a048c1cd012d00be31e82a5046d00ae0178ca500d600ac654802d0f16050a017c02b195a096c654402b8b6a16ec01581af03b2077c0e985bf005e087c915877d0aca16243cb8861012231dc65a8cbd189632c4667806322a51e5e10f877d03a6077c0ec81f103e611c40498abd005248bc21d833918ee32d46258063196232f429f883c8b131984058c393245d00be01581d303be16d42dd80b1005e4fcc42f402f8b7e02c421d802f0b1102c62df80b122961b4608e802c816300ac36881d30b6a16ec0ef8563078a0eec1e0872906e21ac416a80b08b7f00ac0e981df00ce01ac03686d10b6a16ec2b183c507760f040a0872905be0dc4058c0b122c616fc6198d9d1b2a362c15e83450a822b5a2dfc3bb0b6a1d8466484e11876311c29f834515ae1a845a740b1983216fc645402b805602c4033806b00da01a463e8c811832322c12f8796816300ac0f881ef005a00fc04e8abd0f16229463b81a503460d7c05848a58b12467463d8c8104d632523c5c2a50f151e5e64a81410b7f138464c40b18b6a16ec25584bf0ac1022e2d285ee805700ac006803f005900ae04589070b7e00ac033806b00da1624058873b02ee16d42dd856317d224441298ed2816305040368067114d00ae2df808b120e05dc2da85bb013a025c015811d0162162425584bf0ac62fa44888ed304a6229469b40b1957a05dc1e281f10b6a0eec2dd81f3043e48ac126802905b610ec2b58ed3117209ac35880b08b7f022c4838797013a1df410f85be8f2f05dc2da85bb00ce01ac036858902821ca42b58ed3114e094c68487971845229e6998797184d16269fd85888b7f12dca0085899a76229c67c408b920e18f42178239046e0c84152802d00d6)) (q (ReplayFast.packedGroup 6 0x487601f8096a3e7473c5e0827517a9473e5de8d2904f234f28dccd2919f609845de51ad807e02628d4c07f047e384a8d0c66b00e209328c7d21100d2025a8c5c76d085545d628a85c0a2e70ff45d5817f1add458e8b1826d04c23e428b1ce1304aa3842899d13304c6098471051339f5e09e4709431986320f2a88ec3fb223944ae83e8e4b04da40ba88ec6a10f9e44743ab4f0185f21c2c1b447d780d206a20e5c1cb16e60e5c3eb4efb807e0a9a286c28305aa451c06c869d0a1a08226dad36b276e1d6a6acc011035133de12282d697c7100c21349398bb233da412c2db05aa199c3f6c06b245d1f5e0e58b730eee072c3d2c0a116e5189675e8e5501fe3bfa286d113275909ee3f687b8848f1c2c45341cb925a24ac6df8a1d039636d40f682f3070e09ec50e807f01fa2d447dc8247152238540bc8f4d09b3484495a4247943a01fc13e892d12560a0c0f683e101fa103412382a7055202bc0658691171e13c408d87a5104a13642e48441172a1bbc0b48537066a14345ec8938848f09f4141822b062a44ac3a5874d177a2f6430d8247012d157e206912a84fb1a645f1427b871a374a0e5cb0307da0bac6df8a1d1b6a0f8407e807f070e458c3b1855f0c4a0be44cc838d172a35643d187b90fae072c11e827b1522385c06d80a3171e044c76c84d300ce3f3c022809684f710241b38177033e07242b98b9883970e3417c827d04f619c4112832d027e072c2b685730e8a1c445cc4d5987c20e3417c8d5107da24b449581ed0f8a31c454884091df608f46ac83689df70fb43ee82eb0f9d1be62b985468c4b2c0c17583ed143a0e1c2af8d9916a23bec20c83a30742287403f8f010fae09ec13e87a3051e0c143e787e10fe20d2437c862501be44cc0898673231646e2780c7dd0fda0b043a883489df7366458183ed05d620043ee87cf8d423bea2afc763125a0a3c1828b9f0ece222c3e78f0105f2102c1c6870b1a7e35442af4f019606037c50e807f1b323c043d187d7022609f48dc827aa2c736fc50e838716060fb4175839f100221f48b18b9f26622c0a8b1c7691e020e347ee4f018fba1f145818d991e0230828a9c179069544e622e90aa8abf157c1b486a5239144de9db9161049201d42b3513381be414e27a81189e03035c34e8efb81be0b1a6e9c2f91aa20b443a58dd29def05f437d834c833b06741084bff97fe2d4277ac0dd014527e61c3837b13f109462ec841104a1308650e8b03152230845a84eef86fa2d426cccd9916a1379e89b81f49bc717245ca4dd385f20b44203874d17ed373e1d184189b8f1bbc5ca85cb14c5058e37781630665370e34084c89b7f44a46dacdb514c536ee4898a909b6b17345c74daf815e07fa6d5c37b08310e9606b86a50749369e2e58b949b4730cc6cec0dd1a7530460598ea2855f0ee41574be9959630445f4894e98232c0c6088aca9b3308fc5814d95809614ca6c7c06700de078a613cc271111362e2cb92490acd361e0c884630acd35fe178841f1af720043e28c3292730edc49c454588ba15126bbc3ef186535be88982069ad708941994d69844632f26b1c6ad01ad357e9d69175041135665f78d558e9a0a1c1e54d5187c208b4376832e8f231e4408c4d4d831249d26a5c0670135351e11f8ef69a871bb41994d3f8ed2480269dd1390f9534de2b885469a67060c9b34d2f98d234ba688c7ed0fba08fc1bd8d109a5f03f468c4d278b1a142c9034d2583e20bec8954cdd81de33725dfc3e302b62efc1968641046e01240ff4939877e24e2690c0db07f2082268cc0f71dad345611f8fa89a234d4c1d482be9a1b08ac8ed4d098da6050a682d119014a316a680c3e10d3208b41574cfd80ea093267cc5d9108d33de1e591190152316a67ac15502ca00a23f2c40b05f21a043b4855f24021c2c3f28745234e1a9435488a706d20dac2d584a72392009c0d24cf1a22a080a674d115083d339e3b487d30e0e1ab4900840f05063292128c25100e24a7a672c8010f8a468a608c2811821338e11f837b20cd313e453870b189d32861df83b1078a3282670c3bf07620cba66ec0ed005133660a8802899af084c89981a8998b0bf436f414382862de2660c37b1f71157e17e86e90abd1ede38487b6997b0bec01447e58dda1cfa38ad1a307f21f92389c7150e2532a661e800d008a459426447918f222022652c2d7191e0b6a645c421191607f2650d13f20a60f2a64cc3ef07d629fa64ac2eb05e22a6a56cc3ed15b1323e038922e9917011c0684c8583fa108402391ea990346b47518fbf02063b5a56cc3eb15b131f60868ea298f70bf41e54c7181b608225f9cbf3066931b61e5913f050e186a634c0df01ba29ca632c22d0555318640d91a498b7084c88c806f01e9315e88a841898a7012c22c4c4f8bb21044453821322321c2403791a0988f007c0d44c439c2a30ec7d34c3d899649bc2604c3b80d6092261bc3a9058130ce06e8208985f0c541e547618bb210443b047138e26186a615c4f10231309e3c9841c9847036488c4c2181b630660bc8202982f1e4c20f4c15850e1a3a608c0df058930261f19324980f05fc1034c0382c614e25ffc37d1f712ff61c3839e97ef186c5f7824506d12fce1df82ae97df1c14387861a97d31f744004be58f5a20b25f1c3e117c52f7e2788bde97c708b414182a897bf) (ReplayFast.packedGroup 6 0x51a61ee933694bb051452e5121a24250d268ac3771a29519e00c8170a8cb0fdc0bc8d6b9ad6081a189c3cf0625518e02682a6a8c3062c0f2545f809647aa72bce551cae1204728545d8e061c349c451bb8cd246eaa2dc28105ca4e1aa2cc28107aa1e12830c3df20c1454e17b837922a5493625d924ca8af1a84a1a4805801e007c0b8434985ee0faca088805069151560a28f20a8a70dd462b53e98042006c9f4541786ea505aa28c021003603c2a27c01f003203d2a17c709285d51361bc834aa8971ea498646dd8dba144c181544987fa35eaa23c3fd18c151161808368a8870bdc18853fd87e24ff2a20c4a5013150fe1fb93f50df605f48f0543d9d4a3f4c0878fb8a4331d1490c87469abf1f1443e8d5ea8770de41874a5d82922972a1cc37516a150de2cb87110e8950d627884e6a86705f4a12543185fe0daaa17c58b243550b6201942b87ba10b21d3c3a7100150a637d882e96a70fac1f88b528f571eac1cf54278cbe186a3f5c3af06d50eae3f583aaa2230ffc3b6870b222149b63b48246859b011c936428d859a0a32a12c3f70df647845d551a1a7b6062c8d0884aa8470ff4619542184860b52a0fc049283b18dc11c51d986021b9c8ec43a78f8a066a163c04304710b0e16383a70585506e3888193248e204494b54198c6e0aaaa0bd415105d323e3308c8ea82b201420c54138dd61d1aa08c3eb0839357e1fe8d5ea81f01040b54c0787ea301aa06c65d0e314af602892bca817020c051536f82fe0d2c9b78206a7e71fac3e4538ba7162c341c08b36a7170ddc1bd8b12a68f004400c8096a2471bac30d4dbf855a0aa46d7c04925a935660108013019d2ffe0248047065915362a68fc08fb3041c70a47c18fb220023abc1cb1ab2034226cc00d02d90f668d593f687130b6c16b807123a9072e00b800d01a1066e1fe820882270f641c4891317fe2e7c5b98dbf2246072c56582f107120f6407e811307c6136470a411383360e345a881cb15960f441b982f107e2106440387a910061f04400887d268e298c0898da703ea1d5c377813f0df64eec5cc4bff872e066a26cc40d09b1066e1ec838917fe0be40cd940b16e636fc50e81cb01fa448c1c38e17243a025c7528041268e0f8c6d74bffa8162dcc6df8a1d03962b2c1788bfe940316ac26544d9a44e03bc034820e87130e245b98a9107de072c56582f107a213641b9862b9af6106226cc3d909b2101c17c838916e636fc50e8a9107de072c565862b10020e1c4a7462b96e60fbc3e288b9040e18ac5cc44d987122dcc6df8a1d15220fbc0e58acb05e20f445a8837d14010e569fb804306590e261c48a9103962d44a058395143a4e2c26c462b82ee18aa500c41927e6200226cc0fd02f201fc7a684d91c2927e64fc8b3706fe2802a05c3d907b64742089c11b09be044aa04c3eb0831501634e80d905b14e2e1778aca8337066c9c5540388ba42a2a00c16504620cca96cc67525b14ffe03a82d8a7fb309c3aa53fb8442087c16b53f9a6de0d1a99ad3ad07fa4cd29f4c0f327d14fde19693e1046d370e2d58dc2a7eb1bec3ab46e985f21bb43748bf6a3871d348e153f38f8a1d4a9f8c87d27e21a749d653f187ea1f1443e8209068603643fb827f05b54fbe27586c8a7cf066c0ca8028a7874e7c03a82d48ea70fd4619434387ee1d4c1a1820698f71d2c63d539f85b60b54621c667245d0f661ec838d18854c6e7108e1304b23842978c4111a09371e00680f4851b02a41464c4383964c6c6e38c43224701fc50e4c439b32310a777c4432149371e1cc83d89a5f0f4420f4be98f9200140e343d997d21da41ec4be987b21d8c0e58b031596448c5cf4ad98dde371a49cd3e125e20cb23d2c40b273d0f6605087a51b7e4f0c0e58c2107b203f469780d70d3a24e456c8a1d1dde2fa249cc1ed07c61d2420882f912714f861968641066134be05081cb184234ba9e1cb9f16060fec0e580a1184236fc5b98a1d0d420e1c5f4538787f6037c3508c9589e21f9a610cc9518422b929b2c57302e9371e0b493ba9ad71f2400281c498d301040b64c2185d60b9455947d990fa1d4a1ecca631b8e072c5659347270e3254581828107b21f743e28dbf07da35ac5cf8c69058a0afc34e823d12222a44610820308161f626b5c1cb15960a041ec87dd26c91f660bb927c8f7f01bc0d143d987b21efc3ec81f51ad60a729ddc58b222d35ae09f8d6aa737019c04b5387a3da2dca9bbc82709cd4dce2d593718d021d1a9b4c69d1a7d31a606c92a118d14d961fd80df27754d661fc87c5041141be2cb874484df09bc83751a1a3420daa8c5c40523154d1e56580b314c54cbe71e8e2b04de391a992c5b90a6544ce8998e171f5209947eb531b85d20bbc54d530d89e24b1296cc66b0e7d4b1606f81169c7738ec81c93651cad38ee71d826504e2408295cc06700d60b52953c2f305d22b92937ce5920ea095c820431587c20c549374e3b9c5a096471d422b87c208ac77d442b880610aa94fc5b1018602b294dc25b1c7d49ee93d87c8998b144438186e91989383e37d817d1c1d35be1fe8d6f27594a5e2cb8566a4ff11dc737450d87fa143293ec2f906cd49ee00281c8a4eb0ba411f8e3aa4df0a7c1e55269819e0a9a92dc21300de446291ac3e102ca032c0ff5227812e487402081fe9f8f3e9c76b82bd1f8d)))) (q (q (q (ReplayFast.packedGroup 6 0x20e695b853f0bf6160c372886310711a8e28585308d1f01a402092448ab7156c999424d88e219ec38e865d0e4e1c8483b8015001a004c351804f008a38e482a824d245e39645f786bf0d720a2c34794d1233d38e639094eb20ee1a8c022872900a238e272cce5920be43e423f90fea0bf120c24a90f49cb33a3c742847b1cf938e6895826104aa38e2725d05f21ea438c24390f88d4741dc23894eb0e4e1c8472580431cb2415435182672119396683b8e4b08e2010c393800d29d61c8472c90810d45423685f90b108ea429a72cc65d22f1392e32e847120ee0034393872121de392c8bc8e58a0ef19ec23887210e4e53cca7894f50e52392c72c9055211a41dc853508d891e53dc8464e59a1c6123c87c4e4ba9d61c8473e8e5922e2096c72554f784ba42faa7ac47108aa43bea7a8e8f08f243baa7ac475090639b2a79c7270e4253c4a79900d29cf11d47f6505fa0be43bc23990fea0bf116c23d94e68d471a8c82f508184aa099c840906ca9e71974238872108d63feaa78c67b08e21152a77c25520e953b60dc853f0b05473632c91cca9d71c843948fdc91a3135c01b88d1247153a686884752191539e875847521e953967ca8fa904ae385aa71d09b0a32424a842c3810835420684284752101538672784751ca1415643087112491161628c858489b3006426c504d8a6216bc2f846a3a0aa11d482646518ca21a8a88bc587222d4d2617b9432874f0e9c1cf438b85f20e2c9a454df86ea106aa6ec65f08cd536e070933c9e0308cc11a800d0c0248ba699c38d1e011f961c687e484170fd4105442b87be10aa0a9c1531a654cc61fd933093330f8c4cc455d80ee15729fdc3c502821a441d982ac907b4fec41e4abd87aa2af23fec3f70ff94d861f29360a0bb01bc82e47b5886a1ed2a59d0272965536673384891d0d534e197852f065949060c9924088db16ac2cb846c82c70e640b1529b802e003406a49198aea15ec48c42fb82a20bea835ce5304ae41aa83bd29b20ee097472d529b84e64a6aa55c3ef117151fe336861a820f51fc0838de102163a4a312c6251d33534c6f6810b1d311f663ec94ab1bc2044476f54d78dda535a5f9cbf308a5535e1168644a97f52f473394bf1d0d42268448e8704be3912a6ac60108d9534e08081051bb953462db8534956f0b9455b4a9f85d60bc454f54cf876e0eb419754cd82b607aa721c25304d2390aa60c21d298134361f082a91a1a0ab2a65c5ab0991532671d831d1a7a2ef48f9c26519f5473e8f991cea98f02040e454c59c2a3f0c1328fa6a1cb124487251f3a3e609cc13b8d609ab3356415354c399ea1082a5ed4bd21da11e487b54c184420aa2a5fc4771ce152f6242849121b952ee2e285c315e552e61f18cf503fd0bee28982faa26b4ebc89a92dc9323462422887830c7e0cca4b5c96b1321422612e82772111528ea518452a96f18d422b54b58b862dba5f9c05117e5528e1f18165009607fa63ed4a318f952ce81b906d04ae3952a58c3e31ad20cc4197821d19e9409e8138e4504a638ca813c26904ba409aa57ce1d1ffe09c47cc54ad88aa004c30d52f797fe0352967c63d25ed0bee17d92ce91a71804469549d86425272a55c7d9020a042470e54a98b8e29662e28a58a94f17144d04c6d87c231b252fc5c70b86297a997c2e71c754ac600980d499b318ec2284c538c76314a086c04119b20272083c1050202375a07fc10d020e3aa407f8e1c820f040c0838dd6a08701b4814c0430135043676f8e93021a37823ecced70fb23efa617c0431a950c7618e8c2e9c6b1d2417c92b084f338d413c902904b209c499742799c6a09e4131932ea05338bc13290229c6b38d4814825504da4cba814d07b04ae398271ad0432052098471a54a5a94a529c12c82711c89529e7198265204d529682b8e8704ae42225f9c3e10096013c5f954a3a9463aa40858e1ca947043c0888dd698fb3efc63e8e14a4fb01bc038927ca94309547c9496b92f60b8c4b5549f8b8a2a2a4b2c3d111b925764ae8964a93b46241918538a93717145b34cbd87c607b489f8cbd07953ec6036812a92cf0ae415a8fb092cb259c54b82ef12ed2576179896492b32564179949a92b32564173895ca9370ba45375499a16e525e75e829b206d525627e84fb15d54d4e1f99352a9271714a48c5c31715259617382ed12c9448e1e88970988f005c623496785d20b844b3420b82fe082a373c6e722452a4e1f883ef15250b0617082c0a91f0ab4026935c85830a04160548b8b4605840f553f385ee05149f9948b04ae51929f9c2f707ae05148d293f3061d522e1fe8179291552360bd8be91171522e9fc91a4957f142c55f548985ee5162a43c18f04860db2a42cd7b129d520e8fd930103fd51e6a2894790c3504e609c83ca81e303c43df51e9851a47a2a1cd43916595206065815903fd0d8e208824705ba06a209cc3630271505e1f59416a8ff3a8c70a80ff1dad371e0078dc6a8fb003c00680f2a8f7010c04b40f1803e00640785479894e008c07854778446009400d81a506e104e609c94758db60c0aa2bc2f726df0fd49b753f581be515a8efc3f70df64fd48ef9352a8e7092461d807503c118e631c86f09017202c5d554718dde4d22a12c17f284951be01f81e093af0f9406589d6a8db0fdc9fa546b81b6028a638c3fb18e1) (ReplayFast.packedGroup 6 0x31ac64983212255216e0908c2e8cf3010c25d92148ad7013497041db8d0219d431b800b0e9a1d2c10e890f0c3504be1e383b503b5017e33c861a80a72de4290922c8017017c2b592bd08e2153c0058053025e488c65b8bb1090632fa2b5c00b00a614ae65b8bb108f232ca097c3b5078616e437788e50a69017e02f8cc2821b53ec5e484771789017e029800b196e12145d8400b80a611c41e383b50086002c086941d04664af411c863d00be3644a7894d1025e027c0edc123055904be0358d0703be098c6ab405f821a4af4021941d001601ac029847100be51fc091809f196611dc23a8d3d1b7a077c097405fa9e2017a086c00b00ce014c086801d0e9a1d2c10e91bb29e214ac6c48c351b2218dc0ed861a8a57002c029810d237653c400e874d0e96087402f8637095b19d430d41db8cb6137c6cb410d80a611c41e383b5021a027c0918cb703b611dc6598b4300b20ab21cac4ad1685076e029800b00ce01ac034810d08e2027c0918cb7077a0f1c16a801d0e9a1d2c1da85b30b7208740ed8c9719064be431b82ad0c36016432e865b191215ac23a83950e76324a0edccb70e9a1d2c10e81db1a26309431b861b0cb6138468d41db996e0ef41e382d50e9a1d2c2d983c30b7208740ed8c3f185218dc30d865d0cb60dc42b58c4929ee31120edccb70e9a1d2c10e8cc30c6e186c32d84e1199504361de800b00ce16cc034821700d60074029874d078e1d2c1e1821d0112043461a8d07191a076c6c886370c360b54698865d056a0dc46cf834512ea037453641db8016014c0358d0704c6355c0ef885a821b002c035810d090211dc436837304c60ed41e18d0f1a06076c295486d876a0f0c42d81df03b6354c295c52b0661216e02984710b725344a7c854f085e216a086c00b077a019c2d9806900d6014c1e385b905aa0434661865d0cb615ac1cc83951a8a13846144395877a0f0c1b883951936138460d4395872a309412d8c2c872b0e5467f8d231a36150c1a082b915ad0e56270825b1ac904be689825b1ac104361de83c70016019c03582d5011200743a6874b043a186c31b822d1a7a450c4ae400b8086014c23883c7076a027400584390c0e08dc11c810d118e0ab409794d10d7e36f46c884751af104be238809d076a0f0c968872f198653cc21c8cb2821b11c41da83c31b1a53c4968872f1b22017e6bc84731b51002e2388043013602741e385bd076a0f0c005805f021a541443692bc821b16f41e384710086026c005805f003e027402983b5078608746c6925903be04340608939046504360218471013a014c2de83c70136002c02f8d8d03be48541de80ad01ca51fc89a810d196611cc65b410d9a6a356c12d8d0a80bf231c09080ac8017010c238809d035e026c02983c7076a0ef41e185b9043a00a409792f32a0a231c090947f060a043409e81d3030a0e549cf82ad28e601640058d391aba096c687400baa16341c6008c351ada318c10d805f086a146c005550b88ea340c696825b1aa554162388043013a014c2dc8d8d257a22942a74d8daa0a542c6c684731b49542e24384751b1154166b68d7108f635d2a3fc3c7076a08cc11c863d05594bce90a92590279014e0298cb3237711c48c4486d8a564b423ead4fd231235e237ad4fd043a190c42a869f9a26097469e424190aa2ee4a7e947f17a9014e21d874d078e16f43a583c90b660ef43a483c3043a10d4a82862309221f5442a91bb0c36191c33292f300a601dc039806d08ca2eb41b882df174e2ee45f08bdb068a0af410d8ad715ba090434f86f510d94bcea828491043a1f5442a8471091a12249799509977251fe12f8bbca5e7087421d8855078e16f41e185b90086410c11b92f3242a496409e8029018202b40908d3504be342a979cd3904be343a968d25903be0cc23ead505091a124423885ff8c8218f43008623086a0ef41e1833725a2014c03b807900da2eb45dc8bd117ae2f745d3864f25e62f6c34282bd0bfe2f84395836728fd17fe10d86d3068a17fc3ea8240aa0f10ec1e385bd076a08743c5809d015a0ab401482fb04655416a7e8cc2aa07086c182809d035e10d41e385bd078616e40908123187e302c056805f00520434097813d18de002c90a851b1b7953f610e8637284d51fe3a587490cd253f242ac74d0e9610eca3f469390aa1a4a975c04d25d5540623b8b78895b01441e383b509594bce3a683c7077a1d2433292f505aa1aba256d2f3095a0ab2a13c74d0e9610eca1354ff89ae1122a7ec5530e3153ee24284911ad953de1a2854329ed53e66ae84811aad53de15b8ad68aab155497e54f58e1a1582a79c477196d53c6a78847d091235b2a78cd8908ee35c2a68d4d108ee12046ba54d19b1a12346b652459a1601946c4512b839a47ba313c74d0e96087421c86430c351116313851909a2111287fc64d0c9e341a877cd911af211e45ea4eab8c4618846c14ea18d723a842838eaa9d4343bc28380d31bae43fc28380d31d46141c069825f1d4143fe280850701a63a8c814826b1d3d3ad614b8eb4a05301ac81450f9904240aa877c50701a63a8c13b85070d723aae0698eaaa11b18fc88b50818eca4e1283bc777072e4a8a82fc3df03fd415629e86550dfd396698d827104ca3e42093c041024d38e60bc91a506f22fa2114c0390c5e08a26d7c3231b5d)) (q (ReplayFast.packedGroup 6 0x186c00a92c90d6e34d41568db900be0eee6ad8429082e1a0447e405f806219e400085b925c636bc63385371b66148449040318cf2002c3a6874b043a00c402f86370cb6129c30d8015259208e435883c7076a0ab41dd84d108910eee00a8d41077621c468b825d17ae047490e912923b5017e33c84c109a2134c02f8dc5005e302a02fc0310cf21304269893911ca00bc02f48e5806219e426084d314d9130601884c111ca00bc60584dd12722f9a472c4c10062000422d8bb31a7a302c26e8c3f10e2344c12e825b17aa3584033811d28f623946174bb380621304536c93909ba19340058c4114da30a4333827704ea2e9c6169231233a312460d92af107d24e6000845b10e22eb40248bb319f609dc13a8bb9127233fa5d9c0490002116c132825f04c62ef4694893980ce047449c947a975b2fe412f8bf4898319e4260800b175a34f2260cbb30cf200c4000800b0d9e02bc1e383b5055a137422d8bad1b8a30fc14c88711572344c260825b0e7235825d9c67909ba00c4005863d175a34f45d98c3f10e2344a5d9c6790b72097412d8bd51ac210bc2b58dcb0a6e31bc2908b8a94db30fc614825f184900c633c800b0e9a087426d80311ba200bc31e869b1826134c5368dc9175b19349304a6d8e96112433a938888931a04484403189b619e4005862909a229b45ed805b0062112440c91590f36213c5d68d45022209cc12e80871aca346c971922518e606c464d4bad9b9219349554a6d8d22136c00086c900860f1c1da92f9283a137462282ad10db019c021811d23b644a4a3d4787860a342233cc0011ae221b46bc87871afa1ac433c4787800235c433c87870d2221b46bc86370e9a0f1c3a583b5043a196c30d8015046e0ab44368d790c6e08743a5874d0cb6186c00a8239046e21c468184a7078e34b412e8bc5023a51ec8948d0c8f0f00043c38d709273026c472c1df098121b60008d7109b613746c08c3110e21fea3c3c4dd186119e626d8d8080071d2c378872f0e3a1cc41828da51b6e356c28d800280a71d343a5821d00a5187601b94fe87771374620405f89ba2f9a029c63700bd0006029856d03b6116c005874b0002131c30e8d7917aa016c33c864106564c9463786f1077606fc28d832303ce1e1c6b08dcd04c245bc689467983b618746bc800117aa014c0058dcb0a322e0c4078815236a45fc91994ed1b9a325c8b7869e8c3b000433c81db00a615b4000874b239e1874320832b103f0c8c99286f08c3b014c2b685b90a62076c000845b098e002c30e8bdd04ee352230ec51917010ac65eb82771a8100060ed8001065610bc661861d0562317413a8c588c3b076c000842f11c90ac600581db00a6330c32682b08007070429e80030f0d00060ed8cc300a615b42dc85310086002c1e383bd0c9a3aac0008d83103e40ac64e861d1272347c12f8d488c3b000430e481f801620748ac8bb318ea075c30ec61d1acd075e2b5832103ae18f4097930080033aac3268053001643e4000881f1043208467f827519f52086131825f1a51207e40f8c7f04be320a40fc04300d2074c95a850501391fee681825f1a5900060298eab0c9a15b42dc8531001601ac41080012056207c3fd886d0a3214746c28c5f0da6415419c83410fda354c300856a90db14fc2d9845b0ada16e42b0804300164adc5368b7e800316cc22d80530ada16e42988eab10421584035804300160f1c1de886d1272327c644853d0a322dfc0008a6d835e266e2828096800314f40008786927301ac95a835b02424e7c61d486d80a615b4755882103b61d0a410c64d00a6002c918916f104240ac643827519052086326800b1041014e0298a6d10cb32bc13a8caa8c3b09d46a4405380a63344395861c8cab12ec097809e8c3b076c22d8dbd0c9a36f430e8c8d1aea002c2dc8043085e14c46e0865518d621cc19081d928cd19563118d2a8c3b35d46de8623001616e428284c7085e14c46e081d71a5631aa0ebc043064207649a3817080a7076c22d893903ae014c6de886d098d014e0eb89390caa076c0058733097621940298bd517ba188c339884f109a45648da9501107e2ea45d6856b03ba4bac28b8d8880a724e40eb88650caa076c00580530ad6077430e8cc31336213c4269159236a48a441f851725d631e2029c93903ae219439981db0016324c6e58c6f0c5a1b4c0294c938e661954311899b109e4564005827719262de46a44c9384ee3162432c4bb03b635e433ccbc504ee34b20ebc939192632cc39981db1a46075c33c851725d62194666499b801619ca432c521189919e6432862303b6348c0eb86790e66195400585b91b1215ac29b899b17ba2ea4695c55116f1266e914899b1a56203a6c4c00b0c0246746ae8bdd04ca347a6aec6230da619cc42788630dc521960ed8d2303ae19e43998dcb17aa18b43698d5d102a21946c486e2933728242d6807f0a0e266a6c4c5170a424bac6374d5d8c5a002c5bc922918de145c9754d239986002c32a86230ce621348da883f18f132fe410883e9927076c6de893910da32365e882771a7124e649c8cbe95af23446054939927229b60ed8cc2927324e4311865503b6002c339884d236a20fc8e7867918f124e60ed88e59af2354c13a8d2c90db010c6ba86230caa002c2dc842f0a623704339884f109a45648da9501107e) (ReplayFast.packedGroup 6 0x98c03c866b104101e61318241001619c403c800084c7090401780010c8616e402fc42f00bd0906346800083af0194369922123ae1b92005c02f0002190c2dc810f096a002c21781438ad600c629a868c801700bc000810f096e34f40188d910c8610e43a6874b1ac2096c68991c9001500c60008441093e1f52017c001005e075c01886f50002189c6c886611a620974683403183ae00bc0a18001257a075c10e864310aa19c401841d7800200bc321821d04822f22017c45b09d60004313802f0cc2075c264810e83af0004313802f0cc2473c275874d000210e43a58643005e472431386610e721b32017c0010c4e075c22d84eb04c6196c017918884c7000426d8dc90d0246220ebc67100024af40189508821f46240004079a3264af202fc56b0a6900c603e83c707920ef48e78277299100be44b868c8017136c6e4400389b63512000c00309d6000403e81d729fa002c336807922e245942c984ca801700040eb94fd086e1a7a000c0030002002c1e383b5043a00c431b94fd1ada2f2402192f9283a00bc6c982ad09a2043c6cb886d00bd043e3a6874b0cb6112430d402f800253f46b686370006002c3a6874b0e92087401786b118021af46cb84d31b42112430d865d0cee2a8c6cf40318062075a02fc4df186900c610e805f0062043c5eb863d10aa5422087c10f198e10ec3a6874b043a18f442a861b0cca351412f8d1a821f08740878d7d0c7a21543fd410f8016192400186230ce6213c8ac91af00da010c21d821d021e00bc31e88551759043e1da8c0f0562137c620403180be10ec001800b0e9a0f1c3a583bd0b7208746e28d7917aa00bc31e8c0b10aa186c69e84d31a2619940878dc905ae0adc575897b0952118404a825b1b7a2bd44f08d610ae600c42988af280bf017c6618cb300860ef41e1826324920eec03684a906de027490a81df06d50eee131806d043a215432092490cda459493885b30b72497c3c042638006134430f80430d2210ec275800b0e9a1d2c2dc821d0d92199430d864104c633ec68f83bb1a1e14c42228519025e204c2fc88570d9e1ddc34a82ed16c10eee68f806d0b7212a492c8c550a6e4a1a131c06d0c9e097c1318d491a5204bc69c84a9057b077c04e412f825e111202fc05f0876000c005874d0e9608745ea8bdb178a187c33284d10c3619045ee82bd2556213c426915910d611145e886930bfa5424332924900f20ce48b2853b0aa61bfc5f042bd97aa193c3258bb917c201e491591ce8563047405291db012e00a410dc14f084104be8ac884f2555017e348869d27de000e000800b1976000c348805f043604bc6c88d7917aa18a4655878b15ae1282097d4fd179212f497c86b9025e0af46cb421b80be32ec001800100161d343a585b9043a0ac46b68d91086a18a431b83bb25c600c463185371b362de4290880f0436248430d421b8c8e196c32e86611b2e367c68386850da6086c3bf43bb8002355c00082731a610ac665d805f29fa34f403e91cf04ba10a4689405f877632ec158805e812301a4048405f8ce2000402f8cb70942473a02fc05f09422ef42148052894312949358cca80bf000c30f800100162f2402f9159109e19cc32590ff2462367a158c001028632ec1588429086f09dc8f942b180fa0ac21ddc3bb195500c63a58641065600c215ec0430d3a002c1e385b3077a40a46a5809b1a0e30d416f8069057a25e410b80dd14e10eee65d80030d22075c1dd804300da12948218121025e541ca6a823687770eec13b8bc4885316cc2dc866d249201e492f835d22f245942508564877732ec0eb86490006187c00588d1056209dc5d18daf17ba1544324800b16f22ea42b583bb0a3235745f0825f106e2ee21ddcbd1094217fa158c671239d075e0008cb680bf00046b680030d22002c2dc842f1b362de463181d703b20c8429886552601000e000800b00be35b46c9863d1a621afc6c882b11792010c11c830504ea355c21783211b36000c63142b18d7e36440a1c2771a61017e10e843b29fa017c6bc8dc50c7a215469e8d1304ba2f54021806d094a410ca81823880bf087402f88550c7a45c425282b080bf32ac029c25f194d00c6399881e8007188c5bc814322b217ec9524001800219e401880031b52014c6d9805f001600bc31e8d3504ee09d412f8bcd1ab6342c02192310ad651fc6db878718cd017e00080030d9200c40008679000636a4311864d001634d413b827504be2f346ad8d0b2462199c6db919d197e3242029cd3504ee09d45e6842f1ab5000e01886790002002c31b80530656319c001872f2649014e0008031001618dc02f86b11b62138461c874d0d7a1d2c10e80530cc201c4917861b002a08e41c68db91a6a0ed41de83ba80a700c40008db300be1ac46d88d350cf2002c1e383bd0b72342c16b82b704b6356c9718c670a6e148457688e700a5017e31b80310cf2000422d800b0e9a1d2c10e8dad00be36c432986850852186c32e86611b6e342c9228437180a507c69a825d179a21b42708c38886f086c31484370c3a203c8da877f24421b4c6d2872f1b6510a600a92c90062000402f83c7076a0ab42148db909821cdc6ad44c19a6a18dc00a8239003a0f1c1de827304b62f34685886d05b633b2214c0011046017e01880010c6e002c3a683c70e960ed41de821d0cb6))) (q (q (ReplayFast.packedGroup 6 0x215698f86ae909f4104831825f205d213606c9334887b03ac21e483787da107a3bfc43b08721dfa086c10d21dd208e00083c7076a0aa2104cd3b041120861db939e903f03ac95047fba9564454a0345538aa610ec21c8fe11fde11dc7ff465587ca19523eac4050fa91fae2428e648fab1db49cc478b887610e47f78fe108f238723c3c0df05d63b5a3c0c505012a04aa3bfd03b175d1c5620882dc8dff171448b46f5829238e2364d0652186094c84846a387be494a34fc40b07221c2c3f593368d2b1ca4367469387b61dc420293a28cf3468c07084ef267919ce1fc946a8ce3000495f465d8812062c96e465b8dde168c6014655819244f2329c3ed0831193e11382ed20611936140864b81c21c52323c68101390eae1d5830e8c830f6c1cb8be28c5b10449eb462785f2102c494462388f2388230fd03d205a097471b461d88064e8a307c6810d9d181e45889090172233a2f4d16329c9179e3b193448b43102c69944c18eea00242fa8501121d111606e8ece886b10d48554009801211142388777268a0d5600e8015013900260048904816310048df400986aa1d8c05885e708f613042f480090b4117a605885e7090213041aa84390d863f922f3c439098210ec7ef44c186aa1d8c0588475091a121c21d80091fe50d5605883550bd213042f345ff882e3ef22fccfcf082e3eea2f4c5f90bd113062388445003a21cc00a92cd013602c421d84390e621ca428385390ace13022fcc48d08ea10ec7f945e9887610e47f284811fbd179e2f380b108763fec21c94e68bcf02c421d85e71fa210e423a8fce8bcf105c21c85e708ea3eea2f3c43b1f790d560588355087611d42438fee86ab10ec21c8e4b016216841aa8015003a111423880b1087610e496688730e621ca42b385390bea13021aac355082e428423d90a28b4310ec21c85a121be124c86d45a1890211ec8734355887610e4a74847b218d08de20693d6816317a43038015016208e400e844508e202742fc83990bce08dc000809b0b42231c09086b9005a0d542ff825b1fa917fe84584e11df116862388015003a111404e80b10bce181c11c860f073217fc2398001087610e42d090d5257e096c84345ff8c0e00543078001003a10e46b990cb257e096c83f45f988723f8c2f48477200d17a621d8ff08bcf10ec21c85e70bf242aa2f3c015003a1114238809b087610e485585e702421ae477f84e1217102c621d8ff1087202c42f485f9a16a11dc85245e9816210e42fc85e708e200742228439118e1afc1558ebd214a17a485b45f988e202c400e84450bf2231c35f94988bf310e42f3d0b308e64292058c5e70bf21afc05845fb87ba494a2fcc439200e11dc7f145e7887217e42f390068bf317e435c80b1802a00742228471013a183c21d8439016211cc43785ff04a60e4c917907e8163183c00e8f9904a6099c84380b121a917e62228471003a10e42f385f90c3a231c15585fa8c3b1b2c39b85ff08e63e6413390d48bff412413390ca8bf711c430784390bce17e400a801d088a027404d81210bfe094c13385fb20fe02c486545ffa0b6138477945fb84a6099c2fd82970bfb0a5476545fb88e2183c00a801d088a027421d843911aa117422188db11ae4904351922f0e6241e22fcc01d08e2111421c86c921da415c88088c7052e0aac76485e989ae23522f3c47704d64122220c441214916d6a5e84830932123c86f456b88ea120473444c19232248c2b8891c888b10e422284c10906154623a8e188a3f123473944c1888a130421d8439091e3f7a260c43b1c35111621d8439087f3f8c7f884791c3d10f620691188867136c80b408b83da22c428085b50115093621d8439049a10f4219851f196a11cc224443d887632dc23b84730012330a219c433049a10f421f84450982179c2e044c1887615ac0048030888b10f421f85e90b8110ce126843b1ff6154423a844920190936222843b087232cc7f68fdf196211ec2608fe2801310ec0048fef0d863fea004c5f908e210cc00e801508f211d42fd9005201a38a4126872f0e76407c80e8fdd0c5a1b4c35c86bf0136027490a9019202a04840d78f5f1dd601741a08543001117ee2fc84750e6a1b0c7fe45f988723fb43618fe08ad7121c2398ff08aa710ec21c85531fbe11f47f2455388e612247f94551887610e47f684731ff5146e248927e89a30f6c83b4449889232e465d84c1200911162688445087217a46598cb12261134621c8fe08983179c89844a187e2107224fcbed226111262f58cd30bd6179466a9130888b10e47f6444188f242aa21bc521089910d685e85431ee90d5696586bf05550d461aa83508853048c90e43bb80d621ca1cac7291d190dbe2908b790616456a158ce871c6609ac72a426387be4c7a120c5d30be1076e7e08e1f020a3b82018c031200e3ff423e8ff08287050c7a985411ff1050e29f853d1eb9043e0878f230a323cba087c51d0a363fa203cc4dd1dd100c60188fff09023fba018c49308f63fca017c8bf01c223a2005c051000222b49774001801600c40008d5b1a6a076c13a8da8800300bc00092bd0c8616e419181428063000495e80310dde1a32018c001005e01e4321856b0b7200c203cc001021e12bc25891ce805f00bc0058cba805f0e54000400b800200bc00584b52311002e00580010c4e) (ReplayFast.packedGroup 6 0x30b60d981b11cbd2bae16d8aeb05a930a62b58e62984b005c00680ce9037206c1034c1b8cb646240b14bf9802e00345fc4c1387de0bac6748d20981f103443d44e989ea11742744c0d986613dc6ce4c0b85d64b12602c40d01d6083a601c13308413006206800897ff0b8c8db4bfb8ed616a49d54bf98ba62e8c073821097ef446492d8a1497eb144c0cb856497e31d941aa4bef8ba21dcc202875c8a6b14d46068530901b174c40644df89be20025f5c5d50eb100262e9887b0012084a5f4c3ef17d2081a5f3d4db234523ce0bd936486830d0419e9072867f3de419f8f6a91b3236411388f28127024c046802897c71c440c9929697c30294023800897bb44641d681fc9547182c1c682f90c1a1804551497d8e1625f25edc07322f51b5e36b91970de12f66385919a90ef4c5c2cd88768d131a245ebc0a7099d0026004911a97ab0024a564bd18012530a5e6c00929612f160048c6c977b00246b44bb9801252e25dac00929152ece0048cbc975b002467a46e780121b9a5d4c00927cd2e8e0048d4c96c30024a2e46e980121ba257ac00919b92bce0048ca0874b00241d24aed8012374a389c0090e2528560048a14907b002441e470180121c02575c00917f52536004894c95af00249c44aa380122fda550c00917b129c60048bee94db00249f24161801205824bdc00922d1030600480c092f3002482e496780124a2a49cc00923a5186e004861a80530024014492da2f2182c26749298baa1c243ac49058242352a451c06d229d225602692c08aa322542a88e1a912b123c2418fde90cb14b40e8915c8b73011422940038006228c43244ad86ea5042001ccc319aa000c39a8cd51146225439685b9095a18d429888c91a7235242538bbd1a5a14642478b18919300044648bc104ce2ed2256c001095a087c494890511922ed2494c21f237112b6004874b0e9a12b2464c00104d209cc66f489580020ed41e183068007330c4518cd500020ed41e18003060f1cb4197400399aa228c66180030e6a2c5c00483b50e960c1c000874d078e1af4361867b0cea0aa4464868f0c36225421080212561000e66a88a312521c8400149298e6a3352487c37d288d0c1e39a83068b67010403481330352482c0b84307860a1cb418380410b721c8400181cd026605c458b8530894f00046948cdb06123522001c0090b7216cc2b2885f07860ef41b5821300021d341e3874b0d6e1b0c33d8675194a1fb430d84a7004203ec7698905000634c2183c001060e337c679830b18a1232655088c9284e3632183c30706120c3462e48958002225466d8bf905363502485c06b24b1242633087ec920b099c1298cfe91cf516440148a3914632aa456c26b04a6344a44ac001115a225467748ad852e0a5460748a39146330c13580011945228e39b8cd4912b0a645f84875800233ec66d82571779000e0018d348a6f16b439985368ff7010403481cd01311e2e1c187fa8dff142c2c385308aa70024203828305f20b4469281f327f62ffc014927d284114ae1df83b1065913068238f9888bf0024062910488933d3c70b81b11e41049e0048127005202fc0b5421980120864016410d8022483a045d4c50116388412e8fae811709dc12f8e12804f4cc488991a280470bcc1cf401d85e234ba004c8ad0011005607593da801324242608009003a005401185b30b4a0264295890e8047009c2608009003a008c2f285d301e60432013c4c108921d8c00491310be607b443a88e70a561694013890b0116117c45144498dfe24b426084490f161bfc49684c10b4a154a3c5c6ff125a002444a455389ea243a26fc87d266110ee05a8e9a887303ac206916686ab0f3c1c1841c849b175c21e400992120d5448284df001211c412689290bca154c39d843b003a005421c809d0bf21e2c24584731c3524a612687632719137e37f84df1259235e2e8875889bf13042d2890e89430f4c250410d91ae043426f49278b6617ca491c40b0ebd247606c891c924310048a3491d92ce3f1a48cc0c9054d245e28288d086ab0d54484c6ff125923f61fe88b8919f01fc17780a290eb007400a84bb013109be43a826f04ce09ac129907a84df233c12a826e88571ddc215475b880a1d6a46dc1df03a6159a26fc4df2002138476f48d7821a137c26d84dd1dcd234634086cc871f0f7c1c748ab8c5223423bfc77720c1181e1fd86a101be4cb21aac77906a9127e23e84971cc50d56260877f0bca141c4558023002a033c46b850109d616a41aa849f0a56181a26fc10d08763fbc76e84df1fed1dfe08688db098114ae21d84390a561dfc89840278982009c00a85a90b3605b2455c1ed115644c426085e5021a236e36688c38e76028245acf991c8641aa455c3df077a10b2086c6ff125a13042c785a50eea22b421d8027003a22ac4878927021a174c46181a511b5043648786ff125a22d40f691310be61bfc496843b003a005421c86b90a0e026408648e98812084a45ac6ff125a22d447385cb1241239e2cd84c091cb09a4129826b1c8d236e0bd845d1ea5235e00e802d22620ed41e38001054d2356811903104ba38ba467d06704b2426245fc0fb025522c689091a2915b1bfc49685a909812256260824d0b4a225224fc4c11d5217945f5849e90df4484619486d87be1d8c98f486b8eee098a42bcc572955)) (q (ReplayFast.packedGroup 6 0x1db416e48b39a0a4f2a32dc3ed09ce1f9c41683a3182d058e0b18b430cb5223e111821f19d521363bd90608d671deca1642b5911e213449783dd2982088410e82a711660324475821f1196100ca2882b50d66247445d42b59f6e0ad477548b392ca22ca633c22104461d2420283ca92cb0f749a7839718cd22ce47588b311ea0f7410f8013004a4d3c3bb88a902d64cdc0a288f9047e3ce2497c84d1233240c17388ea91971a440a0913f043e329c66a82b70d663322426c84d1206223c10f892118ea232c41148e191c2004c00d80971a0d238610f80130036087412d826704e6025c71548cb8d663352426c84d111d231620783ca909b0bcc44c8221043a22dc42683d31165213665e88c118a2213449748b787ca2462426c21f043a213466683ad06e6096c13394c104de1af4817488f843e0d0446688e305ce223c4628cbd18a222dc4708965109a3334203837b119533366669406909b087c11082d705aa1a744264d0d82fe3d7a685c2f72849342648e8fc711773b9c15b8ed4913722ec44d48a180260094450484f843e213c684907504b24302684c25304d6423a683c21f043a235412982691c7900ae01583409a070fbca298c06914305cc450431386ea0bdc1894c51843e08846284c75880200aa476cc7511de0dec4764cff843e08747598eb704aa3aea471c2f305de233245dc8bb02f2238a67dc515260d148e29191c699eb1ad416c4cf39c8209647394cef8726506a628c40f18a133aea3b839306d133a63b488a69097087c11183931095337e2e7801b004a32242f6c1a30bda159a665c5cf2771332611082231992332c1e54733866a1ccc1964915922a22ca66ec37b11f124562e6891499b7174c1094cd38ba24f1a666c8010f8a21f465f4c49843e087461a91b30e6e3f32622c7750e8d0a5e6248ead188a3a7c14b8ea2998f0b8c20c4c9f83de327a65fc19b280a4eb265ec21f0442103465b4cbb8e56229a65cc765125d327e3a48411227d10963a882c486834dfc212433f993e0d0419f8f7086830d141a09066993f42741a08f78990f087c10e904129de427a46ec2e1047e089c81048ad8d4203849d24425884a10041ff840307d2237447a88c111f223ac14083d505ee1e143e391a5269e22a2029c21f043a014c69e8cdb04b233ea029c21f043a014c4568cea884b327c64391ed2682109465c86910c8e266c36746478036004c323499b8026006c4cd809c997347b49a0842526891b2610f821d0d91321e3bb8c87268132c66588e2c990f0f7c1ed8c86993b087c10e8c9d0c3d321e643934511ea22cc0a288a8990f004c012934502d6237410f821d11ea089c79b8f3504ba37d230fcc870c3d32de07582d4909f087c10e884e996b1c841b44cb184c24082657ce4d04ae419a64fc21d043e46cc009801b193e32bc7d38c3504ae0e6c340809d1c2932be10f80130036094c13382691c263ea41cd8646993f087410f91b30026006c7c88f9f1f26097435e8e110d024d1404e48f1843e08747d98fc904a63e82015c22104460f74a60802b07952286450821f043a17a2450c8a10e62327a450c8a1043e08742f4821d043e326c39d88f11f4214747cd48f1843e23c4643cfb304ae3892478c21f043a147464d873b1f5a095c70f48a1843e087478d8f1d04ae37ca2a8c5511922004c01288f111424a4c9c081709143154447885031922004c012816b190e22844544c878a061824009859b263216bc486c4550a652286012801302d6182430c86f111422432281c50323c922863048013003611c4042809d08ae2282478c5510ef2324430480130036009430c91f10132321c2cd86f102e2115c48688a111e22262643c609002617d46438455087e24325eac3dd0026088410e802124d12afe2e78abe8aa3154444c8c91002600949ba859b02e2245447a8c911152182400986190de2116448f8149021e3ca479185a5088624322a8d1f10c12004c64885510b36115c01281710c321bc407e801b0132243445088f1810222a2450c21d1c3237cc8fe8e250a4223c22a8c0fd0026006c8f880990eea185c30886090c3217d46438bd5087e228447d82f3228910fe2a8843e81eb084c20680f499473f9c7ef84e11db5328607980fe993f087c10e8c9a993b1cc464d4c91993e16a464e8763192203f4009801b004209048f880f30136033c0834c9f992203f400d8021193a1d8c2d4824101e617d410f8013043a47c404d8c9b0d7e041c06883e5298132763ba8c969937396498d8faf04ae3e7264bc21f043a3e947db82531f99324e10f8223224932469bd8898991b1bec9b745ed990e17b2468c50111a132263b58714990f184400d850122f130c637d8c3097d305ec5f44c83870a4fca63fc1431fe2402c2a18f5698f33da47b1904e98eb0ddc1c088f698e7064c9234c6b98ce31ac47a479d8f0a1e72635c8a918d600940098c6702d651544594c6d8baa50ba635c37711ea319e009802504460874197832d0dde05b262ecfd51fba17847e94c5981be037445d4c3fa2f2159a61acc35187d31561f7948498a31ab416b4c49988a3e7c14a8fc4988b0a6c14c8f92988310049f44c3f843e087461ccf951f52094c7dc4c35843e0874a508fa698630bdca264c2f86ea515a515c0b7016a28aa616cc2d1c123dfc0de8f18985b30b46fd81b71e89) (q (ReplayFast.packedGroup 6 0x3fac02d84bd20060174971842f1e62406c01d8b79101e204c40a91b50f3e1fe43d891cd09ba050c77492b5023a03f475784d30176001c927857709fd01767ed80351f6a096c7e5405b8ada00d47da80551c4e4a747fc8659058e0c1401e800b1fd6016c0348f5d0286159c815881d0f5e494479892e31fb60db419e8b3e80b7015471382c7008600d47da809d0732015e6a68fca807b0154713800b1fd611c401e900b08ea21247fc403d88e20154713803d1f46010c02b8ff900da197c236809c80af0154713803d1f46010c238800b1fd611cc80186b9120a225202ac035096500f621980359f9600f47d180351a8100f601e80351c4e333c7e5810b020a3abc774804900e2343a01ec05d006a389c0058feb007a3cc401d8fcb00ae3ba402a805b10321e6c0438273091e34d202dc05f1f95015e02b805d006a389c0058feb007a3cc401d92db1ff211e402d80870f32456402fc0351c4e01e41398fda80af00d4713900300be015c310405fa006389c0888fca80af00d471392251eba015c0058feb0916017401e8f310076021c3cc915916f2161202ec0351c4e00f479881bd03623f6c9128f5c806b002c7f5803d1e6200ec667897d1f460174757805f1dd2018c7e58ee91d5e400c0058feb09a60a545d081290f3e099c4098fdb006a4834243900a80c7002c7f5803b0d7e404c26b829b1f962e8403187a11ff221646759239202d018e14d800b1fd6135c01d8843174211d43d0900b0fa21cbc114901a80bf0174757800b1fd6333c4be8fa30c6201ac01e8f3110e23f2c80b805f20064b6c35f8ff92026135c455923908ea216480591870e5e10dc80d405f89b609b202ec00b1fd6333c4be8fa30c6201ac67686610fda101c19c803d1e6200fc02f805d10e20b2408e883d25524a3404b8ff908e212fc0c2900b1eba018c093405f897a231a02ecee9007e01ac801805f00ba09b69258ff880bb3d7402e800b1fd6333c4be8fa30c6219843f6833900d600f4798845b08e6049c80584bf057a20e2093c1430f69017e667897d1f4648943c4403d8cc2087c0058ccf19a2017c29d826d007a389c485806b0fda010442f900b19da101c0a18133039a02445af8361005225e488c82890b5e16c41e580ad03ee049c19491aa807b00f4136c05f0b06389c13684b90946228c80548959a223ba2136c5831c4e017c29d8ccf10c23fe45c1900b04da3e8c44a80711a623ba2136c26d1a712e0e2c18e2700be14ec43088a382864894310458380be14ec48584bd10be402c347814280bf228c02f85831c4e12f41dd458380163fac9128f5d00f220548bf873b0e62402c80d848f037214642c1407980163fac39d873120162e0c80d405fa006228c01e8e27077612ac7fc805f00f11616398901a807b228c9718fa32006002c7f5848b007a48947ae87370e76407c398900b0bc2406c0dc8584914720e43108e269073333c4be8fa30f133f6c1338fca8c8709ac7e546219fb609cc7e544b584ee3f2a257cd3d1f4510ce69e8fb48017002c7e54051a2e23ed2005c4af2022002c7748d4511463fe402884b12006097c7da805f90e210ca028c4af00be002c7748d4500ce1e247d18051095e404425a852784ea352202fcd450f123e8c32180510a9e149c02f91930471149e3c48fa30a9e145c4518ff9095e4044805848100163ba46a280670c860144293901b0c421d0c9668239013a3d7418281af1071228e6a284af2022228c3368d4a9a8b3514713400b80163e8c3c4c4af04d64042005c64300a2333c6a28e271ab601ac00587890ce1356e25790111a97097c7da4d45895e09dc80847899ff2199c68844af9f9612bc7fc87891c4e46346a244af895e3ba46a58d312005352e25780789a631ae4688c4e1202d12be257806700e2389c259cfb504ba3f2a257c4af1f460144698900b09663f2c6678d111f6a096c12e8d4a9a9b096c7ed4d4b9c4e352615e8fda9a633f2c2578fa31a62389c6678d111a8b09747da4d318ada014425b809d058e352c2a783990f123fe469890170d6e1bbc3a044af9f96351480184af04d2389c02289049a8b34f47da8fcb04d2389c3c4887108663fe26a0c2691c4d34d669a8fda9a7b094c7e54d398e763f6a69ac73b201534ce397901a9a63136c270900302423ba2696c70506020daa695c67b282534a605387bc86470c8c96a4d25802200340d4483f907e21445bc4d238eca280a68fc6a92401306e37793731835346e3b485a31a7e0e4c38586a50d521b9c3a04349879e0d22374c38d0dd133561f98cd49a2f24dc9b048d18eea23423c5c3cf0f15225600088948c3b0f6c30e455f83de157a34fc76d0d3d10de01d84368ad7120c2b5451b8912146a689c3792691232646491b89a2300049724d0f80024b02639c39318e50246020809097eb175c5fa490b897e242a313c38d0c4d08a61868228923b0ee448e497d80024b2a31bc76b12f90b1e31b82c699d712949354cd7a4b6335a19dc3a106750d261ba83488eaf311c3ab46e9880e1ba266ac2e71a212fce66c8bf297a30f8c5e84cc9879e505a18ac00106291f3e1fd87ce95db0e345764cbd87f6447a452c5a31149329e60494a2863b000418e4c17873251c25a1c3f522a52bce1c99436925f0e44888491d878e2bca1d2c76907491b7e18086de91970f446bf48bb880a) (ReplayFast.packedGroup 6 0x9dc30b8611043e006c10e80391c76014c2148c75053500e6017834107ba530430b86110c12087c30c821d0d62248432388750056100c01c94790542185201cc02f043e191c43a802b08060d041ee94c10d62248435f801b004222fa017c21f043a00bc01c805d00c2096c133902e80c3087c10e904504a641f202ec05d043e087401c826f005e018407d889f0d02053447d805b010a096c1338e2a81f700bc01c805d26f60184110821d1126238c470855122520f846ac4061843e087420b8c3880bb00bc48182ed05ce0ad402e88ea8073240c01c802f043e087417982ed056a01742a8891500c222642838273236501860098221003600843a4840f17650176628805c80732464017cc3502d200bc10f801b043a00e40a1870900c203ec71d887303b2164c1ce83250e79018638481430aa2163c1cc8cde8073018461a802f07260e6401c855100b9018661a802f043e006c10e80611c76213c43991f100b9018661a816900c200bc10f801b004a0874394873b0d0221cc937805d0aa2173c1c685ec8177043c05d88f6833f14042fa4169924a30d403081cf0aa20f04017838d07320dcc09f819f122a05a446088a9123e15cc5f4419f8c22006c8b2821f043a22f447b817f1ec23dac7b98259033e1a047bb41cf986a087c10e91b301f70184017821f00360874010868110e649bc02e88c118a203ec30a80e111d5067e47d845d11fd05b6283812a829b004c00d809d26f6026a030c02f043e08740308c8704de053402e814301ae104416e86810d7205b466e805b0d1e487a0c0c21f043a40d48348255212905b6308801b22ca240447d88ff09e6500a0a6c02f00c2087c10e826f002600942e98c91262e05b4127824081770dfc44f4061805e087c10e8061017600e490f805d0aa2174c1cc82410be61cec4cd8e3a8073087c10e926f007207641ce40bb843e088c1c68247081215441b8805d0e52213a030c02f043e004c00d8025043a073c1b18061071a0d5c1af819f02d6154402e8d4f2082213c93790c501761cec42f88d9217e14f48584061804a006c01781cf06c646441ce80390302017201cc325060a0dcc10f801b043a410483a884f24de53ac364862f0e7621cc25b84ab218a42fc23890a7216214640eb402f843e006c012821d007201840a6805d028600bc1d682dd035a06a445382bd03a61ca471d42bd843e0874137871d066623b481882c91e7500be0a18c51043e006c012821d0042327c0d181ad1252165c07d82bd11da0b3c1378efd0d72317401742cf8036008407d821f043a074c71d86150d7204ac15042bd844608741cc832c829b018400d80250aa205341cc838d034606a40c0c58f048105362a88223043a0cb41f1891480c3087410f8061236504c610f821d2365018610f80610e761c9c1674061843e08740308f3d206e41b47ba825704aa395484b814d0e6211c425b84ab21764294855883f0e5242f2030cf1f043a0af47b0830b00c21cc481e4061836a04c4394821d043e40840309299207e195c3698180861708748188315066640f418588f4857b0af418a82c9843a0ccc164830d11e90c5610f871d059f0db419f88f88593087c838825521350af610f821d057a0b2416787310c3d0b3e18688a9073223d2164c1b5037e380a15ec681029b004c00d809d0e620e6447a830d11e100e610f80130036087479f9041109e321c93780390e621ca439d86c9218a42fc186851d0c5e1b4c372886910ce1ecc8c382bd013a4b340d78f7b0262053215ec471096e15a485342a38d7e0aa2150cc59111a0384448429f8ba6293c2ce86c30bdd0a6e35786cc8287102c0a1427784420874921834084eb056c9fb427380ba1cec2fa426d9142246a127c013003600842a8872f0e762f32114d1a5222a441a0a1d1a70e16091c447412f879e340a093d10702f233c2087c37b070e227205dc1ed07ca44fa02ec05d1255021e0bf8ece80f3117470d406382f6111202fc3970aa1017665c890280b7087c10e88d51a0e32ba02bc1bb036e387a02ac97b277501463b289aa80774dac9db8758806b1b3434386ce80171dd499040079f96001c808800b1fd600d42488e2708ee3fe4036848d201611c402a4035807600d4713403b800e12d48084035800e404402b8035202600ec7da806b00a2405c0039011199e334431e8043259e3f2c11c867105460a7c13a866d1fb63fe418a835109c230ec1678ee880a33f2c0039011199e334413b825f04d609d47138fb51f463f6c02182a3049d00d6003901100163fac7e5827704be09ac13a8e271f6a3e8c7ed80351d5e210c4558ee910e2405a01ac42f203601ac02880072022002c7f58ccf19a20a8412790170c92016c7fc84a5095200d4801405b800e4044324805100163fac26d9003097610a480581af03a6146495b8f5c80a3001c8088051096a389a028c0072022014402bc6431f450146028803b1f6a01ac00390110016010c7e582750a4e3f6c805842f259a0eec0a18539021e159c5bf405584d6149c0218fa280a300ec028403d85fe4eca01dc0072022097c7e54035825e402a003c0351f6a12bc003900b0e760154713800720164b5c7ae80571e6204c40058feb007600f47ed81b306de34ca02bc0351f6a4b8c02b400780aa389c94e8ff9058e0c1497c828f008600f401a8fb50016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17145c646d38eca181a364c2f726a51af69fa882b2661181e27b86068d6f0b9414083fb0d421ac627b80df0fcd1a3e6bd83548d070df4630466d9812524a335c0db05d63462334c0db07f201fc17480a2886f4ebc1248075252104de949915503da1d242e8878d17de1dcc92a93ab1a5210dc09b85c08cb707f42108047057919663ba93168caf0f8c0fe927302ca0af4642875725050af620482bd014a21ea324c40d03160e4c696824506d6191e05883088c871a84277932c8c630f7c995462189de187e8d180e10d424cf230dc77926ad18661f883d126620b8c88546178ee2418230ac283081e1ab43e9914707121b6c33580b122790d0e1fe87c510fa0d0c3fb450d8506101c168850d18f6208c12280b08c23520c7c946098ef6098a1a7c669069d17be2888020846308c46a145ed82ee31b22f0c63f08a10d3e8b2846f00e60d3a2cec73f0cf61b7c010458583021cfc33d91d90041160e1cc8c1a8ad31c3438180208ac70e448f645538966446226ec3d302fe206a19ec38318a907de0fb816709ba09b40608073067915462eb805b042d14e60fd83ad27ad054e0fd93cb075e0eb406280bf02a5149e05281e31b1e00fc00d44ff82b60bec9d48221032202240f144bf897e4f640ac814f096513862eb8c090a1607b427093bb084214cc0fc86eb075a0ed422786d70426029c02d44e18bae142c0ab816709ba2f1c02d801b08c60cf226ec5d70a1607b4108911917ba016c1de925c89b70f949a844bfa7ae0eb421044bb8e1233a20cbc513032e055494744b98d5224a225bc185031e08820a9c1530966058410744b381ce12ca25ad3db08e212ce071801a895f0bc41f78d7b1a5d129e2068131041d1296178812e894711c4204820f223206542d88221059e117a238c0e727a911b61ef933a86770cec1a5445f805e07e2127c3df0806093a225c23f0699111614087e6886f1794949915503da1d243c68d290a4909d63ba827481f3012c07c443380061702217c46722f6180400684548783115437f43a58ede119c99983a484b30f9421180c30842032c12c43bba412158c3868336874b1aa446b436fa43e335c62387bc86c71dd41a0436182fa33221afc3e5084609b421043578b4a4e5a1a8c77b28550d062e985f2867f02540f1433d8bae4d52196c0df09ee196a194d37710010c561748ae6861b044c4d4430b87e20a041e8879c86130a0c1d782ff055244f4024801a860f0fcc11f82e9057d0b3e11092ad01590b260a78220857b174c0b482128573006c0b582b5818607f2150c0eb05b10a6e3b6875a84ef1dac46b42758b52090208ec11d04ea26dc0a58a0884eb05140a48a50823b28dc4f581471631015608e921c8027004c02a42738026346a136c01317c109860098bf88127004c049425980263002004c013001109560098aa2849f004c5fb42238026154a110c01308bd087e0098bd0843b004c5dc41d780262ed20e7c0131759060600986e682d3004c5d4416180262e8a0a6c01316c1050e00986e88263004c57a410f80260e9207dc01315d9033600987128183004c50a40bb80261c02058c01315ad01960098aa080c3004c538405f80261df202dc01314d9014e0098160805f004c4bd402b80260302014c0131299009600989788043004c30d401b8052004e02f8025043e087413786b700a60084012821f0442088c00d82d706d200ac00987770175006e017802b1869004e10f821d04de0094396873500a60084009801b00b6425c8189067213a027425b84ab29c611c48498181089601944289220805f087c10e826f004a1cb4a678053192610040174053843e08741378721004900ae0128763056a246414783408043017c01287630042014c61a4021843e087402f826f004a00ac010806106810086058802b0042087c10e805f04de009411088ef26f61cb448080cd012a23ec35e86c30552233411384f31f31033610f821d0b12016c464861f227e23b41848407123232c2058c02b043e087402f826f004a088c183402b875a0ed401589028043087c10e805f04de009411180210162224c06683ad07ca0f8c46688e311de089c8188cb511d90336010805f0026088c0668275043e087402f826f004a00840588893019a233447186c303da23bc39684a7044e44fc818902111da09844258c73080e38b4a288ed2819b087c10e805f04de018401240b1843e087402f826f004a0d041ee80618d7a5302010c05f004200943b1828f056a3122010c01300420d0446680cd112622bc17780b319fd017e012821f043a1cdc8d9405385da0ad201cc6a10c9900be4768c38804b00bc9a2802f06820f74a6086910282319c30b86110026006c0128097013a215448b4025805e09dc30b86110c12004c30c805f004a476c8308c4128f1009602f802f06820f74a608c9700a64cdc47c803904ee087c0098221004a087445b811f18d6259445a816b193a1b8409886810e7644b481385390bc209b202fc02f043e087402f91b306820f74a6086bf0255017e01c802f06820f7499b8bd520c20d0410e821f00ba02c41ee94c100be09741298e1080bf006c01281a3043e017c47282690d62380472482b91135017e10f821d1f21014e017805f00a50176341825d04d23bb2029c0a1005d00e601780a1005e0e6c017834107ba5304348814118ce) (ReplayFast.packedGroup 6 0x386a10fcfdf1fca121470c41f785a625444a18145130905c61f281f7043e05c44eb815d03fe030c3ce8c6c86371d2414188c4843f07dc10f8170857313bc4d04171903207dc1f2817113ae31b410f815d0f3a030c0ff421f98da162c38485d50a16158403b8ad913ae0f940d181570571068e1f2842082e30f940b881a30322087a0d1c1f70e1205c494b81a300e601b418d83458bba0c8e28487d88637165c0fb870907ca361c0d1821f830e14540ff81590ee61e720d1c5970e1217542b28513105505c60fb83e50bba20fc3a1817109ee14240d184210ff6108c13687d883473ff438480070baa15942b38f550846144c3de917125da14543138fab1fc201b41a28e1d0372123c4fa417183ee0f9419184210baa1c2410f813302e220ec027861308b245b433f846300d213220b8c5d50e12087c099874907ca07b42618077034614542058613063605c4255800f1941184e1c687168987024426143238baa1c2410f83e50ed21a048d38beb0eba1cf43a292110d6a0ee419182a8843f159410f87bc8607184c18192128e8712ec0fb431b8996010449c817124760f2c18d87428c2718343099212907f164c0fb85dd09ee14243b490048d171a2c05584ce8e2f102c38b83e503da48d471a92dd050a20f60d08199003520e65f1917118e507de0fb94a68afb251c2be89a4843f159c231821f084520ae28a8422903b2f0c9b68d26845b08b46708d009033170c4d2481587e22fc2409d41d257a131a407c2f305d22ba238dc71b0e4a0cc23fccd5117890c6600083188fd743c428d87eb21b508be11782aa86070c0c6aa47f78c021bc2011c38700451fb600f8513260d1f461798906895b0f3c256479d83221e7228ac0c30a2907de0fb87b58b8a2e420fbc7b503ee526ca498c0907fa17145088b2328920d523dec3e50a26108c21080cb02e11ede03694408f6b0f940fd949283ef07dca4f47b3813246c403382108f630ee492d893883ef07dca4947af8b2a361a3d5c23f068d1e9e28588a48f4308fc3e7479f8d5a1eda3cec187003512c625885308f37118c2614799830e053c0f247798b2a1de23c4c93907951de600d80932781190e1fd864283ef0f942c5842303ee10823b9c0c30845087e061821e80a301444cb475f8b2e0cec9ec818d252e2fd4039801b014a108a14dc019001a05c205dc0bb0d520a6a390c4f11b451b661c181451bcd193634e864c8b3302dc60645158196006a09dc6d90276145208bc38d25a5028e051934f0b32045c4d346db881a0a0c1f2833b0436129c0988161253e44622ccc0a30dbe4d3436d80a3134e2dc43908a8f0b322e743b9875f14c11dce1f78ac922522caca1187c510020e044a747218dbe09d405146db8dbe028c4d38599173a1b6c580872114c209d4547875f8f3e2e32390c25908462e3454780af0dd11b6e5ce8275151e31c43e587a90db629842e68b8c8db7108c057930d171916662cc86de8caf30948ea459997f6028a215c4a70b5e053c944433b87ca5202125c39b085504de1ef839b23a1049e125860d0c021bc496c411785e62dc2051c9a7026e2dc41798a1b134e04dc5b881270ec62e3436f8117151e0fbc19d8b010b322e7427880dd2846028c3e580810f1e2e143bc94348b3317449df869d01ba21ba19dc117151e286c4d3813716e2049c5c686df0f32036c1f787630676102c5a6837d02f2090612082030de61f2c3e288d70fc6200434e86da8677174406d87630ebe1a74458424187de0df40bc82030f961f243e287e30fe2200419d4117971a1e84390840d0dbe174c50d89a7026e2dc40938763171a09641208341181e084c56486570ada13ac06c8177016e2cac08b83830f4e0014a6381c7170a05242cc8b928e432e343d08b011436269c0938763171a1b7c1a08721173a14045c280df27ea2f943b947218482174c0f7874908224a8490f835f18b6341432b800f003e02ac0fc852502e104de5c68a1b0dbe269c09b8721151e1e2453082e91602334c5ce80b509e2037403f87028f13269c09b879b0f3904de5c686df134e1c845478789160204dc5ce879b14c21e7e05a86e989e20374374479b8c121b7a09bc1370f3629823c4c7890f332e7463887cb0f1e4fd23c4c1370f322982390cb8d0dbe21343d04127934e1c845b882f30e422dc43c48a8f1436269c36f812719a62e7450d89a7070e03741d34127951e2c0409380271739049e06d879f07de049a3c4c9a70e422dc45c686df0f120bc41758ac9160209643d04789971a1e243d0c5cd14c11e7e31b8b4c8f13269c36f8a1b171a1c845b88789160209646078ac90cae036405b8b2b09e20e0c3d547898f121af45ce47898b9a29841f692a1243e0d7c56480b71a5e512c4034721971a1c843cf8b9d0dbe269c3d084010c12298405a87888f432a3c0138b008f3f2a3c36f89a7026e29843cd8cd3134e1e761748b008f371e646698b008f3302d498680db26b21e8a390ca1b0dbe21343908a608f131dec1a880d31d6109e604f82788efb1d2c8ca47798d3a23423b9c08120a51dbe1f2865a8eb701fc08a47378b4a4dc2396c3dd26751c862e987790c3a4c5c0b78f33028a051c59247138a02183a381c19b0e034bec08a46e99a76066a373d2ed0f0607e2372c3e30cb51b7e36b8b98865b0bac196869d12211b6e6e782c48daf)) (q (ReplayFast.packedGroup 6 0x93ca4948a3a90646ca450c5c515f222840b8877705c23f32450c5c515f205c42e288a111762e42450c777114250b456148a1804e2a2a449c8d31125227e99889aa91371a64632489788863f8a090c121011521be3338cfc8cef19dc366485b90b602d405b8a2290b734744a546139456255c05c89728acf0f4456144fd81e213f2056c939015913761fa84dc89df159c89b44e789de139a193c4b90c250c6619383188177182c05d47378eea1cda279c7690b050fde1fb84f290370f3c4374759803e028a25cc769097112f625e885a80ab019c02a4255880e0952194c0fd065116ce1f7881a839b07342d944f382fa30c2111c3e1044513861f683eb15a905c644b817109c213cc5bd44e1912e226c27087650eb1138644b84e115f2009c3acc75917211386270889715151d6634085930baa1c243b487590e7a1d148d384b90d4a14ac1ce44e18b2652a427094928f2f0df43cb489d89de13cc5ab48918ed22244494489b82e213bc5b3489789de05c60b8949b0eca1ed43b1892909721a9430994928c4318845bb489189721a94309417182e221ca102c5c70b8a28ba0b8c20502e21714a4f888d804e2e4201ec03d04410816439888d0baa1c24a49850b18da162c0bb856108b60384102488d82e2527a3dec7930f791cfe4fe91a5166505c6a4d81710eca1ed439f8171a936171425d8af902e22b0c30c8b9082e305c43fbd30529511ef61738bfc8f2f0f4ca084789a8b62ad239fc7630e291bd605b82e526191b760a38b108c1f1414307463387a22ffa0cbc0410249016e2eb81970c66031405f84b300b60842319c5d7032e18cc323c4b317b918ce1f1816503fd160654b80b715bd15f655b8ae88a57331437680208607042c70b401f82e2007c448935685730a0c15c404982820c0c9fd401f82e24d3c0b8937f0afa2244295817107ba22ec2c59337003e1a04319804889fb260c0708962803f14ac2c581711122007c1ee8633013e13f44a38581133915f6448942d02e114ae2958891268a05c2295c17126fe05c4448942b07fe100c00f857d12c2261c4d289470dea263a115c04304550c06180802084570104295822a807717548d3803a8acf2044933835b0acd18ce2c59337226d15463fb873e89fb3f047d6825d1c3d11867ff8fab04be3efa1a4d4750f110d168c48a4705510ae612182b904320f2a194c141017a0c0e34888de85730c041228646854718cca0c40998a160ae41518098857301140208532854701a40369354823b118c03d403d833200f200fc17111224d5c00f889102e2230c00f85930b2e162c448834502e222ec2ee872d01420e5c44f811d26d61424366411d813e17744468509013e1b34367866519b213f43f5807f02de047457782e91bed007e0b88891003e0282078c0dd01be29da00fc89102e20f7499b88bb072e0e6c89b80f10d02524c00f8049885a0ee4024870d08c21cf42b3866f1b7e463c35a88968093227436382ad05521abc0248796803f142c34083dd266e22ec0f785d70806007c3de889d0545007e00f8011289e1542151c8230d8e1abc1818603065103c60b8839b072e22441ee93370bba027c078867b0cea1ca41a4842d057203dc1dc941d05461f621a4c3dd03de175c20186dd11361592078c39b013e0e5c1ee93371176227c1a4850b0a121c34366866529ea159c2eb80f10fb1227e2848892913b1a5c0a681810e79226e96f8560913306dc6f948918eee05c20e0c28307ba4d7c8a841ab835637cc70b81c11c3d215614192b90136010c77d44b18dd6243224dcc2523590d160b8877726ae21540b88777014205c43bf80f70eee0d143408593268a1cb445d91372926275c25888970936204c44884cd80fe4c6a24dc9d70a16164c2318461093614c4299818102ae133244bc681112e118444944b18a161a042c992b5012e01b42b3814d0e3e12c436748958b8a2842449c6cd006a1aba448c6d101be278a447cc5309950d160b88777268a1dfc9ab80f7013e0d12446ca0b0106278c93a89fa89fb13ec27e949523522cf2266c28700361334056463d855a18f415348758486068492340ad8036145405648738b8a2be236ec5110dba355401043298ad251d46aa42b9801a484461f4171865205c43b180510baa4f1438a870905722604427896090df0f5c526486981be0b0a194c3292935219e57986811071215656c949290a312642468e6486530ca40b8884b8eca1ed2424c3ef10951fee17984188f2f180c11c432982e21d8c19446138302184a194c9290d4a1a7416e83e90e121c5425c91a70baa4f141948cc5004202c433d86ed29ae1cf42c986130ff50ca6424832909f603743cb484b85d6212a194c4fb14f62a0453a83cf06ea037c1758329083121265a38af915162c8c6bb82eb1091213e07087969097315c6904849879e514a421c50b0b16412a41fcb351666110c598483781ba037c53746cb8d9a1b2c33a80b090571bb433d87468ff7114431f8bf280ef142c2b080772435184e2c587090ed21cf434086128f7b1184a7a474385d620da38bc5c7147d19fe2e38a4c8c47171c53346138b16142c2ea870918da1da45f5912f0ac1130e2b28561032247120b8c171295112ae2a782aa877706342eb83ba86931834300870d0de21cf2169c23f0691087e10f82d308ee188a169cff30922) (ReplayFast.packedGroup 6 0x1a4e11081fc8bbf141c3ba85f30b9e286c8f88a0b09da11747f78bdb09c2177a1abca1d0d2628444f183570ec22744502945b12791d861ab89d9128e0b8c1409387143d0d5e1ab8a108e7f213c5e7870901450d5e50189e30c2a0d5a38dc0df19290d5e4ec83ed05c60d5c4a389cb141602dc06d84f904111a4e50e850706c6287450189d913c6272c171938f0072287a1d3c6fb185d07068f1838928fa07021a1c3a705760d0a341c3ed06ea0bdc47386268ccb0b8c1ba82f70615185e613938489c70dd426e445b88b6138a2f1d0e721fa123c74045dfa2f20cdc7d8456797b613822a3d4bf0b6a30a227bc9b513fe052c4f444e18cca45c416c44d3a19e3afc26990d8894702bc05a842313790dbe3b580d719120dba123c2e7083d073e12381cf000a1d8c12a80d700260dbe2ec84110e920dba0e7c5c52952073c3368b22839f171400284a31516091c5a38013171a073c3e288010f921fc42bb94a90ec609545a18e3906f21bcc09f87d303462d9c57c86271585091e2e280050ec60954123920115161a7435685df17ce21ca251c25508971a8ca5443f786fa0b9ca0a844a8583172c5c541cfa9561cfa0a1d343058100161fb85c5002617740a186df0aee2d1c4d084f7000a178a0a1c14307ee09542e28013094652a41f184e1004b0f8c3a484110bb2009490f925b2542311c6928bbd1766073c14680d70e361d82270cb8d0aee526c4728b4706fa2a2c3418be90ace04fc9a844a382861a4c12a41438026050c1fb82550b8a13842518b23014615dc5a3817d16ce12b440088310a8e1bcc67444e1a952095430b84a28287095425185d929524c1421e83f704aa171430b8b670286480c270841d10e6200c5918b4729122b0a251c3f70026069c12a85c5171a2c8c3ff84a30fca526a3ffc17d02f629f23f2c78b293d128e3b68f5e87ef128c1fb85c500261f945c6949f29361e2c59147e5862209523d5c7ab1472052452a47ab828a051c58e44a3a4da09521fbc2550026177413dc769094509562e28b91002617145c68577292652a41fb8a8b04f62d9c3b287ab164626645a38bab02fa09523d5c765002617145c68577102a344c4048b470ffe03042f184f7134109eea549493181209ea1fbc0130b8a2e342bb817b11fa0ff43e2817510021bec5a38999164620545b3827b8eee41841fb41c984f607221fbc5c51646004c5c683df151623f43e487f107ee22d23aac28900351be61c183cf08311aa688a862787a20fb466345a1a402168443786268d3f0f748c5458588ba2cc2251c2f908161c2c69f87e5071a1f4c35286a90b0a16b408b43698ec60da222fc17d0df61be215cc8330a8d030623884a301c6030422f802f075e0314110816926cd0a4e20483e503de0ae2002c841000a0a4a333c7cd110e51b2012c3e50192009230ac7691226313a18dc61506350f260be817b12b50da6497870b1a7e1a7c33387d319f90c463b89302804b487c9508d25004a07fa143c3f30621033614380cc865f1da43d242b985060ae43be86990162019467b42b9850610241f281ed227a0aa441180c305720f2c16a80ef06110c461bf87aa852705f40e442558df64df20b8c0eb081205c4107419981d64f0c602417188e2128c0ca8221108a049402081f8825703ac2b18c05263e0ec49e1411b98f6019208bc74506d60da433a8cfc802717140098a10807b03ec1e4812a802717140b888e102e21e7ca4981990b8a235408b801307e20fac5a440138b8a045c5c888d50b8a52a456c8143007a007c2b3841d10121ffc40387a910061fa4400887d02e242043aa86f30d3a004c3708b4713422b0c59182f706260bc427b83110bc606fc3c28293023506662e2803d003e23542b388eb022f524c2e288d5007a007c0b894a9022e142c2c593ed293e529c561833d164500f60b8879f007a05c42e288d5049a23b42b388ea82870e0c46c403d82e252a401e81178e22101c0f683e3071a095417c8cc5022e21d48e180210332050c9f0940100360cbc1448318807b171446a817129522e441268b23102a2004545803d292523b60b8824d0f3e05c4a5488d50b8a230c47583cf16462b64a4848eb968e2a2c4878b9091cb0fac1f78a7c80ef0fbc34140138bae10342c593bb17ea01dc0b3801302624f8a471c8010f8a35da470c763279a235446fc765172123661be8b0a91ab171446a8b66839301fc1bf81c891ab05c4200877722be52a2321c8d51599055e0b381570c85235e2e689bc91ab1d9455a48cd85de3a8a464c5050cef1aac33b48c587ca0a0c064863c918707b41f28283019203ec45b863d03fe013411c48c182ce055e0ab88bf81ca03a400d48bd80020ae2458c40703da0f9414180c90caa1df431e8aea914302c432a4643880e0b649f18243005d00f620387c510fa357c65f83b10512090c017803d03fd088e5428765152904ae1c68222825304a4095803f01a90b061f9823f0581093e06c864282e321cc450876302e217142ef88b10baa10c4a54869d049e2f9c54548b1914217143b18171292652a45c88ad907be093c591949f1162007ca538ac318e21f1c45288b5a66e2d1a458d305116122be8af83b926fe22ba458cac305c200e2449c8930d9d22be1ef80c9116e523c82f48ab8c3e2702454c5c71441112e1bf844a914b0feca44424f8bae))) (q (q (ReplayFast.packedGroup 6 0x19048948a4c82bf171c12a866c804b0094030c5c516450096030822d0586057c012825513c5057e0af801282a31d945834061845a01842ec841102a208c60098025a4da0094a544151a542487c92d80e302a2058408783990461091e2e389bc80c3174412387650cba0e640308b5505ce3302123c6ed0c4644a452c83d307da091c99846ed8ba208b437685c7039e4c144df46ed8ba208b42e39305137a4cc43de88888da7073c44a466d8cda26f22e8c5d10da6058e0b1949282bf165c0af46d38eca19760e78a1e8ba31744894865c8d67171c514415f8f72057c3dc818d011e078a2e8c1cf0ba2073c30c8a1e8cbb171c514861914cd17462e289d2865b1814087422d865a08b41618ad080c30f841cc81ef08120be432e8d511aaa0182161c5c7225228ca116c22d0586261a279c70523b10b0e17584f3122249b43b4869d114e1bcc58780df06f608fc2e882c307421acc3f044f3909a0e2e3b28b2e845b1b4c19684f3073244a4116841500a21d641f689ab12aa0f4c1c59081048f22243c9824687171bcc37d865d131d0bf61cc85a30dde305c1c587410e8e0bf4a06422d8bb20e6408786ed25e208b2358c5cd172113ce35889870d620cb420a871700a213cc40c4717865a44a4196871709e6297a38bc71705c625c238bc3ed2246107c400887d113d1ac636982eb07da1c5c3b28aa9165e0a04488869d0d611c5e20a920505d60fb4196874310021f7438b884d0822176448892a11a0a1a7406c93cb0b8647dc55246d3865a1b4c428c4f3109f44a452f46d3865a1b4c311d1290c450cb60e7832d0eca185450f432d928e278c1968607143d21363038b2e8c67137c3194197a3f2011c0cb484587de215a09cc1ef0e92104406b88a7254204e490f484187f24cfa416c5051401208e28294ca87570bdc1f983aa8807100c3bb812a901b0f7ca414495a7424bfc363449382fe4fe41054185830a50c215cc2b90fe90ebe243880c827b0ebc09e428d802200340d64139851a04e2243c48710a2178a243c4870926125473441b99e523c5c0dc8df2901b536473f480b809e11523feca69044e29e23f2c13323951f0622f930b28d9198e33180208f37022428285950f351ee69ec82fb09651e860138b748d530f5414086a88c9f0e0432740d5a5360352383c4e122f1035606a80531b2912863e084a0838f051438381c68f2b0fec9de478da3f64acc092472187fa05fc37d91e128d91c1e3ca87b886e348fc1b843bb87764f62359c7f126a51aa635087fc8c371aa48d145038506345a0ccc283033113f60ac81f8857315c415c44b787e2202a0f2c5a32796057425b81e483330054206819889830e047dc4461812a16aca66415182a2057c00d44458ef64c821edc0df01ba270a1b7c9ad02fe26ca1a9c6a101c21112183c63706dd0b161d88c0284131ab43e98707194901e6070820a8073287403c80390c361acc10489e113920c1c4a082c5142631c43e587e30e5a27dc17487a0858b08244f086b313920c1c4a080db00920fe41ee87490f1a2fbc34f869d0de60dcc8d187cb0f921f8c3f882c513ee0e5c36489ec858b0d4c13f82e905890c1e359820913921dec9a5935b285621e450983ff06e627dc9bf858f13da2024507420991ae0f6c18386b301ee1cb41ee877b22aa02bca15887926fe4c841dc837301461c8410489c3138e271435082f723bd0f6e3bd850726964d6c396887923e2163c39d872b0d9a001c9b583db13f61bec50d43db941a13b423043078bf6287a104c4f12846037476f87cb0e0614043c7834527ea139476d847913bd00e603c8a1d0072182410480d3060e274c4a089b901662332183c0390c12235a104c0390c121dec283934b263e21e41ed85030b36163c39d88150ace1b3c9d0830713a627b41048a06860f159c2838307135e172c4ea43078b9a26c44db8209844e130201cc7e50412274c4f080391281082646b87e5109a082418384fc8e43069c07b8933128a3b3a104c2090e411f963bd8507269621e4395873b17de224a01cc2e50072034c1728039182226e201cc84d0c62272401c8a1289fb273c3f288aa860f251ca2d89e28413080446b91550c6213f4057830713b627944a484f107d20b9410447e589e224d2390c84d0c622732183c77b22bd01e650e8079060e280c50887211396096446b47218e421f941f8894701ba35dc27887cb0f1e50d434e88d114160bcca0547ad85e636aa39fc37b0702279a333c667180d1c8698288d68a1b0f842864307860e28422e8ccd510020d5a251c67b0d321b3a1abc3ed05ce36aa183ca03143a01e439089e3060e251c27884a2860f20344f1873f01b60fbc3ba8a1f0ba218dc1ab83071aed128e9fa882d0f5a128c605473f84021dd44a485d10c6e24cc49d873f23e224fa39fc4ed0e7d0c1e17587cb0f8a1f8c400841907460c1c16289fb0d3a248a406ca1f0c2a272a390ca1d13c6141c17391f11f7e13b4505435786f627ea03cca1d06ae284403c8a028bbf0ec41448c8a80f327642ef807905e2251a03cc7750bbe251c05b8721104647c4990880d00f2282a411c6e913951c8666989470eea1c848f89321101a283403cc09f014645ec04180788e4302dc4e683ef0e41177e2ef8a108acf159c233481599b2467c367480985ee32323f2ccd3143d1d861f1927302aa) (ReplayFast.packedGroup 6 0x118428285ab0d020f54a658bd922c24af464d403384c61d8ca49916b03f6168c0f2815d279600cc0af83ad017e03148fd85af0a1e1d746da801b011207ac3948c9a84c71b4c13187630d5a245c3b18263278a16bca49815f82be4f2a131c3bb0a721d8c131853b0a8e140c11786430ace1d0c22e82ed1f790eee3b18263293508be04a85051b86232492b8780831b137c11741738bfa1bb2015c59707764f64015851310ad00ae2cb83bb27ae4f642eb8053031a16dc28983ad0772039c0b9802b28c506360c681e28b7f05842df45fd8fee03522e8cb35179e2daa261c7090b2e130c494422f879e0b9c9c1410f821e4a8490f80e701c61a640c18161005608ba249c3f5092515f61f78418896b2a7c2be4487879e12d2196c3f3065905c62b68486802b00540b845958eee22ba1f3c3ef07cd031e06385d08073225401c40bb8c0202ea2c6c205159d14e60d786d284630c1411842c3860a0b0a12ac1af04a900160d780048a2f07c43f6430b85c60c2a264c5cd14510a66264949705323ad2264d0590bfa42da253d301256607aa06ad34f01a9029604a85950a0a1e0409680a5018a1e740f182c90f36118c22c867d099110f6447812c81ab171406a43d58d0220b206ac0d516cd0ce61ea8227087903562e28ac30b8a0ce406a8a8b07de232c4d04339867252a4a49833f82ba16345e181f9009602fc40e879d067d107e4d08c1315f10ce62e28b8d0c320fbca5484a729260f440b183390a2e14e420f88010f8a301c1398ad51826262a28bc1e516462be43418b468673186425394930a2e1d3c0b187690fa61bcc5918c2f0671186606a949e8a730bc44b544b587d6537a253c4a701aa12bca4f44a7a94e524ca5481fb075a0f440b181e5094e12d45ce8b2b169a12b4332880127e22c0225ac4a7295207942e287b522e62d1a253d4a901aa058c0f28823094e22220f2c39303c9129e3c983d1152a29ec1f882ed210910f61bb944287cf0ff41fc8ae886732e445c58273168d0bfe2e58ac683af0dd43f0417382e607c493141858726521c2038185003503560eb949301aa168c1cd833881ab075c20885d901aa524c17f88b301aa075c0b183e705fe524c253944f087a33a2253d2a103ad10f6208874903de09cc8f489108673043c3b48d2a85ff244c0ebd49303ae035405185392951075ea5487b502c6524c5a7806102ba168c253949b10de07562e28b4682bf168c0ae92070a661bac91e41398c26268a06ac0d5243e4a840718161011e524c029815302c6075409c4053a7b2039c0718053031a163419f887c81ab524c2d181d702be2aac0af843d2926168c0eb80d5269e2ce206ad4930b46075c06a861915b5075e00a82fe82bf075c21e83390b8e524c0a98a27049a057c35943398b8e075ca498153096a075c21e86b10672524c1ba86230c661ace0a98a328d63524c0a98163004a093451d85cd163d075ea4981530d6610f45d5888103ae0acc01282f707e6516221ed4930d62054c53341d7887a221c4468bab11121e4c25681d6911b0ce4a498623004910f6a4985a3111a035456e82ff87260bfa06ad493081a10f460280eb002a0352446cb07110f0ce4a498623881a10f460280eb01ab0b3c3b685af0312060c2d1812501aa003c31144b5896a293243ec50b0775211e9ec93d70a4f0eb464244fd8022056429381f88857062c1c9842b02b251bc0fc44a78726518209ec40d094e084c0a7821b0b5e04f2215c847031610aa167c43d180a03ac2d881890306088416784fd003521d6489802485ff102417f486f975644242564857811e12ca25acaf114c1057e512815f144d04e61f3876902710bfe0c581e92342023c17f84b4909b229459c4841844e288a230c39908c120ae9a786d290472a0454a8bab151d20662078769272a08223f0c17f0b651ef603793fe8f7348bc16c476d980a06240c1801501d61034047862282c7058c369456b8ad62dba3aac98f05de2aaa3a1cb5d0eca2e220e7c1cf0a8d1c662e385b594ce1d94526456b8eca2e5a2a3cd23143d147ea5f85470b6a15ac28f47178e7232ea34ac7250d291bb600288948cdb3a3470585431ce1197639783328c8310349e1820e887306cc44c411b881a07bc141827d07c2046c21c46238eaa4e7a035c06b012d174614183e116f913fe30286010e310f6e1ed893284634dfc1618205004a17740e782fb0ba21d944e58a1f046227ec60387c5100213fc60489bd07a60d5a2e8c1cf0586174427f8623143e45cc4fd8999048d188e01282c3039e17442ee82310ed214ec0d38d0d13f517460e78025139513fe2e18a1885f7073c50141e18f8a21020adc2fb02b64ea405f80c504421e7404481e08863162c77042c3a6fe171416143cb86ae2d32161cb8d040a00942e280130b2e0b0c5b388df1516004c2cb82c311190cb614082e127390b0e66287690e1212e449486a50a56008433d873c84f71a0441142518b2e13fa102c20515a1093e0a88ae6840b081460494ba84631da48d3827a845b20dc4bb41d7a69e2b9a0ead21f03061764208925b25421d240f7876d23020e6c21881d70d1645d20afc24f27b100960128060826b07bc19d83e50436211c97887b103fe0f2c1968134804b00940af83991262043c3b482510cf620ac90f81d52265057e01282310c2a00960af80250b8e)) (q (ReplayFast.packedGroup 6 0x4d630a84110bb20c143a4801301aa1b6c09a414381ee1da40a141878896526a0a1ceeb045a0384542413d89b62304458401f85060702009c13d0026050c051882b003e0e2c36987a703c9050e29d882b003e04f41c586d30ec6171c2da83e305fa213a09ec13d10a21b4a09ec01f00c1049e206813d09fa083a028c0dd0e021d4a019c0891c21007e00f80330b8a237c5b34033806621b4a544033803e049c127801f024e073c02881c905d61d9400981430eb2049c00f85dd030e45ac2b5856f172213ec01941c98286049c0e4916b296908262e68b668393049c33f4143824e007c1278127003e190c0a1876500a2007c5c882e50dea1ea440381508287050c093801f16ed061e00f8719024f007c09382550bce278a093c01f04aa014418280130ec6049ca5483df285a520c0e48a1113b213ec05b822708da3e6474f8437030e072c21441c9a952092c093c01f04aa0c140098763024e1d6439693450925049e00f8255060a1d8ca5481c913b20e6c9cc8b4f07fe049c68a8aaa8393007c12a8051039228445e589ca839352a41ef8051060a1d8c1cd9399169e0ffca4181270392237454041c9803e34845e587c7172222945a34187844e2374708807f13f5050e35b8051803e014412a814280a3007c00985e700a1050e0098946819f03844c0406383de0f9492d833b04360d2200fc063003e004c9a7861481770aa41558645050a012c06740878286061a031c087003e10143b1806324a60ec410440638026007c45d80a300c625844c084df131d018e031808786d2007a031c01f0176101403186ad04c6494a031c013003e22ec051823b04a6069c0e4801301ee09cc031808684e7036c767817b0b8e0dba0e4c01f0026094c45d81c90145094e00f839b04a6007c34f801301ee22ec051823b04e6037414c85c714590a66182817f0b8e21041bb8ef11da20a3411942738b8e143a129c23b115107260e48a74810f03dc1ed808713b907264e58a810aee0bdc0be81c9050d08ee00f87d50da5007e00f80130c2a08ea128c2eb06c108ee11d801f05f508ee009801f047614e44a3423b802608ec9ca80f704a20bcc76b423b8026007c3b1823b19ce4f343e980a30de6094c61789fb067a2aaa129c9cb150229ac0be82f1199108ee00980f70475094606f80dd14e908ee00f87870a72278a0aec3cf07021fea052c467266618342a8403b8e1241ba00fc0130ec6029400f879f0e12165c01d82310ec60c140ae423192521a9425c85d50d0219ec2f784c282bb1cf498491b2814b057405294a88447061c11f82e90fe61f8c43441d58b9a2d1a0c3c3770d9105761399492822f34fc3528d1f07261c2c205939517b2045c33d830082a30f3c1c08652814b004c0518763014a244c67387d30de6004c0ae8a810eaa054459c83ef168e1664555415d86ee0bdc9b7949e81570f3ca0440a58026028c3b180a510e607541bb80aa82a3004c4c740ab88c2527a019cfc100663efa052c1ed0e92176445384110426316c68292a1030602ac9e593a70b8102268fd930103f100ce2d58508804b1a2c2e04013804a02249a7801280571e749da801a804b00ac012884a805719fc012803316e200ac29c838b04a2151a015c03316e2004c012803316e200ac2cb833f0a0615ac3218b67014a1d0c2bd8443060a1d8c1138151092a4bfc3c692f5087905468248cd925da0a62087d03704764292015c10f002600940ae8765160e1d8c01982c3021e0544118802b02ba33bc012838b10361d945aa8187044508c6982815182ba00940878cef02a1061e672835682a31d9401982c3071605445aa86830c8505763b1810f00660b0c012815d260a00ac111802516ce1884573402ba7ae014c1de8231005505760128b67069e00945b38643004a043c25f82230ec6219c57380e100660b0c1c5815d0fbe20a427386a1065a2cea087c033004a2dc43b28b9c804b1d8c0128033279a1b5a012c0250026022601986d6804b00cc1618089040a1d8c0128b2b12521a7433c8b22811302243b1810f12521a941938a5e821f061c044881b021e00cc5478b01171a00cc8d186790f8a1a744008d3f0795061e04480330ec62dc449486a5064e29342e58b6e811300cc3b182c30e921b5c2cb85d50e1212e449482dd030e1a941d692970aca4c1428b81fd10221444a4182210042022433d8c9a830f0b741d6818703221a4a087c0330ec61c54087926d114e035c9508253243e1bcc34e80d901c616fc0bb808f04f62d342898ae31562227417083f28a2720bc5c687f30f1e139a1f9cae315620a041f987e682571004095450f9442290c26fc37708c1124e4fd89cb13e20ddc40489e508c30bdc070823f092510f634692b30a3d0f5627b82690db90eee8bd92fd00e6083a1c5c38b16290d3e2e685b484d305140a48a48804b009453d426387623292129c34f114d00ce01994a88463141434080950b5610f4307415d96ee2134573403384c6057401982550a8e165411885050d0209a2118c03304aa05743b1854720c2272c1ef933713f605fc29d81a70b2a098c118880d22be0ef405081ed0bba282c2ba82530b5a1cec8aa84210bb614943448d290d8d09a63b1889284a73dd47b2825304d23db461d8e0a83cb170c2b5415d82ba1d9401987b482bb4d3ca4d40338da6098c3b18033012a) (q (ReplayFast.packedGroup 6 0xcec1f28597023a1c3408b814d227a0aa406180310d2a1424046802b01e62082046c463011a204a018c0050052028c3ce87990ef207a4284846b058e4e2c01882f31f7100c6002803116b5047601480a307ca04740d1814f03b2045c0fe85150f5e0644191411d8052028c19d85970f321dcc2cb879d00361de494b81e908ca11aa056c33b07ca1c4415a81848127001401480a3015a1bcc3848711012609d408b92a7000a2c0c5cf8d992239024e01480a30b2e332c01480a3015a1c443848413029a1c3419d83e50b2e03dc3b9879d02621c9439492670126049c210409387ca00a405181ed003251d46aa86af0d8a1424049811c8263001401480a30f3a03dc0f48c3b2716045c9538131031d02b601480a30ebe03dc01480a30016001401480a30ebe0cec3b9879d252e165c9e983e5084202b43d7806d03d20dcc41c8117254e0354098c005026107960028b86832306440399296831f00145728a83166e036c6a34137800a50e2098c0a51521049e1f281ed02b2053c05685bd069102b60ac814f015902ae60a8020814b00145968b5111c602aa024c00515ca1e845414029a252049c014877523e24e4c2d7815f164617245944029824e01249d8812717f616a413a8775026e4e4c2d7815f0dce00a409880a5031e079410d8223151a0e9c5a542238446172454542238ae20e9c44b8b4684372aec54384a51681063e29d81e5131e086c4ce89a51342258437d817f0ab64bf42218f84814b00a409881270eea04dc9c985af0b52057c373827517f614ec1c980a50436063c5c58ac7151a2e5c0e0c0b705e61ba20c7c18f0ae20e047ea418f8b922dea098c1270eea04dc9c985af0b5217d40af84eb04ea04c40c7419f96b203742e8418f9672265c5428b5d033e05fc06e85448263049c3ba8137272616bc2d4815f0dce14ec1c980a5040900a60938775026e4e4c2d785a902be1b9c024853b0ace081402485a90eea04dc1f28029031e14ec2b38423015e0a3c9c985af0bea057c37384eb04ea2fec0e0822304360e9c0988a8705e615c489c421b933a269410d89a084472d1c2e48b4a83832a540e08b55135601f4028421b888615c422e90dc840b2d9c5b78b5d033e117422190dc831f101c1c9818f10aa07a20f2c9ab159a0bc45aa812f1529070621f8b88833f2d742b88b6e826f169c0cf4131951a1b6c5634127800a2cb40248137024d0296233865f0149049e00280490a7607043a780d5079e26a40f28b5105ee0dd437d83a715221b6c2068acb171e0bc405b84f1096e1d8c11382051f3214242d58681024e05dc0c48183105e1fbc3f887db0fd2220c55e829d061e51b4370827f0d3a4dcc39e81d3245611bca5282df098e1474098844f1729081611a92b325fe47ec78084ff1bbe3ae41328ecc83cb00141f8842b1522075e6bb87c5039f20040ae41c1800a012406a8b9f1b7600141e7939516a230bc0eb86f30ec61f4a024d12900922b440e0934d038209d40e79129009229ec3358b14839f44a402489868227001408941c1809205cc0c3c005061905ce0028b2c80c74a0c29382128093012413a80051606012413a800502e6018c5cf81871596516c5c74187800a45ac6f18b8e80c700140b98049030e0bac1f683050e9233e42ec8411171e24443b4869d0eba1c6c03182811595061e002824b16e505ce0248275022f00144d440498092045c53a87750b5247c49c98aef0b5e03dc067815f1dc215c457e4117800a2c0c024c117030e01243ba85a923e24e4c54385af01ee037c0af8a8b02e62a32024c0490cd6061e08b89610eea16a48f89393133a16bc07b80cf02be26844d281738dce110c2b88f06822f001402483cf13522a4417580db1826348409787cb16a21e3c08b8b9f000a4fd45c74117800a1d8c90081170d3a16ac2748b8680934d3c02440d5800a2dca024c049132e2b9c5b380d522d61e2206acb6700c317245b7404980c22d3c0248b910b922e5a024c631009101860028b7317f62dda024c0050faa2e7a009c3ad042500162e38a59000a095401c804900c2004c06a86db293d04d68a381630712090c122800f229a18f43384049826a004c2e2804922e62d1c0b9804907fa1714030801301aa0a0c0f68407030e14346af880102ba2c8a0c3c38f2935058e14184070efa451c12288bd01620aa2030c00504aa018209ac01301aa17f43ac406180c2171c09a8a3280c304d40b1806113c5058e09a94ba8287062c94241358092004c303817280c3004c0e040498b8a2e44002c00510ea004c03081630da617f41f08135081e1ab414183890092453418c81ff295104d60028205028605cc0c3949f0b8a34843e288010269061e03087690b4105ce00986d30bfa529a0a1c44b00261b4c2fe814280c30014030413580261f445a34005802600140c38013026a05cc30a4135830e1da49368913114e073c37981350026171c52182d31465073e009891324da1da445386f30896244434e85fd132e2b9c1118b38830f004c0b98135048e1da400980d519ce03dc77581870393258406f8a74830f004c3b480d519ce03dc77580cf81ba033a09ac01302e604d40c341c1a2d603520c3d493030e004c0e480d5038200144e541c1802603540e089d9095e251a0e4c18719ce527c00983cf0b8a107a0e0c3cf07061e2c2d985ed0145) (ReplayFast.packedGroup 6 0x1fc440083470afa0a4412e8d6a852304fc0a2814906d20c349dd84db0dc20a44093421d864e035408b818702e60f3c8d287c51002109a072c2ff05f501de10087630eee039403b832d071e0ebc089868f067501de3b180d5030e05cc1e7807681cb1ddc3b18061064e05e43b4814d121e088c6b783d3079e0f44114823d0d3a0da40b98127056e03241ba82d901ca03a410e4391812a11ac46d42cd9c2a0e4478f40b3828a02cc78f82cd1d45127e8bb917888b73d4c0d88f24837f06fc3ff8b44879b08cc8fd804302590dc620393628697101c1b842bf8ec60fbc1d083d307a20f3c1b4812702e6230c4628655064e1a5c8d28179191a1f2c3e486df0f1e1fc4662856906960d1c05880650d961d4411e86750cde13ac22d413d87de4f343e986df0de6211447983a107a60f44186936f06d2049c09e8326819b0fbc1ba80e12346186c3e587c5024e1f8c40086f90afa05cc1d183cd07a61e5432582bf06d2053434e83a703da03248cc8e35113603321a7c07f05e60d3c40387a918550d3e179811302e605441a743d581be0dd219ec11302e60cf40b883d5100e1ea45ef836e87ab044c0b983830c4e0d3e1ba82f3022605cc01186f90ec60fc46b1814c851f03549ca814d07e2044c0eb817284c7044c0b980d507260bcc26042538ed2053209cc11302e502de05b834f0172094a05bc0b70166098a038c28f00e204e21e0c49f078109a61ea82691469127e37f804f222d0d7e1af8c8a8927432486884791cbd008633a867b00410bf62c682eb05850b4e17e82eb049d051e0a382d288df02d405b8a28847f08fc56f435787960d5c173838a84cb0994841825720a10996138826520491196254928088c714b43f244618e7e27cc4f444598a7a14fc7c742af875a0aba220c4410fd6146c24f444f97360502223cf5903623caa214cf5b03623cb219ac68d066a18ec21441bf8ffe05e454441b9870e0dfc59941b5837206d40d881bf1ead06d670f81b51bfd11063f58441091611cc73944419cd211fc86f443f89664a0a21ec76b264d10ee1e986d8884f0fac3d643c587e2185a1d9c6ef222d0b2616494e11ca90b26220848f09064282130ce5704c242ac24c90ac84c3120c24290b482b309842e982c902b2191a1cdccd909550e5e2b98396860b4fac0c042ff8736049c53591f10eea0c140d782ff0b364c5c98893750b5e028c0bd83b3021a14d48fc84b08767034c5148f571d3a15e426a844685ff0bfc514439b824e0e6c2b693750ba619641cd91f1060a06bc0b78a29028a034c1d9857f158d0ece55c843b12d10e6e514839b024e166c17f439b9452051418281af1e5205bc09385d30cb1081e1fe927b040d0e5e1c1814917d10e469a3940e8553216c0598a2e843311246ff81bd1e2d01c630980b314b500b61cd81f1076607bc2008071117e03a42dd802d084e011c01c814107221efa0a0cc4b175e06c463b40718766100421381410d220e6c1e283b3072e4fec1548055043201c4268843c872f0e5c8a5800d00e2019c119858887370e6c21f443d8b1210f4006821888971dec98f443f8766474221ec589283a17dc5e98bb704be2eea1d4c6fb0d4232f41d4943e886f0bdc0a2943a885718d431d86ce8853013c22c441f8b9a0dba209d189055510462e79312881f401c29f8ff2800b001452e440b800a4e2a202c00515250fce0028b5287b700144fc43cb800a4a9a1d7c00519310e9e0028d98871f00144c6438b800a25fa1c0c00515350dde0028a7286eb0014581436f800a2e3a1b4c00514c50d5e0028994869f00144cf4349800a1d9a19dc00516190cb60028b36864f00145a84323800a285a18cc00516d90c360028b948607001453f4301800a2a0a17ec00516c90bee0028aa685c3001459042df800a27ba169c005164d0b0e0028b12856b00144dd429d800a287214cc00515810a160028a4a84e700145324263800a295a12ac0051479094e0028952849f001457b424b800a28c2123c00515c909060028b7483ff0014582405180a25194057813f03fd08ee1be817907de0bac06d8240845b28b49fa8a4084470fbc1be8179121e46941d093f88437293405a8b6683d3309446341c1a25200ea030c00516ce2dcc0e0859b00c10706002937516e5068e032891d05b5064e2e9887b178e0022010c74b0e9a00820c8c38706fe26220c7cfb906063a920c2c3ad257505360028b9e826300146d3408d800a02349bd8b8e815b0bb425b40a5800a2cb409b880916a102362e6800526f6298a01dc0290146165c6658005003a2dca018c029108e028a00ec0290146165c665801d0ed200a4051801d0baa18b401882dd279a1e941d68231011a00ec1b980a5015a184200ec0310052028c00e8237024e00145c78b9f28b62c0a00ec0310052028c0c28005152200145499203003a1d8c093813105e219ec0a681370c550076002801c830b00145b9889102e200145658b9f03822e3a0b8c005152105362cb87110726064c67784070e8234b4378401d9aee1f14400801d159504c60028a930ec62bcc09b8127129e20043e28d771521049e0028aca823b0ebc0b8811d0bc6122c876411d892e4392046c08d000a3082056c0050ff9024e0028ab305de2652046c005132a25bc171897e80634d3c015c0290146165c66580290146024c05686db0506))))) (q (q (q (ReplayFast.packedGroup 6 0x119c306860b02b745ec00b801919f5052e0da80388293112421c8218828f0dfc58441378b6217c2098c387070a0b0a002c005056a0b7c0a58322800b00140a38254824319d438786ab048a19ba087c41501fa043c147821c821f080420a80fd022603dc06e810f05fa3b5a087c3ef021e10541e5410f9af61be2073c5cd16f500ae98291290055033622a908d08a5031e3b1838b06ee044c2c6876903fe0ff40cd87c510020d543bb82468167051416640ad85d2092a052c0dd01be0dda03cc0fd014901de14285cb0631014e03b829d00a6007608980fd269e035400e808e80a701e43b4814d0ec602cc06a811700ee0a74029808d02e60f3c193837b018e05c498284bf024e02b436f40c7864e05cc17b83cf06f6342c36f8597067e0c340908503024e0bb4113848710061fa419c830f0a3a1484087405381aa0c9c1bd814d018e0dd4173912906ea053419380d507d60da41e98053083605c4400834327f9031e1cc80d5064e0dec0438171018e0da41e984dd094216cc66686df0de605dc6c540c7926e056c5df86df05ea509203cc077053a01e41b78583016f17241864087a25206643b680eb0c8204941df83b105124bda029c0d506ea053409880530dbe1a84193946d110a1f8c1ba83eb074e0dec1738c3723bd01e6059811700ee01e40434095830a0b52043c29d0dbe021c047c36f0b9a0da2043c0d5026e05cc1938087029a165c19f808f06ea4c1417b830b024d023e18681730a06049c1768227016e031c81b80e72072033404a808f03ca1234229903281cf1cc433d8681207a147428c8f37106a40ca066ce2d1c7640e4924849904f60792063d2b31e024bfc04540b7894e193a043c0d5279a0dd416e8597097208c438483ad07721d1427783911a2e520c9974079864e05cc17b80b301aa04dc08b83eb00ee0a74046808702e205fc05b80c706ea033403c40c78a764f1411787d30b5e0794379815f105e0ae418640b782fe0bdc1e783eb029a1bec39094290d3a1fbc3fa89170f0a1f3441981e504fe082c69b80d905760c341ba81fb075a0b6a043c173260a049c04382cf064e05343548374810f0c9c40f8911114e0dd434e86f3010d02ce03b934f0539024e1798092814b11bc05b829880ef029403b832701aa05c40598117030e05cc06386df0bae12ec073840d184605220c6c33d024d052608b813d81aa0d3c1b740e7829a035408b818702e60f3c193837d07d60dd4175841910021f741d387ce818f031c0a68769114e358c379825106e9031e37d82f306c102ce19380a501aa0df403b81710166031c36f817d01ce0da409e814d0df605240b982f7038e50fc2bc869d122e07920a4c36907a6052419386fb02fa0df434e891703ca15e40c686a106e9063619380eb05b208f422e854906990526193837d07d651b444188890fe21e4c77b8419074e046c097413d87a60c9c36f817d07d6229c6b186f307ee0dd2095c45f22ae3bda073c3270dbe05f406a837d035e039c6049305061a049c2b982ed025604f4282860f122e1a0434388d30d3a1a6c3e0842b029a1c5c61e413d86de302418681e50b5a329c777412b8256425c7b885ad00d201d4340913281cf1b7c19380d506fa06bc0b9839d05ee04ac07392a1029a50fc34e9305092a193c093412b864e04ac1ba8c0501d6190416281a882570acc173824919c5031e03b8171018e175c073819c818f01dc0b8824d06ea029406a83a704920b9c7d340b3814a01dc0b882530ec60c9c06a837d01661b7c37d943307420f12059c763064e035405986f3018e016c1268173024306341ba40c78bae0c9c06a837d06d20f4c2e593fd061a1a74350850b0b160dd42b09249054102ce3b183eb270a22243c9879706d2016c1aa8172814b1ddc03b8171064e18740b983790efe0da41eb8145285a049c05980a506e902cea168127035e18740b9877f06d204ac08b82ef016502961408227075501de03b80c7014903363e487f1074e0d1a063c327264605cc1bc82f702f20fd4063814d234a1f243f88347074e320c4358368818f05cc1bc82f702f20fd43518369028a0f5c6b591a50f8e1f243f487f1086e095c1a340a580ee08740308327014a031c1be83eb019a1b7c45c87c90f8a1fc4400812105ce0bb41ba8ce7024d04860bc837d07d604f420c837507420a1a066d3cd019a0dd2063c32702f201841be83eb029a46943e487c50fe2200409080c708320e841a382bf074d031e03080c7025f0bb409340c780c20c9c0a6817906fa0fac173837504fa031c09789170d3a01943338cc50dbd04be0f28455010a35ac103813f0ada15fc961830c824346943e2880102f20df41f5841d045245cc1118d6f0f2e0f4436f823d0d3a0adc1b48127198a0dd445086cb05b219d409040cd85ce0332052c21d00c205cc1e7832702f20df403b80a50e9e04bc0e283490b6504be1be813f028a05241b4830d1122136c36f8127025e515c17186f30fa60dd20e2c88b10c605cc1e782f702f20df41f581e10f761fbc40181c5068e09742be41e182e60f3c17b817906fa1fa4189830f044a18bc17d86df279a0a441ba81e110010bee1be839728ae1bdc3714291a79a0b74448837507720c3431385cb024e22dc1b440a580c205cc1e7832705ee05e41be83eb029a469405287c70f921f1436f87e90f0a) (ReplayFast.packedGroup 6 0x1de9a7807684c300a405142379cd6082c73d421fa1d243cc10e8e82840b3ffc1298fe083173b741188ee28287044c01d40778b52168c07e818700760bcc03b4107a8fa041a090c0fd05e609ea077c275269e03bc17580d481df0dd49a780ef19a610349eb933901fa028c2d491f10eea0eec52781210cf60bcc10241218522114427f93c881f70bcc12040ef84c208dc9a7809301fa061c05180ef04c608dc206828301f6244c9a7840b0c823f447ea80ed0a7e14f47a7800702c245bc8a386ab02421a0435c821f1fa504867ea8fd7243208a435d8ca881df014c9ed80ed01de062c11b840d269e16ac1c98093077634b40a181210e4e1c8c05886c7061221c48fa42bb9bfe150c70d420588a2081215cc2f316690ad60068456855b3f6471181b71eb50aa611e866c854300a42c880a284d317a498791fe83bf06148b341d98daa198a012d21f01ae229c950813b0049074e13081d303be07649ba91f104d10a461488ff3200e08647f242698eea164494080a318fe1c7c394887704d216e4148c291045209447ef42919fe2086c7f1428f9dc23b7410c8eda850f03740758edc850b0b644ae427f87c20ab213dcae105d2264a134c40f1eb109861c9805284ab089c0b94023891e008a129c4910045094624680228107020c011424d89f2008a124c4ed0045091e2458022848b1224011423d8af2008a11dc571004508c62428022845f120c01142298902008a112c47f0045088e23e8022843f11ec011421d88f2008a10dc4770045086623a8022841711cc01142078932008a0cec497004506260ce818880e3184c03840fba2ee03ea046c2f9011905de07e81768327059c0c941ff8436078a0fdc2830bbd039607284f6812703f404941e5a5da0e6a0acc1c70749053e0a7815882a30b9c0a841d183a2118a0e0c0fd038100ee07e803a83c701844cb413b8ab204ea0a1c649028507861fd835283bb358c18d41cf8c6a202a0e4c0230592467c13040cf819e07220e3c1c70ed64c820d0c03902de039479940e9834203a4121834a838f17541978052838b0bb41738380835715fc01141a9886a14fc29e8f78833b11647c685432205065e7b984350a8242ba0c4cf8921ee150487d40818102008a0c1c4f5004505de154846f1531015e02b826d1bfd01c60388ac482d30bbc1798aac82bb01a43eb887f0349052e0f581ab007104be0f1814a825310a471140198022006404e40db81b6008a08ec11d0996008a08dc63b237903ee932925705a903ae22e802281cf158c02940e5835e09a206dc49327a2396c23f90c6811b0e34a694085810a008a043c42b08ad005620180eb011a4f6c04380148143087c011408da62a00e400a811b01b602341c3812f1f71023698a80d4802b4c54050808d01d600e40988c05002a065c06d836928aa05ca06dc40d01d644642d7824d180a4c5404680a1002a0e341ad819700720a8465b855d05060a243c6812901ca05a42828cf50d72036c091829681b7008c092804b0a6e147a050d31500a50236075876d180a04940c1818904420232043c399010d01462628441004500f628f8022804f110c011c0db00462d74013877f03ca0f7c22580f7007a01444af80df05d23b5a028c03d07be07943bd842d07fe2d04013863117121dec45686a117ce4e44051403d83ca0f7c2258aee80673b5c1af8f4c804f0794283930525260f7c3bd844b0bea457c05081dd07fe4ca42cd873b053609244514023804e2bbc01181e517f618dc5a0876b00660c1c01c899d04762a1a019c023271e0792011c0231711009e0118b8919a60792011c0fb133a105401181c101b5008e0118abb01f626741f88a0b070e253c40087c5035203ec4ce802315760fc45058387129e2004418807f013e039c5298027229200ca013c1e50eea03ec60486e517024c845a0845f0145008e20a80270ec6008c54380e714a600ac50583870339008e06d8027007a2bbc20a876302ba07940158a0b0cd24e44011403d82ee2c6c1f0841502ba00f45a081c514a600ac5058b7b06fa13c403f8050838b05dc58d803d168205741e99449084d009e06d81c5150e05dc58d800302ba10540f6802b1416009c57782d116820bcc1144027838a009c54341c582ba07945bd80e714a6096435e8aee8333196c1ce8e1682ef057420a81e501f606640e08a5302ee2a1c3ba81c482ef05dc0ae841501f606640e08a53079e0fc46098aef0506071c5a084071abe073a0e3c0fb03ca138c25685cb014620045c085a9157d07160f28a4f038905de0ae841503ca03ec0cc81c114a61d8c0e38a87149e05da0ccc199150e071e0ae83f103ad06a6a118a86833305741f881990ec6282c1c1819d0352294a0e2c5cb170106a65bd80b505e610ea0cec15d01f6079412c876f26422bbc5a080a305d6037c1d4419981f607940738a530ede2d0443781758016028a0aec99d01f703ec9e781e481f703ec0f287750a0e0d0454340fb8046282c9bd81e48047008c06dc0e714a5008e1c383fd01b6028c45c80230f8a20040ae899c81b74c141c38abb07a20bb44228b848047267401183fd11721f144008b1b01b62d0464683a1084d036e1fe88b90f8a20044a78abb0f961f8c0bd81ed01f626645778b8105d6036c424857302ea0e8c212402387fa22e43e28801004505de2e682c082bf)) (q (ReplayFast.packedGroup 6 0x7e1ff8117030e019403b8275003e02b203bc72d05de173414c4065822e007401c832902720194396814507ae01e413d81f50f861ea499d83b1263a03643ad406584ea02b41ee91e301da058a024c05708da1414280805700ba045c19480650092024c039c40707ca0a0c09a4049822e007401c80f7014a3bac06382eb1a7e0122032c5050a0200dc08b405d80ba1aec280930300a5017634e85050a02045c275805d0d5a019412080370602037499e942280cb0bcc08b405d8a0a14041ab405985e60bbc55a403785e6035417782f3156a0bcc01b82590412293201bc2f3062900d601b803500af1404029403580ba015c02c805d07b600d47e9405da3e200da02bc0fd003a02ea01ac057007200dc00e807709d601cc34088d10eea1cdc3a284a3006a076202bc10909d600dc07e81af00ca017405e85a500ae01cc1158097273601a476781bb1dc101ce01b80fd00e6257202bc06500ba00dc2d2811109d61f6463e80570295019603281af09d650f408480551db101960888e16806f0194126803680cb0bcc5b34037806e022c032803901023872082d1dd0e720d0205dc187073901960458037007202040c0814700ca166c1ce949d01fa02ec051823d204e0ac492492250e520aa205dc59b293a1bbc07e83b30a162b6442183c1039e0c7c88780bb02d21dd4080c6c708de3a82032c2f3020e05d401b8181028e00e4040808b01fa01944ae81e5020a163c27781011c8a08fc599410581fa01944ae81e5028e041c0ba8037030200e4040808b014604140ac82e9058603ac731410581fa028c4ae81e5006e00e404081050116048499992fd05d2203c7078ad280cb051c01b81810eea041c0ba80390102041404580fd19a601940518567024246248cf8cd908a61b1c0068c43099904860758e711cc61cec013883f1ce62da412f812a80cb051c669803703021dd40838175073a00e4040808b0b1e3314747819f04fa04840328e7124920b6496d9088833f02040b4810125da46248cf8cd929663a6443886c68243079413e81011cce01945b4821b1d163a1c3a88394820f00dc0c0839d028e13ac045812105720bcc1778aaf00160a0c01c808101fa028c0cf856702fa03ac5468e071792174c083855f00de0b2a0bac147006e00e407e823d02e906060828037007202040458e16828f03f42844107881a4f0c10b4105806e02f402e83730116041c08286ef028e462419981cf1889051e01c808101fa1bfc051823d1c3d04160838037007202040dc80bd06e6022c4c881048217009c70c410781fa00dc02e858f014602f41b9859b132200e404082f30116096c1bf883f1c7e49242c28e62820b04041bf82b8820306ac16840bd85e602a623089f3028d022e07e8037013d01ce3ba8cd30b4a234434087370cee1c4c3539219242e14ac0c0863880bb00741ed4059803a47c401bc059006e0b0407780fd2276320202cc2c118fa00de03980ef00ee0afc0e082c100b2017407e808b0d721afc36180bd020a040408380a901ee323c15980371cce3a2426b8169030a451a01bce19043200dc73a8e771cfa135c91c86290d0a214c42c885d230e19442268e7b0a321c7473c4107a4924b6c16c8df11bd2379415b82c2820b02f416e924925b60b641628dd4817b042c08280bd00460b3c96d8e94817b042c74c8ec325b609ba045c0590116042c05e81ff020d02f601182071d89022e02c80bd2492022a16fce9104a239aa05ec0bd020e399c10d8e7085a3009c73340bd817a0b3c16840bd8452086405e42d19cc6094473942cf8216008c1178ec084df087476341ff8216094c76141079d92042c74340bd9cd2042c762409584a23862039c2bf03820b4407e80ef2276074c03b82bf03820b0402c80950d6a1afc05e8073187609ba05ec6bf01fa44ec821902919ea0b14167409581fa03bc89d80770556410c8148095058a0a3a02cc05905a2462407e82ab020e449a039d14d075a459a02cc05908260b4202ec073058201dc02e80bd015302a408281fe817b02f402e807712120a420ffc625015208bc0858e96817b017403982c1003a0afc0e080ef017a040416282d91d42025667a8283012902f603b828e8153189416e81011bd608646f4405d80e60b0400e82bf01de492405482c500ba142c94094dd0da1017600e82bf00ee0b0403980a901fa257407782c5249214cc298832b05561b04208928100b902a692480bd0ace138416c85cf0a160c1437f4073803a0b0405e80ef01fa07fc92492f500e603dc8bd80f322fa173c28580a90b820ef416b41ff85820afc0e0807701de03f489d82f3010607fc16ecdd91bb608646ee42d185de13240b442c1857e070407780fd0cae0afc0e080fd058200fc612809a859f0b3c7838f0d04363c52167c2cf1e06094478742cf843208a478442c38242009c1798ade85830b0c15f81c100ee03bc07e8c25058a1c1c08282c0859b03ac05142c181fa034c1608e1f0593386c10c8e18858b0bcc41b42c3857e070403b80fd1bc204441618c25058a0b24011822f040e3c0c8c18f0885933c1c129821d1e2a460c78642c5a5ce48f43009179058a3c541188f0c858b08bc1038f0e85873c44011822f040e3c147858f1300961272160c283068a30941d6939e857f4d3400e427b85d20bbc1c0427585de28a2131c26300a5) (ReplayFast.packedGroup 6 0xd69878ced001a50741c6803480bb385c39d8e1e80b702147088e2104d6385202ad305006f141c047403585f24fec35f86610042061467e8d2d0ff100ce2838052806300240474029a12a17fc858402580620094982808e804b009401885fb01a9009608b81c7004a023c051802900ee0a72018c03100a60c4406a4031804a05c4093805305da4e5469f864d06e900960188615004a0174018d2a101c61da4453921f0276035c35285d903de1d2498340258ee217640f78749004900ae9948116802706a40cb40098efe0024019802b0ba600c40a781f90842031405f8161002500ce004877f0286045c0a9800b816e0dba004c0090016061c09a876080170024939815502ca00dc004927302aa1b941f181fd00721dfc033800b00aa096428a80c300b64a0c06c93af006a3ee470a81b70065016e033877f04da01d402d8035806a06447d4825d1c2d016e0338fb91c2a02440e180810b4a076a02ac00b00ce002493981650dca0f8c0fe80390efe07b403e806301a21d5c7dc8cab1c2a029c0e1854c80170024372810500ce0f8c0fe805500c6002c3ab4055a4e60c8418b832502ca055460483e303fa174c06187b1221a051c19a81ed23e2002c35f86970142056c3068466806f016c259843f02ba05b2004c0390012015409e80fd00ce1dfc01b8e1480ab1dfc0048037007204c402a839d1f71015601c877f0262002401b8fb90112002407e840900aa1dfc01b91450071015602a803f256a083a004c08900721dfc00480cb0192040c09880c10255032e00480890072045c2e980670296032c025804700c6058c3ba91f1068217c4234873b0141058e7dc8e15037a3c7a0a5c1170012022401c877f057a0e74048c77f03223ee203ec95d23d6303a004c009012205d408b4009811203240b1800902960852004c0890192024403e80c502c602fc004814b250500262108009041a05b20b1c01502c502460448091019200540818163838a04aa081c0c923f6031400a877f057a058c1ce8268812300e43bf811700ce02441f2876f033202a61c380a88123045c03380890efe47ec0e5895d00c63844607840d03f6517c8f88e19093e028470d820b1c3a1ae416b922504ce385a044c1690206108c033808902d602440ba8dd71c220a544b84175807247c404240918206108c0b4806300ce385404884eb06c502460fc81fd075a04cc0488fbb1f7e0074011821d1f8211a47de416b820605a403380390efe00dc70a813da3e20202081c77f007205a408b80371d46007c7df8103027905a601c877f002a05a4982813102560714060cfb901820e720b4c5d303fa07e45ee83ad01c60024020937882c70154091821525060734210414b823e0d8a0a3c3bd076a002421040638ba6018a0a2d0951c9a08c484c4091907614a40c9406780ce01a4048921d03f1019e2e992830426019c1d69226818300540e280c127ba05147c98235079a4acc300801d08ce16b40e4414584aa049a09cd1e70d2504d6238805282571dfc06a4129845e08a410c8e151f862c5c7dd410982123f82088c111214500ee01d90ea82430b24011822f1fbd0446729821d2151043e3b184328213387410e8fee820f141c9c091f10dce2e345c98093804e09247f0401790160d643008093002e45e2080ce19048a388207dcdfd044637e2076cf271e5606746f940df848e3f92063cf8b048e3e0a05ec0271fc102ee1e7884481671cec32e40b1a66649dc97e9140815b3d9c70682571edd02ae055820b044a39b2055ce7d048e438a052c43d0e7a21dc27f880a812f38a47f6821d1ff502567118ff7045e08c410e9009201e3f9c2cd94b68127180c267407f840a3872002c07f035e1dd4002407f902a16e48cf807f1c4206bc0028507035e07dc00280950bd6024c3d5409580fe11443008453001a16e48bc8e1f0452386a049ccd9233e0794080407f835e0014040850703ed01e671080951c3d01ce7f6900504163fea035d2ed0b7204b202bc05700d63f941058ff280d709141118fde80cb435c864821b21a1015e7f78fe104363ffa01dce85043a43d2016c40105060f748f18389005a51f489e82a7063a4d7200fc509003b140407385050a02007402b80d503da045c2758187007600e4098801f00ca0f94141807303ba01e42068293073a0fcc035880700fe1ea408c8e4d01b2209203cc11700ef043c0b8407389d61d8c360839f227a201c05787a927bd01962808505022e015c06a8187007600e40c68116803f14042828117003a019400f406b8df205ca032c0570a0a140408b8187007600e400e80d509d601ac127806500fe037c3c8406b8a0214140c38057022e00ec01c80d507aa0d3c08b406585c2054412740578a0a140402b805d84c6045a02bc5010a0a00741b48039022e01fc0c380b30271012605880aa803f03dc0528ed6803b14142808117003a039c049401d803e1d8c02b805d0a0a140400e946906ad007608b8329003a0a4c039401d830e0a0c3b1840722ce451c08b801d00724d5c01b8131071251f48e0806b02d6063c1ae835b1a7e001c094875101f5007e02b805d0a0a140408b801d0072012400f818700ca101c049803702620a0c8a39167071251f48e0806b02d6063c1ad81b505e6167c39c81a080cb045c1698d3f0b9a019200fc4eb003d019612586bd04e5))) (q (q (ReplayFast.packedGroup 6 0x3e461681b1037a08947be40f981da044461681b31c1a088c70340ed81f604747a482251e9500160828817026a0014010808d86b6153c64d40058042019c0828135025a153c002804b01f2115c30286010c06471c01b859d06ca09e2002c02100ce041409a808d102e07e401c8991000a03b2046c54f03a221941f1808c823b03ec08e819d1e8d04d604781050042019c098cd2508a504b6082881700424bb409641058aaa015a063c105018e094c0ce8f8081bf01fc0ce80de824f38841118e1a8223397c72e82231cc10196093806481a700540698110825f00547df8fbd04163eea092c06d0249049e093820b048a434a095c33106660f8497c4127a19a088c8634125802a217c087d2790d99034e069820b048e3942069ce4f044a4282066c08f0599029604e845308a2003c30286030a46133c0874017885e029400b80cd001e00348bc892d0c0211448cb80d2802f005c3c14123a2f6119c30082b481f703ec6fd4121824239ec1148e90824308bc10390fa823f087c11b8247044a438208ec231044637ea012c23d004901e676e821b1dc5008e03c802304a6081c7f140e381d6038a087c10f0b8201ec000c3b50001044e7aa81131ea5045e0138a7c8227082c7a84107889e00e2020cb5f0dfa010420481950aa504167048e05048a3832011c02300f1040e086812e8047401c0118fe481fb060c12489a08133029404c40e98a5e07aa073cedb1dc2094477140e39f7a3e5c1338fd081c300dc0424095804e08ec7f1400b812a002a02ac05500150366083800a81af111400540d5826e002a066c0cd0015034e1e0800a81a3056400540cb99b6002a064c277001503161a0800a81870a7c00540c18c6e002a05fcc0f001502ee527800a817321ec00540b7a642002a05ad311001502c699c800a81574a0c00540a9842a002a053d1f1001502962e7800a813b179400540918b0e002a047c58f001502262e9800a810b17d4005407d8be6002a03dc5f1001501c62f5800a80cf16a400540478cbe45c419b82d88043166c0054001808e019c03d8001001616a42cd816f0b1e01dc01085070b7211940fb8c6f18be086c6314001801601ec03380470b52166c0b7807700020f1c07e803909360a9c62680710f5501ee005807b0b5201dc01c8081176101ee0058067008e16a42cd816f0a0e07dc62640778b4a002a038c46f17d9019e005804700020f0c3998507001616a42cd84d9001649342d2858f00424ba40384047801607f40238c090b4a4bb4010850700cd01c68bd80a080cf44a404f8cb31762094c66140478016166c00585a5001610842f5801505420a6c2c7917b001607f497683bd0842011c2f58015054247bc14d924d085a02841de83c30e4e1cec1b5805300cd000e00580030ec6249a033cd57178208746a940538152118201ecfd51e9e14fc7e8403b898e00f201bc775001500c60908e1f1fe208747f1400b8016014a017c7052889002e2b1800a804b03ac7c3400b804a107c1b480531332002a012c053004a05cc0188171022e0184017837523461f144008150805f00940b9841f06d2045c030802f053a140c093801507260f34327402f883e0da40128173022e01841c1803102e20054461812705da089c05d8f930dbe4af495992ff04664e84028811d001a164c963402581ce03540128113006205cc0eb8170804b00bc1f783ed07d600944899395060500be0188404805b02ac01d402b8056037401b801d269e00e40158081003e13ac0168703022a1e8c3e2802f0ac6019a017c3f5183100b60178037269e00e4015801f002a13ac057802d00e20ff423788cf158500be00e934f007200ac040801f09d600bc38181150f461f148d18b06805f039c03d807707fe00dc00e934f007200ac275835108de05dc01782e5158501ee01b801d269e00e40158081003e13ac1fa817904061f2c3d4811500f6299c05a8b9080f700ac00e934f007202041fa8179040613ac3e587a9023201ec2e68af905d200aa03dc03709d6187c5194077806e00ac00f806703361f2c3c781d50459019e52285cd169100de00e80e7269e00e401580810402005430480f701ba027c6f0403381c225d2015c01500ce00ac0698037269e00e400e809f010a375a015c06701ce4d3c01c877b002a00741ef92930056322c43c842d027e20141b983e9262200cc4d3406781ce1dec9ab8062806f02bc01b8063005b0f74073877b04020054951913d0d6a00b2031c01f002a13ac4d5861f13010156052904c806f005405791551342255405c8970803f007c6698053272a007e1008015003e03dc00e8037038e0e9414380a2806f00544c08015003a13ac07091a30f961e3c27280eb038e269a019c23d2919007e00a801e805f0204339402580620dda00ac507002a039c06a401580aa141c0938053002a0dd4140803102e20fe407084eb038a07843f3936902990056283800b006e005408f88c103f10056019801d080e0dc416a82db0d4e009400a850b024a031405f883d005e259a012c123279607e40b3809c802b005428380250bb607b409c8125076a2f5c91b8220806707b40128015003a141c1d883c705120a2c26792ad0246047c06284210272055c12186b9006602c42ed852506b200f2019c0e9107a155c03d402590321ab42838025076200cc04781570841) (ReplayFast.packedGroup 6 0x18d400494dd0016004c0d6839303d5004e0f387290025002e35c8015269e002c00d87b912b9006e279895d080e068a003d34f0066006c00180190d721afc004801504c200b40f48027005a0024001801504c207a400c94dd0d721afc4d080292276001a014c003002a2684016800904c207a400d80190d721afc05880c3017e103448484bd228e0a5c04a896c804f03bc02c913b03bd006e00180190d86035435c86bf002a009c01681d3003600a4019808b12ba0a8c15581850cea00d401780488067002400c94dd00763ef2014c027005a006c00481d300060064a6e86c303c600cc014803b82523f02019c01b0012074c001801929ba1afc00a895d0556061425e8035058e010c05c827f013625641df8069007a0d9c147837b006500b6004801929ba00c2013c00900060064a6e801504c207a4018401b83a647b200cc009006e006c00c87450e8e4ccc074803a8033006c0048003002a028c01b83990726006401d886122f64ccc23392fd001a1cf4306860104721bc405d94a5004e150416f8083131e05fc4b04027a94a03ec10380ac80330e4c00d8009000600540518037085e009c00c805508a5006639e9189001a48ac07582650031009e21791890e3e18fc2f0845501760a340c48c79004e08c4114866c804f062401382711ce1009e09082070a82381a00dc1d3006e1d1c00d804526d9006e00492810521002e3308284801300dc05b400781d6328c75384d71fe90016000808480070384000c08f00ee002400080030e761ce4002800700da043a002c0030e760014004c00100061ce439d8077004200240058111024e08940ce8ff2803333cc718400b800201dc001873b00421ce4004854f295d002608d86ce800f01fc06f8100800b00fc000c077011e019c010809d00020014232917b001a057c0f981ed03e2041c26c801a800b0054001873b00ee001402092e90141001600a807700ce027c00280030e56001c00a873b00ee023c03380a3057600e422d8231088d001600a80030e7601dc0478067004201040508131002a008403b80030e76010404680a0800700240478465000a0274001802700160024033803900ee023c010815f195a06dc5d74005806e031401b8019004e002c03b808f0012019c01c800500424ccc430836d037e00b40929132805b028c0bd83c9151a093405e400380ee0004001402780ee1554004400b811e002c03b94dd001100660858008801700240028077011e008400580c7013a000463b815e801700240478464801301dc0058009000a044c00c804f009a019c01c8735000a17e41c390ce8033023c00c807700422e4c0138b8c8033019c01c8077004205ec0be80570032045c5464019809a01dc8f6800500ce00e400587270e6a013c00c80db005a047c0db84170a86034c0258e6e8033013403380510e4e1cbc00491ed00ee008400c80cb18d2001c1db85430256014c7e8405780ce00e40bd800900ae0224474405780ee00845468027151501460268735001603140338039011e01440bd8a8b011e014439a80c5004205ec2e48a8c80a30364051404f801600148f68077011e00840278b6301262daa027c0670012013c8f6803902fa02244748b38809f019c01c91ed009e05ec542404fa3da023c5b8404d8016001401fc07700ad002e00280770016013c050400b802a01dc8f6808f014601c400480670072001439386b90192027c1568097000e1d440758fd10bfe2dda004c00500ee023c0338021007e0054051804f00a204cc05086b90016069400491ab009a038a005c07701421c9c064800700e2025c00a806700720084006807500de1ef40058d090ea22bfc57d80f913050146028806700ee001401c803f009e005408281bd019a386a028c077000a00fc02780a10ada3f3c7e8821d00b9013e00a804180ee019c04f403f80ce01dc028809f00a2023c01f8b5f0112010201fc05100ce00e400291ed00ee008402780650e6a4b5c01f80b303f2017c07287ab1fa2134c2fc820b1fa5017e7a28f4104163d0a027c05100be3efc00291ed00ee019c01080571e4e1cd496b803f00e602cc0fc804e80bf014400291ed00ee019c0108057025e1cd496b803f00e602cc0fc841701ca3c941058f22807f01dc01f921480a301dc00280510e6a00b406d91ed00be03f403b80050211017e069841700c1013e20b80e4809706e41268190800b01dc047806700424ba4002811d007216e40a44005800a027402f80770042012c20480a50425012e002809d002a01dc04780670042012c03e94b68097019c03b8005002a027402592e900424bb40fc8cd90222153c8f6808f00d6013c007800d1a4a03d2035d119015602a405f83b7055e34941ec895d00a60512025c0450f650016033808f00960014044806b009e01f66928211042610346e3404f804201dc22940058096022402780770009013e39a807c800b022420480050425012e03b8021233e01ac0868067022201dc043804b008a013c076947d01fe251a043c03700ee0084043410d811e019c0868077004252dc002406b80ee0084035405f83de01dc010808f00ce017c08ec10d08a5017e03382a500ee008408e805f028200e208ec00d08a50446047802100ee048a085c08f00ee5372082cf231e4a08746f940fb9c1638141288e0c81f3020408540ed81da)) (q (ReplayFast.packedGroup 4 0xc01c800d00022a540e380d10182028c0d38a8102fa0092006c7a3104e2a2c9fa8a74800f0074001803900120204275802b003e0f9c0068007096a3bd2003c00707ca002400f800d01e200ac1f380030072007404084eb18661f2c3d4800f02290036004800d000d003e05781fc801b007c01583e7000600e400e808109d6037477a8703015e003417582f108462a72006c02b000600e400e808109d6037438180af0846187c2c04009802a018c4b04007802a033c00a80f7000600e400e8009000e020460f8c1d1bc2005c3db928100da4a7400780e7125a152a003c009002a03dc00e8003183e307400b8edb001a3a4c612849b230a001c1298ee2801b007460e8c1f002e3b6c00a89a109ae3b9435f800101cd0026004800d002a03dc0018039003a004c4d3823d00023b82009cedd002637840c5822f0862467a009c5b901220262008c23d1bd90036006801501ee00740018e931dba3b6c24d821d1bc1003600a80f7001a00260058008801b00544d0801d1db6135c03c86bf1dc9002e0018015003a027a004c01d000600e4040801501ee3782003cba5174e007400b917922f646146f4860b1bde2f5c128854b1bd9000e05380010006005400480a3000600640039295001e00548cf80c3001a03cc35f918925ce0aac0088b17039e) (q (ReplayFast.packedGroup 2 0xdc03d40038002000c0058007003a002435c80470061002600080228007000c00e9189001600e402d801d00061b0c8cf81cf252a008405a8102800f0054003800d12b2003c00e800300720024040801501ee000406b80a3013e0042006c00d001f0054067400d8012000c01c8007003a020400a84eb0232) (ReplayFast.packedGroup 0 0x6e001400080030112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30205 : (runProg 6 (evenMask 217) (s30205,get4 s30205 0) p30205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h80 h88 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R Z7464 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z724,Z5007,Z724,Z724⟩,⟨(R u93 Z1581 93),Z6068,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6766,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z159,Z3882,Z7596,Z159⟩,⟨(R u29 Z1044 29),(R (R Z5256 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R Z6246 u88 88),Z1826,Z1826⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6857,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z356,Z4534,Z7818,Z356⟩,⟨(R u93 Z1293 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2073 120),Z6410,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z3026 124),(R Z7112 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,(R (R Z4824 u62 62) u126 126),Z536,Z536⟩,⟨(R u20 Z1424 20),(R (R Z5772 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2260,Z6556,Z2260,Z2260⟩,⟨Z3319,Z7354,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7489 u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5071 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1631 u16 16),Z6114,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2524 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4082,(R Z7643 u88 88),(R Z193 u84 84)⟩,⟨Z1138,Z5433,Z1138,Z1138⟩,⟨Z1849,(R (R Z6294 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u39 Z2807 39),(R (R Z6933 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z386,(R (R Z4668 u62 62) u126 126),Z386,Z386⟩,⟨Z1347,(R Z5620 u102 102),Z1347,Z1347⟩,⟨Z2156,Z6442,Z2156,Z2156⟩,⟨(R u124 Z3083 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z558,(R (R (R Z4874 u62 62) u102 102) u126 126),Z558,Z558⟩,⟨(R u29 Z1469 29),Z5954,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2283,Z6600,Z2283,Z2283⟩,⟨Z3378,(R (R Z7408 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7511 u88 88),(R u65 Z63 65)⟩,⟨Z962,(R Z5129 u102 102),Z962,Z962⟩,⟨Z1712,Z6152,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6809,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,(R (R Z4246 u62 62) u126 126),(R Z7677 u88 88),Z276⟩,⟨Z1170,(R Z5476 u102 102),Z1170,Z1170⟩,⟨Z1865,(R (R Z6326 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u120 Z2880 120),Z6992,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z460,(R Z4742 u102 102),Z460,Z460⟩,⟨Z1370,(R (R Z5670 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2199,(R Z6476 u88 88),Z2199,Z2199⟩,⟨(R u124 Z3101 124),Z7238,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z581,Z4922,Z581,Z581⟩,⟨(R u93 Z1494 93),Z5988,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6644,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3452,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,Z7553,(R u1 Z102 1)⟩,⟨(R u20 Z997 20),(R (R Z5181 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1799,Z6198,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6833,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4366,Z7739,(R u39 Z320 39)⟩,⟨(R u20 Z1202 20),Z5535,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z1996 39),Z6362,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,(R (R Z7075 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z500,(R (R Z4782 u62 62) u126 126),Z500,Z500⟩,⟨Z1400,(R Z5718 u102 102),Z1400,Z1400⟩,⟨Z2236,Z6512,Z2236,Z2236⟩,⟨Z3263,(R Z7308 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z612 u80 80),(R Z4970 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z6024,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2452,(R (R Z6733 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3539,(R (R Z7445 u16 16) u80 80),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R (R Z7470 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5014,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1591 93),Z6078,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6771,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,Z3886,Z7612,Z172⟩,⟨(R u93 Z1082 93),(R Z5279 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z6256,Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z6864,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,(R Z4556 u102 102),Z363,Z363⟩,⟨Z1322,Z5587,Z1322,Z1322⟩,⟨(R (R Z2078 u102 102) u103 103),Z6418,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u124 Z3031 124),Z7131,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z543,Z4838,Z543,Z543⟩,⟨Z1440,(R (R Z5788 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2270,Z6572,Z2270,Z2270⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7495,(R u65 Z34 65)⟩,⟨Z908,(R (R Z5100 u62 62) u126 126),Z908,Z908⟩,⟨(R Z1654 u88 88),(R Z6124 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4114 u62 62) u126 126),(R Z7652 u88 88),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),(R (R Z5441 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1853,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1853,Z1853⟩,⟨(R u120 Z2818 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4692,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1352,(R (R Z5636 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2171,(R Z6452 u88 88),Z2171,Z2171⟩,⟨(R u124 Z3087 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z562,(R (R Z4896 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1477 29),Z5964,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2287 124),Z6608,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3395,(R (R Z7412 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7524,(R u65 Z67 65)⟩,⟨(R Z983 u84 84),Z5141,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,Z6164,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z6814,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z287,Z4318,Z7689,Z287⟩,⟨Z1186,(R (R Z5497 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1869,(R (R Z6334 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7016,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z475,Z4750,Z475,Z475⟩,⟨Z1382,(R Z5679 u102 102),Z1382,Z1382⟩,⟨(R Z2214 u47 47),(R Z6484 u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7259,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4928 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1498 93),Z5996,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6660,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3463,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R Z7569 u88 88),(R u65 Z116 65)⟩,⟨(R u20 Z1001 20),Z5217,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1813 u103 103),Z6206,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z6842,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z4402,Z7746,Z332⟩,⟨(R u20 Z1207 20),Z5541,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6378,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 Z2976 124),(R (R Z7080 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,Z4803,Z504,Z504⟩,⟨Z1408,(R Z5724 u102 102),Z1408,Z1408⟩,⟨Z2240,Z6526,Z2240,Z2240⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7318,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4980,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨Z2469,Z6738,Z2469,Z2469⟩,⟨Z3564,(R (R Z7450 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R Z7477 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R (R Z5027 u62 62) u102 102) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1595 93),Z6086,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3994,Z7631,Z180⟩,⟨Z1096,(R (R Z5305 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1834,Z6264,Z1834,Z1834⟩,⟨Z2734,Z6872,Z2734,Z2734⟩⟩,⟨⟨Z372,(R Z4593 u102 102),Z372,Z372⟩,⟨Z1329,Z5601,Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z6426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),Z7145,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z547,(R Z4850 u102 102),Z547,Z547⟩,⟨(R u124 Z1446 124),(R (R (R Z5816 u62 62) u102 102) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2275,Z6580,Z2275,Z2275⟩,⟨Z3337,(R (R Z7398 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7501 u88 88),(R u1 Z39 1)⟩,⟨Z929,Z5110,Z929,Z929⟩,⟨(R (R Z1658 u80 80) u88 88),Z6132,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6797,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,Z4152,(R Z7659 u88 88),Z255⟩,⟨(R Z1147 u88 88),Z5458,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1857,(R (R Z6310 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u120 Z2867 120),(R (R Z6945 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5653,Z1356,Z1356⟩,⟨(R Z2183 u110 110),(R Z6460 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3093 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z567,Z4908,Z567,Z567⟩,⟨(R u93 Z1486 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6616,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R (R Z7419 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,Z7533,(R u65 Z71 65)⟩,⟨Z988,Z5150,Z988,Z988⟩,⟨(R Z1759 u102 102),Z6180,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2586 49),(R Z6820 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4333 u102 102),Z7697,(R Z296 u102 102)⟩,⟨Z1192,(R (R Z5519 u62 62) u126 126),Z1192,Z1192⟩,⟨Z1936,(R (R Z6344 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2893,Z7057,Z2893,Z2893⟩⟩,⟨⟨Z488,Z4761,Z488,Z488⟩,⟨Z1388,(R (R Z5700 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2222,Z6494,Z2222,Z2222⟩,⟨Z3216,(R (R Z7297 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z595,Z4955,Z595,Z595⟩,⟨(R u29 Z1502 29),Z6004,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6676,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3495,(R (R Z7435 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R Z7575 u88 88),(R u65 Z126 65)⟩,⟨(R u20 Z1005 20),Z5225,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨Z2628,Z6849,Z2628,Z2628⟩⟩,⟨⟨Z347,Z4442,Z7770,Z347⟩,⟨Z1215,Z5550,Z1215,Z1215⟩,⟨(R u39 Z2034 39),Z6386,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2997 u126 126),Z7084,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z509,(R (R Z4811 u62 62) u126 126),Z509,Z509⟩,⟨Z1412,(R (R Z5741 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2244,Z6540,Z2244,Z2244⟩,⟨(R u120 Z3299 120),(R Z7332 u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4989 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z6048,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6744,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3575,(R (R Z7454 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R (R Z7485 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5040 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),Z6106,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2519 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z189,(R (R Z4042 u62 62) u126 126),(R Z7637 u88 88),Z189⟩,⟨Z1111,(R Z5422 u102 102),Z1111,Z1111⟩,⟨Z1838,Z6278,Z1838,Z1838⟩,⟨(R u120 Z2773 120),Z6894,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4652,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1341,Z5610,Z1341,Z1341⟩,⟨Z2150,Z6434,Z2150,Z2150⟩,⟨Z3051,Z7180,Z3051,Z3051⟩⟩,⟨⟨Z554,(R Z4859 u102 102),Z554,Z554⟩,⟨(R u124 Z1455 124),(R (R Z5855 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2279,Z6590,Z2279,Z2279⟩,⟨Z3352,(R (R Z7403 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R Z7506 u88 88),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R Z5118 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6140,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6805,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z4196,(R Z7669 u88 88),Z267⟩,⟨Z1158,(R Z5464 u102 102),Z1158,Z1158⟩,⟨Z1861,(R (R Z6318 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u120 Z2872 120),Z6969,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4738,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R (R Z5661 u62 62) u126 126),Z1360,Z1360⟩,⟨(R Z2188 u110 110),(R Z6468 u88 88),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3097 124),Z7226,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z574,(R Z4912 u102 102),Z574,Z574⟩,⟨(R u93 Z1490 93),Z5980,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6628,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,Z7547,(R u1 Z91 1)⟩,⟨(R u20 Z993 20),(R (R (R Z5163 u62 62) u102 102) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1763 u102 102),(R Z6188 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2591 49),(R Z6828 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z4346,Z7711,Z300⟩,⟨(R Z1197 u88 88),Z5527,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1947 u37 37),(R Z6354 u88 88),(R Z1947 u37 37),(R Z1947 u37 37)⟩,⟨(R u113 Z2933 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z496,Z4770,Z496,Z496⟩,⟨Z1393,Z5710,Z1393,Z1393⟩,⟨Z2231,Z6502,Z2231,Z2231⟩,⟨Z3258,(R (R Z7301 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z605,(R (R Z4964 u62 62) u126 126),Z605,Z605⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z6721,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3527,(R (R Z7440 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7581,(R u65 Z130 65)⟩,⟨(R u20 Z1009 20),Z5242,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1822,(R (R Z6236 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u124 Z2662 124),Z6853,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4506 u62 62) u126 126),Z7781,(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),(R (R (R Z5557 u62 62) u102 102) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,(R Z6402 u88 88),Z2043,Z2043⟩,⟨Z3017,Z7100,Z3017,Z3017⟩⟩,⟨⟨Z518,Z4816,Z518,Z518⟩,⟨Z1416,(R Z5754 u102 102),Z1416,Z1416⟩,⟨Z2251,Z6548,Z2251,Z2251⟩,⟨(R u124 Z3309 124),(R Z7341 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4997,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1567 29),(R Z6056 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),Z6755,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3591,(R (R Z7459 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R (R Z7466 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z5010 u62 62) u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),Z6070,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R Z6767 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3883,Z7599,(R u20 Z160 20)⟩,⟨(R u93 Z1070 93),Z5263,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,(R Z6248 u88 88),Z1827,Z1827⟩,⟨Z2681,Z6861,Z2681,Z2681⟩⟩,⟨⟨Z357,(R (R Z4546 u62 62) u126 126),Z7821,Z357⟩,⟨Z1304,(R (R Z5579 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2074,Z6412,Z2074,Z2074⟩,⟨(R u124 Z3028 124),Z7128,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z539,Z4825,Z539,Z539⟩,⟨Z1425,Z5774,Z1425,Z1425⟩,⟨(R Z2266 u60 60),Z6560,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3320,Z7356,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7490,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5088,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1632 u16 16),Z6118,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4084,(R Z7644 u88 88),(R u1 Z195 1)⟩,⟨Z1139,(R Z5434 u102 102),Z1139,Z1139⟩,⟨Z1850,(R (R Z6296 u16 16) u80 80),Z1850,Z1850⟩,⟨(R Z2809 u56 56),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z392,Z4676,Z392,Z392⟩,⟨Z1348,(R (R (R Z5623 u62 62) u102 102) u126 126),Z1348,Z1348⟩,⟨Z2164,Z6444,Z2164,Z2164⟩,⟨(R u124 Z3084 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z559,(R Z4875 u102 102),Z559,Z559⟩,⟨(R u29 Z1470 29),Z5956,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2284 124),Z6602,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3392,(R (R Z7409 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7516,(R u65 Z64 65)⟩,⟨Z979,(R (R Z5136 u62 62) u126 126),Z979,Z979⟩,⟨Z1723,Z6154,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6810,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,(R (R Z4248 u62 62) u126 126),(R Z7686 u88 88),Z281⟩,⟨Z1171,(R (R (R Z5479 u62 62) u102 102) u126 126),Z1171,Z1171⟩,⟨Z1866,(R (R Z6328 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u120 Z2883 120),Z6994,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z466,Z4744,Z466,Z466⟩,⟨Z1376,Z5671,Z1376,Z1376⟩,⟨Z2209,(R Z6478 u88 88),Z2209,Z2209⟩,⟨(R u124 Z3102 124),Z7239,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z585,Z4923,Z585,Z585⟩,⟨(R u93 Z1495 93),Z5990,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6654,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3455,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,Z7556,(R u1 Z103 1)⟩,⟨(R u20 Z998 20),(R (R Z5185 u62 62) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1800,Z6200,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,Z4374,Z7740,Z328⟩,⟨Z1203,Z5536,Z1203,Z1203⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),Z6366,(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7076 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z501,Z4783,Z501,Z501⟩,⟨Z1402,(R Z5719 u102 102),Z1402,Z1402⟩,⟨Z2237,Z6518,Z2237,Z2237⟩,⟨Z3264,Z7311,Z3264,Z3264⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4977 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1532 93),Z6026,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u47 47),Z6734,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3540,(R (R Z7446 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7472 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z750 u13 13) u47 47),(R (R Z5019 u62 62) u126 126),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1592 93),Z6080,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6772,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3888,Z7614,Z174⟩,⟨(R u93 Z1083 93),(R (R (R Z5283 u62 62) u102 102) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z6258,Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6865,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,Z4564,Z365,Z365⟩,⟨Z1323,(R Z5589 u102 102),Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z6420,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z7137,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z544,(R Z4840 u102 102),Z544,Z544⟩,⟨Z1442,(R (R (R Z5800 u62 62) u102 102) u126 126),Z1442,Z1442⟩,⟨(R u124 Z2271 124),Z6574,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3328,Z7371,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7497,Z35⟩,⟨Z926,Z5101,Z926,Z926⟩,⟨(R Z1655 u80 80),Z6126,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),Z6793,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4116 u62 62) u126 126),(R Z7653 u88 88),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),(R (R Z5452 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1854,Z1854⟩,⟨(R u120 Z2820 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4702 u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1353,(R (R Z5641 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2176,(R Z6454 u88 88),Z2176,Z2176⟩,⟨(R u124 Z3088 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z563,(R (R Z4903 u62 62) u126 126),Z563,Z563⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5966,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u124 Z2288 124),Z6610,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3397,(R (R Z7415 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,Z7525,(R u65 Z68 65)⟩,⟨(R Z984 u84 84),Z5143,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,(R (R Z6174 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6817,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z290,Z4322,Z7690,Z290⟩,⟨Z1187,(R (R Z5501 u62 62) u126 126),Z1187,Z1187⟩,⟨Z1870,(R (R Z6336 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7017,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z478,Z4754,Z478,Z478⟩,⟨Z1383,(R (R Z5691 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2217,(R Z6486 u88 88),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7266,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4935 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1499 93),Z5998,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6664,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3464,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3850,(R Z7570 u88 88),(R u65 Z117 65)⟩,⟨(R u20 Z1002 20),(R (R Z5220 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1814 u103 103),Z6208,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6846,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,(R (R Z4414 u62 62) u126 126),Z7747,Z334⟩,⟨Z1209,(R Z5542 u102 102),Z1209,Z1209⟩,⟨Z2030,Z6380,Z2030,Z2030⟩,⟨(R u124 Z2986 124),(R (R Z7081 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z506,(R Z4804 u102 102),Z506,Z506⟩,⟨Z1409,Z5732,Z1409,Z1409⟩,⟨Z2241,Z6534,Z2241,Z2241⟩,⟨(R u124 Z3296 124),(R Z7320 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4981,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2478,Z6739,Z2478,Z2478⟩,⟨Z3566,(R (R Z7451 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z7481 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R Z5028 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1604,Z6088,Z1604,Z1604⟩,⟨(R u113 Z2515 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z4006,(R Z7633 u88 88),Z182⟩,⟨Z1101,Z5306,Z1101,Z1101⟩,⟨Z1835,Z6268,Z1835,Z1835⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6886 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4596 u102 102),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1330,Z5603,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,Z7146,Z3038,Z3038⟩⟩,⟨⟨Z548,Z4852,Z548,Z548⟩,⟨(R u124 Z1449 124),(R (R Z5841 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2276 124),Z6584,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3339,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7502 u88 88),(R u1 Z40 1)⟩,⟨(R Z930 u84 84),(R (R Z5113 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1659,Z6134,Z1659,Z1659⟩,⟨(R u113 Z2549 113),Z6799,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,(R (R Z4182 u62 62) u126 126),(R Z7660 u88 88),Z261⟩,⟨Z1148,Z5459,Z1148,Z1148⟩,⟨Z1858,(R (R Z6312 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u120 Z2868 120),(R Z6947 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4734,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R Z5654 u102 102),Z1357,Z1357⟩,⟨(R Z2184 u110 110),(R Z6462 u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3094 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z568,Z4909,Z568,Z568⟩,⟨(R u93 Z1487 93),Z5974,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3420,(R (R Z7420 u16 16) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3810,Z7537,Z88⟩,⟨(R u20 Z990 20),(R (R Z5155 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1760 u102 102),Z6182,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2587 49),(R Z6821 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4334 u102 102),Z7699,(R Z297 u102 102)⟩,⟨Z1193,Z5521,Z1193,Z1193⟩,⟨Z1937,(R (R Z6346 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u49 Z2895 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z489,Z4763,Z489,Z489⟩,⟨Z1390,Z5701,Z1390,Z1390⟩,⟨Z2223,Z6496,Z2223,Z2223⟩,⟨(R (R Z3234 u47 47) u61 61),(R (R Z7298 u16 16) u80 80),(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩,⟨⟨Z599,(R Z4957 u102 102),Z599,Z599⟩,⟨(R u29 Z1503 29),Z6006,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),Z6690,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,(R (R Z7436 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R Z7576 u88 88),(R u65 Z127 65)⟩,⟨(R u20 Z1006 20),Z5230,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1819,Z6220,Z1819,Z1819⟩,⟨(R (R Z2649 u56 56) u60 60),Z6850,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4446,Z7774,(R Z348 u103 103)⟩,⟨(R u20 Z1218 20),(R Z5552 u102 102),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z2035 39),Z6392,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2999,Z7088,Z2999,Z2999⟩⟩,⟨⟨Z510,Z4812,Z510,Z510⟩,⟨Z1413,(R (R Z5745 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2246,Z6542,Z2246,Z2246⟩,⟨Z3300,(R Z7334 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4991,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6749 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3577,(R (R Z7455 u16 16) u80 80),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R (R Z7486 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5045 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1628,Z6108,Z1628,Z1628⟩,⟨(R u113 Z2521 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4066,(R Z7640 u88 88),(R Z190 u84 84)⟩,⟨Z1114,Z5426,Z1114,Z1114⟩,⟨Z1845,Z6280,Z1845,Z1845⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6902 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4654,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1343,(R (R Z5615 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2151,Z6436,Z2151,Z2151⟩,⟨(R u124 Z3079 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z555,Z4861,Z555,Z555⟩,⟨(R u124 Z1458 124),Z5856,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2280 124),Z6592,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3359,(R (R Z7404 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7508 u88 88),(R u1 Z44 1)⟩,⟨Z934,Z5121,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6142,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6806 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,Z4198,(R Z7670 u88 88),Z270⟩,⟨Z1164,(R (R Z5471 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1862,(R (R Z6320 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u120 Z2874 120),(R Z6971 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4739,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,Z5662,Z1362,Z1362⟩,⟨Z2189,(R Z6470 u88 88),Z2189,Z2189⟩,⟨(R u124 Z3098 124),(R Z7227 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z575,Z4916,Z575,Z575⟩,⟨(R u93 Z1491 93),(R Z5982 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6630,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,Z7548,(R u1 Z92 1)⟩,⟨(R u20 Z994 20),(R Z5164 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6829,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z4348,Z7733,Z308⟩,⟨(R Z1198 u88 88),(R (R Z5530 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1983 39),(R Z6356 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2934 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z497,Z4772,Z497,Z497⟩,⟨Z1394,Z5712,Z1394,Z1394⟩,⟨Z2232,Z6504,Z2232,Z2232⟩,⟨Z3259,(R (R Z7303 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z606,Z4965,Z606,Z606⟩,⟨(R u93 Z1527 93),Z6016,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2433 u103 103),Z6722,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3528,(R (R Z7442 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7582,Z139⟩,⟨(R u20 Z1010 20),(R (R Z5245 u62 62) u126 126),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1823,Z6238,Z1823,Z1823⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6854,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4514,Z7785,(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5558 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,(R Z6404 u88 88),Z2045,Z2045⟩,⟨Z3018,Z7101,Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4817 u102 102),Z519,Z519⟩,⟨(R u20 Z1418 20),(R (R (R Z5759 u62 62) u102 102) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2253,Z6550,Z2253,Z2253⟩,⟨(R u120 Z3310 120),(R Z7342 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z5000 u62 62) u126 126),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1568 29),Z6058,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6756,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3593,(R (R Z7460 u16 16) u80 80),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R (R Z7467 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5011,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1583 93),Z6072,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6769,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3884,Z7604,(R u20 Z161 20)⟩,⟨(R u93 Z1076 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z6250,Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z6862,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,(R (R Z4548 u62 62) u126 126),Z359,Z359⟩,⟨Z1307,Z5580,Z1307,Z1307⟩,⟨(R u120 Z2075 120),Z6414,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z3029 124),Z7129,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z541,Z4831,Z541,Z541⟩,⟨(R u20 Z1427 20),(R (R Z5777 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2268 u60 60),Z6564,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3323,Z7360,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7492,(R u65 Z31 65)⟩,⟨Z883,(R Z5093 u102 102),Z883,Z883⟩,⟨Z1645,Z6120,Z1645,Z1645⟩,⟨(R u49 Z2526 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4094,(R Z7645 u88 88),(R u65 Z221 65)⟩,⟨Z1140,Z5436,Z1140,Z1140⟩,⟨Z1851,(R (R Z6298 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u120 Z2815 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4686 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1349,Z5632,Z1349,Z1349⟩,⟨Z2166,Z6446,Z2166,Z2166⟩,⟨(R u124 Z3085 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z560,(R (R Z4887 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1473 29),Z5958,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2285 124),Z6604,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3393,(R (R Z7410 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7521,(R u65 Z65 65)⟩,⟨Z980,Z5137,Z980,Z980⟩,⟨Z1733,Z6156,Z1733,Z1733⟩,⟨Z2574,Z6811,Z2574,Z2574⟩⟩,⟨⟨Z284,Z4314,(R Z7687 u88 88),Z284⟩,⟨Z1172,(R Z5480 u102 102),Z1172,Z1172⟩,⟨Z1867,(R (R Z6330 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u120 Z2887 120),Z6995,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z471,Z4745,Z471,Z471⟩,⟨Z1380,(R Z5674 u102 102),Z1380,Z1380⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z6480 u88 88),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R u124 Z3103 124),Z7240,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4924,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1496 93),Z5992,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6656,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3460,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7565,(R u1 Z104 1)⟩,⟨(R u20 Z999 20),Z5186,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1811,Z6202,Z1811,Z1811⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,(R Z4386 u102 102),Z7741,Z329⟩,⟨Z1204,Z5537,Z1204,Z1204⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),Z6368,(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨(R Z2970 u60 60),(R (R Z7077 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z502,Z4799,Z502,Z502⟩,⟨Z1406,(R Z5720 u102 102),Z1406,Z1406⟩,⟨Z2238,Z6520,Z2238,Z2238⟩,⟨Z3274,Z7313,Z3274,Z3274⟩⟩,⟨⟨(R Z614 u80 80),Z4978,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1534 93),Z6030,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2466,Z6735,Z2466,Z2466⟩,⟨Z3542,(R (R Z7447 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z7473 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z767,Z5020,Z767,Z767⟩,⟨(R u93 Z1593 93),Z6082,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6773,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3982,Z7617,Z176⟩,⟨Z1091,(R (R Z5296 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1832,Z6260,Z1832,Z1832⟩,⟨(R u113 Z2720 113),Z6867,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,(R (R Z4582 u62 62) u126 126),Z366,Z366⟩,⟨Z1327,Z5593,Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z6422,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),Z7138,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z545,Z4844,Z545,Z545⟩,⟨(R u124 Z1443 124),(R (R (R Z5805 u62 62) u102 102) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2272,Z6576,Z2272,Z2272⟩,⟨Z3333,Z7377,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,Z7498,(R u1 Z36 1)⟩,⟨Z927,Z5103,Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),Z6128,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z6794 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z4134,(R Z7654 u88 88),Z244⟩,⟨(R Z1145 u88 88),(R Z5455 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1855,(R (R Z6306 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u120 Z2822 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4704 u62 62) u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1354,(R (R Z5645 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2177,(R Z6456 u88 88),Z2177,Z2177⟩,⟨(R u124 Z3089 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z564,Z4904,Z564,Z564⟩,⟨(R u93 Z1484 93),Z5968,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2290,Z6612,Z2290,Z2290⟩,⟨Z3399,(R (R Z7416 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,Z7530,(R u65 Z69 65)⟩,⟨(R Z985 u84 84),(R (R Z5146 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1737,(R (R Z6176 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R Z6818 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z294,Z4326,Z7691,Z294⟩,⟨Z1190,(R (R Z5508 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R (R Z6340 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7025,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z483,Z4755,Z483,Z483⟩,⟨Z1384,(R (R Z5696 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2219,(R Z6490 u88 88),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z593,Z4936,Z593,Z593⟩,⟨Z1500,Z6000,Z1500,Z1500⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6668,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3465,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3852,(R Z7571 u88 88),(R u65 Z118 65)⟩,⟨(R u20 Z1003 20),Z5223,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1815,Z6210,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6847,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z4422,Z7748,Z340⟩,⟨(R u20 Z1212 20),Z5544,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z2031 39),Z6382,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2987 124),Z7082,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z507,Z4806,Z507,Z507⟩,⟨Z1410,Z5733,Z1410,Z1410⟩,⟨Z2242,Z6536,Z2242,Z2242⟩,⟨(R u124 Z3297 124),Z7325,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4982 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u110 110),Z6741,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3572,(R (R Z7452 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R (R Z7482 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z5036,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z4012,(R Z7634 u88 88),Z185⟩,⟨Z1107,(R (R Z5312 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1836,Z6270,Z1836,Z1836⟩,⟨(R Z2757 u56 56),Z6891,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4614 u62 62) u102 102) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1335,(R (R Z5606 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2133,Z6430,Z2133,Z2133⟩,⟨Z3043,Z7152,Z3043,Z3043⟩⟩,⟨⟨Z550,Z4854,Z550,Z550⟩,⟨Z1451,(R (R Z5845 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2277,Z6586,Z2277,Z2277⟩,⟨Z3341,(R (R Z7400 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R Z7503 u88 88),(R u1 Z41 1)⟩,⟨(R Z931 u84 84),Z5116,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6800,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,(R (R Z4184 u62 62) u126 126),(R Z7667 u88 88),Z262⟩,⟨Z1154,(R (R Z5462 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1859,(R (R Z6314 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u120 Z2869 120),Z6952,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4736,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5656,Z1358,Z1358⟩,⟨(R Z2185 u110 110),(R Z6464 u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3095 124),Z7202,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z569,Z4910,Z569,Z569⟩,⟨(R u93 Z1488 93),Z5976,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6622,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3422,(R (R Z7421 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,Z7538,(R u1 Z89 1)⟩,⟨(R u20 Z991 20),(R Z5158 u102 102),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1761 u102 102),Z6184,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2589 49),(R Z6822 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4336 u102 102),Z7705,(R Z298 u102 102)⟩,⟨(R Z1195 u88 88),(R Z5523 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,(R (R Z6348 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u113 Z2921 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z491,(R (R Z4766 u62 62) u126 126),Z491,Z491⟩,⟨Z1391,(R (R Z5707 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2224,Z6498,Z2224,Z2224⟩,⟨(R (R Z3235 u47 47) u61 61),(R (R Z7299 u16 16) u80 80),(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩,⟨⟨Z600,Z4959,Z600,Z600⟩,⟨(R u29 Z1505 29),Z6008,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6713,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3506,(R (R Z7437 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R Z7577 u88 88),(R u65 Z128 65)⟩,⟨(R u20 Z1007 20),(R (R Z5233 u62 62) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1820,Z6224,Z1820,Z1820⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6851,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4462 u62 62) u126 126),Z7775,(R Z349 u103 103)⟩,⟨Z1254,(R Z5553 u102 102),Z1254,Z1254⟩,⟨(R u39 Z2037 39),Z6394,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3011,(R Z7095 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z511,Z4814,Z511,Z511⟩,⟨Z1414,Z5746,Z1414,Z1414⟩,⟨Z2247,Z6544,Z2247,Z2247⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7336 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4992,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z6052,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6750,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3578,(R (R Z7456 u16 16) u80 80),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R (R Z7487 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5049 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1629 u16 16),(R (R Z6110 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2522,(R (R Z6785 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z191 u84 84),Z4074,(R Z7641 u88 88),(R Z191 u84 84)⟩,⟨Z1116,(R (R Z5429 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1847,Z6284,Z1847,Z1847⟩,⟨Z2787,(R (R Z6917 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z380,Z4656,Z380,Z380⟩,⟨Z1344,(R Z5618 u102 102),Z1344,Z1344⟩,⟨Z2152,Z6438,Z2152,Z2152⟩,⟨(R u124 Z3080 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z556,(R (R Z4866 u62 62) u126 126),Z556,Z556⟩,⟨(R Z1460 u84 84),(R (R Z5862 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2281,Z6594,Z2281,Z2281⟩,⟨Z3373,(R (R Z7405 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R Z7509 u88 88),(R u1 Z45 1)⟩,⟨Z936,Z5122,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6807,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z273,Z4210,(R Z7671 u88 88),Z273⟩,⟨Z1167,(R Z5474 u102 102),Z1167,Z1167⟩,⟨Z1863,(R (R Z6322 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u120 Z2877 120),(R Z6975 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z455,Z4740,Z455,Z455⟩,⟨Z1368,(R Z5663 u102 102),Z1368,Z1368⟩,⟨Z2197,(R Z6472 u88 88),Z2197,Z2197⟩,⟨(R u124 Z3099 124),(R Z7231 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z579,(R (R Z4919 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1492 93),(R Z5984 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6632,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,Z7550,(R u1 Z99 1)⟩,⟨(R u20 Z995 20),Z5173,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u39 Z1770 39),Z6192,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),Z6830,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4362 u62 62) u126 126),Z7734,(R u39 Z309 39)⟩,⟨(R Z1199 u88 88),Z5531,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1984 39),Z6358,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2939 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z498,Z4773,Z498,Z498⟩,⟨Z1395,(R (R Z5715 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2233,Z6508,Z2233,Z2233⟩,⟨Z3260,(R (R Z7305 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z607,Z4967,Z607,Z607⟩,⟨(R u93 Z1528 93),Z6020,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6724,Z2435,Z2435⟩,⟨Z3536,(R (R Z7443 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z7587,Z141⟩,⟨(R u20 Z1014 20),(R Z5249 u102 102),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1824,Z6242,Z1824,Z1824⟩,⟨(R u120 Z2666 120),Z6855,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z353,Z4516,Z7797,Z353⟩,⟨(R u93 Z1287 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z6406,Z2048,Z2048⟩,⟨(R Z3020 u60 60),(R Z7107 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z522,Z4819,Z522,Z522⟩,⟨Z1419,(R Z5760 u102 102),Z1419,Z1419⟩,⟨Z2255,Z6552,Z2255,Z2255⟩,⟨Z3317,Z7344,Z3317,Z3317⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5003 u102 102),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1569 29),Z6062,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2499 49),Z6758,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3596,(R (R Z7461 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R (R Z7468 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5012 u102 102),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1590 93),Z6074,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6770,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z163,Z3885,Z7605,Z163⟩,⟨(R u93 Z1077 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,Z6252,Z1829,Z1829⟩,⟨(R u113 Z2708 113),Z6863,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,(R Z4553 u102 102),Z360,Z360⟩,⟨Z1321,(R (R Z5586 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u120 Z2076 120),Z6416,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3030 124),Z7130,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z542,(R (R Z4836 u62 62) u126 126),Z542,Z542⟩,⟨(R u20 Z1430 20),(R (R Z5781 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2269,Z6570,Z2269,Z2269⟩,⟨Z3324,Z7363,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7494,(R u65 Z32 65)⟩,⟨(R u20 Z894 20),Z5096,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6122 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4096,(R Z7651 u88 88),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),Z5438,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1852,(R (R Z6300 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u120 Z2817 120),(R (R Z6937 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4688 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1350,Z5633,Z1350,Z1350⟩,⟨Z2170,(R Z6450 u88 88),Z2170,Z2170⟩,⟨(R u124 Z3086 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z561,(R (R Z4892 u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1474 29),Z5960,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,Z6606,Z2286,Z2286⟩,⟨Z3394,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z7522,(R u65 Z66 65)⟩,⟨Z981,(R Z5139 u102 102),Z981,Z981⟩,⟨Z1734,Z6162,Z1734,Z1734⟩,⟨Z2575,Z6812,Z2575,Z2575⟩⟩,⟨⟨Z285,Z4316,Z7688,Z285⟩,⟨Z1173,(R (R Z5492 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1868,(R (R Z6332 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7002,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z472,(R (R Z4749 u62 62) u126 126),Z472,Z472⟩,⟨Z1381,(R (R (R Z5678 u62 62) u102 102) u126 126),Z1381,Z1381⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z6482 u88 88),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 Z3104 124),Z7257,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4925,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1497 93),Z5994,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6658,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3462,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7567 u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z1000 20),(R (R Z5192 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1812 u103 103),Z6204,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),Z6841,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z4396,Z7742,Z331⟩,⟨(R u20 Z1206 20),(R (R Z5540 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6374,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨(R u124 Z2975 124),(R (R Z7078 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z503,Z4802,Z503,Z503⟩,⟨Z1407,(R (R (R Z5723 u62 62) u102 102) u126 126),Z1407,Z1407⟩,⟨Z2239,Z6524,Z2239,Z2239⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),Z7314,(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z615,Z4979,Z615,Z615⟩,⟨(R Z1552 u126 126),Z6032,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2467,(R Z6736 u88 88),Z2467,Z2467⟩,⟨Z3543,(R (R Z7449 u16 16) u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R (R Z7475 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R Z5023 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1594 93),Z6084,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z6777,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3990,Z7622,Z178⟩,⟨Z1095,(R (R Z5301 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1833,Z6262,Z1833,Z1833⟩,⟨Z2731,Z6868,Z2731,Z2731⟩⟩,⟨⟨Z369,(R (R Z4584 u62 62) u126 126),Z369,Z369⟩,⟨Z1328,(R (R Z5596 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z6424,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z7139,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z546,(R (R Z4847 u62 62) u126 126),Z546,Z546⟩,⟨Z1445,(R (R (R Z5809 u62 62) u102 102) u126 126),Z1445,Z1445⟩,⟨(R u124 Z2274 124),Z6578,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3335,Z7386,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7500,(R u1 Z38 1)⟩,⟨Z928,(R Z5106 u102 102),Z928,Z928⟩,⟨(R (R Z1657 u80 80) u88 88),Z6130,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6795,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z4146,(R Z7658 u88 88),Z247⟩,⟨Z1146,Z5457,Z1146,Z1146⟩,⟨Z1856,(R (R Z6308 u16 16) u80 80),Z1856,Z1856⟩,⟨(R Z2839 u103 103),(R (R Z6944 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z406,(R (R Z4730 u62 62) u126 126),Z406,Z406⟩,⟨Z1355,(R (R Z5652 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2182,(R Z6458 u88 88),Z2182,Z2182⟩,⟨(R u124 Z3092 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z565,Z4906,Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6614,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3413,(R (R Z7417 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,Z7532,(R u65 Z70 65)⟩,⟨(R Z986 u84 84),(R Z5148 u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1753,Z6178,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R Z6819 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4332,Z7696,(R Z295 u102 102)⟩,⟨Z1191,Z5516,Z1191,Z1191⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6342 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7053 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z486,Z4758,Z486,Z486⟩,⟨Z1385,Z5697,Z1385,Z1385⟩,⟨Z2220,(R Z6492 u88 88),Z2220,Z2220⟩,⟨Z3211,(R (R Z7296 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z594,Z4952,Z594,Z594⟩,⟨(R u29 Z1501 29),Z6002,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6674,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R (R Z7434 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R Z7572 u88 88),(R u65 Z125 65)⟩,⟨(R u20 Z1004 20),Z5224,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1817 u103 103),Z6212,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6848,Z2626,Z2626⟩⟩,⟨⟨Z343,Z4426,Z7753,Z343⟩,⟨(R u20 Z1213 20),(R (R Z5549 u62 62) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z2032 39),Z6384,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2988 124),(R Z7083 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z508,Z4808,Z508,Z508⟩,⟨Z1411,(R (R Z5736 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2243,Z6538,Z2243,Z2243⟩,⟨(R u120 Z3298 120),Z7326,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4986,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z6046,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6742,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3574,(R (R Z7453 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R (R Z7484 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z776,Z5037,Z776,Z776⟩,⟨Z1624,Z6102,Z1624,Z1624⟩,⟨(R u113 Z2517 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4016 u102 102),(R Z7636 u88 88),(R Z188 u84 84)⟩,⟨Z1108,Z5420,Z1108,Z1108⟩,⟨Z1837,Z6272,Z1837,Z1837⟩,⟨(R u120 Z2764 120),Z6892,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4616 u62 62) u102 102) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1336,(R Z5608 u102 102),Z1336,Z1336⟩,⟨Z2136,Z6432,Z2136,Z2136⟩,⟨Z3044,(R (R Z7173 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z551,(R (R Z4857 u62 62) u126 126),Z551,Z551⟩,⟨(R u124 Z1452 124),(R (R Z5852 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2278 124),Z6588,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3351,(R (R Z7402 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z7505 u88 88),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),Z5117,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6138,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6803,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z4194,(R Z7668 u88 88),Z263⟩,⟨Z1155,Z5463,Z1155,Z1155⟩,⟨Z1860,(R (R Z6316 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u120 Z2871 120),(R Z6959 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4737,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5658,Z1359,Z1359⟩,⟨(R Z2187 u110 110),(R Z6466 u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3096 124),(R Z7203 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z573,Z4911,Z573,Z573⟩,⟨(R u93 Z1489 93),Z5978,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3430,(R (R Z7422 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,Z7546,(R u1 Z90 1)⟩,⟨(R u20 Z992 20),(R Z5160 u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1762,(R Z6186 u88 88),Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R Z6823 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4344,Z7706,(R Z299 u102 102)⟩,⟨(R Z1196 u88 88),Z5526,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R u113 Z2927 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z492,Z4767,Z492,Z492⟩,⟨Z1392,(R Z5708 u102 102),Z1392,Z1392⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7300 u16 16) u80 80),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z601,Z4960,Z601,Z601⟩,⟨(R u29 Z1506 29),Z6012,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3508,(R (R Z7438 u16 16) u80 80),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7578,(R u65 Z129 65)⟩,⟨(R u20 Z1008 20),Z5234,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1821,(R (R Z6234 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u120 Z2660 120),Z6852,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4470,Z7776,(R Z350 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5554 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2039 39),Z6398,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3015,Z7096,Z3015,Z3015⟩⟩,⟨⟨Z512,Z4815,Z512,Z512⟩,⟨(R u20 Z1415 20),(R (R Z5752 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2249,Z6546,Z2249,Z2249⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7337 u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z714,(R Z4993 u102 102),Z714,Z714⟩,⟨(R u29 Z1566 29),(R Z6054 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),(R Z6752 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,(R (R Z7457 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R (R Z7488 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5056 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1630 u16 16),(R (R Z6112 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2523 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4078,(R Z7642 u88 88),(R Z192 u84 84)⟩,⟨Z1128,Z5430,Z1128,Z1128⟩,⟨Z1848,Z6288,Z1848,Z1848⟩,⟨(R u39 Z2801 39),(R (R Z6932 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z383,(R (R Z4666 u62 62) u126 126),Z383,Z383⟩,⟨Z1345,(R Z5619 u102 102),Z1345,Z1345⟩,⟨(R u46 Z2154 46),Z6440,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 Z3082 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z557,(R Z4871 u102 102),Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5868 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2282 124),Z6596,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3375,(R (R Z7406 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7510 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z941 20),(R (R Z5125 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6808,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z275,Z4234,(R Z7672 u88 88),Z275⟩,⟨Z1169,(R Z5475 u102 102),Z1169,Z1169⟩,⟨Z1864,(R (R Z6324 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u120 Z2878 120),Z6991,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨Z1369,Z5666,Z1369,Z1369⟩,⟨Z2198,(R Z6474 u88 88),Z2198,Z2198⟩,⟨(R u124 Z3100 124),(R Z7237 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z580,Z4920,Z580,Z580⟩,⟨(R u93 Z1493 93),Z5986,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6638,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,Z7551,(R u1 Z100 1)⟩,⟨(R u20 Z996 20),(R (R Z5176 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1789,Z6196,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6831,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4364 u62 62) u126 126),Z7735,(R u39 Z310 39)⟩,⟨Z1200,(R Z5533 u102 102),Z1200,Z1200⟩,⟨(R u39 Z1987 39),Z6360,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2942,(R (R Z7074 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z499,Z4774,Z499,Z499⟩,⟨Z1396,Z5716,Z1396,Z1396⟩,⟨Z2235,Z6510,Z2235,Z2235⟩,⟨Z3261,(R (R Z7306 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z611,Z4969,Z611,Z611⟩,⟨(R u93 Z1529 93),Z6022,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u46 Z2449 46),Z6729,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3538,(R (R Z7444 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3881,Z7590,(R u20 Z158 20)⟩,⟨Z1042,Z5253,Z1042,Z1042⟩,⟨Z1825,Z6244,Z1825,Z1825⟩,⟨(R u124 Z2668 124),Z6856,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,Z4530,Z7802,Z354⟩,⟨(R u93 Z1292 93),Z5571,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u56 56),Z6408,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3023 u60 60),(R Z7111 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,Z4821,Z531,Z531⟩,⟨(R u20 Z1421 20),Z5768,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2257,Z6554,Z2257,Z2257⟩,⟨Z3318,Z7345,Z3318,Z3318⟩⟩,⟨⟨(R Z722 u110 110),Z5005,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1580 93),Z6066,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,(R (R Z7462 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30205 ok30205)
