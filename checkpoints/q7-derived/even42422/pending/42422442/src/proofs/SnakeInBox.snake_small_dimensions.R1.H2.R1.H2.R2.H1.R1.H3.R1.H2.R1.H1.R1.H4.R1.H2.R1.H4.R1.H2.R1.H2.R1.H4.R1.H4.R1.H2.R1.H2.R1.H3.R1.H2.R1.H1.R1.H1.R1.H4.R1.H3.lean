import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712130791) (lf 130851950936086) (lf 57349)) (node (lf 11745419399) (lf 1335374) (lf 11745419399) (lf 11745419399)) (node (lf 12953575609) (lf 8264925058224903012382) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 882806692436803640) (lf 15101305045) (lf 15101305045))) (node (node (lf 7305658333200028598407) (lf 3318163) (lf 936856486444400708) (lf 7305658333200028598407)) (node (lf 1433647) (lf 123158389325902) (lf 1433647) (lf 1433647)) (node (lf 7047028745) (lf 963864884029276204) (lf 7047028745) (lf 7047028745)) (node (lf 16443547845) (lf 135249057988616) (lf 16443547845) (lf 16443547845))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 134153572876356) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 8855337954478412857360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644899552838074382) (lf 9150539922645040398388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 7305649321597894688782) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171532435) (lf 3408241) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622837) (lf 138550545711156) (lf 16711622837) (lf 16711622837)) (node (lf 9003002017000365523092) (lf 1080981565829988430) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 1071953478270435348) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597575) (lf 8121147497) (lf 129753378816036) (lf 1597575)) (node (lf 12416589989) (lf 16107724912) (lf 12416589989) (lf 12416589989)) (node (lf 42336097181701) (lf 900806792127774750) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827031) (lf 76974940848136) (lf 1827031) (lf 1827031))) (node (node (lf 13490069641) (lf 3244301) (lf 1098992670099800144) (lf 13490069641)) (node (lf 131403384971407) (lf 9664315408) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 8264961095818015064110) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 828759097855115276) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015053) (lf 3162439) (lf 9003083079038570184784) (lf 97316511015053)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 963870381587415094) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 882802293517877262) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 123158187999296) (lf 1564861) (lf 1564861)) (node (lf 999917328870719638) (lf 9298240000213807661152) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16309182643) (lf 6789140491931134230550) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630814725) (lf 136905708339384) (lf 7674728331454972461094) (lf 4630814725)) (node (lf 3154485291) (lf 1008913529518686238) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 8855446048566051340318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 828759097586679816) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3178789) (lf 8560172056890246201400) (lf 42334217707533)) (node (lf 16174686383) (lf 774698305979777040) (lf 16174686383) (lf 16174686383)) (node (lf 100344827885064449117683724) (lf 8855392014166615818286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282196226605860044872) (lf 8560181039900245147660) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7748434236364146507923) (lf 3178841) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 963875879145553984) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 61029808201775) (lf 8560172033800502018062) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1581215) (lf 810737552788455440) (lf 1581215) (lf 1581215)) (node (lf 8389107757) (lf 131955086458956) (lf 8389107757) (lf 8389107757)) (node (lf 1549304248956272724) (lf 936833944040112140) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139104664576213) (lf 91269531746326) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1543626759) (lf 1139544861982818492) (lf 9076734924254977064998) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 900818892459933748) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259987013) (lf 7084369473998944649260) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 9002893888271801679880) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3408175) (lf 9076897063737167347768) (lf 918828891447050372)) (node (lf 12282405043) (lf 9150395787665754980368) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 9298023803242437673012) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579048063176) (lf 81373390077966) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 47832446984211) (lf 3162467) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405189058262908980) (lf 116559910174766) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 5704933397) (lf 9150539933640156676168) (lf 5704933397) (lf 5704933397)) (node (lf 62129856913489) (lf 9076870019049658892302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10773348927598900822020) (lf 13087653934) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 136353804124246) (lf 12953575599) (lf 12953575599)) (node (lf 1810635) (lf 747687708499165220) (lf 1810635) (lf 1810635)) (node (lf 9150688575524852891828) (lf 101165136543766) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 286727) (lf 136905775440055) (lf 91270471270436) (lf 286727)) (node (lf 100617059360903) (lf 14227767363) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 7822230222052832739358) (lf 12953526449) (lf 12953526449)) (node (lf 16980353237) (lf 1044942876092203076) (lf 16980353237) (lf 16980353237))) (node (node (lf 9740205138888510980100) (lf 3449251) (lf 1098986073030033476) (lf 9740205138888510980100)) (node (lf 11142328842320922066958) (lf 1080987066810892384) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035271) (lf 9150539918246993887276) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 8559928838321111941132) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908614) (lf 3408193) (lf 9002947965552190685254) (lf 783713206245908614)) (node (lf 134702322573477) (lf 9150503874056812068880) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523155985) (lf 9298239976024551850036) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091627) (lf 90169483231246) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2039993) (lf 12214452278) (lf 2039993) (lf 2039993)) (node (lf 5839052823) (lf 1117015860944044110) (lf 5839052823) (lf 5839052823)) (node (lf 1085498367919390896) (lf 7674674278363839266836) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1335443) (lf 66528306077753) (lf 936845490657034278) (lf 1335443)) (node (lf 15637717129) (lf 16912769148) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115943859833552900) (lf 8265060166213724373022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510321745) (lf 78074452492296) (lf 6510321745) (lf 6510321745))) (node (node (lf 2885787659) (lf 3490065) (lf 1071984266475061352) (lf 2885787659)) (node (lf 7010555477762724118670) (lf 131951059927056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 7896107279136445759534) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1107982274752593932) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940489) (lf 3457357) (lf 129757942218856) (lf 9731940489)) (node (lf 31339772698647) (lf 109961766567966) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901283135817486237712) (lf 9150593966940080570422) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368016167116) (lf 1062946278613024782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 112163608428616) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 698136016694919176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867093) (lf 8707601875600417259542) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10000375941) (lf 2072701) (lf 9076680881059448520742) (lf 10000375941)) (node (lf 11611234443) (lf 810742501865848876) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 9298239963929923944478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 1044931879700856840) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3309861) (lf 7674737348549831868472) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 6641611572038928285712) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323595) (lf 9150548926545760272430) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712016103) (lf 8707908114877520871436) (lf 16712016103) (lf 16712016103))) (node (node (lf 1243039678052057092) (lf 3342681) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135801968320663) (lf 116559775957036) (lf 135801968320663) (lf 135801968320663)) (node (lf 8855446076609772716176) (lf 8855392024062220468288) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13503516619794991923246) (lf 7674737325460087685134) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1843345) (lf 1008895936393117712) (lf 1843345) (lf 1843345)) (node (lf 12685058221) (lf 14362001486) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 828740405016592398) (lf 778333) (lf 778333)) (node (lf 139104933028053) (lf 936845489583292438) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4764917767) (lf 16510730430) (lf 129753513033766) (lf 4764917767)) (node (lf 103915728511117) (lf 1135006073083625524) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028807) (lf 8264961094718503436332) (lf 7047028807) (lf 7047028807)) (node (lf 7315693637) (lf 9002902895471056437256) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789811215) (lf 3375413) (lf 8560181070686570725444) (lf 43432789811215)) (node (lf 16308953267) (lf 8264961079325340647440) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 9150485879449511854132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 6789077437138304417806) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256777044239291965458) (lf 3211625) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12416639157) (lf 136351119769646) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 963882476215320652) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171728) (lf 6124994653782087483412) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12148056197) (lf 12215148598) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 138553498501216) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 891803996086911014) (lf 1826971) (lf 1826971)) (node (lf 66528440377399) (lf 107762206408726) (lf 66528440377399) (lf 66528440377399))))) (node (node (node (node (lf 1106053) (lf 135805995245751) (lf 11812503588) (lf 1106053)) (node (lf 12416508069) (lf 14362001475) (lf 12416508069) (lf 12416508069)) (node (lf 614467) (lf 8264961087021922041886) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 1044949473161969744) (lf 6510338135) (lf 6510338135))) (node (node (lf 1122439) (lf 3383707) (lf 1044943977013116998) (lf 1122439)) (node (lf 131403519221931) (lf 86871082516496) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 9150593961442522431532) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898509) (lf 3522881) (lf 130855172161606) (lf 44531361898509)) (node (lf 134702859460773) (lf 1134986279256702992) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192783) (lf 8265006136212335362102) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 7305658328797149446158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237129) (lf 3342709) (lf 1237129) (lf 1237129)) (node (lf 499739) (lf 131953610063926) (lf 499739) (lf 499739)) (node (lf 135804116164807) (lf 9298122900026426048596) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 8560181044298291658772) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 872488965) (lf 136905775554793) (lf 1098975077242667046) (lf 872488965)) (node (lf 15637880969) (lf 810737553727979550) (lf 15637880969) (lf 15637880969)) (node (lf 125908377215173) (lf 1008893184392675358) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095056) (lf 792716006916276232) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476787339) (lf 3162391) (lf 1071986465498316908) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 6715326490739862650896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 42336231399437) (lf 9150503890549486485550) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 8707691942095406694412) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638247921714299016) (lf 3408207) (lf 134156257230956) (lf 7674638247921714299016)) (node (lf 65424633159703) (lf 117658348077086) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353741) (lf 7896107289032050409536) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298226494919463764140) (lf 7231952417295469838350) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551960982613777399822) (lf 3506557) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 123158724870216) (lf 1400987) (lf 1400987)) (node (lf 6510272585) (lf 891797947497889800) (lf 6510272585) (lf 6510272585)) (node (lf 68727329169461) (lf 7231871356900223533078) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221666949) (lf 14020088513050138345532) (lf 8707755006783841157158) (lf 13221666949)) (node (lf 15771984011) (lf 1008913530458210348) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 7527055302971760164908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 1107982274484158472) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835723) (lf 3260711) (lf 8707800052675719594040) (lf 112711552835723)) (node (lf 12953460881) (lf 7822203192758487072784) (lf 12953460881) (lf 12953460881)) (node (lf 121510062301381) (lf 9298167915131978907694) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145189) (lf 134149814779916) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283283) (lf 3539291) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 136350985551916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309199059) (lf 9150548936441364922432) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 9076689875064563744782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 319523) (lf 10940039198) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 16912449614) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 747682760227078164) (lf 761883) (lf 761883)) (node (lf 136905641074869) (lf 1098975076168925206) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11208302727) (lf 135255903944894) (lf 891813893100847160) (lf 11208302727)) (node (lf 130304812884133) (lf 918844288233209928) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 7896071249239915102252) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 9002947931467330224136) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 3408183) (lf 8707800059272789360708) (lf 25840603750407)) (node (lf 31339638579237) (lf 864770298527350800) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523106831) (lf 8855355988668131672116) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 8559964868217642598414) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 3391851) (lf 12282159251) (lf 12282159251)) (node (lf 1515703) (lf 109963242962996) (lf 1515703) (lf 1515703)) (node (lf 134705007206597) (lf 8855446073854818779212) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 7305649324896429572116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 125906229502117) (lf 12885450816) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564831) (lf 7527046288075924013086) (lf 1564831) (lf 1564831)) (node (lf 999920077649821850) (lf 101166881923128) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 65427854778423) (lf 8781541974282720559126) (lf 65427854778423) (lf 65427854778423))))) (node (node (node (node (lf 1597573) (lf 9150697582724241866934) (lf 8560181053094384680996) (lf 1597573)) (node (lf 11879637129) (lf 15033172035) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 864777995108745246) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 16375832692) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731907717) (lf 3293449) (lf 13288996934) (lf 9731907717)) (node (lf 105015240155279) (lf 100065222246416) (lf 105015240155279) (lf 105015240155279)) (node (lf 936859236700815496) (lf 8264952088618760306734) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798663) (lf 90169349013516) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080250851336) (lf 3227973) (lf 8781695128555888640080) (lf 1225023080250851336)) (node (lf 9002857885867424759956) (lf 9150593946049359642640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 9150485880549023481910) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 8781397854696597929998) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1515657) (lf 3277175) (lf 1515657) (lf 1515657)) (node (lf 516123) (lf 112163071557696) (lf 516123) (lf 516123)) (node (lf 122609976533143) (lf 9150666041026793046100) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 127553281785876) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 136905708437736) (lf 7305739406784581795878) (lf 2483134469)) (node (lf 1044936279761125512) (lf 900827138461597726) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125908377182341) (lf 8855392005370522796062) (lf 125908377182341) (lf 125908377182341)) (node (lf 876647) (lf 90169080578056) (lf 876647) (lf 876647))) (node (node (lf 42332338626571) (lf 3440927) (lf 16376004724) (lf 42332338626571)) (node (lf 97318524526737) (lf 9297870661063897497616) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132458639373) (lf 1080959575597367342) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642313) (lf 8560172032700990390284) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 138549069316126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085524113) (lf 8265060184905422045248) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856929839) (lf 9076626824669780443150) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14966579343) (lf 10939924496) (lf 14966579343) (lf 14966579343)) (node (lf 4362575917) (lf 13690847308) (lf 4362575917) (lf 4362575917)) (node (lf 8120967253) (lf 698136016963354636) (lf 8120967253) (lf 8120967253)) (node (lf 112434676557187076642734132) (lf 8707610882799672016918) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1006706695) (lf 139104597410012) (lf 8560226090190170095654) (lf 1006706695)) (node (lf 59926403964965) (lf 95668451000366) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 7084360466799689891884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 101164197019656) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3457325) (lf 9076843020541638803512) (lf 112711552835717)) (node (lf 1466419) (lf 9297942718657935556624) (lf 1466419) (lf 1466419)) (node (lf 121510062301325) (lf 7379562419573154644020) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803273) (lf 7231790287708884205582) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136283269) (lf 3473761) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 105564793733166) (lf 35737953558581) (lf 35737953558581)) (node (lf 16309182611) (lf 918844280381472840) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 9002947934765865107470) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1466531) (lf 11543273516) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 136353669906516) (lf 4228309039) (lf 4228309039)) (node (lf 680011) (lf 96767426347030) (lf 680011) (lf 680011)) (node (lf 134705544077493) (lf 7305739397988488773654) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 1098979475960266808) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 1008918477656555596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 7822338316140471222316) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 9003074032256896827400) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 3211577) (lf 114362363281476) (lf 96216999387271)) (node (lf 31339638464533) (lf 9150449830861283524624) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 1116991671688085556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 82472901722126) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 117659824472116) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653364932) (lf 1080980466318344270) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507191877809) (lf 882802293920530452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10847144907794593103878) (lf 13423370312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 9150359766565317345310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 130853695873134) (lf 8389402717) (lf 8389402717)) (node (lf 13798705064517816729654) (lf 8707908120375079010326) (lf 13798705064517816729654) (lf 13798705064517816729654)))))) (node (node (node (node (node (lf 155653) (lf 16712130775) (lf 134150485868566) (lf 155653)) (node (lf 15503581351) (lf 639043) (lf 15503581351) (lf 15503581351)) (node (lf 12953575601) (lf 8855220868584682405918) (lf 12953575601) (lf 12953575601)) (node (lf 15101305037) (lf 936849887965347896) (lf 15101305037) (lf 15101305037))) (node (node (lf 1122313) (lf 3326211) (lf 1044942877501489220) (lf 1122313)) (node (lf 61026049777679) (lf 136352529055822) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 1008900880974069804) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 792711609138135052) (lf 16443547813) (lf 16443547813))) (node (node (lf 711647915559436422) (lf 3506491) (lf 135253084520516) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 9150485859658302554128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 8855446060660679245876) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 7674584203072756809742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532423) (lf 3457393) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581241) (lf 105565330604086) (lf 1581241) (lf 1581241)) (node (lf 1098999269653250196) (lf 1117010363385823310) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085498367919587536) (lf 1098975076034707476) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1204363) (lf 66528440295481) (lf 828759099599945766) (lf 1204363)) (node (lf 11879620745) (lf 16644333688) (lf 11879620745) (lf 11879620745)) (node (lf 97926090784102505085681668) (lf 8265042151815214858270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 6124958618387998687240) (lf 14967038111) (lf 14967038111))) (node (node (lf 1646729) (lf 3375377) (lf 1107999869354557520) (lf 1646729)) (node (lf 105015105872015) (lf 116557896908816) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302231115) (lf 864786791201767470) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 882802293383659532) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3211591) (lf 130855843250256) (lf 114908697059465)) (node (lf 31339772796967) (lf 98966650126366) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750363153) (lf 1008906378532208694) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 891809492772634638) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1302683) (lf 3187075) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 131954281152576) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 9298276029010826690656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1108019665060905138) (lf 7231862349700968775702) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 9463472261) (lf 136905574121656) (lf 8560172046994641551398) (lf 9463472261)) (node (lf 7181017131) (lf 1080953531370700830) (lf 7181017131) (lf 7181017131)) (node (lf 8412670172895966150788) (lf 9150593953745941037086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 882802293115224072) (lf 1925349) (lf 1925349))) (node (node (lf 42334217674757) (lf 3195173) (lf 8707746009480191049784) (lf 42334217674757)) (node (lf 132504104607919) (lf 7822194185559232315408) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947084) (lf 9150539919346505515054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 108861046964236) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3211609) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 109962706092076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080978823225868432) (lf 1008911876090347584) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13503521126143666995246) (lf 8781532962685419290638) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1843359) (lf 864780748316999696) (lf 1843359) (lf 1843359)) (node (lf 12953559221) (lf 136353133035596) (lf 12953559221) (lf 12953559221)) (node (lf 1549304248285167688) (lf 10403020812) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 139104664576181) (lf 828759098526203926) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617368583) (lf 16577847519) (lf 114360350015526) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 98966985883700) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 40136939708425) (lf 7379517379178834346028) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 107761266884616) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401540) (lf 3457327) (lf 134152767569976) (lf 918828891648401540)) (node (lf 12148170899) (lf 9297969740255699828752) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 900818886755680308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 6051207674188580175886) (lf 1925227) (lf 1925227))) (node (node (lf 30238650327047) (lf 3195235) (lf 30238650327047) (lf 30238650327047)) (node (lf 1405189058732695606) (lf 117659421818926) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 7852433477) (lf 9150548940839411433544) (lf 7852433477) (lf 7852433477)) (node (lf 62129722695761) (lf 130851414065166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12148121765) (lf 12080930868) (lf 12148121765) (lf 12148121765)) (node (lf 12953575583) (lf 138552827412566) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 11007123492) (lf 1810587) (lf 1810587)) (node (lf 9298262528114529304756) (lf 7305793441184017317910) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 548871) (lf 136905775308983) (lf 828759099465728036) (lf 548871)) (node (lf 127005875364007) (lf 14228676692) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 8264952079822667284510) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980353229) (lf 13154607172) (lf 16980353229) (lf 16980353229))) (node (node (lf 9740205138888510980100) (lf 3482023) (lf 1107993272284790852) (lf 9740205138888510980100)) (node (lf 11142328850567594852366) (lf 1080987068958376032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614601) (lf 9298113870836938735660) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 9002650696090946486284) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 3440961) (lf 114362497499206) (lf 783713206178758790)) (node (lf 134702322573461) (lf 954842291477528592) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412361) (lf 9298276004821570879540) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 792724803412082702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237141) (lf 3195253) (lf 1237141) (lf 1237141)) (node (lf 516157) (lf 116560447045686) (lf 516157) (lf 516157)) (node (lf 7986667543) (lf 1135030259721961550) (lf 7986667543) (lf 7986667543)) (node (lf 1085498367650955440) (lf 101165002326036) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1597587) (lf 8121131065) (lf 1044931881714122790) (lf 1597587)) (node (lf 12416589961) (lf 16912449603) (lf 12416589961) (lf 12416589961)) (node (lf 117111747322053) (lf 8855355976573503766558) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 792714907404632072) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9597722763) (lf 3358995) (lf 1099005864239333480) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 136349106503696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 8265042160611307880494) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 11812306956) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940557) (lf 3490125) (lf 9076897090125446414440) (lf 14026940557)) (node (lf 65424767508519) (lf 112160789856286) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 9298276005921082507318) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167084) (lf 1071953477867782158) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10551816850382935736334) (lf 3416479) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 13422411848) (lf 1564843) (lf 1564843)) (node (lf 6510272597) (lf 96766150270984) (lf 6510272597) (lf 6510272597)) (node (lf 68727597867061) (lf 90170020102166) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11074117765) (lf 14020088513050675347548) (lf 107763280150566) (lf 11074117765)) (node (lf 15772000427) (lf 864785697394393132) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 9298275992726942973982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1062946278210371592) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270128132100) (lf 3326245) (lf 8560181064089500958776) (lf 9887797121270128132100)) (node (lf 16174686381) (lf 6715398548333900709904) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871749) (lf 9298122879135705120814) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 127552744914956) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981059645083369476) (lf 3359067) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 117659287601196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 8560181040999756775438) (lf 16175194347) (lf 16175194347))) (node (node (lf 1843393) (lf 1080953530431176720) (lf 1843393) (lf 1843393)) (node (lf 16980091061) (lf 15033172046) (lf 16980091061) (lf 16980091061)) (node (lf 761939) (lf 936833944174329870) (lf 761939) (lf 761939)) (node (lf 139104933028021) (lf 1044931880640380950) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 4765048839) (lf 16510599358) (lf 130853024677926) (lf 4765048839)) (node (lf 130304812916909) (lf 105564055650368) (lf 130304812916909) (lf 130304812916909)) (node (lf 4899528713) (lf 7379562415175108132908) (lf 4899528713) (lf 4899528713)) (node (lf 7315693605) (lf 108860778528776) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863553039) (lf 3391797) (lf 9002902928456405270596) (lf 43433863553039)) (node (lf 16308920467) (lf 9150404794865009737744) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 918833285265195060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 7231799294908138962958) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777044238822162438) (lf 3260777) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136901614297269) (lf 138550143057966) (lf 136901614297269) (lf 136901614297269)) (node (lf 134704470319301) (lf 1008918473160114252) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792662138960) (lf 792716007721582612) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15369412773) (lf 12214362166) (lf 15369412773) (lf 15369412773)) (node (lf 1564855) (lf 136355548954736) (lf 1564855) (lf 1564855)) (node (lf 1728715) (lf 936839992360697894) (lf 1728715) (lf 1728715)) (node (lf 66528440279095) (lf 7674737329858134196246) (lf 66528440279095) (lf 66528440279095))))) (node (node (node (node (lf 1138821) (lf 16577781975) (lf 101166076067876) (lf 1138821)) (node (lf 11208532105) (lf 14362894422) (lf 11208532105) (lf 11208532105)) (node (lf 680003) (lf 9150404802561591132190) (lf 680003) (lf 680003)) (node (lf 6510338127) (lf 13959913552) (lf 6510338127) (lf 6510338127))) (node (node (lf 13490004103) (lf 3178761) (lf 1062958375522631750) (lf 13490004103)) (node (lf 105015240155303) (lf 94567664025616) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 9298167914032467279916) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 792716007184711692) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898505) (lf 3547567) (lf 134153707094086) (lf 44531361898505)) (node (lf 134702322458773) (lf 8855391997673941401616) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412305) (lf 8855301946572114755638) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 7674593210272011567118) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1515671) (lf 3211639) (lf 1515671) (lf 1515671)) (node (lf 1007677) (lf 136351656640566) (lf 1007677) (lf 1007677)) (node (lf 118211661586583) (lf 8855446078252865290324) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679251) (lf 108861583835156) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1409359877) (lf 136905775554745) (lf 1107982276497424422) (lf 1409359877)) (node (lf 828759099600830600) (lf 819744752982736926) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111478853765) (lf 1080950779504345118) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 8707538817509052563464) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3277079) (lf 15839133804) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 7084261372214724771856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 954858784151945262) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 101164465455116) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3440975) (lf 135255768875116) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 123155906297886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556881) (lf 8855337980866691924032) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007367613317292) (lf 7305739393590442262542) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 86441664369572064459407374) (lf 3539325) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295240175770) (lf 131954818023496) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8120967255) (lf 936833943771676680) (lf 8120967255) (lf 8120967255)) (node (lf 112434676557187077582389332) (lf 7305658333195195957270) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 13221798021) (lf 114852565098911132447113276) (lf 8781541983078813581350) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1135001675037114412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 7822203208151649861676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 11812274184) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 3326247) (lf 9002947957855609290808) (lf 95117487743109)) (node (lf 16174817457) (lf 7895990169053459496976) (lf 16174817457) (lf 16174817457)) (node (lf 130306155323589) (lf 7379517383576880857140) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 6124985643284297842702) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12147925125) (lf 3318163) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 138550008840236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916691) (lf 9298122889031309770816) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 108861181181966) (lf 16175194287) (lf 16175194287))) (node (node (lf 1351843) (lf 10603749406) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 117661971955796) (lf 4362592311) (lf 4362592311)) (node (lf 778315) (lf 828747553519894548) (lf 778315) (lf 778315)) (node (lf 139104664461525) (lf 1107982275423682582) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 936849889374634040) (lf 13355786375)) (node (lf 130303739076749) (lf 1008916278633300040) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 8855301941074556616748) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 114358336749576) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794823) (lf 3424567) (lf 8781587035567761784900) (lf 43432789794823)) (node (lf 31339638579221) (lf 7822284257551779889168) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028331806735) (lf 954862082686828596) (lf 61028331806735) (lf 61028331806735)) (node (lf 1071986469458493610) (lf 8707538820807587446798) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14429642899) (lf 3457387) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 112162266251316) (lf 16711622839) (lf 16711622839)) (node (lf 121510330671253) (lf 9298167931624653324364) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 792724803814735892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 125905692565637) (lf 13087801408) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 7822194193255813709854) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 107763951951940) (lf 1810525) (lf 1810525)) (node (lf 13798705064518622167126) (lf 9076689879462610255894) (lf 13798705064518622167126) (lf 13798705064518622167126))))) (node (node (node (node (lf 1138823) (lf 2039929) (lf 108862657576996) (lf 1138823)) (node (lf 15637815463) (lf 15033983072) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 7896071241543333707806) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 792710509358055432) (lf 6375989279) (lf 6375989279))) (node (node (lf 1122437) (lf 3326217) (lf 1044949474571255888) (lf 1122437)) (node (lf 131403519221903) (lf 105562780467216) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044945627757707400) (lf 7379517380278345973806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798631) (lf 792724803277864972) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250834952) (lf 3260741) (lf 9003056057440805912656) (lf 1225023080250834952)) (node (lf 9002839869819446395028) (lf 9150666003643397701648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 7896125297933001785398) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 9076545759876487626766) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101165137297544) (lf 3342711) (lf 101165137297544) (lf 101165137297544)) (node (lf 1007679) (lf 12885540928) (lf 1007679) (lf 1007679)) (node (lf 135804653068439) (lf 9298239993616737894484) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662515) (lf 134150351650836) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 1121531563521933496) (lf 7674674288259443916838) (lf 4630618117)) (node (lf 1044936280432230536) (lf 89620801503262) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8412670172896167502018) (lf 9150539910550412492830) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 792724803009429512) (lf 942183) (lf 942183))) (node (node (lf 42334217674763) (lf 3473695) (lf 16510222454) (lf 42334217674763)) (node (lf 132503030849709) (lf 6420241635954756255760) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 1116988373153202222) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196226605860044900) (lf 8707745985290935238668) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 95669054717996) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178546321) (lf 8855355995265201438784) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856897103) (lf 101164599672846) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 122606218043535) (lf 9664225296) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140541) (lf 116561923440716) (lf 8389140541) (lf 8389140541)) (node (lf 8120868937) (lf 698139315498287116) (lf 8120868937) (lf 8120868937)) (node (lf 139104933028083) (lf 8781397859094644441110) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1543577607) (lf 139104597409980) (lf 8707800042780114944038) (lf 1543577607)) (node (lf 59926403964941) (lf 1008913530592428078) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 7379508371979579588652) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 7305793433487435923464) (lf 1990819) (lf 1990819))) (node (node (lf 774698310208405636) (lf 3506477) (lf 127555697705016) (lf 774698310208405636)) (node (lf 3691421747) (lf 810727102998806544) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 7822284277342989189172) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712081641) (lf 7305577264003856629774) (lf 16712081641) (lf 16712081641))) (node (node (lf 954862087049461892) (lf 3490145) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136309) (lf 109962840309806) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929188018558074372242) (lf 1080973869248528456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 114358739402766) (lf 1974385) (lf 1974385))) (node (node (lf 1351717) (lf 13087637548) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 138552693194836) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608356753915930) (lf 10066550806) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513108) (lf 7674674279463350894614) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 1107986675215024184) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 1008918479804039244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047094345) (lf 8265060173910305767468) (lf 7047094345) (lf 7047094345)) (node (lf 16443613413) (lf 129751499767816) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938927759) (lf 3277113) (lf 8707908145663846449220) (lf 96217938927759)) (node (lf 64325255864357) (lf 9298023783451228373008) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364581849158054887438) (lf 1135006070466002996) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722662989) (lf 792723703900438542) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12282159239) (lf 3244399) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184565) (lf 123157382692916) (lf 136902151184565) (lf 136902151184565)) (node (lf 990909030104334484) (lf 1117009263874179150) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856721) (lf 891809493175287828) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10847144912192639614982) (lf 13691543628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223028284) (lf 6715398556030482104350) (lf 175926223028284) (lf 175926223028284)) (node (lf 6241820749) (lf 1441819) (lf 6241820749) (lf 6241820749)) (node (lf 16712130803) (lf 9076843001849941131286) (lf 16712130803) (lf 16712130803)))))) (node (node (node (node (node (lf 90119) (lf 16712130743) (lf 135249997512726) (lf 90119)) (node (lf 12282290311) (lf 1597518) (lf 12282290311) (lf 12282290311)) (node (lf 12953559225) (lf 9150368773764572102686) (lf 12953559225) (lf 12953559225)) (node (lf 16980386013) (lf 1044936279022436408) (lf 16980386013) (lf 16980386013))) (node (node (lf 40133315338247) (lf 3350935) (lf 1062957276011003972) (lf 40133315338247)) (node (lf 11142112669538808283150) (lf 1008922877850550356) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 8265096202707324796972) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 6789041407241773760524) (lf 15369543845) (lf 15369543845))) (node (node (lf 783705509597364358) (lf 3350935) (lf 8560226107782356140102) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 918813494055895056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750412365) (lf 9150593965840568942644) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 8560027918612425900046) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711688377) (lf 109963377180726) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 1135024762163740750) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 1107982275289464852) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1335435) (lf 8121147449) (lf 882802295128490022) (lf 1335435)) (node (lf 15637815461) (lf 16643981379) (lf 15637815461) (lf 15637815461)) (node (lf 97926681079912863791333380) (lf 9298059819944828796958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 792711608869699592) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3408145) (lf 13960085584) (lf 1138699)) (node (lf 131404458746023) (lf 117657408552976) (lf 131404458746023) (lf 131404458746023)) (node (lf 7181295691) (lf 7527172397661583638574) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 891809492638416908) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456911) (lf 3260743) (lf 134154378182736) (lf 11879456911)) (node (lf 34638441930791) (lf 100066161770526) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843385361) (lf 1116992771199713334) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 936845489046421518) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269907) (lf 3219847) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 136352327729216) (lf 1548459) (lf 1548459)) (node (lf 1108003719927611542) (lf 9298276037806919712880) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 7305649325995941199894) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074084997) (lf 1024123) (lf 8707745999584586399782) (lf 11074084997)) (node (lf 3154468875) (lf 1116982328389730334) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 9298167906335885885470) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 891809492369981448) (lf 1990885) (lf 1990885))) (node (node (lf 9887652990688889487364) (lf 3227941) (lf 9002893914660080746552) (lf 9887652990688889487364)) (node (lf 132503030849681) (lf 9150359758868735950864) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939109294114897932) (lf 8265105211006091182126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 8560226075896518934540) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801122323) (lf 3277145) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418967) (lf 112161729380396) (lf 135801968418967) (lf 135801968418967)) (node (lf 1080987069898653840) (lf 1080969471202017344) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13503521126143666798638) (lf 9076680867865308987406) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 15101075615) (lf 900809545336029200) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 138552156323916) (lf 12953559213) (lf 12953559213)) (node (lf 1549304248956272712) (lf 747682759824424974) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 134706483601589) (lf 882802294054748182) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4764852231) (lf 16577847487) (lf 8707908129171172032550) (lf 4764852231)) (node (lf 130303739125925) (lf 1008905283517022260) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416071) (lf 819749695416352812) (lf 5436416071) (lf 5436416071)) (node (lf 7047258181) (lf 7674737322161552801800) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3506479) (lf 135252279214136) (lf 1171471)) (node (lf 16308936883) (lf 7084369458605781860368) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 7822320306140008218676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 6124994650483552600078) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 3342691) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405189058732695604) (lf 123156980039726) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 5704818709) (lf 9298122893429356281928) (lf 5704818709) (lf 5704818709)) (node (lf 13577312605488510992464) (lf 134149948997646) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11611185285) (lf 12080144436) (lf 11611185285) (lf 11611185285)) (node (lf 1581247) (lf 131956428636256) (lf 1581247) (lf 1581247)) (node (lf 1827027) (lf 96768164585510) (lf 1827027) (lf 1827027)) (node (lf 9298276040562678857908) (lf 8560172038198548529174) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 155659) (lf 16577880279) (lf 891809494249029668) (lf 155659)) (node (lf 8486322024707295297670) (lf 14362001443) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 9150395795362336374814) (lf 565315) (lf 565315)) (node (lf 1135030266232471756) (lf 1044943975603830854) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 1188989884648439812) (lf 3514795) (lf 13154779204) (lf 1188989884648439812)) (node (lf 11142328850567594819598) (lf 1117015863829921888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147913) (lf 9298122878036193493036) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 78074720927756) (lf 7986815079) (lf 7986815079))) (node (node (lf 1187857) (lf 3473729) (lf 127556637229126) (lf 1187857)) (node (lf 134702591025301) (lf 1080943082922950672) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843434569) (lf 7379562420672666271798) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 6789149494732342476814) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659209) (lf 3277173) (lf 10134659209) (lf 10134659209)) (node (lf 499763) (lf 117659958689846) (lf 499763) (lf 499763)) (node (lf 47834326425623) (lf 1117024657037197390) (lf 47834326425623) (lf 47834326425623)) (node (lf 1085497268139327664) (lf 107762072190996) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 7158066364012550996100) (lf 8121032761) (lf 1062946280223637542) (lf 7158066364012550996100)) (node (lf 15637881009) (lf 16913031292) (lf 15637881009) (lf 15637881009)) (node (lf 125907840344261) (lf 9298077834343338311710) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321425) (lf 8707529810309797806088) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476770955) (lf 3195157) (lf 1108013063494090856) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 138548129792016) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1053954476615417994) (lf 7896125293534955274286) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 7231952416195958210572) (lf 16577781959) (lf 16577781959))) (node (node (lf 14026940553) (lf 3539277) (lf 134155988795496) (lf 14026940553)) (node (lf 65424767508503) (lf 10603839518) (lf 65424767508503) (lf 65424767508503)) (node (lf 132505178579145) (lf 900825483825446976) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855504637150434525356) (lf 1107982274886811662) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960965571011592206) (lf 3441021) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 116561655005256) (lf 1564827) (lf 1564827)) (node (lf 5839167561) (lf 96766151057416) (lf 5839167561) (lf 5839167561)) (node (lf 66528305913909) (lf 792724803948953622) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221601413) (lf 14020088513050675347516) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 11745452171) (lf 900827139401121836) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 6715398563727063498796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1071953477465128968) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3162407) (lf 108863999754296) (lf 95117487743115)) (node (lf 106114751766673) (lf 7084333429808762830864) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 8855446057362144362542) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 129751768203276) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12147925139) (lf 3391835) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167571) (lf 9298113881832055013440) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 8707754993589701623822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 123158188507280) (lf 1116982327450206224) (lf 123158188507280) (lf 123158188507280)) (node (lf 16980091053) (lf 16107044942) (lf 16980091053) (lf 16980091053)) (node (lf 761931) (lf 10403037198) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 1062946279149895702) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 9597689991) (lf 15973728446) (lf 134151559610406) (lf 9597689991)) (node (lf 130304007577741) (lf 1080969474624847936) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 7527136367765052981292) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3424565) (lf 108864805060676) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 7379562399781945344016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 7896125296833490157620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 7305586271203111387150) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777044239291965446) (lf 3309929) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 100067638165556) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 1080976068271784012) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792527921232) (lf 8559964871516177481748) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 15369281669) (lf 13087719478) (lf 15369281669) (lf 15369281669)) (node (lf 12819226783) (lf 138554572243056) (lf 12819226783) (lf 12819226783)) (node (lf 1728667) (lf 11141341222) (lf 1728667) (lf 1728667)) (node (lf 66528440148023) (lf 8560181045397803286550) (lf 66528440148023) (lf 66528440148023))))) (node (node (node (node (lf 1204357) (lf 16577781943) (lf 107763145932836) (lf 1204357)) (node (lf 15637733541) (lf 15033172003) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 7379562407478526738462) (lf 1614019) (lf 1614019)) (node (lf 6510338079) (lf 15570526312) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490004103) (lf 3211529) (lf 1071965574777389126) (lf 13490004103)) (node (lf 97318524477583) (lf 95667175669776) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035209) (lf 9298276000423524368428) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 82472767504396) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 3178821) (lf 135253218738246) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 9150539902853831098384) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843434513) (lf 9150449851752004452406) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 8560036925811680657422) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220745) (lf 3228023) (lf 1220745) (lf 1220745)) (node (lf 516147) (lf 138550679928886) (lf 516147) (lf 516147)) (node (lf 135804116164759) (lf 9150593983432754987092) (lf 135804116164759) (lf 135804116164759)) (node (lf 111830139851395719213236274) (lf 114359142055956) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2483101701) (lf 136905775456441) (lf 11812519974) (lf 2483101701)) (node (lf 1044936280432230564) (lf 864780749256523806) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377247941) (lf 1116979577060179998) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 82472499068936) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 1108016362028974190) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 711647911196475408) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 963865983540903982) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 7305793435686459179020) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570224147) (lf 3457359) (lf 135256305746036) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 131951999451166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579089) (lf 9150485886046581620800) (lf 132505178579089) (lf 132505178579089)) (node (lf 1957999) (lf 7674674275065304383502) (lf 1957999) (lf 1957999))) (node (node (lf 10671546511) (lf 3383707) (lf 10671546511) (lf 10671546511)) (node (lf 1548349) (lf 136352864600136) (lf 1548349) (lf 1548349)) (node (lf 8120885321) (lf 1044920334828765192) (lf 8120885321) (lf 8120885321)) (node (lf 112434676557187077582258228) (lf 7674593214670058078230) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 7231862348606289805445) (lf 139104664527069) (lf 9076689888258703278118) (lf 7231862348606289805445)) (node (lf 1417261) (lf 810743601377476654) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 7895990184446622285868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 7231952413996934955016) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3375405) (lf 114361557975096) (lf 112709673787525)) (node (lf 16174686353) (lf 8855220860888101011472) (lf 16174686353) (lf 16174686353)) (node (lf 114912724033677) (lf 8264961099116549947444) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016101) (lf 792714907807285262) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295408773) (lf 3375457) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 98967723868206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309215443) (lf 9150593972437638709312) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 8560226076996030562318) (lf 16040943791) (lf 16040943791))) (node (node (lf 1368227) (lf 13087522846) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 123159530176596) (lf 4362592303) (lf 4362592303)) (node (lf 1007711) (lf 738675561106538518) (lf 1007711) (lf 1007711)) (node (lf 139104664461493) (lf 11812388886) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1044936280431722552) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 1117002669690388552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028805) (lf 9150449846254446313516) (lf 7047028805) (lf 7047028805)) (node (lf 16443580645) (lf 8707908112678497615880) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3506487) (lf 9002947964452679057476) (lf 43433863667727)) (node (lf 29140480991253) (lf 8265006115321614434320) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197523471) (lf 1008905279020580916) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 8781325797102559870990) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3244397) (lf 10671546503) (lf 10671546503)) (node (lf 16711622839) (lf 12080234548) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206549) (lf 9150666036628746534988) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074449) (lf 7674593213570546450452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8412526040113556504708) (lf 13423108168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 8264916051025648255006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 108863463579718) (lf 6510321749) (lf 6510321749)) (node (lf 13798705064518622036022) (lf 108861718052886) (lf 13798705064518622036022) (lf 13798705064518622036022))))) (node (node (node (node (lf 1204359) (lf 66528440393833) (lf 114360215797796) (lf 1204359)) (node (lf 15637880999) (lf 16107462768) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 8265006123018195828766) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 7305541231908302716936) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004101) (lf 3178765) (lf 1062963873080770640) (lf 13490004101)) (node (lf 96218744414351) (lf 109960827043856) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747592) (lf 7822239238048180518958) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 6912794663) (lf 7674593209172499939340) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 3293509) (lf 127557308317776) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 9298275985030361579536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 8265060179407863906358) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091565) (lf 91268994875406) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 253979) (lf 3375481) (lf 253979) (lf 253979)) (node (lf 417835) (lf 116561118134336) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 9298276023513268551766) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 6125057705276382412822) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 136905708437688) (lf 101166210285606) (lf 2483200005)) (node (lf 1044936280432214152) (lf 107212987547678) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7822338331541218279556) (lf 9298113863140357341214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 8707610875103090622472) (lf 942147) (lf 942147))) (node (node (lf 24740152582149) (lf 3490079) (lf 7305793459875714990136) (lf 24740152582149)) (node (lf 12953460911) (lf 6641602564839673528336) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947140) (lf 1135002771931119662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 107761535320076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 98967589650476) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353681) (lf 9298077853035035983936) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856897071) (lf 7305793436785970806798) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8191210140077751713934) (lf 13087408144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 8120967241) (lf 738675560435449868) (lf 8120967241) (lf 8120967241)) (node (lf 136905641320661) (lf 9002758787979561713686) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617319431) (lf 139104597278908) (lf 8781587019075087368230) (lf 2617319431)) (node (lf 59926403915789) (lf 1116999921649516590) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 810742496161595436) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 7674728314962298044424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918813498284261508) (lf 3522861) (lf 129754720993336) (lf 918813498284261508)) (node (lf 3691405331) (lf 7822230214356251344912) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629957) (lf 8265006135112823734324) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 7674512145478718750734) (lf 16175145161) (lf 16175145161))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 112161863598126) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 1117002666804363336) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 127552879132686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10773348927599370608674) (lf 11678277678) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228243487) (lf 123159664394326) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 10403102742) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 8560117995003019984918) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 12349472824) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1080976071694614604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416009) (lf 9150503889449974857772) (lf 5436416009) (lf 5436416009)) (node (lf 15906676933) (lf 130851011411976) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 3309881) (lf 127556503011396) (lf 96217938911371)) (node (lf 64325255864341) (lf 7527172381168909221904) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465358) (lf 8265096207105371308084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 6789140487533087719438) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14429642887) (lf 3285391) (lf 14429642887) (lf 14429642887)) (node (lf 1515701) (lf 131953475846196) (lf 1515701) (lf 1515701)) (node (lf 1098999269653364884) (lf 1135023662652096590) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856689) (lf 936845489449074708) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88859811120685952352403462) (lf 13690830915) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028280) (lf 7084333437505344225310) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369941) (lf 1441947) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538391) (lf 127553416003606) (lf 136905775538391) (lf 136905775538391)))))) (node (node (node (node (node (lf 155655) (lf 136905775440087) (lf 7674593222366639472676) (lf 155655)) (node (lf 15503646887) (lf 14228414548) (lf 15503646887) (lf 15503646887)) (node (lf 12953559217) (lf 9297942726354516951070) (lf 12953559217) (lf 12953559217)) (node (lf 14832804045) (lf 12349300792) (lf 14832804045) (lf 14832804045))) (node (node (lf 1188959098322862084) (lf 3416479) (lf 1071964475265761348) (lf 1188959098322862084)) (node (lf 11142328850567594852390) (lf 1008923977362178134) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514274869385) (lf 8855392013067104190508) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 7231763265011608305676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206245908618) (lf 3375425) (lf 8781587036667273412678) (lf 783713206245908618)) (node (lf 99517816152213) (lf 8855355968876922372112) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843434573) (lf 9298167918430513791028) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 9076536752677232869390) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 118209782145159) (lf 3359091) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711688377) (lf 112162400469046) (lf 16711688377) (lf 16711688377)) (node (lf 7986667591) (lf 1080987063388209230) (lf 7986667591) (lf 7986667591)) (node (lf 8892402629997261095088) (lf 11812372500) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1597579) (lf 8121131113) (lf 891809494383247398) (lf 1597579)) (node (lf 12416491657) (lf 16644595832) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115941660810297348) (lf 7896125284738862252062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 9002650693891923230728) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3457297) (lf 1062977067220303976) (lf 1006739467)) (node (lf 131403384938639) (lf 123154966773776) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 7822320302841473335342) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 936845488912203788) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026940559) (lf 3391821) (lf 9003074085033454960744) (lf 14026940559)) (node (lf 65425170178103) (lf 105563719991326) (lf 65425170178103) (lf 65425170178103)) (node (lf 62128917192721) (lf 8855446061760190873654) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127393965) (lf 1044931880103510030) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 138551351017536) (lf 1548443) (lf 1548443)) (node (lf 1108007568553853078) (lf 698134917183275016) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329415221) (lf 8560027923010472411158) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 13221568645) (lf 1007723) (lf 8781532975879558823974) (lf 13221568645)) (node (lf 11745468587) (lf 1116999920575774750) (lf 11745468587) (lf 11745468587)) (node (lf 47834058006599) (lf 9150666011339979096094) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 936845488643768328) (lf 1876163) (lf 1876163))) (node (node (lf 9887797105876965343236) (lf 3260709) (lf 107764488110136) (lf 9887797105876965343236)) (node (lf 12953460909) (lf 9297933711458680799248) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082885) (lf 8855401021365870575662) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 114358605185036) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801122309) (lf 3293529) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505322663) (lf 11543363628) (lf 135802505322663) (lf 135802505322663)) (node (lf 1080987069898621072) (lf 1116998268757852224) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13503521126143398363182) (lf 107761669537806) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1581201) (lf 900827137522073616) (lf 1581201) (lf 1581201)) (node (lf 16980123837) (lf 14227767374) (lf 16980123837) (lf 16980123837)) (node (lf 1549304248956256328) (lf 96767426281486) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 139104933028069) (lf 891809493309505558) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2617434119) (lf 16510730462) (lf 127554489745446) (lf 2617434119)) (node (lf 130304007577765) (lf 1116991674574110772) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 7822239236948668891180) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603766799) (lf 3522863) (lf 7674737355146901635140) (lf 25840603766799)) (node (lf 12282388627) (lf 7822239221555506102288) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 8855337974269622157364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133265261412394) (lf 792716007318929422) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47832446984199) (lf 3178857) (lf 47832446984199) (lf 47832446984199)) (node (lf 12416639157) (lf 131953073193006) (lf 12416639157) (lf 12416639157)) (node (lf 7852433429) (lf 954875276826361932) (lf 7852433429) (lf 7852433429)) (node (lf 1657386792662171752) (lf 135249460641806) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15369347237) (lf 13087703092) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 136354475212896) (lf 12819292335) (lf 12819292335)) (node (lf 1827019) (lf 828753601303609382) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 9002893895968383074326) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577880247) (lf 936845490522816548) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 14362632278) (lf 11879637157) (lf 11879637157)) (node (lf 581699) (lf 9297969747952281223198) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 13288824902) (lf 1826911) (lf 1826911))) (node (node (lf 9731907719) (lf 3547567) (lf 936857585956028486) (lf 9731907719)) (node (lf 97318524510351) (lf 1135030262339436640) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 8855446056262632734764) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 8707529812508821061644) (lf 7047274567) (lf 7047274567))) (node (node (lf 9346855575561) (lf 3506497) (lf 129755660517446) (lf 9346855575561)) (node (lf 103915996881045) (lf 1116971880478785552) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523123217) (lf 7896071254737473241142) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639757) (lf 7231871352502177021966) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12416376981) (lf 3309941) (lf 12416376981) (lf 12416376981)) (node (lf 499755) (lf 123157516910646) (lf 499755) (lf 499755)) (node (lf 103367511432038389123694614) (lf 1135043453861691470) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1990771) (lf 7674737328758622568468) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1089541) (lf 13872496543863466164280) (lf 1071953479478394918) (lf 1089541)) (node (lf 15637815433) (lf 783715955963707422) (lf 15637815433) (lf 15637815433)) (node (lf 112713432342661) (lf 963857187447881758) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305041) (lf 81372987424776) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624254603) (lf 3277077) (lf 15570698344) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 6420178585559972954128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 8855355985369596788782) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 7674674273965792755724) (lf 16577781927) (lf 16577781927))) (node (node (lf 14027202705) (lf 3359055) (lf 135255500439656) (lf 14027202705)) (node (lf 30239992635415) (lf 116558836432926) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912724066449) (lf 7822320312737077985344) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298240007368015970476) (lf 11812323342) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10551960982613777399830) (lf 3473789) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 117661166649416) (lf 1466539) (lf 1466539)) (node (lf 8120885333) (lf 882790748243132424) (lf 8120885333) (lf 8120885333)) (node (lf 68727329300533) (lf 6789149499130388987926) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 11074183301) (lf 14020088513050675216444) (lf 8560181054193896308774) (lf 11074183301)) (node (lf 15772016811) (lf 1008900885470511148) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 7379481350381815316524) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 1098975075229401096) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 3211559) (lf 8560226100085774745656) (lf 112709673787531)) (node (lf 132503030833297) (lf 7527055287578597376016) (lf 132503030833297) (lf 132503030833297)) (node (lf 130305886871693) (lf 9150593962542034059310) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388489) (lf 130851279847436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295408787) (lf 3490139) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 131952938975276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150867) (lf 8855401031261475225664) (lf 14430150867) (lf 14430150867)) (node (lf 16175194343) (lf 8781541969884674048014) (lf 16175194343) (lf 16175194343))) (node (node (lf 303139) (lf 1134996725959720976) (lf 303139) (lf 303139)) (node (lf 1135012671898681516) (lf 16643981390) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1007709) (lf 698140415546802196) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 1071953478404653078) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10134560903) (lf 135255903944894) (lf 882806693846089784) (lf 10134560903)) (node (lf 103915460010125) (lf 918844286085726280) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416069) (lf 7822284272944942678060) (lf 5436416069) (lf 5436416069)) (node (lf 7852564517) (lf 8707800026287440527368) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 3359031) (lf 8560226106682844512324) (lf 43432789794827)) (node (lf 1482805) (lf 7527136352371890192400) (lf 1482805) (lf 1482805)) (node (lf 61028331806791) (lf 8265060178308352278580) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 7674521152677973508110) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 3342697) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184567) (lf 105565196386356) (lf 136902151184567) (lf 136902151184567)) (node (lf 134704470319253) (lf 1117004865827618892) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107241) (lf 82473304375316) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99517413499013) (lf 12886237248) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564847) (lf 138555109113976) (lf 1564847) (lf 1564847)) (node (lf 1663131) (lf 101166881374235) (lf 1663131) (lf 1663131)) (node (lf 65428660084791) (lf 8707754997987748134934) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 1335429) (lf 16577650871) (lf 7674737337554715590692) (lf 1335429)) (node (lf 12416589991) (lf 15033720928) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 7527136360068471586846) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 15838961772) (lf 6376054863) (lf 6376054863))) (node (node (lf 9731907717) (lf 3260681) (lf 1107994371796418630) (lf 9731907717)) (node (lf 131403519221927) (lf 98965710602256) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 6715425586424339398702) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927719) (lf 792723703766220812) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250851340) (lf 3195205) (lf 8707908152260916215888) (lf 1225023080250851340)) (node (lf 9002857885867424759972) (lf 9298113855443775946768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418185) (lf 9298023804341949300790) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 8707610878401625505806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1515669) (lf 3252619) (lf 1515669) (lf 1515669)) (node (lf 516139) (lf 109964048269376) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 9298167936022699835476) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630585349) (lf 136905641238713) (lf 7231952430489609371686) (lf 4630585349)) (node (lf 1044931881714614408) (lf 900809546275553310) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111747289221) (lf 1134993975838097438) (lf 117111747289221) (lf 117111747289221)) (node (lf 827427) (lf 8707601867903835865096) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3408159) (lf 15973351534) (lf 1155085)) (node (lf 106114751783085) (lf 9150296708473952649232) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 1008901980485697582) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642341) (lf 7674728317161321299980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 82814444134824463330082835) (lf 3539279) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104703966975552176150) (lf 136350046027806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353737) (lf 918839882334961728) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856929871) (lf 8560117990604973473806) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12819095695) (lf 9663963152) (lf 12819095695) (lf 12819095695)) (node (lf 4362575925) (lf 138551887888456) (lf 4362575925) (lf 4362575925)) (node (lf 6510256201) (lf 10402988040) (lf 6510256201) (lf 6510256201)) (node (lf 112434528969722038816768052) (lf 8560036930209727168534) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1105927) (lf 139104664527037) (lf 108862791794726) (lf 1105927)) (node (lf 24741897609229) (lf 900827139535339566) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 8264925065921484406828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 7674674271766769500168) (lf 1925283) (lf 1925283))) (node (node (lf 112711552868493) (lf 3391789) (lf 9003056044246666379320) (lf 112711552868493)) (node (lf 8855301943827497320592) (lf 9150368766067990708240) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130306960662733) (lf 9150404814656219037748) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241481) (lf 6789068429939049660430) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295670933) (lf 3408225) (lf 14295670933) (lf 14295670933)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 9298276011418640646208) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 8781587005880947834894) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400995) (lf 11544059948) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 131955623329876) (lf 4362592287) (lf 4362592287)) (node (lf 778267) (lf 747682760361295894) (lf 778267) (lf 778267)) (node (lf 139104664330421) (lf 7231952421693516349462) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 1071957878195994680) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 1135017068199903304) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899512329) (lf 9298059827641410191404) (lf 4899512329) (lf 4899512329)) (node (lf 15638241477) (lf 127552476479496) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 3178809) (lf 9076734940747651481668) (lf 96216999387275)) (node (lf 64324987412517) (lf 8855301925681393827856) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465414) (lf 1080962874132250676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 9076473702282449567758) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12282224791) (lf 3162479) (lf 12282224791) (lf 12282224791)) (node (lf 12953526453) (lf 116560312827956) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 963886874261880910) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 828759098391986196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1368103) (lf 13422362691) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 8855211861385427648542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 114361021718608) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 114359276273686) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 1335431) (lf 8121147509) (lf 127554355527716) (lf 1335431)) (node (lf 15637733513) (lf 16107044931) (lf 15637733513) (lf 15637733513)) (node (lf 46734412161093) (lf 9298023791147809767454) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 7674476113383164837896) (lf 1843423) (lf 1843423))) (node (node (lf 1187977) (lf 3195149) (lf 1071971072335528016) (lf 1187977)) (node (lf 131403384971431) (lf 112159850332176) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249731208) (lf 7896026214343152943150) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040927463) (lf 91268860657676) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956877) (lf 3342661) (lf 129756331606096) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 94568603549726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418129) (lf 954863182198456374) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 828759097989333006) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 221203) (lf 3424633) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 117660629778496) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951430) (lf 9150666047623862812768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880243) (lf 792723704437309462) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 1121531563521933496) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 1400875) (lf 1008895937332641822) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 9298122870339612098590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 91268592222216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42332338626565) (lf 3522847) (lf 7674728341350577111096) (lf 42332338626565)) (node (lf 11879702673) (lf 7084324422609508073488) (lf 11879702673) (lf 11879702673)) (node (lf 100344237589254090412032012) (lf 7896161322331974303790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196222757368004680) (lf 7674737324360576057356) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14161207443) (lf 3490135) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 100067101294636) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898653896) (lf 954868679756595264) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856700463) (lf 7674728318260832927758) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1302673) (lf 734173610343907344) (lf 1302673) (lf 1302673)) (node (lf 8389107765) (lf 123158993305676) (lf 8389107765) (lf 8389107765)) (node (lf 1549291054145634376) (lf 828747552983023628) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905641320629) (lf 9076545764274534137878) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4764803079) (lf 139104060407996) (lf 9002947947960004640806) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 864790095440904244) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899528773) (lf 9297969755648862617644) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401546) (lf 3359023) (lf 130854232637496) (lf 918828891648401546)) (node (lf 7717969971) (lf 8855247882485865283600) (lf 7717969971) (lf 7717969971)) (node (lf 121509793800333) (lf 9150449850652492824628) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712016073) (lf 8559955861018387841038) (lf 16712016073) (lf 16712016073))) (node (node (lf 30238650327059) (lf 3539297) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023605) (lf 11677581358) (lf 66524816023605) (lf 66524816023605)) (node (lf 5704933445) (lf 1135017065582280776) (lf 5704933445) (lf 5704933445)) (node (lf 62129856946257) (lf 129751902421006) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10773348923200854310916) (lf 11677491246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 131955757547606) (lf 12953575607) (lf 12953575607)) (node (lf 1810643) (lf 10067337238) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618382004) (lf 9076626829067826954262) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 13356032135) (lf 3293443) (lf 891820490170613828) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 123156241842254) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 9298077842039919706156) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 134149546344456) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3359035) (lf 129755526299716) (lf 96217938911367)) (node (lf 64324987297813) (lf 900799095546380304) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929432590) (lf 8855392017465150701620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 7231862345302922264590) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429905047) (lf 3375473) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (node (lf 1098995421161226388) (lf 1008923970718318670) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057660081) (lf 1044931880506163220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282355879) (lf 13691805772) (lf 12282355879) (lf 12282355879)) (node (lf 175926223011896) (lf 7895990176750040891422) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369933) (lf 1441915) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 129752439291926) (lf 136905775538359) (lf 136905775538359)))))))
set_option maxRecDepth 524288 in
private def p38515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x269c4d684ff1122222439d893b130e23b42c78795060923ae042811507160e541cd83d30ba6176425884a50fe61fbc19388eb232e2582475c8d70ac6159402d805f00b225fc4c08891110e24bc49d898711d613fc2c787950e760c162e29141128e19c4440830511fa0d928cbc0850962235c2b185650bb2174c02d805f001600043348425122e246443c887b11f2250c4ba83650b8a1c1c2c7825d232d46ce44f89170196109433882609847174c8e347ef8fde174c25887f3010a128420e8115016e016c02e805f00b225ee1ed91bd0bba187c3128c29188246fc61147ef89621fcc04287ef11ad245630283cb10bd235e00580010b8e46c421147f1934a245a3f7c7f3094a12c42ec85d3072a0454042805b00ba017c46b88791286171448a91b30cd225ec3f887ef228146ce86e9069042e42ca48ac0850dea2454448897f12c31da43b6873b234d24561e8839500b6017402f80592381235e2b285630962174c1e88395022a021402d805d00be01640058001113e245c2128669238646ea3f9c0010962021400587f30b72108c48c887b12ea22844b084a50ba617341cd83970716045400280cb122a20ac1ad89830c56255c44388d71352098442786690e09245602c805f022a258448a87f2932b25d44cb89188fe71fcc19384b10bb2174c2e683db07a60f441ca838b022a021402d805f0016001400091c9132a19a421289171232246c43c887b10fa23e445088af06ca032c12e91d90ac646cc315858f12aa476e4da893aa3b3016c02f8059000e00048ec91b30292163c8cbc305232e24ea8ecc5650b560c144748891125e13fc8ebc73523a221b23f9c961094a12c42e985cd022a02148e787f2a3a318843128b30922b00042588085001616e4211891510ea25dc8eb85d30b9a0e5402d805d23a1475e25285d30b9a0f643f5862b0e86256427f91d5911624d28e9c9ab11ad474619b88ef239f22444aa862aa39b45444ab4995896217642e985cd07b60f4c1e8839b072e0e2c08a808500b6017c02c800b000a00044ca8327239613fc39a886d0c42189459885ab0b1e108c49d89171232224443c887b11aa269c47c88a110a60d9406582fb04c1472e1cd838b010a016c02f892f1266224444489a7127a214c2c78563236546fe29684e4932b258425284b10bb2174c2e6839b072e0e541c58115010a016c02e805f0016001400087f3112223544d388530ac619b421191b3123221ec45080cb04c2260c3d391410fe225ee19b91bf0b1d1fce1ec839500b6017402f805911de24bc19b84ff00160004349874312ee25ec43a887b122a265421284230c6a16ac3f951c98b9a174c02d805d00be016431589551122471e477892f127613fc39a91aca38b222449e51c391224706477892f066e13fc3f3873510d125862e689611122255489e51bf927e257447a51bd87a20e54435886d0fce1cd419b84ff11e6268449951bb91d223542588397072a0e2c00280010606032c4c18260a373159421191b7923621f4457814892c317344b0888b12b244f28d6c5d90ba60f6c1ec83d307a20e54434886d0fce1884312858f066e306c61f8bff06ae0f1c8d1c2bd0815260e0058009000219c421281e1123a254c4644961810a12c408a85cd0ba6176425291a300b2017c49784ff0e76469c4c3893b07360e5402d898312c20c9c2c791b30ac61e548d69140a36b182c27551b38016000421185c32363245c8d7c9a51285450600580090002109431f9141122925864c18085096204542e685d30bb212948d1805900be24bc27f873b234e23bc1ca805b00ba0cdc4b091ad8cd21db24b0c7e7010a12c408a85cd0ba6176425291a30e76469c39a84a1083a0f6c1e880b7001600240008425122a21d44b0863f0fde46b437a91af10e218843128c26a35f13ac2ee8870a35b260c08a876ca3570e148d4c6df1081469e00580010cca109435f91a5922e26944b451a387360e5402d805d00be01640058009000216e4315842312aa256448a8891111621d4477892f130e260c4b084ff0e7646843b686690c7e1fa43ca882b066d46864168821066d467e0d181a7020546763d583bf109d466e374872aa33323b44d089aca32f26d44745195848e0aaa8c9c6a10dc14646123872503ce09da8c7c159086e160a8c6c88b1305462e0eb81d907654626123827aa30f12a42f85185874a0aaa8c1c3cd0e4e21828b2c3d322c9460644588a7022d45fe8b483f6a2fb243c08b88a9911a22a28bdc1e3079209d28bcc90922ef26ac47551758832106c2f85173953a2eac8b78b28a2e30eec5db516f81d2186c8a7516d848e0f241d9516b908a0d7c3d583f7109a45a68a88908a28f21141e086ff0ed225fc4c08891110e24bc4d488510b92451a8b3c3d507a6326a8b2c2db0669458e3408440a2c323048afc9a31199041e083801b0211457648383f692230fdc447c88f1221239e44788e6a2b721d44b0863e91c726144715159851625fc46fc9b511bd455e2a7857ca2ab07a411c51538ed221444c09151935626a28a7c19d07ae0fec0d8914d920e452e4da88b4917b257445e514987460d328a3c5cd09f945161e48276a287259c8a0c9a312c144fe32a86530c8615ac2ad8015088544f628883ff8c2618aa1fec3ff07160ff289dc19d0c2a0f5c0d751398e7e1daa89bc4a709c5) (ReplayFast.packedGroup 6 0x19a602c805f00b6017402b86689117107402d805d00be020c004800700023f1c813818b1ef6126c2b28149042a22bc806887d0ce2231c0ef4669857a072c1f086690a8a3c948478fc92052105c35889a908b119a615e83e10ea621a4334886d1e462604785466987c2040c12682ab0d5e46b2182c05900b6045418281c1057a222c042810d016e002c00280010196228443d8919084a1994334913116862ea459483c5033a06ac8c488b50e3e22445d9897f0ed9212e422884a911707041828115010a0434060888a927b1fa4295893c926b002c00380011f92062c8dc8f7c9117016c02f8059039644c45948bb1033a06ac30a88b5117622444458955126a46845d551318106017c02e805700b2016c15e83832262080c8d68ee71e4a3c8c20b8489232d46b61f083210206008c01382a710da188422c81891f8d44c68989028a34313e42e6862aa32f1164793859d064e3cb28a0c82d066d44c611d8489204d108e12381a3036a03f47e48fc71f5a151401686b107661c34175865c864f208434691a6860b0454042805b00ba017c02c808300ae0c1419383db07b20f4c1e88423164d41a614a8eeaa0431c144d34c45841a1aac357887098473f1c7d688878d621152211cb97110e108c5ac47f383aa0832193c3db07b21fcc19381c107b60f4415e8b1f078a26b61c1840a910f221c61181b51359308e7e484831f8d221e79081b51f890c9e08680c107b60f640e087f307b60f4419089d516522cac15e8383064e221c4d6cf2509063c8a443c1030046221c8478fc9205206244d4c2a7132f16744c3c62110e1221e29684d3091e120c59a823b2122424c153875d21290c9e83f90251f8a41bc358832708b21674845430587b60f4c443892f060924f679284a9020524be0e18b26860b0f4c44383051735157e49784b9936a2552211c625034621ac43686a705360a5c0de8f1102f225d2182c887060a0f6c1ec83d3022a021402f8059084612e41e98ba10c26261a211cb2716b224f402d805f00b2015c005800700022e844f989ef0abe2e74211891b10fa22bc0a489971dce26760c58ed4932f06d407e893b1ed524f631281a307a2016c02e805f00b2015c005800700022e844f989ef0abe2e74211891b10fa22bc0a48997037a05e40c58edb127a3b4a4cbc1b501fa0a547b4893b829e055401648878396221c49d49958ca61f72499c247055d221e02c805f022a0c1449944b18016001400080cb0962108a2afc39b0732184c2fa84f91262221c4a6855f0bb52626303857a930f13e48e7892e9303105c358862108b125ee3568975882e1162499c3db07b225d43f9861309f224bc448895507b60f4415e8383126617e4315497583822cca4b0d1cd0c5524fe20b893d8d621162182c30507a62e6c182893b87b60704596493388160f1c0e08b3891fb0754358820c8fe7070459047ef922e269447c47e98c0614ac27247958dea1da239dc54f0b0112c648c84a5932e228219bc68b234d0c1604281150b9a174c2ec84b1094a1fcc18283370e76128420e80b700b6017402f805907b60f441cd838b12f62094415884f134e2244497893b09fe163c8eb473b87360e541c5805b00ba1cec3f48851134e26a4448888711de26048d0876c8e770e6c1ca838b00be016441688251056213c4d389a91122221c4978987130213fc3ca876d0e7619a48a04705936a24ba19bc0850962129419b87050fdd23d60a5891b11db25f44574705801600043348425132a1c1246ac99712e91fbe02c805f00ba016c08a80b7010a0f4c1ec841d094212c43f983371846224446a83050ba625ec1ad898310562094416881b094a0f6c1cb838b00160014000826111da032c43c88a112f221ec48c8425084618cc32f855d0e8613fc499888911e624f48d687ef177e187c47e88f5204241a410a912891fb18145e248f58c621dc469d81c518551fbe3f79133226246d4475c7970fb51fbe47587ef0c0618c43b8852b17651fbe3f78da10e3e324a3f7c71b0e4e323a19bc3050fe612c420e8115016e016c02e805f00b20cdc41687ee911b180c27247ef89420f6c1e88c23112225fc3b6876b0dea1cd443685dd0c3e189447e4337860a1fcc25284b10bb2174c1cd8395022a021402d805d0fd21fbc19b88ef11e22244443897f13121db435a86b7104e1e548a047ef87b60f4402f80590fce20843f6876d12fe224449784ff0e6a474443847eba35e22b23f4c05b00ba017c02c800b000219a4212891710f2250c3f4833711de23cc47a8891111222344ce8933127e13fc2c7875d0b7e158c41747e98fd21fac8a043058fe6129425885d90ba617341ec839b0716045404288d70fde158c1938305135a22444d3884f12c126b602d805f00b2002c000892f127613fc2c785c51282250c43a887912ee245c3a18633084925861c5839507a612943f987ef064e465c18284b10bb2174c250841d07b60f4408a8085016e016c02e805f00b2308c44888d511da21e44a185c50b1e24f4444893309fe1cd443685dd0c3e189447588fd89d630a2476c3970716002c0028001236523ae30f86251852310438d8c44860b1fbc193808509621fcc25285d90ba617341e981150016001400088eb060a19a437f8425123221ec45080ca860b021446b85630aca0e6c1ca838b00b6017c02c88532396)) (q (ReplayFast.packedGroup 6 0x427c83981b50d620a04359823d0d0a014c4404947934625da440c82d1bee105c02b845910f616142cc859d0b26428c2f88743213a1374221855d0ae2170c850894705fa198c3c887b71102263a43ac0570d62001402c8875052a086c77f8f051e813bfe3588085000a21d41078295052e064c0c580591db3105c02b8009000212c422c84830b3a3b647a18f311dfe3d14349882d1e73199c17c8f378d7e07847b889689e0b120c258491d8d0a014c21f487580ae1ac4258848321191d0e34986610eba1b9435f896710ea25dc3a148ad92a6247219bc6a908b100160028321022a016c02e805f00ae0cdc4568feb11fa3ed2456c115010a017402f80570316064c456908f209a43240ea820d0d561a9410791071e724412456c115010a043402e805900ae23f47898f75207606d40808023031216142ce886f104a418219bc0050642021402d805d00be015c78283371f8e3ecc0ea820d0d5e1aac352820f042e3fcc7f88fed1f4a3d847ec433786420014782805b00ba016402b88fd1dca043408280b30046004c08381c3038234047db8fad083a02dc04188ad032e3ebc19b8fbb0d521de43ac82d70a8a1ba411c84eb03c6181c0ad48ad80ae0c8447e805b00ba34047db8665010a002c0038001115a3da2782c10d0316064c7828edf1e6d21be2b28007000221ba3f5c14b0fd6170a7b8c9a511853d8641188849e7320b414988850aca3dc279bc08500ba017c02c80571e223b6c79981d5041a159435586a51e9e0a4c7a54f0580ae23f420b8085021a017402c8057001600046808edf1da63c3478a85650cca20b414984271e32245c354887908b2250c2c285c29dbf06d40834337810a016c02e882d05260cdc442856309763e747de8fb903a6013c33f8267062607d2680c48911eb1a8c25848cb82720eca457c6650016001c00088ad8aca46dc21348858d1619940048001066e1afc060896f03be1af644288ca816b069c05a44c99e32108e2b28292860b19c417c88f5084d0a4e00580010cca1a2c41688ae800b043400284c90526070c2a282c1021a070c2a2875b0a820fb408a808500b6017402f805900ae002c0048001060a3f1c7d68ee7082e12240ea82a71f963f3c332868b0d7a25a443c88c3122e109421384bb018215942b18fcd03be3dac7e88f9f009e19ec18981f504e2108a264c115010a016c02e805f00b21324445818b032622b46808f49052a4132680c0570016000420b84530962167434486b10d463dd483090590aca208449ac665115f1afc8d28426915b107408a808500ba020c02b80070002127c24c86a3082e11642c2859d04363dd481d90610aca2094437c5c30293250c4d288ad0291132620e805b00ba017c0418057001600048478fc92052105c0c581930d623df483984b108b2159424f85850b3a0854851900f104a19c42e191b1084d0a4e264829300b2016c77c805b00ba0a547e0429389920014086818b032622bc317862d05260b042a14293883a017402f805901060a4c24d886f04363c42437c05d00be0a5482b42938642015c20b84890526062422c8023034a04fc32584ad0be10a4e02b805d021a0c8449a841d00b216742c988410af60a4c7868ed31e2a20b42b28bd885270a4c14b886e927b0a5c49e8f051e6e465c76f493d864e3d848a08f38926b467c081887b004646cc0c448af821a0b042a244c9800a0214086805b00ba017c02c8057115e1504611862f0c5a062c0c9909900ae105c22984b10d461322457c05b115e3f5248dc96b123325f44a248d78f360bb2457c32100be062c0c991ad0c5e18b484c8085021a017402c8057082e1224264818908b2008c35881031e15132602b810d226216142c985f1099221ee059810289933b54793856509911fa617e8d008993199400580070002109c48b891b10f221f44a188af0b8605244168f76800b107408a805b00ba017c02c808300ae0014264887b111606d40bc87e91e92228620b845291173bbc14a8fb48fd306d40bc87e91e2521ee1828fc88993070c086805b00ba017c02c80570992151c160830518451326257841d00b601740418057099221ec7e083ed03460a540de86230fd121ee20e808500ba017c02c808300ae06d40bc81930fd23c4478684170912116478a8689105a469a3f4c203043625d424d44c980b6017402f805900ae3f54182c1b502f23c8c49f8f0a800b12bc182841d022a021408680b700b6016402b80052342189c30184c909ca17ac25481031dde062c0c98edd0af63cd42b28b9d06ba235a264c52b172e0ee48b944b1882e1152002c4af083a0454042810d016e017402c808300ae002c0028001235a032c25888a110f6246421286650992222c3f4852b093e12a4081821b1e25222e15a8b428993180c257841d00b6016402b8935226224f4445862d168646e412384c9235e4622611cfc7082e308a8dcc05f00ae426420b84532367164c2f851af80be015c1d091752132115435486b1055546b618291a1821a0732445c05b00ba017c02b89351f8e3eb44458887882e221a445c05b11164684244818b1f953c1614a820f04363c128d0c88b091215947bf519785f2260a898d19f1b8d320e0f2802c9353185430d8c82916b008c0c444b9897222d24c0c4f90cd3475445d4305838204540868305095e19a2448d1cf1169) (q (ReplayFast.packedGroup 6 0x20b478d8f150b3a25da264c42300b2017419b81931e1a062c769893d0991263e3e8883e92ef105c24486a308ad132602c805d1b8a105c042810d00ae340478b84591e2a3c3c35484c8927b108c02c805d066e062c7698dc5010a043402b858510de3c5c7874337821a015c0da8103004a004c1498edf053234040c98423082e020c11c82bd056a0cdc49e817f08b2190435681f5128b0b841a6493d821a015c0da81030046467c43d81890b3246ca19bc62f03990a4e0c9818b0846105c08a8085021a017402c80572052408c7b989770aca3404815882d052621bc8178585066d135e1dd83fa8847108c35884d68dcb3dc447c46c18d16002c00486e50eba198431f91430d81108e49e8423022a021402c805711fa0a5414b821b041e085c79a8f571eaa3c0c0c58df51db924f635884d70846045402c8f250d62015c47e82a70546105c4cb845890eb21f44a285c28847108c43a488184aa0b5a43ac6b100ae23f426bc41700ae135a349c41709af05fc22c442388461ac410b820f04360a5c349810d09ae021402c818b00ae12c476c88808d271ac420b80570d2611623f7c671001600042b282f9084e1fbc1b04743978603045a846938b3a043421184d700ae3404349817f11f91a4e002808500b205fc15a8217031624f4344c0c1167d135e14a8ede8847043402c80570846371c26b8f171e41135e02c84230d62021420b80571a02116479385850b3a3cb4410818b10de3b52211c6b1082e0014042810d00b2015c0da8edf10f644c42588459054e120c2cc859d0b26108c84590870be218bc680908310421a4c0da819320de135c2a2875b0d8225ac43e88fb06c60fcc0e644d78c5e135c84281cd0eba0fcc360836312d6114e4be88fa8847015c358841708b2043476f82a70b3a161402b8d01010a062c0c98453084641dc7c090b5104621ba229cf7f20ea42b4412886e8847108c410886f1f0d108e83d84231f0900161908115010a016c02e805f00b2015c0048001000a21d42298feb1dda3f8c7e38fb3052a075410686410c961a2435786a5041e085c7f98fed1f4a3f6433388230d7e25a443c88c303be095412e8f191fdd114e190805b00ba016402b84531f923ed444588fc88a7105c190810d00b6017402c805712363ec46eb8fad1dca120c229898f0962190435486ad1f763efc6f28fb90e86042408281b9002602cc7a1474380ba016c02b8d011f6e021414088210e85246e02d805900ae1ac447e8f0520d23f1243ac321022a021402e805f00b2015c43a891b1e92423c826829503aa083435586a5041e085c0c59107220a405c8648df51f1d246e43a810d00ba017c02c891b1e223b7c02e805f10ea246c81380051bd240fa7b0c41503a6014c0164de980ba017c02c8f110536414c14081b50642021408680570206064c0119039031237a4316859b20aa20947b090510e86413c3c0848f0a8d3d862698f398efe15126f4c32100ae017402f80591e2206d40868103004606240c99039002621ec14d9053050210546f480851ec2413c4168f690b2a153c82a87431e7241427b4c5f10c5e13442a282c303993d8620a848f0cee263c7a1c4411e6f153c2f8491b90ea00141908085021a017c02c8057001200040ea891b041a190432586890d5e1a9476f8f3d1e463d447a5820f042e3c04799866710461afc4b488791186077c12a825d1e9a3c66269877f0e59246e43a805f00b2246c791805900be0a5c7a78edb80be01640c581931db63ccc042805f00b2086c1078f4b1e0237d617c8c5a92370a54153829d0502246a62dc00900021a2c41686671e6d246e02f8875032641c40c58f7b000a41fc20a9095036a07541908085021a02dc02b810310f6004c01181891236123c33b86a5131e10fc22084d30a9e15f410a90930de6403413c865d05f209743e28c5a9237161402f819320e210546fa808321221a2c4168f431e3218b42cd90970e86424c33e84d30a8a110c3ad855d0d82246c2e14f199e3217c27a1c4150b2a153c84b874321263ce633e84d308853c662c284150c5e13442a2875b0d8208f44b5868510fa110c4a2855d0b8521d60028321022a043402e805900ae21d447e8f191dbe3c4a78cc32111fa043476f8f0f1b8a3c5e24184170962114c320864b0b32164c4c785f1098e12b4009843e931f18bc268854090eb21d41408005022a0214086805d00b2062c0c9898f208240a47898f75207606d414d905d1bd6105c1908057020621ec0098023031216142cc859d0b2641842f888250fd637dc82d87431e17416477fc48511e937de33e84dd08851fae2ae85710fd60bf482f498f83260a04042810d00ba016402b8977131e3c3c7868483010a043402e805900ae34042588f150d521ab44168f191e361d0c78b8de589a61dfc2a1498f83260a0420b832100ae06d414d810310f634048cf8013004606242cc859d0b26263c24184b10c8210fc26885f0931f411c81b9043209217c441687430c5e41143bf84d70a8925de20b90251bca3c2c24181b5020621ec2588453002619042cc8593087e110430385f09103120c7a04875800a0454042810d00b2020c00480010316064c43a88811e4a3b7479a82970436083c7ab8f551e0620b43458f389103015c358829521023df4440909b090a12c23f5c00700021faa440c295054e) (ReplayFast.packedGroup 6 0x1f7219ec7970d021f7219dc33d06760eca7a6c3e706953d2632d802c9e5b3cb47a48f2d219d3d26415911a9e871454293851f1ad53ce60608bbe9e6724144b741df839e00e412e81de9e5b20b441390d29e4f462c1d9879f05d93c6e84e909f0eba426a78cc1d5041b1abc10644c587c2131278bc105049202ac13e4f15882a1804301844293431bf488f48f3934223ca789c0ab01b93c460d380dc9e1b15443d1498b934a262a785c0ab02053c160eb824900593c0e19581fa9e03007c32e4ef58d3a112620784489de7209c41690e09de3103c035844a9ddf231c4c6c97d13193bb617083b29dd70754355865c9dcb457c4494ee3874e17c276ecedd15c61ea456e4edd8f561eb458b408b8116230e4618edb934a225276cd15f12cd248649089a311253b5642291529da719743ce85f0933f0f541fb48899112267a6fac3bb1099212e2fc884a884b10342124deb934624826f4c5e30bde13926f2c1cf03bd2136422884c9bb321141df884c9baf1e642f84dc785f2199c01e81e09b8b199423a86be919b0d8446689a311ed316e3eb885c984705e431181bc81c718941f8886c81bf037c00980e2932f147408b49838c0e10ac27249778c42205c435493d833a0f7407a81b0926b1b64296878c89af0f5426b491b8fa61f0432e48fb87821c0c42848d7877617e430888af8c56222e1fd888592b62574487487d87ca187c43586a7078e181442f86e90ae921e630f87ee898b091c15b82ae898313042e684c490ef18243e4886090df17fc37e91528fdf0f9443647eb8c16217a2bac85d10be1e5c33d865c8ae30b0c3c2445980a210f21b1c557005600742d185a10d5a1152193c023003a188c0814305912a0a66007887910ed0a5637784ac821301f4084428f8ff621ac2f287a28213105c2ce86ad08b102161f78870801719dc21d4001851e016c000805f1fe900261ba8840800b0fac4344001851e0454086805b00ba01640418057082e00047e48eef1f6a222c35888fd042e042408284590026008c77781b9036e0022000c05b00ba0a3c7e0828f00b6016402b86b10002002c042829511fa086c10b8004810b3b9c7e78d01054e3f2c18288fc801700043588417051e021402d805900ae002c14a88fd04360a6477a8ef10ef211642588759102e120c3748ef71dd63bcc25d83268533002c147800100ae016402d8295021a04140118013021206e40db86b1082e116410b88fd01060026004819a852b0a5414b8ef4801700043588417051e016c02e805f00b2015c7738c231f9e116424182a71f8a23f41b8828f00b602142c2886f1ed601647738057021a0a9c0828023002604240dc81b70013205c2b840018d620a3c02d805700160a6447e821b042e0004002c41708b200147ee8825102e3fea002c82d1042205c7ef400180160a6410b820f04360a3c0028085021a016c02c8009000215d47788ee31dd21a2c33386bf12d225ac43c887d118623ec0ef836304aa09741f982d70efe3bca2bac00b00ae1ac410b820f04360a3c042805b0962120c2ba8fd71fba22147d0457580ae0a640868105016602c40118013021206e40db86b10962120c20b8459233e002c10b820f043623f41478005010a016c2ba8fa71fca1fbc7b680230026015c358841708b2085c0e081c30ae20d0c2c883b30be21fac0ab86070c12151416583ce8fd7008c009815b05de0f2c4c184af0c1915d6147808500b6020c0e1819b0ae216443f58fa30be2316c17782fb02b615d47f347eb8d1604348d38885095e12ec79c8fa88ae30d3c2d182e10a9e056a14cc00b051e016c02c82950532086c10b8ef1105a3ba214cc00b052a07fc005828f010a016c02c891b0436083c77888851dc5002e3588417051e043402d805d00be016402b8ee71846340422c84831f9616147e2829911fa0414009802300160c1641688211f860d047e9400b851e016c0428fcb115e3dac345800b110a15742b18f9f1fa20c4c0ad4299851e016c02c8ee7010a0a741518299105a3f0c45781971ed50a663458dd903aa469c005888510de12ec2b18f9f1ed63f347e8804f062619ec0fa81ff04e20ecc09c88d6851f0454086805d00be016402b828f060a3d24847904d036a0a62182c28f00ba017c1829056884715ac2b885f0867f189c0e643378c5a151a182c28f00be016402b81d5060a3c8c19b8f4f052e1aac10d820d1e960cfc1a48f331ea21a34411805f00b23c8c10d8f4b000a021408680090002083c10b8f011e66199c35f896912d621e443e88c311f6077c1b1825504ba0fcc16b877f1e990cde147805f00b20c1476d8f22860b015c08681b505320a3c02f909885330a5408442938046040a005c00b000224d2147c423082e0454042805d00b2015c00580070002062c0c98293066e3c4c7ba903b051e2094416906120b216743568457090a089482090070aca0c12147c19303163dd4086828f05311b0617483b28993181c2744299836a40ec20b80571dbe116408182990536190432886ad0d46004c011905d20b206246fa834d200e0b8415a81f4851f064c81d818b1eea04342c2886f2082164c2cc8585036a37ac20b80571dbe040c43d828f0536004c01285f120ba1fac6fb905b0de63c2c20b8df50d82401c3c786850cba113422043378326108c02e805900ae0cdc78684c9104a)))) (q (q (ReplayFast.packedGroup 6 0x3e8e1d5827a88ab01cc22a48759f46162443a89248533103c14c8fa2a38f01cc47a51c391da231a090c29b0241470646081e0a37f1a440fc42f5912a224c7b8915f03c237940fc9069077a0bd412083d910e623c6478833489db017482e44e789ce178427651bd8e3e1e1a355c2a70d561fca8ddc3e9069d3e8e0348fa2a3731eec32e51b785c20c528d9c2e91e1946be127865ca35b162c3fb45778aee110a8d3c64b0e5146760568252a3230fac1d946998d32161c8c851978c0a21628c8c925123217128c7c6a912e9245e48b8912a30718042bd517382a205028b2c04722a719dc21f51498c0e15ec2f584e48ac3158445f85daa26315dc7d84fb580e622827d3c07312e53df631281bc9eeb12a405a4e97875e0d52622c1111d2d26d68a581ae93571aa422b49a5a292102a4d1c8430f2e21024ccc67d087d26162f2857c92fb1ac422b49738d46115a4b6c05d1f4d11b6236896c90df2114437497187823df24b2c1d51889257620a915292b711a47ba463780ce18da4a9c4151f6923ee42288fa90fb21f443c492f839624ba429c607231d06ae0ce81aa836306740d84429908a214a0eec1cf03b907860e781e0881b1034214495186b245920d9c19d036506be0ce81ae835b06740d641fd83a207f2225c40f089507e60e881f8929f0ad48c8494d908a4672427c845109d21464228850922711d489848bf922622fa455c95d115524ae4ae895a920b257449544f1920a13c244dc905113521fe4a9887e8dcf26143734929930a24a2453c985114d240e4d58902910726ac4414873935621ca493c9ab124d24064da8900826f26d409b48ef936a23ba4a5c97d1331227e4d2889e801f268c00746e792e61b9a481c9710dcd18fe4b2863e8bb725442ed49019296176a455c94f0bb5220e4a685da873f240c1cf487392020e7a09bc8ab026d003e439800e90ff21fc00744f19106003a224c69d00d613c422444f58d521142032c06509e93f5e0358fd686a7105c1a94f8f882e3e3a7b6c1d31ed9077e33581de9deb01ac77a4f7f8c3e3dfa611c1a318450a5620c8294927b186c49e4459882a11626fbc4151bed002e20a800a828306940a0425383ae094a256c419095907d60e981f4887b105421e4443882a110a22bc41708ad0bb60ec82ec8ab7106c2ad41bd834606f221fc415087d10ee20a843a8f671ab43d9497787d625da47ec07f11f9247620a891ca2c7182c8c1427f8d2209fa8a9c4d5087d451e1d783ab069942b62a7859e924705bc016427f88ea42b20fdc69103a2248c0fd427984f20e9413f5143890e12c27d2c06703a205ac7cf8fa49f6711d47d9514180e612c2898c03f1f65446e01180daa20f01cc869c6a90961433e3748728a02f19f480b48d3920a234a864c621010942d635386e90cb942b601f8dc5234a3eca491ced90d7d0a6614c89229f6710343328fb2a14700dc04650a183520732817c1d504713e8e207902e86831abc1a08fa2a13b04ec2f84f698ae63da284ac1d1050607e283bc07d12e9109e2068426a0d307440fd5061852e08321a4c6a71fc5083603d81d50692083282fc125020d22ce02d905d116605aa7bac663104e3dd282ec0330119416e03c8974927f01fc49f4f339e66226a803c597200d1ece20b807d0b3a115a37bc6f70f653e860338fa0a0ab181c2be50538ae6066a828c32b119a3c0a826c023021523fe4da88ff073d22ce459897d112d3f963518fe48d2b19cc374876f0e5913d634a84f5089141263298758a08f0f2c18a504580ce1a6c7d04455882e1a8c24684549fe31fdc7f888d28b07202c1a8457f8afe177c2c1504390161692220c415088140fe3218758a0770e9415448b1934622c281cc04902b518de31b8633065207ea80bc415009a405a81bc5670f6d3c0e0e88f02922f245c2b289a51286171a817c589089505ae099816aa05706d4081502780ba023280bc4e1087d403e26f84cd0be13f9633b8fe4a00f16442f84ffb809203727f9c1b902050d1e3fd865c86870d0c1a383b29fe324144cd4963934a258c31f4121815604840824003800605aa7f7c1d100ba3c0e34d8f029fd71ba43964fe787de0eca7f2c4850dc13f8e37487589fbf1dbc34f87589f733ee43944edb849e0eca3fccedb122d1fd63fc863b0fe93f7601b85a69fb3074434d833103f53f5e0e8869d03f53efe08281bf02151a6620786990b0e112a7dec051033525be4b788d29f77179c2714fb98ca61f6a2d3c40d0cda158c21345a58b4a17942d3488780fe221a7dbc54f0b453ed63cb86810cb93ece2b284269f6310548b14faf80923c4a4b7c90512de1aea4b6cf7500be25b4046889992a622621a9c6ad00e6115a1a8c35107520d4a6e3c1cf1b8d3ea60e88fa49f4f07440fc8ee501193e96348806703f53e8e3cb88331031114620b84509f430744099832903f605ac7cfc8d11f3b25f44594f8f80f2115218fc1e902b20c6e18f83a306353e160bc86230b45317e24786770dc1316662f8ce10782316262fc3bb076e0ee462f4f818bba1f961f5886a8fbf201400247338fca19143ef472f8e66190c3974f7f874221b27bec8450bfe030447d870304c63dde4d788d9930a23626a6c7ab0f5a353246ec91311b93dd634786be9ee709041454f6d8d0a07d27b4c56d0be13d5e28a91469ea302ac06d4f4f8f2e) (q (ReplayFast.packedGroup 6 0x21ac43383d10e6a48c40d8434790020d1a9a6c3f10c4a038c435874f068d3df61f88f7c873f0f4c12083f5073e0c8c142534b809609cc0fa5349899613742f853478cf64bf297fc0370cca1a3c046846d112a224c3f88deb084e16bc97f4faf823e3eba9a2c1b707de041a9a1c61b130206b2901c0350cce11b20a5c56705fe052a09cc139240546fe02e91be8aef01442bb51c78926471a7dcc67b1f714d0617f81e0a67f0044258533d8856127a0fdc32903f54cee03a8188a65337f470b804926514ce60c885a2a66f01043388de49e03008478053318dd24cc299ac5e9075a21b2998c3a70bc615d499851e18ce24782999c25501c14cc62f483ad10d54cbe40b85a8a5eb120c97a532d92c22142994c1a726514cae40b8354a65309b406d53278d4e1d62992c5b9166d4c8e413846ca38719bc17f91c2a64345846f2531f87620e9c0d380dd01be012c13b531d825e150a98dc04901b54c661178dfca62f06940d381d500fe00b2045c6710082022c6f253158536041a989c45b011137060868106821701dc0854da991b224326d3cda91b4e043c0888db29b4f369c0898dc0a62303ac5964da99b5236e408a8dcaa61f068c0e6530d87ae4c2e49e915da2964572984c69d1f414c1e5ff80eb185d24862c48920a5e319f4023849125e13f7e3748fdea60b06940d38415008e00b2965c7bb0f4526564ca872a809f013c96553018cfa4c02981c6530e614c062698feaa5ff017c22552fd8dd23baa97dc1d303aa08d297cc415082e126a97bc199046d4bd633e92f0a5e707bc13a4f49834a069c32c8f48a5e3134c21f52ef8f922172976c05b010d47c68f888c8a5d7040c157416b80b605aa974c3d707f1048e091919ea5cf12c4972c487090a08da62dc6090796316a971c201040625d2970c1ff06e208ea96fc15706fa066a96ec70b0e2e197296dc67d0cf615e296cc5f924bd4b5e311880b030a168a96ac3f925a723cc48552d18dde17c2967c52d085e127a0c1c181030600b295ec52d0e36182c2a7842b257a15e489b891aa59b153c2bd52cb86264aca964c24d055d4b1e2fb9280a58b1c54384865ca5871f0c3ea865ca583193432087e0a57f127c24c86a312e94af6362844d092d4aee2f585e70b453fae3b88fea88e311cc2388e76a57343e4731847f21f922ae42288aaa56f1bac25652b58d6608da941c09f05aa4a0a923c3a50742080492352b38d0607d2958c20104651d061b8820504650ac61f782ad90060a66310886a81770ac41d582ac80d301a43a0803b01760a62957c1ff06a14a5e3a992a6915722ac4284d19902e4a5a669cd1919d20d746694d1986be0d6468c52ad8fce21aa955c1ff228e0aaa954c61f254f0fbc4364217855e085c15952a591be0a12951c5f912994a861208970a53f155c0a0529d81823b3294dc3c710bd4a662ef85a2a52f05fc1a748e78516239c27e52958bfe2142949c0f524a94a3e947828aa5232014435528f917a2392946c39d06014a2e46f828aa513090413144298e0617fc2145287810608e247dc5ff11f54a163a987dea5070e2436d823ca503128c261527f8f96217293ec2091e9949ee407881524f31c64386865ca4ef147c3b45275877e1ec4427527383c60b8c18a524b8c0a0f3430f83eb10be21ac4368711249549461e69250a4df034c9375271848e0ae41f782aea4df0334016526d81f20622935c2c903c608ca934c5e709d1499e8b4884ea4cb19f422048ab915626c2931d17f109d49860ae8350a4bf0fdc92ed16910a1496e2f584e8897b128c25e525982ae15f292bc1f7066546661df9199109d49561ed861902ca1fb40d9833524a723cc45c52518c0a48da927c681087d49363a983ef055601dc157524b8d4e15d2924c5530281491e07c82a8a48b186c07a81b2a487078c18b5241a31a1daa91fc54f0b4148f625184fca47701dc01652398a3e21ba672c7a90f56339291bc71d10bd48d638f923381ae09ea918c66909f93dde7bb8260a45f1ab4228522d8c3605942238981036546668cc8302a45745444a652298a9e15e2913c5fd0f52213a912c5d30985488e3818beca4430964439521f85b623fa90ec1f70555239e4738936a4371ab48a04905920a26c290cc4ad0be1485e33d87dd0ca61ca290ac1ff0551484e03e88a0932f030407381b1132e3e9e45388ba92430174235869d011a2484225448d891a3e9a908c74505f61b92907c3890dc1483634e81f88d5701dc355520b836a413603a904d03114826055811f0209481e30f886a9f6701e486947f9806641743fc8fb2a09319348245205920e0fea8fac68523e9317e3ba8c5ea4071e6c1765201809a10f28ffc59912e947f63428053088547ee48483f8a3f31bc4129413b8276156a8fbc6530c861f828fac053088147ce26385f0a387470c0f051ed89062572815c0752055478e33b848f12b944c6028913092bb01344ae502b824e40aa77fc67723c51d1e03f8efe8e8b0bec8f646398e8a18e43a351f19132021a8f7c07d11e910963388424a3cb1a8c8f251ed8cde07828f5c157063147a625386f2a3cf0b841a746e58dca0d828e1d1c3029547962448f8ea3c7121421f51e1807e0be40f051df80ce0ca483451dd8bba168a8ecc6410961475e1e49188a3a3035c27351cf82ae455a8e5c1730281472648f86bd03c1) (ReplayFast.packedGroup 6 0x2f941fd890922a228fc14b44d98dbe210c3df884110ca218c98788030d4e0f248c583bb0f4a1f4426c865d14b645d426b85f324cd13661e486e904961bbc1d9942505c60c242ad827d0be2137c26c93d485230a449f34d9f87762ccc6c9d16f1795349e1d783a5076246ba04ac201012a08e2545c51502312a2607e802c94f707ac527c0a3047928fe3d287d115110a5e36f884285232deca00845b285e12bc52791c90522197c2168a3f052e07ac36b938c947f10b432f84af08b62a2a148c863285e1d543ab873514f60fbc3958a3f0cb2196c4078797101a349c634829b052207349ef941f037a028c18d897502de07a4112849d093600b426384d5016931a6859907d0dfe31a41ae8c909a4f367c693835d21c64e5c3d48d92852f19fc3398296a63f0b943d151c9a6ca0732545c6830cea0a5e2128297014608e251fc72b147d2a26426884f0dfe17f46424a4f96f650045274a818da64c7a53fc3d307f529469b581cc949f1d5453d8a4f0e5619ec3398842884b4044846842500824722527c3ef285a1d543ab873514f628fc520c6d30f9e210a51fc3bb147e068c3128a41142e19745288a8122ea1bfc28a85f31da929065448a8b0cb928fe7808a410cba009451f8a89149e29fc08180e90dfe3d7aa17c73514f61cbca1754338dbe263aa17c545077650bc7a1886f223e50c637f8c7aa85f35c44b88c8ea85b0b943df828ea75b1e943e8884f0bfa2f52520ca41275a186c5404a7b94f64f9aa15c85128534e9c4d9542783c60c6a864c803219150962a293d52826110a9d6c3bb15024eb4520542385c600b2a0ed241121929ee53d824707920fbca0e86470c921c940f8827704fa0a6c06c80d1039a18940de8923283f18940ba81bca83b1d543ab83ef261e286ca10531f8f9e20fa53dc75507de4c7c14d8a7b0e52099c33d831b039a4f7e312941c94f71cd453d824707924f7ca1181f10cea09f4a0f831aa8471d543ab83ef261e50829efd31f053615149ef81cca8430f248b6918b05ca197253dc3bb14f54f7e1f7862526ca06f408493dea63f1d543ab8735048e0f241f7931f0e5219ec0f8831b04ea507e0e6804907de1894789941d831606f298fc24707920eec8eb8277263e074c0f8916d05ca197453dca81151629ec28a886ea837181c21593990af14a3e49e83dd251d506605980ab09c9505e2ff8bbea82b4544a0253c3902a4f0aa09d3d50022011ca08c9750939503e454890ea81b129c2548252a81709341595409809a127aa02d40517cd46be8c591af0765501e1eb83d3182150169138bd4a807012c7a853f987aa4fe2a00c37d16f54ffe8a888fb16994ff611f827ca7f71b643c553f987a632829fbcf010cba009c082493387de24ca9fac1931ef94fce17283b2a7e310c43ec8686a7df19143208818a7134e2418e53ed9eba209c7b253eb80f625929f1d3e3196e03a460053e983e209e29f3c0e303994f9654080eb14b54f8e07380eb18614f861248104a7bf064424e53dd80da3c5a9edc04d088507764b48f7103b94f662a290a4a7af01b47be53d5893e125c039897486934d941a480e2a7a710ac27153d18162094a9e7c0e90c3606c29e6d365264e038a9e5c6a704961d629e4c1ef04f14f1e31283f110e14f163ab865ca787203c32e53c181d6142408c53bf8e6a1daa9dec2b503fe4eee051823aa77303042849280a70b1c0c9c253b7849647a29dac3d322fd4ece3a986dd05821e1a9d8c61903614ebe1eb81b0a75b03a48a753ab8eaa47a29d4c75305761e124b8c3bb11f625c44d98397274f223c1fd53a587d20eca9acc2cb03c64d6418a53a38dba4dea9d0c0eb05154e7e0b2939d8c3206ba9cdc2b523114e662f584e2a52b1bf494a539788564e560ab857ea72707ac11e539185821d343c2538f85c205dc1a7538d885a1a1a9c5c42b0afd4e261d7827ca70f0c1c13e48098ffe202432e53858182098a9c1c28b2703237c48351bb85c246ea9bdc2cb0146078c11e537987920aec0f89341848e09da3a6c74d0ea21972916c3db2459265e1ee8996a5ff182c9bd518587c24612976c46125fd052e01e814aa5b30eec96c47f988ea1fe248bc475122d4b1e33793409a330fac68c474181221d02921c505258d48d601992ec908f0b3c91a44ed8792490a0cfc48109d904de0cf81368dcf211c3734903908e240a9adc2b526f148361e5935a884b0104212406b80d64832091c06d0245491e15f9246a4eb17f493a4fdd88ee3f729bfc6a923fd10a61e08428a2d70eec8b5537da2fe3762779c8211de54d2e33f934a82730c2c09c45778d0215da98bc417262d4596249916492fb01fc4be4f6d80a63db285ac3e50fde42d4435537b89a6131c771885ea6f30fbc3ab820323294dde2fb851b0c554a36946825ea6eb08140368236a6e726cc44784d6a6e30f2c0ab87d706313d360ff8f4c8fcb187c3f2536f8c0614c4318536d87720fd29b5c2e102ee0da49ae8f7d054e038a9b4c75301c54d9e1d583a1059209da7d3c1b11f4e04628c2c2c3230a102a90ac3e724294d9631283f110d54d8e25185fb0bb54d862ee85e524b31f4492c535f910a18aa9aec17707d20d2a9adc7cb10b54d661d783a303c609da91dc2ab055e02ac91d52278776489a9abc51f022d4d56401883ca6a71c9c3f5535187de1d4c434534f8c36))) (q (ReplayFast.packedGroup 6 0x1c6c3f54cd197ce2e3c9fc830b021a0d748ed83fd120e237c98781cd20fa038c1f887350e961d3c3b98cd10796216c8c58a1b258533466688c931b1609049d051db86ba0b2c83e430b86fa0c2a6c9c1ff069918361eb93ce86170c2c30685cb26d62cca2e5c3bb1b250c2e9d6810d10920bbc1488bb10c1a0eec1858b8f07a60fec4838909121a452c8ed9151231a2f945e585250dfe4f3c50d8a1710a221343b68769166617242e585fd0f4a1ae439a8bd517ce43249e393dd063e2f743f38a89088e3df40ae858e86170c2c5a6540f83224b82a00c17d089e16929ffc90d07e94fde8fa93e78bbe17ac27553e58db61e129eec15705c650da9d6c60d271b04344d4538183223df40e6528783b2508a528c4bb217d0c2e086860d061629441e98b8e86170eec1fd890922a20c2c086860d17ca4a545df81cd14360fbc1e481a322da462c17280e30eae1d544a7865ca30317749344fc98e3e3c4a185c60d057604341854cc584960eca655c3c903e21f3c18b4bf5a81e046251fc3bb18d126ae36c883e924705d4491460d8c1a46048d093f917ea18341dd862507e20fec655890901ca474c8a881bd03162e3c5f289ab147e2d9418d81db196e2d32655cbf5021a183416b884905de0a446558b64996f1bfc120826099572e3c5d8810d0a8e2f2c2878f2520e62f9476f873f1f920ca49c049ab821a0b5c5f388e186ba41f2306c8e1021a18341708d19280123868d08bf5021a212417782910c4a0fc407188e101ca06f461181751356151ca1c8ccd1956331465b8525088e442a470c3f10c4a04345fa80e300f61cd49fc884905de0a441dd88e1199a32ac29283fb121a229c8c681190ed6020c359938c91c30fc431281a327f20f245fa810d10920bbc14880e30e6a01ec47084d7120e243446f88a7231a0a2c11f8be517622f2c1d9852522720c1c08c86b3250d2386086884905de0a445fa80e311c2135c484915107764eb4a1348e187e2189403d873503464fe41e49365264e1a9c32186e90dc2238461181e327ba08e25fad3e70e6a2fd48d082e126ba05dc0fb8f7d01ca2d949c0c3d5051a4e0426b4bf5a7fe2d949f38bf50e6a4fe426b890711be0a2c1208b4c97eb04341e48bf505c23baa5fad1a127ce043442482ef05224f945fa8b64a7cb0fc41e481a323164f9c312874f0e9603949f281bd18464f7ca0f816f27ee0b94a1d943d0cb94fde1e483b3062a07bc7824bf587e2068c9fc874f0e961cd41dd941518460fec1e4918b021a241c48688df114e0a2c11f83b305ca4fdc5fa80b7022e2ec42878bcaa82b4fe41dd9415240923864708818a82b0fc41e481a30c4a01ec9fc873511be0a2c11f83b3282a50eaa1fc7cf0d9a210aa1ec1f10f9e0c6aa1dc2e50e9e20649b2518185c234648c09401884a0eec1fd8b65120e452ca00518185c24d740bb81f71efa03945b28a7b169918361e482e10c19236e8c088ba9153045c45488daa7cf04349f3543981d62f2aa1bc16f249150d60ae8fb6a85f0fd4a12d14d035d505636d82cb280b078c11a5401966646bc5ee53ff979603ac5b253f187ba06c29e5c1a505c645b2544c0ff15114ee60f7815306354e360f18238a6f723ec4828932a35f039c1ee93b09dd70734306c3eb03464d740bb83b31efa092426cc07702090a46a008b7b0522136430681cd1dd64e8c8d752cda59a2f9a8d7d3f907760fec484915127fe46ba966c35d171d46f629691bca54b07bc78948e185ca1e5c1d98319047e055c145941511c13bae36c88430f9e3216071874b1436285c9a64c7b8f4a213a62bc42b25992fd61e4871903e209f2306c60d039929ee1ea84d704824a94483460d85c24d741f58177069e20547be80770dba4dec40781d50c4a068c68c8bf5020a25d40118027016202cc055860d17ce29ec4b88bbf0a5a4b7427391e9271929ee62b84d7121245449ff922718f6321429689828c1b1b743a58eeb14f607ac3b9877927e2125c2ad842d0c1a17c29c6c42d27854726075938297eb1b64402884089b32fd426c8291280247245bd5267a79e2f2a8e4c3bb27462d344b88b8f07a60fec4849151235f50145df8157272e10ac303852d13121e942f5884d0dea138a5fad40116f62fd40e64c69a29648125fac2e103fe4d7252dc42b09cd29068a681b093531d4c9f344d9852250045bd82c109b124ce2ff8703277113663a992a721921b641f7878b0f0a14b4185936110861f3c398824f0556028c971849b23fa08f2185c75326d2091c499924d1e1645ea148d40116f60a4426c830b27cd25960ae819a884b0f541eb8c0086170eec8e48a4127f20fec484915117ca4a5418582d7084a31a2185c865261e0f244d481e30d4e0eec9fc83fb12124544172881901460c2c4b2831a86170c2c0cd8179039929068e4886517ca290416b8a5b1366223c26b8c5712e21bfc21290b294b70eec94a842521661bfc62b8c9107aa135c9138907190a452c05192df02ba05dc5fa80e70355109622d872f2336197c33f842d08492906170930f079226a69e583b292cb055ca0244d989b24f9a431c20d12ca01dc7be46ab8c8240fa26ccb7b28020a4426c407b8d56259403d81bc89b329041dd84d905ae466c4318a5b21661bfc62b8bf501ce26a48a74a5b8e6a323c6208ccd01ce09049478d8690c70eec9b2880527f2) (q (ReplayFast.packedGroup 6 0xdc40bb8f7d01ca53b45b282c103fe4abca709078a9db09041ea828510e607dc16c935ca9d32e841858b7b29d20d64a75d455171d53a65a68ba126d22d94071824107aa47265e5873523924db2a64c2e71e9952461ea936c94f70704a648b4d17422f9437f8a7b17ce0d7c3d583fd22d2376253dc1c117422d345f286ff29920efc4228a7b171e0b6c1ac94bf07a6241c484890d11de45448c68851109a17443d787a711fe52441218b65143228543128bcb0a2a1da43b687350d16021486489630fce2f744678333066a059c0fc4a7b97422d341b9880502ee3df4957835101ca2d940fb8a7aa9cf0a6c16b54e58aa6154417654e387a64db28fcc2a123f153863cb87dd0da21a0c11a54df808a4acaa6ec2251085495e3f39256932b19ec4ca54db85ce0eca146c1db06010a2614683970511536633c827894b714b452d5453a6ca038c3f3829b28a60cd296ad2d512a1535e3e687bd2789535633a87e2a9a71f3442154d18eee038a9cfc3db273d533e32087dca99b08fc13d525382ca186419a9253035d136e16184daa9970fd48bc8300a9930c2c5bd54c787c20adc20547b98f9a19723dac025002e037231ac7b90c6a1ed272bceaf1cae043c79a53df877209829e2c75527893d0e1dc82629ae315146b880df1e723a9a6b8cf4327be35c2a62c0270032036aa5cc3cb0fae182443054a18c0e13ac2f58580a8bb0f6c953862129710c2e185945ca817193c353940b00590c2e18582bd2941530e3818d70a983113424e54bf87a60fd2a5ec259109952ee33c867506352a2e5458bcaa973527c9cf8d7ea94351741bc94a0a4fb186c074851524f952de329864b103152d62a794b388562622a58c67b0e5552be3858540a95b075c0ea82aaa957080c05d54a1a9425172a54c54f0c0e10ac2bc54a781d2145446d949ea94b21344d3914b293e2f2aa51c3e10786102aa50c3c309b60c2aa4fc3db279d5276024804b063551b61e5927e9e6f181c79b4f399e722d328fcc0b123f151aea35946d021e044c75352b583b64ad2185d45d06f20c2aa4dc60b0fd61c3c77554998aae17c2a42c3b907f551461f49450a5230fac94853a585c24e92a06c241251d01c611a823d00e21fca794d40d07653bee794825d1df50c2ea2e81c129322f945b2830b169a090459993e3290933460a98cd0a9330f0ca4bc2d32905097e120825ea92b188c0de5493900a0d3aa48c241108a2e3c1ec88fea91f1b64421548d8db6210aa45c60709c5522631181850379521e5f2948597964a3e39f928e860b0c14046548387ca102aa40c6db0f1951fe9e883b2a8fb1d3c43454438e96510aa3dc5dd0af551e63129174a8cf1a7ca3354738a12516e0758116a7af091c15a8276a4fb0f6c7d3406d80da01c41544ffb82f649f2775d36501c618943538eea89b70f842054401888647f4026827486174f5c18583e107da4682185c30b17424f5c20093d707be0eac1d483c9021a51cca2d947903c645ec2768277062a19ec0f188fd1ff61c4c26d84e1032a08f424c86a50fe61b843df8f00a8f34f5c1ef945b28e60eac1d483c9021a078c8bd8277062a1c7c7fdcffb00361fcc0ca86a50479516ea3993d707520f24a2d54778aaa1ff43df931ea8b7078ca2d8232a8eb06447ea547388064f5aa38c621254d2a2e0748a8aa8bf0b841a553d786fa517a037c06f27ad51be28f84c2a88f511c729545fa8be5172a36ce251d060454792546b9c4a386c0888e46a8d31f6c18b545f8792517c2054f1f8d8e19726e0d3e31b823c7aa33c6a110e151966e68db7021e370a9d0d3a11d650c1e18383b2a8c70b84402834ca8c31b7c11c545f858e51761858ba0a8b7065418a545988b61afaa2bc23d046a01c478c430b87e60c2aa10c3ef284151564029364a8a705747be53798e324de2a28c80b030a0d3a777ceef0f6d01ee31283f100f5513e1dd884ea89b205c438544b82ba06baa24c3b91699511e755810f1e5d51161c783f4a8871c2c8f454418fa2507e0ab831aa743043c72c434983c60b2c13c430b86160d249d083cb0f960e04906885d0bba182c953941f287b1a54421541f8f960f2c42e85dd254e1d542ef920d07021c8ca0f543b8db21272a1cc757010950863ab8755284150de4028f8110b90d269d0830b021a4834a1b8349039950de9d0830b0f960f2c42e85dd0bbe48341c087150e12507e50d8a17068e219c41d931f0d3e1972a0ac7cf03d60c6a81fc6a7207d4fe638f8278a69b038c3a5934c90c7145443153df8a12361a431d3cf01d2236a26cc0e71e5d0c2e185886309b22fa41b482e1079604340e683e7034605dc9ae83b3053a3df226cc86309b24e829d6c619229d136608681cd07d60da417083cb021a068c0bb935d07663df405884d890c70df44314eeba2ea15d2431d2cd0616218c5f483ef0796468407193650eae3bac61193df10320b943e183189dd70a6c83e4cd183d20c6a470c3ef0eae0aac35793c690c733440868eeb05ae0df45f388e1171d01ee431807b278d4e363eb938a9dd733441be83c9061604345f48be517ce2e3c9a9835d177e147c2a290d499a333441b4938d1dd533461be8cd09dd733441708eeb27420f2c08681cd07d6068c0bb80e307663df43a593d0a7430c2c5f44eeb87923344170810d1dd533469c68cd0a3b7241c8a593ce9b17) (ReplayFast.packedGroup 6 0xa9c9fe429190920c2c0868cf51a060a4428a94cca5ab541c5d04c8583fe0dc49ae426987de091c1d9894f0f3e4f120a2d507021a073417981452a0e09a2470c0b31b3d09a61e6826905963212134d36501c61cd45d083cd17d20c2c5bd83b5021a23845f28b8f24720d64a5f8bbf1212454493a945317aa09a413592d4a99b151c85253d983ce09e296acd9f094e4c9a81fc35925a9367e30384eb207e13a20a2d507021a073417994f526a62efc0a28b652a0e2e841ea830b16f60edc6cf83f5120e237c48688a7299a2f9428f810d27b15336071873526a62efc38e8bcb01d651cc14580b7299953d6a83814505e604340e68c85a6ca1f9c5f4830b16f62e841db8b6507aa514c6428be706be1eac83e94f5033201ec95a8b8e990b515464286db071201eca65c1e70469514e9b287e717d20c2c5bd8ba1076e2d941ea88e100f62e3c1ac907d071206649fecbe70f564ad278fc6d11e3d4ad61af83fb12162224a6592b5105d4d5e1c486db047545f613a86e90cfe1ca20a2d507021a05140e6416783b64ff20b0c025003e04020a2d50b05e60b2ca83830b07e2285450c8b7b16ca2e845f283d51b3e0edc1fa8907121224344779177114e45f45c782db26a62efc28f816117ce514c0729357023202fc05c80012a2e2f543d68303028a16ec1824161aa0e0c2c5bd8ba11b3e2e3c5f28bbf0a3e0edc1ea83f5121a229c48388ef11be286450a83f103460434156838901c64d949778bdd0e6a1f9c3fd8bd512a205740b381611efa03949ab8119051602fc05c8305047e116c20f83b30a920bb485f8015087945f65d0830b16f60edc5b283d51b3e0fd448388df28aa2f9c0bb837122fa205c5ee95170b5e2f52a8bc6092a1154562d78bdcaa2702cc25655118e221c8c9e1517d9efa03948be550987e2068c8c5950910bd543e011801d020945f69e3917d06a154364018fb6aa17541c08681cd05e60b2ca83830b16f62d945d08be917ca0eec1ea83fb120e242446f88ef22a249d494a8bd5177e5434a858b8eaa1b0b2c470cbe917420c2c5bd80e326ca51544078be706e21eac1af88e121c5542e30383d90c4a0fc40d180e326ca1cd43f3895102ba3df4072828b047e0ecca7292d1264d40fe215854691c340fc3ee402b876600ac12388e101c64d943aa879f0cba0bb44a781e70046005406e8274935b0f1416389acaa131c44775550785e654161e282c72235365e3d68d96aa071e6c3ee550183ce1c9413c517d83ee1cd41444f39902e3eda6aac3e5281d34463d0855705d933566888cdd22fa3352688cd1122fa3ce2688cd5506b634421a6c2e9069953fe16d8300a9fb0ad40ff83e7232953ee1c48840a9f30bac1d9402b8cb200ac176533d8046005406e416d84ea53ac11941698dbe4cf2003c16d000e05a2a7bc4a7123553d61b8907ca9e71f248b154cb85b60d64a6554f1877e4a52a77c36f08154bbe30492eea9db128c28484fca9d7010c06e54e185ce0d3aa44c35f07f10bce1798b4ca8a73df4611815d17ba1fb44a8517d86b20d746824f3986be34a26ffc0a3033535c68be83fc8673452c19c42f3a9123ce4179810d1ae207326fdc35929c535c69b4945317420c2c5bd83bd17ca35c45c783d305b60d649b68907121a23bc453918d01c64d945e587350fce14544a8815d1efa039408b8dff1bf61da412d88fea3934f8c1a34d71942e07fc8e48d70a8a72e841858b7b29c22e3c1e982db06b2538c48388ef28a525b6235869d12d94f8e30593e2a9d3010c0cd54df846a537c11d54e181c60a6ca52c1771ef9522679c82f3290f0f1ca2e4d71821a35c2a2ec3e1057a26b2a26c3e1057a503e1c2840a9e733ce45a6511b8706520a79cd11b021a3ce40e653e38e4248763e38858a3730faca2647eb8c161fac42e870f0e4246e279cd11b05e604341e3921d1b163ce406f810d27c6041c1698e82a43b487488dd11b1699499e36e933ca393068c1b8935d0746526a146c7a50519446e0e0830b16f62d945d0824107aa367c8e480e29bb31f2442c4dc18e6a038a6cfc35f06b253ac5f34a7b802204124cec3e929112366024911b2071172e8a6939e85e72fa453d85cb05e6367c5d04339920e4db2179c30b16f60efc599819d169a211408682d305e60f843a987ef10d2376431087e7171e2f741ed82db28ba059445b88b910e623cc19c42f385a60c2c5bd83bf16660674422810d16ca4f8c12083dd07ca2f2c083893d116e22ec43988e307060b6416d82851b822e3c0fb82f3133a0d2a2e5ca7b166623642e54a8ba73e2f7246cca7b281e0c2c5bd8b3311b22e3c5a68be50dfe0efc5458be70f565292545c2bd07de2e3c59982ad17ba2f2c0b280e90a2a3f5479790a5205601d445a49a58dbe08ea46ccb4d11b2172e2e58ba091b32f940ff86ff06162dec1df82bd06da26945f387ab109a269c4d7914b114e2364933839704c2076c1198083151548869109214a81f2d3490ecb3316ca4f8c1209486867308fc90e8338934b0f7c40289a4a4430ebc7a64dd983fe0b4c1b683df08160e8c1d28f4d1bb248540bd81910da2040c119801303e93766a078f4c94f72fa40e0830b108a29ec5bd8b4d17420efca748be706be1eac1fe890922ee45444a68dd90ba253845c782db07a6488418054e197420c2c5bd8be706be0ff448388df1212))))) (q (q (q (ReplayFast.packedGroup 6 0x37649f190a507460e8438782d7068e0a3c9e28868a9ef2a84a7b8a9b2b2a0f1c98d8aa90b0217d455189b9137a563c2f9929b10ba1c3c48d95c9153a1ae488e869f0d42448c39f8a952b970fbc43455c9ab1e1604aca85f5154626f44dc83c70be6217494d870f12361b2cae4882d223957262c0838321a953de1f985f5154656544dc89bd2b1e17cc31381cd034618942de85b3153a2a94215854f1f0a15e42f8881329ed571e2a7817918461684072844509f1570e3518450a63756542fa8aa32b1e1c6c6ec8aab0bea2a8c4dc89bd2b2a563c2de85b3153a4af455245818bea2a8c4dc89bd2b2a563c2f985032b862a84288850b15522a7438d842b2606139c89b85eb0952246c2c09163263557162888aa0ab87570c28185f51546563c55085110a162aa454e842b0d8a125aae1caa10a0617d455189b9137a5654ac785f30a22142c5548a9d0e364af421584e7226e570c354891b12ea458cad055c38e36139c6c583cd2b4225d43518782ab831c3c8f455bf8b662aaaadecaab2b7716cc55255b98e421f4c4305489876e5222918c0f5246156de07a928ea8c70daca31429787120a5a9c6c15727194bb602f92ecaa430f34a9054c986e25322668c37d19a14eae12793aaa82f17e4a0b52c7807a4b1a9bfc07d26fd239601a901c85eb00f417a439f91ca0e7a91dd4ad24754a361de928c91570eec45553318c9a4cc2996c5f9265956d65de85ab177553e60d294f8ab674dcc47d55b18cee121422055af862e44c418a55ad8782213aad5c5f91459410e0bf9042ab5323ec5a0544187025102ad3c01b00220382ad2d325165d472e0a691caab1719dcac555a38d02110a569cad3155d4fc607393f0ab43006c00880daab3f16f45d75553aaa618aa9edc4e127b5094612886f288af190422b559d8bd617842be559b87962182accc3a907420c5aacbc88507f956260e99588a54b0f2413b92a504f556562fc8aacab2717e45db55918a3a148c5d451738aa645caac7c5f7153d55961729564a74b068c9d2558d8e3a52e2ac5c04d088156260eb8276ab0f47d427351cb8aae472aac2cb5b0b7a2da2ac1d5590f0d560633b8440aaff4534a42557d87722d42abdc5f70bea2eeaabcc2e3031155de1e592c310c14c0e30584e28c8b1914981502f83a640baaadc1d32ab5354630a8891035907a60f480549a6334c42de8d509acb35942de8d9c81ab0354016557587d60d2a8b9c2e322e5472e17191caaae72e7cab8c5b3174955be59b956d8b662cc2ab5c3d707f555a6023843e95a72b2c9cf8ad2aacf17e42fb8bc4aacb1f14786556387523c32ab0c01300220402aafc555101a168aaaec5f90bea2f6a528ca5121a1556e0ea8232aab319f421d53db8cfa4f6aaabc3eb101e0d324b0c61512c155561dc83bb16a5554e25c81aeaaa30304595554f86524842520c3d7148155369e18870a3230b848c841fb80ce07eaaa5c1b503355526171814d0281551e0bc85a080ef01d403b945eaa8b17e42fb8c2c94a70ee41dd8a52aa8717e42fb8d3ca847462ca1183b2a80b0df4a02546983a60764a345541877650a4a2754698cb61924a34553fa44e0eec8bf553d8c2a0f5ca9dc62b097206c2697cd2f1a9616dc69a4dada2ba06c25fdc3d317f534be2de85b91a5d36ae6d68dab11fd2b1e1dc83bb158d54e638192d8aa6f19643278818aa6b0074008815a8f731ef43dc549b87e2526a6ecc6091bb14cee0d1933b037954ce304891b10b954c60bd820906a154be339867b107546fe103823aa33719cc8cd4d978776453a683c7571031067e8df8ee5033d33f667e8d971a0d33f63d58cfca75b0eec9d6552d9e7620ac7b2552b9eba20b479d552986da0ddc176552382c2548c32e514786e607fc8a39214aa4b19fc0fa54159eda07d433f84e2a67704f41d94f5faa4a4cea793d1f91e4d0d161bf9414827b0d1409e4ecd9d9a043c7af53a1a7423cea81fc3d3207d0a4e03a8293031129ee0098a7aaa4f004c0088102aa4b008c00e81009da745d476955239e02009c08055218e461f1c42d551f8936151aa8ec2fb05f23e0aa4dc1a32316526a09ec13d2a31546e1be81e9013608caa8cc79f05d9545e16d925387b6494aa85c19d1665541e17c9010a99305c4a64499fa2d2267a7cfc7d123d507f67cf81fca9eb188c7db4cfd8f5233f2a77c6ed27a1530e1ef94eea8a70f1c97752b5850640d2199c3b706664ad2a18c3b706054ff637f916aa7eb1a4434b8766a6a70d6469152d584da0b5a650cc9906b23282969c3b707f536861dd88509ae709041de88729a0722dc8bb83029927454494a42f7a3a621cc17b826085e309041e0884523a621cc1788cb6991f323c6b98c930e023682647cc8f0dfa50c2647d4c3191d253e1e69352866707dc179c2db07a652fc96983328057541c086802b039909a61e687bb10b905b61ac915c828b4534a5f402b821a0bcc0a2826907de068c68180e30eaa4d940158a1b02d900ae086830b05e6051413483ef0346340c01583cd17d100ae0d182b507de091c015416d856a091c0ff921506e232149e180fd0746079c4a7816c9a07462c1e68a8e85230f341d94269a6ca1f9c0718735028a4da40d182f3056a541c08692d507760a4450d8a1717962f9428a9239214a2efc2a3826901460e8c6428b8f06b20f4c83e93f50712) (ReplayFast.packedGroup 6 0x4cfa090c00d23c604843a38e9e8243478c032845b001a1ecc74a8dc310623b4440d8329019200bc02992111d31032605486d510621a84220843f09a2131c7b481208153165c917400da3c600341178eab001a08bc77a9035001a08a411780a900724042054c00d045e20c403280a92172206c908832928e902a6114822f20210036418806523c63c0400681bb006202a446688ce815300348f181bb103620c436a80651dea032440280a8819300c40a5805d1e02116c22091f500a2249425282fb0cde1d1446388c9131a2264043810d021e032414081f90c7640da064c46b11363d4c0da9560815300348f181bb103620c436a80650db63bd40a580c909a23c042ae859b028600c402e81d11de2089449282fb0cde1d1490888c1118e0c8c192832908a626341b286350f6e21141dd863d0f260fec4838137001e068405488fe8b37157401888311e02019440d9157094a0bf447686330c761edc4c886bd0b3523b6018805d23be07e4140846b1fea23b4043810f1ebe3d4a476c031112a23367b8859b8e8a24941128ef0894b11ac7c941bb88d63b0a064cf0108b610fc48e802f124a1d1446488990191052e2359056819300bc02e8087021a150a006c8311e02206c36a80650db63bd48f1845b1c4238fc7358e53044a249417d866f007223340f083210652230446288c71c6a457c25288ed08a626340358365263a00e425784d31cf6097400680a7019500362698e7b04ba131c25782811b6e140c714800d1c5e01442208f690b3606ec826400d8072159c0a58635001a135c5fa80c89ebf049c0da8f5e919b23347eb4ef5843e086c77a4f019cfe11ac8894ef59ca63bc623590989c0f381c235847d2215381e73984651cd5249671c846b20350226044910b08de43b248fc2f905f63e6a44dd11320ae553c7fa44498892426243ac47721d9170e2e18e6308de39ca2e1c47d08ee43e2277c45f08d6398a224c45f2119022622284652bb101d68e3909880cb019422d889b106a20c487186d500ea0144029804d008e3e2c8098e59258e11ac46490cd11321ecc22492351fc101d6aef8e5908fa11ac86a90cd23da4bd48f28eb30892437479d803100b2021c44a8f7103be13ba032c83500ca3964aee88351136019472c91c7219a1b5441890e3092601d440d821f207a1a7443a4065906a226c0328fe1011243342c4883121c61b5440d907d043640f477889251232170c36f8074811320d444d86a1090a022422491e321aa044c7c78f3a8893020c75993a1022a479486a4089906a226c04180651fc23ef477f84af00b61b5422490d523da4bd48f28eb321ba3cec01880a70112225444f80c904ba13be809822520f911263508831106a1b5444d8065090a020c7de8eff0a0611242208e0709de133448f8f6889df226c36a8485106220d404180651f7a11043508eff089215b43038e0709de4d2448fc59708a113be36a86a109d248bc47a84a70ffa3c02224c0831f7a11043038121a2ae114203ac55d0ace11040288f8a80cb226c41a8065219a12143d94065906a01d4032903c80eb20d410d907c80cb226c41a891f112a224c7b8915f1bd63bd40328eb323c6435422484ef1e76437c03a812120f9019641a907d106a3bc42c28fd700d60c84140920b1e76019486f8fdf044a43740ef9012923f017c82e818b1f15226e41a907d106a431c41890e32bc239647ee891f113600dcae8821b204e40f2af0c8352bbf08bc83e4ef18d3a3bc2aeec1911fc1574641a90c70d42116cae855dba19a117c86355d9a1f2117c88555d7a18e440480a8fe920960ca417d8360abab1edc31d91deaba701cc68055d188be11dc72c91412199573e82b845f20955736721845f1c89571e2f585e10af156ee3038578ab73407489282fb21a93eee3018fbb0c61565680d845f20294df61db86ff26f9563e3009156a7130f240f19388a6370e1ca4751eb85c20da48f5525d87761bfc92e9484a3931c6c6ec45818bea2a8caca89b9137a563cadc90b50b022aaa85acdd926ca1c3c8e44581ab2a563c98d90b5153656542fa8aa30f922aac3eb8a9706be0edc3e987c12b7226e44de858107f20f5454a93c501c5160655095b907e218942c085f5154617242e689070e0a16ccae38aa4ab7342d454d85810bea2a8c4dc89bd2b2a563c2e485cd15220f5c55095b92b762aacae687c10fae1f4c54b83b706be0fe4483914b127a16cc54a8aa507de4f144c355cd8b9a1724ac795950bea2a8c2c08a91154256e4add8aab263717cc98d95c98e36216298dd58f263617d455185f30c4e151c21595ccab771f248b192ef27c62a4c1d183a1051e572443455b98bea2a8caca958f0be62a84adc871b2b762162adccaa1216a2a6c54883d7263617d455195952b1e17cc3138547085656e41e68a93290a241c8a595cf154a153c2bc95bb8fa656eaae7c5b3273e2aac4028a98ab7317d455195952b1e17ccadc95bb10b957362d99229154956ee85a8a9b15220f5c2fa8aa3137226f4aca87c10fae1f2454b8aab076e0d7c1fc8907229624f42d98a95154a4f14a3850b58bea2a8c4dc89bd2b2a563c2f983c728a656e4555929b10ba1f0485a86212b7557264dc89bd0e6a4f1454a824101ea0f7447354f7878e362a98dc5810bea2a8caca958f263653dc55587c922c6514c4dc89bd25de)) (q (ReplayFast.packedGroup 6 0x57489d89d4947b188420b841b1479297651380712296241c2d98a1312ee27b4526c35d07f9291e282862a947b05fc99749c7834651e220ac3f105590e165418a47127a2972038ca4d00e10db6915895680e301c416989f280e327cc323801922360f141e181f500e20db46f186dd149d01c688d83c30032191c1e281f5074a0f943278415070a1b6c03892970ea635541574415a2360f14a6283c30032191c0fa864f0042105453887530fe607041c18a3d046a1dd43b786dd09ce1d1c4e34a7187ca1fbc43486212a6d28f630986151479295e07594ec949b071c4f9437b86f6102a51cc5f713fd271e4e38a4d14e228e44cb8a56a1470fa49c750938fa24e52836c7810a8d41761e6871d10b541361e69236a07b1b6497c503786be1eac1dd894d122346644d983951221409e2839280a0270d7c1fe500d8ea60aba804c71d26813fce8b492e89fdf182ca364fdd8f960f2c18c4fd785c20faca494f9b8f523e2a7cac2db06b61fb49294f8b8776498a7afc3bf22fe49d27a9c6090af50f7e1ef834a9e031b643c64ef586fe509a778d1890eb13b0e3bc80e29d3f039c1ee8fa69d330faca3149a18246286a299c74711da27e220cc5651f35048e20c8de30dba048a20cc1c91d3e1d1c74c85331342181409186550c8e10641d38dfd10be1cb415a8fdf2669106620c8e989d3f3a640918de3092a3a646f1852b00423a7c20c919f28c93a7e00c8f1108313a6670c89a09c43105c20a8cd29c3318146e2c61f0c6126860e489a11379334e051849893431d1c0918a2119a6187c31886030caa191c3948a2d140a27fc28a89a099a704340108419233e27e40868019004e125429580dd28c9048e20b84151bc6126c24b812d137a105420b8de3092e126c6e2862d0832020c0d1812313aa2814510819901d254ac6694ded825e37f26f1c74713f1371620b84150a6e125a669ca2713aa2814948927d13d92a1e3f188428a6714ac29989c6950b18742d0496fa126403412e8ea4913704b42a3474792de06645428a8712de105c20a889b19a643b423a8191032a44347fa8f930452087c2b295952b9e1d1c17c91e1065216f43724cd3882e105422f846921fa06440ca821f1fd23e3498495ce950f105c20a95da950b25bc0ca8cd28e8f105c20a8a850e8e2a1a6e1c6051aeb187431841dd8cc20d741ac81dd0b85355601080271fe53436235848108ee43a266cc6210be125be20a84170375106620c841b12dd334e20a841b0b6216b450d918314152fd620b84150db2028424d49918c2a0f6caa9498d85821e1244dc89b082e263422f8e0e931b105c20c8415083602244b7c62f0c5a17c244dc417082a226c2818088924b0f141638d5488930f7422448f98576475a47bc2c903c609e2476c417082a1b7c466c0a30935226e466862f1135233620a90f89163188caa3489b882a382c3169174913320dc3ee487580865022411c77b04f11ede320864b0e591e4e08780868e8f153ca3d923e8d7f1f5c8f546bd87821bfc2fc88508c7b15ec927857c890f121c7da463b8a3a35d22d3c5a7234a209c6e2463799a6343466c835b1a6918d6411896f1fdd18ce23c90a28b8719843ae86ba8b3747d429591fc8b2f458499b45498a7a14c406f87791d5513be340958e89a3146c37e932c894b1a4435f445390623d3a224c52701ce0c8a1b2c3d70c2a22ba1b0c0f528190c961e086ff26590c8e30a85f92a750bee30a932c83f30f9caa641d181d2144ca9e41378796181493f407586ba52fa006c3c922da33143ac400380ca20d4418881b08b61b6c006800300ea04dc114821f20c6412c83690090cda158cae780410e8a123446388c90b0a246445685c1081a189c257812d0a9104de0068137037713bc43a8e6a826f116c0068075026e11dc0d0c8871c7d04de825821b211901d640d883100ca003422d807522024234117822509de398c80a90ed006a1ecc90883291fd101d6006845b08ee117c03a87b31cd608bc224407588ee04dc03a8229044a394a09bc81b1062019400688350006117c23b9113224a574c73f407590360194006845f0ac601d4aca8ff502430bec0a54075903601942b1847700ea0bec0a58e35019308bc7ea407588b61a848a08e388007116c28185c3011208a410f848d0f66161403a846f22024054aeb8fe911ee0ca403388b10006484203ac46f209500360068075019211940908e07043e415a090d1c708fa1d1c71f40c9a0c6087c3a38e0680eb003422d80650daa20d441880c91c0e011c114844100ea56e4892855d1036052c0c88ff680eb00340648e07045e119403a40c9801a20c40d080c90242384c6f1847d045236da090c831001a0684064845b0f6604dc03286d50d42206c0dd847d203a074c8fa891d0aba052c17e8f9508a2105409041bba38e20c400681a10192116c3d98137082a019436a86a1103638e40e991f5123a15740a582fd1c5e1144090c7fd0b2e048432e414b86520d8447b814b22be18da0d0d12508fa471c73f40c980ca003422d87b3026e0ca436a881b05f619bc06484410aba0d840a5c8f911ee262c8af95d4826f3fdc23e91c71c6904862538f68819300bc908400d8242003422d87b300ca20c440d80c91c3237743a38ded026e4c646db4137865200c49088dfd044a378a064c45b001a0324006845b0d42) (q (ReplayFast.packedGroup 6 0x4574a4f50098c0a4dbc298871b24d137860e589ee9bab028ca304dbd93c645fc0e58dd49b7736ec17c8dbc9bab27bc1ac89e88b0705fc2c14dd18c4254326e7c1d503a6373c17c8dd5065237826e7cdd10652373a6e3c2bb201129de0ea81d92ae929d653a8a610f5629da372c2f90dca371a52aca3101ce29524dac9070b9226d29a0ca0101d22742520ca4107f94cc60ea81d705824bec3b782aaa65f20043fd8a0b1bb14c861ac9516a63b1c2498e886d0bba179c42f83a50de54c761d083ab10be1784379531994e20012984c81324554bf6283923ca5f3026c0f28232a5eb1d4c43851cf8fae473a580d2eb1602144457f52eb8a4614842858b0c945b0abc51682a8a5bb144c28e8bb8a58b37f41d952c3855e52b454452bd8036004406e5093a1262474a2052b582ae563a959c3d718d24fc2943c6170a1e3dee22384fe9ed73dac2c48f7aa503093cae0527f8e0648da93ec15d035549ee8a6893ca4f319d4475526f89720ffa931d19110d506062ab81810b45492e409880d0cb948ee30a93f0a46f0eeca154417848e0e1415c82a92312105c13a52318c3e0f94435522b8c42219a905d14b127947b630f860510d6464443651dfa46224f202ec03500ba4c8483450338d421e7c32e432d865a0ca481951d79fa60cac7d651c78a0e21ba8d2c02b1391024e04e8093005918ce42e85dd0bc621ac8c58346894b199402e86331e6612928d1c7d722ad46661e682692a42217c388865ca3231a9c42f86e90ae945fe40287e4a2eb289c37487c10e61458637486a90cb91f8e6eb84230fc51e4e02c80310f25450e2738f6d2039446e9778dd907460e8414788690e9e282a004c805001142d61dd956a9faf18748564311809609bc18892b29e57464440c4f1f8dd602bc2564019803242d20fcc01903f13c1600c95769dff00649434ef18032508a710c0192a651ee600c87b89bdb0064a8849238032248a3f5c0190fd5378e00c93c49aab0064a6b4a8980322a22693c0192841320e00c8d2697eb00649a64a7180324f0a51ec01924f528e600c923a868f00641a34a2d80324bf2513c019268d288600c92788e9b00643a64a1b80324e42404c0191011284e00c9330830700640c1493b803224ea505c0192589281600c92bc93ff006496e49f980324b0a4f9c01924dd27b600c924a93cf0064782491b8032246a43ec01910f915d600c85748cbb006432e402d803200b24f0c4b10c9612b24eacd0100223bfa4dec6211006219a471c3d511c64ffa4c3c2c5017501ce039914292a3011c21e48f3911e23b61ac94be8ecb0064aad8f1e8d33017c23586988cb335cc48446558256037a1ffc51307fd191e29388ae8a67006413d82770156320a224c3e5130d106e1d783a50629035600c80cf01a9105e00c867f25f904b600c95572789048e5a6870117c9006609689d50032048c50d85330c8e284a00cc1231436185400c8417083618842d0815d2276452c4aa86551bc63884281862b089256ac9c68bf48cab048c50d80190836105c31085a102ba44ec45c88f30b3e1f9c51e801913ce25444f6464f876e0d92323c5b3144d11260918a391435006600c89f2870b091c15c82ae825b04b407140278c3e219a010c3eb10d900660e389bd004e006409686550c9e191c32c81c10042548c4f082c713aa288407383851e550f861f29160870b1cfc50240719e5e4ad485b4027839601c450d4021803204b401080270eca13121a1c6d9108100660e3917f039627fc16988ed08920f1c4ff82d3004e19541f082530706071c8bf85030396286c096864700320f940e0886d13b627e42ee85e9066e188451083432322217c05181f50dea08e4359876d12fe452c6aa8384889327fc16983e1038e072c50d81c113aa28844de89e1089228b2476c8ed0a8d27fe0e383e10caa193c32386590382548c4ea89bd09b227821f0c021057a071c1c183e1025a009c4d083a503824baa4fcc12d14e1276e1f28868938f118c88549a187c2468a3b2c1c1020504b64d08071025911c673184711cd504960928dfc8e8f0f5ca42447188c239da097c471257104b6778917f0246286c3a3812d025e271c0e68ded13f245d429786211fae28b2097c123143604b4778917f0a061d1c2f989f313f22814309862b12ae4544097852f22362882097c5f322fe140c0918a1b025a3bc42998a2713e62814309862b12ae45442a286071416489c516412d9de245fc091919922fe04b4281812314361d1c39a8a2113f2281429792f9147227fc359913d12b246343b286f50e02276c1e6812ea33307342a2860b138d3bc68bf812314361d1c0108027233227e429789bd140a14cc5138ef1138e275408180e91b9a16cc8ba862114253bc651381231436181c2dc8a0a825f45fc32a864f025e04ac7785199838e048c2a2917f9c42378a8b0c3c70815236e46d81b0a23728b44ff90e387764a520a2c359076e05149cf50df86e64aba1bdc3c306f543760748f5aa07b17e486e4c93992624227ebca2113e6284c4ff83bb0c2213425fac5f5141529761ba8fd680e3437c52e8bf500e20fcc3138021004e4da40829381207a378a86fc07117ea0fcc19f4bf594ba2fd46f1500d87de403286ec3bb06c943561ea83fa94bb289c52e8d558b66284a541c3cd10bd297652e80710c42105c20d85a11162) (ReplayFast.packedGroup 6 0x243c4958a52866b1f9c1e983bb03a6510401489e3142e0d6416d85f907ee241c477833502ba200c507861102ca27447be81bf115e26e4742852714390c7618182fb13d228a40e9831d288229243d283891079294e1ff8a00949300a450b85f913c6272e1ac882f87764ed4427440587a60d647af431d9452281c181831d0f4a1ec44f1838110790c765148a070bfa0bec4f48a290776213c4d9888f14fd0c0e17d89e914460d7451483d3060654fc5034303863a28a451182fb13d20eec0e983030352298c03a8a17121217e48a8890b129a1e94a0f89e2860720bc17d89e914460d7451483bb0c92196c4e889cb0fba278c20282db18d2285cac78143060645dc484807493972744417831d14460bec4f48a2903a6055c18d87a51396285c2a7862106ba28a41e983bb0ca2007c52485c90bfe50bc4fd815d1bdd20be17d89e914460d7418e86510cb6206450787ed21c90c765148a2305f627a41dd831d00ea24248a8837d13c61014485882e863b064c18e4a4986ba28a41e983bb00ea2924484958f22a231ea18eca2905f629dc50b85f914a617e451189e903b2074c4e587a50f52281c0ab831d0792275c2a789e907a6415493f89fa93970eec4e5890a94ef28a43288649003e196c30e8a770bfa17fc6f88a0713f61f740ab854f1bdf3b5c91f4a7785f627a4511835d14520f4c5298a770f4a3e2a53bd2b51f36281a529c2fb13d2288c51483bb13c625344e5c9b3111e01d217dca290c92196c53b8a2314a6283c0bf89cb13a20f5c17d87dd13c60d7c2028c69142e37bc7c58df18bfa281c0cb958e9bdf294c50781d91a310bee0ea81d903a60da4a2f83a105f531a62fc8a8f87760d7c7f9894c9397294c4e58a0e94a729dc5118a5313a2070c2d98a1694a70dc430c8a53145129de51481d506ea160c50781d926ba274430c8a53877629dc0ae83d7138b31a40d747db93d20f4c5078a29140e17f45298a8f0fb650a44e24a8f871216bc51149c59452275c6d095ad26821e94a468a1c8fb727a45078a0714521944324865b14461f6c40c835d0fda1ea4870490b8bf2513a094c129138a288a094c90b0252192432d881b151e0df43ee432f83460cba547c12906e237bc547812913a227a4507837d1f2a278a6f7c81b121604a4328864903aa007c32d81d306fa064c0cb87e10c12153c2bd92e7188b188491f490b92162a3e45981bf1371272e1f481d503b20614995490b93962714459812906ae0dc41be81971216288a546c60b2b91242e519890b151a278c4f489d11f2a285c50785b9140e18248ab490b92162a360e489b894c345449514a3387ae0f4c519490b921628a41fc890922a2278c9518a169493281ca9f8a28939f06c40728130939b0a0c81449c5871204a2485c3b707722922459c1290712095e094837d04ad22262fc9540865f0fc48c54257820227bc511812904ae0d5c19789e913ae285ca718a63120e452ca4f8a00905f27a44f18a17141e3e54531432f83aa074c0948101033208dc3598197032604346fe835703ae076431381cd07fa242c44483f10c4a0ecc1e7832f105e16cc507482f8c1219440ea801f03a648fc2a784b125ca15ea197c9e30c92075432d87e1140e1eb48188fd11f06393c41783310b1616f4459425786e204a6aad89c50322272c53b89d714460ee40c881d503a604a44f483d306ba3f0c9b68def1be2402c8118ea1065e241c12b88fe939704044f749c9920e52124e2d2fb0dbe556c0ca819113890be683e881b03aa074c7ea903520223e1c033832905f200f48289211217620c485c49c583aa2714418907d1faa40d485d8f870b1641124e2c1d3063620f40e980650006298448f9010865b271419691d71f850cb6198832d2045271683d832d1fa526fe1e086ff0a424cb2080c3e502011cae29693d285f70c540ab94688203075c0ec8101078e4b12080c9d705f604040948eab03a609748084129802e009409480da85f72a340eb81d9258904066fe918b02020bea202ca290f56288a17dca8d07860ed4324865b080a1cac17d87dc8e570bec04f89cd21710bee17d809f139d0bee97d86df0db600a404f81c11392272c4e289bf0a420bea080cdfd2316195c32490b30e5604043bd838325f504068598101151b1014aad4101880a195c324872b002e009408680db0786007c32d81d325f64cc436d87dd038206540808a8d14aa2a3c80e951d20e52a3e62281112a3a3a82546d52d144529965468a650f562a3a4e6c9cd139e1eac4e053478e4e0f34ac443e387c60f1c8c5534194521bfc4eb4a5f813e556a014c1c91372072c01489ef14be298a534c35907f9297e1eb8a5f25a5298e0e189d094bf241c8a593cf140100a60e48029138229a40e581c314be28c4531926981d2186c6cb43df83aa07641ef4ed7a96612c2742c01f004a4da40824dc9a4a240246dec9d7018227ea2fdc52b0c6100a60e189d1039200a44dc4561802e009406d894f0f6900a64f181c31b7a49a40e48017003e0094081802924a2036c80489fb2682275c0608e84805336f46f083d70052253c50089d706724f3a014c1c9003e00940e1810313c636f49348de1002e00a49a3815b13f60f5c0ce8a070bf628049a0861b279e128c6e485611dad4d1e32b864925de37641e6872ca4d307244dc83751bc20f5c1db89e91402)))) (q (q (ReplayFast.packedGroup 6 0x6543ed80a3038a192432d87dd2172075c5328a750b7a299a3dac01f03aa074c97b92fa83af007c0e9907d2a0e3e1a0e2c01f03a6075c09481c5079a09d49a381c90f6926e630e89748117007c094825503a6394c808808b2119195e40193c685f7142c457401f803e0b4417d4409a4f6135a197c6ff065d0bee17d89ee880f144439f80f511ce54f217dc01f037e0b2415f840913ba0bec1fd89072296280449e89d0865f14442fc8ed4825f4ae4097911d08f239ca17dc3d507ae28ba163c5ff246d00961e088fb0e063dda00fce8505f6007c01282c313dd00960128eff058e0cbc20389ee858f26e477f8657058e007c15a82bd149628d43bbc6151d39195e00f82bd14d9100e074861b14810b1e20191a4803f3a1417d89ef058e007a201ce85038b0bec6f041618c0214dc318401f9372007c32d86490cae1944a9181c50806101c0b08dcd2315071674282fb13dd007e77f801f13de071450b401f803e2772012ce851451007e77f89c30346007c2038776803f3bfc00f802505ae0414535851301d6038c3bc8f5a938707044e14eff9d0a0bea775c7ab2a813b5e2fc83fe9d3b149c1924e85802e26e2709c1e727ad38161e387ea9c03182c4304dfb8f161ba43c64df183de3bfa022c23b008a08d2030c13300c2003a6f7c1332385317e34f8c5e9bcf1ffc174834e930b18c40cb89849ba71b54a6945db8bfe128c2ed4003907a000c4214dcf857646226e4c6091b8f19d43398858936b0f5ca4289b524b936fe59c9275165d36f651f913a9b7728fca25441787ce091c1548209079a105c4f981a529b5105e1e683e7048e37f4360841698f7188463d4db9876e48126bac7df06ea20143a5874f0f7220f265bd32f0f92446a179c3b705e5294e1978a528e57181c3954c838c12468a44cc675113131ee0bf8f388b871a2c2e148b3859e22ca53fc6011ae907660ec903294fb1dbc8cd41818c46060253cc3c5298d29de1f792f494e7180491446bf87961afa229c67508a529be1d58c82899f133c78f4a638e264eda52cc48b220d0cce1ae833285ef0ef417b439f921e0e7a52ac6af28150bce1ac82f294a7068c7754a49876e40fa522c3c12709290e1e08cb694770e047cf4a37879a5422509c65b142528ce31080852502492a518c621249621aa511c621143b0f1c1f289fba4c61fba4f4c35f1481278ea2981cc93af0f9415648e787aa17242e684fd11ce24dc1c793a6932f482c4aa48e5879a1c9c91943df879a0f7a459c0d727f11dde0eb81d907ca0eca2b0c5ff1b4110261dc89d682db0f5c0b6939e87c70d6416d943087bf1c74ac4427f8c2622ba12bc3cd1b8d05860b080eb01d228ba0b0ca5901ce28ea014c0e72a79005e00b9505002e0f3419789fa802f043400b802501b600a2088c51328b5040621593d48053275c12b811107da04340148101261e462c1e589e302c20ee4071936526d21f9c45981d929ce3df4642815d207e27a212bc11102021024014810d03aa007c0e98025020a09fc1ef8d8b0e360e8450089dd01d63bec312938104ad0f7e32b86510eb2038a1a5c2d71d5509fe086801f004a041450089dd01d63a3212bcf7d0eee064c11c4161820227ba088c9fb0203040415e83e30202100c1e3918b0812182c42e82570c92075400b8561032a064411780a306960f7c47281111036514c22089e902c2373c4f141619bce374c702827f1c0104461a5810d02c217a42f686490cb61f844c492ff144654ac0888e1291cb04340b081d31b7e36e46dd8a548ac304341f1816128c9102608686570c9222cc2b08409078e0f8c201918b0bc64a6c396877f058605846d344099166043400f802513f60fc43128409032606f447282c1020923964fd862507e204342048193037a22cca73886c881300a408689fb065e36f41e5862507e2265c2b088b30ca2075400f81d3205e102450e811b022e0394611877705ae0a042a289751d3a23944b68ebe8eef1ddc4364a1d9492147429186dd14dd27ee01491a0932f00a450b4561832a06640418029069636f4204811b0ac229e429180a314dd158628e8519014629ca204c9fb13c6229c486802913ae15842048a168ac304340ea81d9039a27bc9ae8dfb13d110261e383e3134227444ee8615132d0d2e0ec81d3208d00a60148de084af10240804029869600a4086856124a2095c16081c302c2372453189dd01ce3a321a5ca01038600a430f8a1d07a20f5c519886d148a290c39a851506960ff4486918d0ed61acc35c8a3706e2028c817434b87ae07640e9835706be0d2c518818b208d2876086801f004a040c0eb81d913a203a49e78dcd2296241c1fd838f076a0ecc50e83ef251e2772014c137005104060eb81d3078e09d408043e383460f8a524c51d0a4e29f2507c0e71481281e2fc923693eb1ebc3d3863e8fb707640e983c90629160e1ba8582880b4a64318434b83aa07641e8834b14650cd613e877f04e90c761eb925c862f187c9b743038c3e4a5a17dc31d06060bec4f48a29062e26e419a80030dbe27d219ac335013e40ba19ac335140e0e0420289e2862f283c50b830300520e0451482fb13d20c7419a8a070bfa0f4c1dd81d903a6550491b83fb0f4a242418b91510792275c9a087db11f6287430e936f13f5283e51482fb13d20c0c18e8335140e17f41e983bb07f6) (q (ReplayFast.packedGroup 6 0xcb2508c62114212866310854f0c12216442f87d314230e841d38a2f25a221b2504c6810875280e30481d710b127f64ba810913ef01e47be49f1900a4a442f289eb1f021f7c3a7874b0cba48740e249eb85d24b2a4f2d477241a1f2c1c0865d100e20f24efd46d241a0f2c3e585df0bba1c543848633068e0ea43d188670e9e19724ecc34710d5274e1c087d1291926ee40387fd03891ede3db8fe29307182442e885907461c84387893b14363c344e84883878e21723f7c3eb101e21c2314c555263d157e30d80f5148114e63a5931c898b205c53b441382f237421c2c539070a28620dec09b2992024401641838c46060c0de43938496092490c4385870a17e451585f514120e4c3e485f713fa18a4977801907460e8450189d327c637641478d950e1e277c1a389d12b950e4e1c285f9145617d450485f713fa17cc51285bd0b6627dc5088c57271a52a40a189e50f4a0e4c4f8902906be31ec4f594bf082345e41f14393870a17e451585b3142217cc5114385870a280a1c8c54f085652cc24c8155029e113c01680d50952260a1c2c3910a0a27f428589f70a2626ec0508385143e10441c98a10882316cc2d58a251412103e2158a6a87270e4428589f7070a287c1c98a250db20e6640194fa87270e4428589f70a2626ec050850513fa140c1c28a1f0b72499c50443918c26104c208862b12aa257c382888f081e1cd41c88a250b7216cc5048a1118f618844f587ef13e20e4c03a43918c2618ac4aa8705081e1cd41c889bd14210e46309862b12aa1c142078735070a287c2d58a090722067407189d28723255c2098411110621145188a2a870b1444309855f227a1cd439f895512ae257c4ef870522a2223c1f7903101ca0e145158391144a16e42d98a091422182463d8a23239e27ac4f889e5076e01d21c8d0c9142216ac504860928a651b44f880e32b961f7c4f289d30fce4c844f543858826104442286bd120227641cc8391070a13144dd864713e1157e288855ea173282c517922b07de1aa43ac507d9efa355403c80b313820412488c3bb0bf22444485455fa27a157c207474185aa1d0283dc74f2611411e0c194f4881f103c208861309ed267e4cf88faa08b1d3c4de503f877601d2819c3f1184540c62078411205f184c27c5029876e0ee44f28fd113b10e4e1c98391120128763048a1c9dff1d4ca7e4d9587ba3bfa29cc5391b293e961988fa4a047129c0e24981a8ce1b8229cc53913ee070c4c04e05ab4222824c0c9d314062604702500b8c3a3eda7f9c7a525693f663da802d086e15ea7e8c7d722c53f0e3c487bb0e99260628789809f3f11444508641002210fa7cac43f14e53ce6228922f1e7126061eb89809f0f1ab47c74f77887a10ec00891d8930303a44c04f398e9e009a78fc6430959115e21e843b0022115a782c43b2ab21a0442c4eff81ea2602777c3ad074e27fa76ac71114153b4e1f789fe9d0b061440b94f49c430b84a284539838614e268cc2e106d2346229cc53913a537b61ae953e9bc71e9442886f5283514e66f1853903aa27c229ccde31c32140c29c8e211bda26ea710c3d71406260620784110c3626040d844178572105a702c1c9137537be1dd92e89bc728ac6ca83bb0392378c4dd914f1bdb03a45014de38c36280a2fdc6030bf5378640b85a49b9b223c85a4dbf8142066a6d1c4a90f6936560e589f09aeb0fac4ff4d558c4648fa65cc3cb0f9650da601cc0301d6039c6194c03997203a4601405d86620172682c2cb03ce1b4411e48e781d60f54289861311ce22bc1ff838f2516255267ec9c103792bd61858af4996f091c1d182e704ee373c025802c97eb36fc5914a8985761d349f24a758596078ca2b4a7187ce4aaa536c6070f92571c2bc948b0aa21c3c0e24a6b8db214b424f4a6799fa34146ca87b11b45299615a921494bf134caac4a4587aa22ba454c0c1048222a452249fb87ca0f1c30589fa94ab064c2d24a4b8a2240f2163c6fd058d28d617f8a34947b1e4440f91ac946b3bbc0f04a338cf61bac0e24017802e3812518c017196d105e00b841693f7005c4fd4a1d802e2872511c017144528be00b8a309453005c6ba4a21802e28ca50dc0172631024e00b8092942f005c8b04a0b802e492a502c0172321280600b919893ff005c8f64533802e14ca06ac01701a904b600b812c8033005c00c41f9802e07e24fcc0171e0927ce00b8ed293df005c71047b9802e1ee24f6c0171bd9248e00b89228fd7005c3f549dd802e29524e8c0171bc5270e00b8d549383005c5444953802e2fd249dc01714e1246e00b8a3c868f005c1a34899802e28823a6c0170e9921f600b8a1a9013005c40447db802e4c120c1c01703051ed600b893a8cbb005c505465b802e2812328c01713fd192600b89f88aeb005c4f943df802e27b217cc01712a5075e00b891a83ab005c43e41d3802e15d20e2c0170cb900b600b802c8253019c7ec401f8e5617aca594017803e196c0e987b5038a064c0cb837d002e226485c8f8720223f54045c567007a37ba00bc1c5071206640cb81930f6a007c09486510c9207540e9801707be1b8422d8f87202240d47ea8e53007a019c490808b1fca42620e2c01f025207540e9823314be06543ed81c5002e075c4e041c583aa074c00f8233032a06443da82f9003e04a40ea81d30466) (ReplayFast.packedGroup 6 0xa48c580b9017e1bec0d58d8b154a2e7c1e592510606470c5a581fd0672475a0d5cd8b0796181438d88590a6249449f191c90f7640247dd831111b2013422086d90f061d341c480a3047248cc0cd40bf954a462c01480b924a247b406f83030df632d40838e831c32494430285490efe3dfc42f40b98df62e7c55280b92316253c5e48b4b11ba2cc205ccbdf177a462c014861f173e2a9405f80b91da64a9c1e583cd0e6a1a7428f890d231a15c45a540bf97be00a430f918b154a2e7c05f83ef10d64a9c3aa83470f8e1b5408cc389108502fe09b811922fe327c05f8d6919da346c1ac81c307ea476c61340bf83862d8c5e48669166102e60d58b9f23862a9428f918b005218145f080bf079a0f7c5068b631662217c5c680e70dea0d7405c41aba31600a43028a37017f0b5c93140b994820ff42e48907121a228c8a588a7231a02e405f81ab02be0c1237dc1c3005300a45ee40bdaa420d1a014c0290399007e52d872b003e56846d140298df600a45cf80bd23162a946c58a8d26d24d9407183b50f2e1cd43a7874b038a4f8c9f781771efa03944908a2507f6241c46f8f7316c5248662a88e719011bee8c5894f005107e653181c480532e7c05e81f913522a948f680df0052038c93191790ef23b1a12bc3472b9507e68c583cd0e3a07e412b82bb048e373c0258f13201907e6552918b03f22a948c5802917c228dc304860f8b722f4a0fcc71d2a4241743dd8a8912a600a68bc8028817b02f45ee4119876e2de205ecbdf0c1e462c5528b9f22de2d2c49683b9017a2cc430a9267229d02f61dc85271792184c95c8be12586241c486890f0e0a229c8c6892b227a16e42de85cd17a62ebc9c68b79023202f45c641198c4a05dc7be80e501fe03f427e87b50e6a4e2c94087d303f102f637d8a4905e605747be80e5022e046427c80bd12414b0e5f083fd00ea07f49b58b8ca573038c9b293e3098545be5528b9f0c1e462c8b785f5251e2f4c393916325574eac9ad81d6a2df091c1e68bc903a20ffc598895f111e0ff48b78be103fa0d749d28b8ca2df548407184c326c9183e3078bde925b2d2c1cb8bbc80534a3c5b180291661183e5cf8aa50c1e2d8a46ec3b922dd09a6a908a0104d2274440095ca89871fec4e843978772149c2fb80c10e024aac9bb85d3098624b444788dd072d4aae1dc895712be474c447839784c60e5ca42426381821c0413152998e7e3dca2adc79d027e156a947c5f717794a2e391871103891bee3f38821277e4f1a35bc6b70df61db293fc73f25f949be4af88f3876e23ca90ed35b0ea60fbc36d93a910d21fec44c518b800e2f8a2b8c7010ed10c1608c876d00021ae41824007800e072c2b84d81a57a3c2a4b0c4370afd15c60038aa503862e7c1dd8bc922de2cc2003c00707e615c2003cbdd039a25849b48006837b1b4416081bd25c11a761fe81fd96f20d7c5f0400792c206a45cf82811b020f4c9b280e313fa2e340bb8f7d054e0a6c81a90991faa019c34e81fd000d446e8ec80e2a1bf05dc40290de9b032a946c083bb0bf222bc3098bc892c325845ee4c9f87aa327a4b0c571154a28944b0407780ee4f82512c3d516c525861dd918b07f5183e8cd8bc88ae348745cf8bdd144a2a9488d8571058607044b083c306f2520a2b8c2c30c1e136c1da85f9214a18ac4ab9151109e1e9498d8570a4c72a9406f91ed1d5515c62b88540a237144c5e4460f8c1e4a5a26dc38709b528965ee8a25154a0704914926e944b498c55281c1144a36044b0c5f91662258488d526781d22f22931cbdd24c6499a937cbdf1d3a2d2a933cbc90c262f7c8188b4aa4c70e1c53c436d86da0ffa25cc3ff0972527a925c5f90c56473447d521d973e07045ee8aa516c617e45e4921d166148ce1068840a453185459852258596532a90ed26f247532d665a9306a42305dc52e51ed977a03045a548918c2a224491d51d9853642928ebcb31279e2f22823c00f11810e16823844080c30e1403049f5870a27d2182c385060913c61c284f0801f0e140074963870a258a31fc3850c7d456e1c2915a90ff0e1443f51c387ae0f545ff486f81d61cfc43751ad9e9a064411d51598dfa51ba437c6fd0a3e21bc3b4838f0716456247cc3ed03461c7c1e4824705764de447c93f301b21d349e592c2a34b180c2958dc4996b039c0748cb4914b125c35693d49147039c08b88a3114a452c493922527e1468e38f8a5a85ef45444228da105ee37d28cec3bb07aa0fd4484884524ba1bfc120937d05ef174417b4c9f87a6327a8cdc73f11cd46661ea895512be237c4479445051546461ea824127064db28c5c5f9121e24ac1ff8bc8931f1b6c4c7432f87820cba8bcc5130a3a35a2795d3f31e550bb6662933b2a1e0bb26c0c5131b01446e88d8be0a2c30efc2684d218ea61f7c6904de39bc6213a88dc94d16f135fe30d8d7e926b1c7c49a4d818a4e3602883d19d076532de44c8cb6a1cb200401346698c3619a2870c3cd13fd29d636d8a75108119a639f80f5127a19a497e45718ea64d4440087fb0ca21b6c2b841678bae175447f81670601411e00a855a9b2b17e46ca50318a220c92191c3dd0a2203d41915029920e269c1fc882b1215365647d91cd148d315e1eb957f127928ae3d29054944b0adc1bc94a293fb1ab44fe4a1f9416411a196c32100f6))) (q (ReplayFast.packedGroup 6 0x144c8198545223501de03783c907fa0d5c81b93a507d201dc4ce5037a2ce466c81b516797d60d745c8503796d20d745ab4edf8c1627e276ec7a92a813a168508ce5978e26a62dc8bce90ef21dc2db85bd17b121de5d685b9176906b65f785bd176d01be0d68a9b0c4e01bc0e6465b8c26128c28284f880df26a476e806f19ca06b443b8aab1dbe2ab432d895f111e29a47428a988cb7184c2c0913d148e2aa432d8a9e9dbf184c2c0894d206e26c40a1892b296a3b7a43bc9a91dba184c0378ce50a9e06b42c0887725ae2ab454c89cb14d21e9448794a912563b7e5238a9e9dbb06b45504ce5835a428451bcaab0b722a8a4d4c1ad152d0a462888ade835b0a4476e8a371736184c2898b2701d206b467289a90bee253c5cc41ad81d2184c76f8955229606b40ae8dd09dbf0ffc76b85f7174e53cc5cc4a3785223b7420a8ce50c1228da76ec2911dba2e6c3098513173a2c9c2fa80e913530ffc8ed8d5112aa0f6c0ae86210e0a26a45c14edd882a0a446e7cb9d0b722e92148d0a10522144c28e8bcf16ea2ee4809890922a24a8c4a78bd08523189c14881cc9a5f274451049a9902e3b748dc42918522153c8e191670c26188c0d190331d0a03944d486090be212844588445129e13e449b91d5111e256453483ff0bee2e1a4d4c2911d0a153c8e191670c2626a481980e501c634bc45849a9926e4754447895914d23b5c5ca4291a142188c8b391c31b9e068c037903307e247349b4950f14f64d944d489771dbe54642d08291089e279a8e6d03301ca373c98385f507fe257c4478a69261e466c1fe835706be2e4c8e68b68a61f404c5f55307879a2f645eb835f233635c41fe8b61016e243c49583ff2af61c9c9cd4dcfaaba0ffc4ab91511b9e49d497dc5b917dd470e311916721422dfc8e18b8125f62ddc30481a30a9e17c425090331d0a03945b6835d07fa241c4588705088a40ba97dd0a123b316e45bf51cd82f2205c95751c387763b5c2dc895f16ee223c2a780751f0a205c5b651678c4642845e78b7522ce2f442dc8bc70c12068c2a785f100de0f341af83fd121a3e144589033114e204c406844f01ca02cc08b928b020a02dc9cd51678bf21eac4e58b890b723a145e34877879a05e443b4fb392aa1c147d950a18c4e10540e64fb3a06603940bc8803278e3b762d28d2f8e6a111427f406f80de2a6c0378d2f1c432a742858aa09a5f189c850806f1a5e2aac2de8a9c830b06149874d2f80de160454b8a911542184c315895f111e29a454c880b133a388498344c58c421312672cb6f174e2e946728b9a984330d42de8c2099cb4a8c8e68ed6994717e45d341bb8a9e18844018dd1037648aa52dc5f5173901be313806f03991bce0738ca286c7168c0ddc59f02fa434a037cfb3082a01bc81989a91f0d01be20a8d2f082a05e467286270de615041b18a5b0a820d8c38f81792066470c7c3950f14f61644071877923b2034426a802d00de06ea52dd30f22e2557431b916707f2243c49583ff1dba338a379c17919ca1bcc20a8edd25ed1bce1f682bb18463e1c52d85eb0b4a091c8bc87530de64bec505530f902e470a1b1c1790e3e188c1f682bb18463e1c1b191d901b233b28ecd3f704f133966728fb38a9e3e1c8194ce59f66339469749a9879a177c2aa885d1352217a7c3c1790c463e147c385a099cb3ecc67291d920654bae33c86e0a5cb18dc1fe51d982f2188c8e188131f1e16842ef8a3699cb356c313955d0a8e05e4311903307e225dc435881301c64b9431185a10bbe47643ac8fe314f633943218441226d339653d8ce5087a02226adc51325d6149c6ad4fb3900640cc9e38fb3260f06d42d25305a14a3cbc0898e52a5f70b2c3688786a5ef2dfc2de8b709dbb0edcaae958507aa0fec48491511b9e16dc93a8bb69b9f2f6c4a68bd899d33b746e74ce58c6e45c48b383f9121245445db944f19ca358493a8ce8a5eb147444852e78866126a972c0e31f6640ca6e7cdcf16294b0e1dd8aaca5630694a4c52678aaa1c92931c8032385309e61380d100592c3658685110a0a2c1a586cb0d0a362c1292cc37d27453f9e1238fe6a4670f5ca44521986ba20ba8eec1931081476e30a953aa3af039c0748cb2a3931a6c338805ca38716949e38fb31ef90bae175929e98771bbca8943df87be30ea6a6c23923fa126a6a5d32710d918ee293863a99c3078c165914499bf32f40748c0699b7336c66f8d570f62352a66dcd4d19c21ea466d517987e21c3438c8a2ea2df1d2c37950438a360d927ddcaeb0b722b9a7bfd0431c43221c2c1436b86d63882741c5df23b9373e58e87b115c1373637981c49b471414a9e4d6d875e4e1a392c7250e260712613cc27005935a612382b504e9346e3e591629a1b149c289851d1ad933f641c830d108133b61f68cfc951315542d14877a9ea2a2443b44719a1a11c264fd2d114c5320621a95ba984f279c7ba4a898e461c444dd4a5b910e3ecc8ca4a498046155c90c4a2586fa0ad40f18091256128366e689b2867305f419c49a98e461f82496c71d1b9d248622285a491b3144c28e8d369147144c28e8d6e8e570d6437dc7b1105d1a762a7860724b10f7e3d887a918190d363a990c8867305cc01643119612146c58d4305aa0a00a20fec1c1005106ae49d9350817f0d1c3a789da817307fc1b8834c8053) (q (ReplayFast.packedGroup 6 0x1774a17514da29a5242792c0e30e9e1d2c9b282cf0e3a41749268a030f2e3c943f041ab8a721d4c94b82c50356177438a8dc70f0925161e392970bba2512513c6db05aa0dcc3c5878d1bf61c54404883b0f76289ca6f4ccb991a4e1c66554318772410a1b3c36728bd251629c81ab0e2a217a430c3cd12890a3613b828d10c125161708cc5128950be3dd88670e9e0712792c6830cea3c920f6c1ed13a14c1e28293068c670f243e5920d2a421c443195327a96e4c9a926d05d0a724d9407186a70c913bc615c83ef2796091c1e4900d249a03dc6fe857525e63bc28bcc50522f1251617083eb06ce13b43248815040e2512776c24d1dd950ae3d2890aa8530ebc1d283189ad3078c6b454278a0a2d7aa11c6db108150862888bb894c329844ab540d86ae268aa05c60925b628622a0c5410f155026acb913ca7ff0ee41db8abca7f3184c9378a46a4af021492b80baa597155496553f78a3a492a9f4c37713411d46160875129553bb61f38eec8d131a2454c53b78a0a4eda007c00f11254f9607b80c581f200b201dc03b001e03129f0c1ff1d2f3a5c90a53d787762ce29e9c3ef0c424a9c3aa8a2f10d620343ab83cd2516384a9e2c74716794f0e5348b24a77f236459653b78a3630ca9dac57504e90cbe39f832e95ab146c28e8ad4a4471c0491153078a362f32405d3072acd0dbe405836ea60f514cabd436f86de0d0a624c0c1163d2fde62488fb17ed4b16382914b033a128c27b84450b3e16942a5815d12020e6c0d7509f8e324fa2792c27902561e324e6d09f139a3c920f9c575251609ec13c824b13ce07cc0e2523da60e167a577ca9501822cea46cc613148d18ee46c8aee862318ec18851598bfe45622edc8450bb5291e2fb8a469ab70b4c9624b0d8a0a48f2580cd5b16010c3e6868b0c860f0c3c18340bf8c9602fa05cc3e7017149ce1e49272a06305544b049eb8c2640c2372c82d0dc9271e1db89c6925b0f344964305801a0c123ffc7ff13d529961238a64a4f320c493c433387a60cca3f1c6810fc5077634581dc873f0ee41cf53a987ae50ba31ac6910c6945d633d91748b4f11d42d3531f8a720f2c9d286490bbe216c38a865d14164c7a9d3c3bb178901de03b89bca74b0f2c324885ca7472e8c2888b9aa7374e6c69d85051a894e6e288851b1a6d01de822874b00ed4e6637e8da0a72b17dc5ae538f87aa4e3a9c8c6fd140d031644e80c4a2f30f748bc535fa6be0fe29c7c703140d4e265b588fb16754e1e1ea9484a70b2d5c5348b54a7070304a39537dab522e9a9bcc3cb0faa216a780c53b1e01267e1dd899ea6d715d48bd4aef95de1414578535ba8ee1f3c0e242518956094262cd555138e31628dccf6d0935129623c84a48417091c10542e98c4246e440b82e8a6b30ce403c85a0a58b028c36e92c4a69b1a8c2cf534795ae03d45874cbb95ae24f4587400daa0a003202ec69b00b93016229849a94eb29d465d80e9180948f6309923ca6831b440e2533b87ca28ba752ce45021e3a9202ac18b0322015419c4299a64e0a62998c85f10b6182496052c5870608ea105c20904164b1265bc33903350ba6153835084170ba41058cb6987b1eb461e4de182fe37827a9c54f1ea54cbe33994d8a657113435085a4a63b18848dc53198aaa4d22987c5f903591b2e0eb844d0d96126a408c81103894c1e10685a08103113c04052eb8bbe1774741921b0b414b5e11d92eb0465473e07391ce8307008c00a950f0305125e24b88429a230ecc68895190b454a9628985271799125e24b849d008e568a931d1ef0b3d48962ee85e709d5469e32091a6a39f03a465e48cb834a232a78cc8fd1e321692543c9a3150d09d613d867f04e947366eb94d4a38753e43924d119a220eca657c5270a3a32ba61ac539141607143a7922a94eb03ac0738c34938f0efc5d343498db60e2491240778f720d22037c4a301ea4d3a006c627039a01bc47c8077001a373a1b5c12f1ce643e437086a3138d00361588627039a01bc006838106d629d28bcc0f523b5459e311817919d930660f19440932f265c89e4bfd8c12473a379cbfd0de630625fec0e901d62ff2006c06f0c4e003257fc621252d2bf657e850515fd42862ef9398a06f055ca5a4acb87a60f54565498f86fe263a7d9d541155935561259442801b00340e6407780ee189c6aa4f8587924d6278bc6ad0d42127203bd0a100ee28da742ca0b245537c63ec8c809adb153c2cf807d1f6d35566aa81cc91f3153c47c40778c4e073403b8d558a9e01bc47cc1791f0a355496f80a324350d2640188390db206ea184c6a30b4900368198803278e0fc40d183c902f2498c2d294010d5204140068fe3015635b49c483091e2d01de31381cd00ee3a1403783c90c460d2447c84151b1655741ff895712be4544447903716d6239c1fe8735237226721a4c07700de0d241f6824703460f248198fe7279603fc07e89c11be2036413a829b01c50d2674283491f6616e45eb919b16c13ece5f5919b16d10d2603b8e850c26144c0378d1b2aba3ecc1ff40778c4e07348508e852af60ffc03783c9034601dc1a4824707da4de415d93f30e9a0abc8bc92a486933a14abd83ff214201dc1a4806ea2372fbc2dc8bda869340cc8bc8a7b1e260d2281bc4d7289e2da43d48b60933b2fbc1ae8b9480ef257c44780770c4e) (ReplayFast.packedGroup 6 0xa3e9f192ef0f9237641d183a1051e1c3c1a381c510d21a7c41c43e389ce13a421b84a900590ccea548362801f14041f9803b1932003c077c0ef0e1e1c846978a0b0f8618a2077c60b2b364eac76f87d50eae2882007d44907ae0fcc43982b119aa0fd4483914b0c422e3c5f38bcb16f6186c0d781b102ba0394077800f17aa153c7db880d1a5e051e3e98c80801f057c16d8a1507ae0fd4486918d121245dc48388ef0c4204343d683e329fe051c00782bf013e0ccc92b8dab10421cd412c876690e705fc1b888aa8a0306a41f9803b0c1651242808c0107e600ec54588730fd63352474c7550eae27ba280c3f3007632642808357013e07fc15f9557047608cc33c89d1250224ec53848ab9e9a0e8c04f81ff057e4abc11d82330cf22812280c8ab07ae51241fa942507ae3264a2483f5120e452c6bf88e907ae51241fa8907229635fc07285009aff4ec46bf81b08a030fcc01d8501193128163058a05250224ea280c60b02ba07fc15f8501140a02ea64ccb6506c22f2a3f5c3ef27c632643f583a31942274494081c499431eec1474a8b87ae0fd4483914b15162e3a64cc64b0eae095a600d46d180121ce650836126a621ca474c3a501ca485245ec70f0e4224ea455c61917b921ce64c836119e9218612093871b524f7a2d4c3b9117914061f393e0860300ec3ef830116f6563443043018fbe00eca1787df007641ec5c782db209a18245f38b6505de41748fb85dd0bbe1c741e68cd51e4a2f2c59984a325262f7445587350c3603d43d283b7059e21cc06980cd06720c049b38a2f0cea1e3428191de8603076c0f38301141623a42d48705088a1402439c27904f6079c1d58a2e87f349ec1fc428da2ee21cc11f828ca0f700ec75ec7df209a18245ea8be712ee54526f3c3a914730ebc1728a2c8fbf28e43ef803b058a027c94186db07124d5c101884313461a0c32e887c947300ec3ef8a391bce2e3c1628b7b07962bfc3a993511f022f745e586a10d5e128c3c589870a0614ec0728bb1245a3af27c0c53926a24a5c2ee81d29bcf379c75ed3691665379e1778cd50ea30b145c78be705b62bfc29c935117ba4a5c92a85dd01ca40343a883a503a536b6162809f0db64b8251cc03b03561f7a512c36905c205fc7a649f9837e2cca3efc03b16ca1f7c5a648558a7227e23efc7df10a927e631f8c35145e282c3e0956293db0b5404f93569157188429c886726122034505865d10b619d416a878490ab21545bd89df18b621862e58be72a2a2f5242ac1bf16662e3c1ac9491120e452c49e8bca8fbf2d345b284ed13e206fc3ef47ff8a72280c0eb87151d7a19723efcb3316f61a565f38bcb06be178e8a6893c8b9741ec98f44ed8a724e947c0881526f10bde1dd835905ee47ea01dc03b177d081e15f85ca829b0df434a814d24e507ce102820706e20b241e681e305c213b418a87c3029a07ca0f8c3cd048e09dc8c483ef279607c451c87570eaa349c2f189f88f470ae40ff94c914ca0dc43d141ed811e00b205cc375100a54c404f82bf228e07fca648233017229c407b81ed00591e8e07c80f725f200b2146c3cd05191a5615c82470d291ade2d28e83142e217a1a7c3eb069d1ad630d80f524fd0d3e1648dfd10c1030e0a68153005900ee5d080c3037e043401d4135871246a2079c80507de0ae41238de7069e27441d182e7276900eea858b3317ca2fa450a87a317960f5ca0b86fd2732095425185070c3622ac4d389af229624a40d781b1204e12f409a80ef01e600ea061c0c3174102f690687cb07021c4405e883c84d30fbc13485dd254e21ac3aa80bc8d2b28949b5463f8a9e502a2e5c371244104964e892a6818706fc5998be5179619a45b283ef01864f4c5ee8005171e3004319826916f617749569320800b0ae412383cd07de105c08f812504ea462436089d113da0012061c1bf16662f943348b6501862f9c2e582b117b9172e2788b8f07de06fc599814516f651b49068381285a1774953869513a2027c15f939289e34a4440287df06ea17942ee87570eaa1ffc0e287c72a5e2162091c3b706be36b2061c1bf16662f943348b6507de186c28383d7142a048c5a69485120e2424486914b11de474c8c681b1035e1db43b486b701ca03bc07986b30d6a1cd439b809f057e0abc970823f171e172c7a1835d02be1884061925709e20b7c31f47a396662f945f48b4d07ae505c92e41638bbe1c449458855017a1e8a007c163001e48d2600cb3317ba2f9c5c7861906ba05943f69253071a4ea22e5cb3317ba2d345c785cb0e8d0fe697483f907aa300275ec93b23653a4630c89c48ad33b4474885691d7927fe0f7802c92370eec8ac8905252922f69448da9292121fe1e589fe8fcb18042be442987d61f94436891b101e20543a593410f190e7eaac800b0f190b7632e885e81e31d3c87240ed908a067432c870304820eec1ea88b7117a474c8a88873073e3d0c9ef842905ba03c407680c30cde21fc46481e0a8bf24f407a88bd073d19661ea835905b61964a48545b8572462290ac2bf2429515e22284f6a8a30f343918e12a897127c351849884cb099420d4d699006009a657c3c91ad128d63378a34959f32bc56754458bf236829d2c539274a50de3209436a6f3203c49d865d26f150de3a78a1a9acf144c6b3542f8a72413482e9521017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c9c68bae96372f5c2888bc690b7559caaa83d5178a2f4413fc50504fd1ede0f188b28c1f16cc307434987960fc43e5863310b6038ca4d87b685333cdc2538298865b2f242d58bc684bf0ee412f424984923dd201dc34916aa00ec1a48a9480770d24196803b16d20fcc5648bfd15c716e45b0403b86920cb45b4803b12e316cc182403baaaa2dac2fc8b3b16be25c428986131dae27ac5ae88af0b72255c5b383d316c245445ab815712160b841b4935d21461e9418c941f101e0e940f5820f0426510c01d434986922a5c1a4907a91f3144c67b44ed8bf22e021a4c8f906920cb458e83f309da2c6c2c085b915c62ff468c903316263eec58580e50e7e44f41ae919896371604587957d16362bf63098511148913b61e581a30c4e0fc46c584ed0a72172c07193650e9e27f49f786491e56216c9e887730ede3fac9c090a51c0e127457e4b1d801a2b8e1f98adfab7e00a247cc8f9060a0d24196924d0b662f3c8cd8bea957b49645d548f986920cb41f98abd11f22b7c57185cb159123e61ea83f32afa228c58488f9115e2ff47c04b098bee2f0a55ec34907960cb455e8adf1b162b8e2dc8bd723362f1a56fc3f317fa2b262d98028957b0fcc47c8bfd271a00a455dc5b1176923e6abe880921aa243c49583ff179d20262fa8bd887d32c74562938f16110d261968349155a16041f983d515563b742d9802911f22a8a1a4c3d5065a0d2418283e91112235c3d285230a2614742d985ab1aba35bc9cb8d7a87d316cc5f7434987aa0cb41f9955507f6243c49583490bf23b5c5e78edd178e0fcc1ea955507f6243c49583491dae2f3c2d988f900510d265f78bd107fe16ccab3955d005240dc987432d87d20d241968fc3152d0fa61a4832d07d23f0c5aa43e987d2466c7e18b7487d30c147e183e886930cb41a48809152d0d261a4832d157620245aa4abba3362dd4404c38107961f2c071949b287a48321a4c349065a2a5c4ef8aa886930cb41a48b5513be2d9a1a4c32d06920fcc20a802907d32df451885ab16ed0d261e583d507e6277c20a946d169e00a4a4d85f30772184468688ae865b0d2419683e9060a2a5c5aa852707aa235c5c043e986920cb41f48abd15c62b2435e9169270d0fa61a4832d16aa0f548cd8b810bf2497462e432d865a0fa44048abb152a0eec18286110bf22b06ae28a4495770eec2fc83050c22149c3238a4515bd2026556880916d50cb65608b6b0bf248441968abb15964972196d2110eb60fcc16b8ac116d6149c196918b0c22235c74e83d318990cb61c08d1902f2200c1968b5695831d6c1f982d72aaa0f541fd890f125633142fc925d227a31948c586110c8e2b02632c3811a3205e4401832d18c933161ea955507f6243c49588090b023dea404d19b17a10d261a48ce316a90fa61e4838103460fa417090a3195633144044ce39fb22d9a56fc3d316ad0d26811830521ca338c56f895328aa01ee03d834899c70f546718d090bf2235caa08a070a06148c28e87a50dea16ac6738cf1283633fa671c95301c61c6439a83d511ce33ec2fc88d72a82140c291851d0f4a16ac6718ceb283633ca872d0e520460c141ea8fd917da17e446b9541140e140c2918d0d0f4a1bd42d58bb328362f5a811d023152e408c872cfd91551408e811907b81c61cd44738b74a0473f64aaa90d5121e24ac5f68ed717993f661c0943f12a53f0e1f886329f0318440144f7ba27a2c427a6c5350e3e3002199c6212192200c4e183329ae71d4c8c248f185b60f646b988f089cf2054407865109cd3c961ee92449aff0b6c1de89091afe45dca7f4edf8ea61e2a75ec53b093d39b653782aa9ccb013c4214dab8a7612726c3c6071fb135fe4228907121223fc8a894bc8593071c1648ba087f30fac402837505e305c4a7042c996f60b240078be8859306fc16a82c9057e0edc21283fb1212542c1fc8b4d16ca0bc45f243f987f22d348ce8b6483671cfc07a8289036607dc93043f9876e0fe2273c4e7099210d48114ccd802a00440c44c41879e0eca3b9c77301c527c673684691cc91d96028843e8d2b504cad143f9999a31041fc8d868abf034c9e443018d4e071201dc1c50eca46fa007c00f038e2e82007c1bf001e0c044a783f3001e50bc01d43018d2a0c0400783cd01ae1c9ca2d8b33259a2f2c2af8b648603003c1f9803b177e0c0482685dd252d1f7e21591d08d2b0fcc34a800f13e2253c01d46958d2a253c007469587e600ec75e8bbe801f1a541e5800f1b161f7a64ccf810d5e02ea34ac00f0d2a1f7c38d8c818a6a300616a94809407182c38d88590f76362c1d093e30a720d1ca3e81c48fbf071c5d081c70fbe2efa34ac695169921a638d85391b16280c1d0874f10d21a843c14a8b81ee4b223a8c2e7029e492234ac1c716f606fc34a8a8b001e3354599875116c92a2e5bd8a8b001e06ac5b24a8b837e1a5634a8ba09443460427382f910d5286e29c936501c61a9c5014a05858a182c38d853527c63f0c42c47ff8a7250dc3ff49f981aa0f8a4c1c1d70fa922ae2a78cd8801f071c0078ba090e7153c0a38621144234bc40687c106651f56297941a801f003c5f245018a02260c38787210f82274450d400f801e2d3234ac69516651f0e2868f7a8c5314bc21592be8a034eac4c18a030fa61d5c50d43f5917a4d92007c00f13f1) (ReplayFast.packedGroup 6 0x1edc459802918363fbc61f83d50bf248dc37a8c809167058c01d81ef18aa1eda444c8b306091ede59895a50a9e2c9c2e58157206e41543d288890f6e0c12444c97107aa55546108613111222bc2858c2492e317e459c485397f216e45f9470f814232da1bdc5f5165d058e3878bdf0e1e214c0f7803b06f62cc41ee8163173e2f8c9c88bbc82c72e7c1c08163251e2ef4a188b4a86f71c3c42981ef007625c4600837a989f17e45f14c2f969649745f1437b9fde0dea4b8cfef187e17e460d84d7121e24ac89e8c2e8e1f214c01d870f174625c459a8ca52ace313c1dd8bec98a72f5c2db8bb2989f0d94506d307178125c601d81ef10a61c3c5d18b351fde20ec26b8bec9077314c483470f90a607bc01d8c4f0e1e20ec2038ca5189a249681e8bd0907732941ea89248e1f283420383d507021c3c5e8869d207a22245038a3f0a061e9437a913b02ba20ea387d47707961f2c70087210e1e26ec4b881c4941b3fbc5064ca7963e1af459c4c4f90a607bc01d8b27189e3294aa18ad2994b0e043e59354989f00ec0f78853164e3fbc34e955d15a528ae293889090a728ac5ef81ef10a628ac6274c9d9aee16e46c14c4f973e30062038bc8945707bc4298c01189e28ac1ee8bed17d60eec8148c53a29624f45e64a2b880e0f745e88ce50bf240f4aa0854f02ae28ac6264c4f974607bc191cba706462e6a600c8531802313c5f585b917fa2f5a627c1ef080e30665fe8ce498032e8c42981ef17fa2b8e52d8ad3932e2e6a429c03b166200ec0f78853164e2cd4506cb2d1672184c28885f907762912492cb2b27222ce2429c03b17fa5692226c03b164d0dee6a983231a8107be0038b54811f071c1824007811e07bc492808f03de00ec1f2837b038e275c226800705a61844627444d90a61134445cb6b28a62d82429c9df16d511360e38b2113ae11345b58cb916ad11362fa8b6b152a2d8c7f78d0d1c0d023e0f7808f13a63154571408f807607bc6298b2116b230045ab81ef18a600ec5068b2116b211344458c19011e2b4c663408f87ae0eec30a838109a228fc89d81b1273e05740728cbf195a45cc0ab87d110a6023c0cd4c1983de314c01d8a0d16422d6422683d7147e44ec0ae8dd116c130061eb8a5d02ba36f2226cca51116200c5b385b728ee0f5c1dd861509a228fc89d815d16b62d7429780d708992b5604f926a911717e444589d3196616ac182488b860a0f5c1dd86150bf216ac60c888a95a70f5c568ca3f273d222e4458ad0889b4aec74185a509d211343924a0d98a607bc01d8a0c959f23f44f6415382a6066a4c7c98f13da027c10692de941b2c8430a8b5907ae28343e889d3159e027c6dd92de959f0f5c2fc903d246e140c56a86f5159e506c5804a0d96422d642fc8381141a2b4c62a8ca7194a32fc64e939f02ca22dc4c891510a06511437a8c00994f2014a114ca58b562d8a569cb5916ce0f5c2fc925d167528365908b5907022b4c62a80290b5616c46538a0d2856523a569cb2116b20f5c1dd86150bf240f41fd92371112140c56a89070dea1e94567914b2276057452e883b00522b4c2d5888b8c8e330241dc3811006169441f92bb1d0613a4271949d2b6118ce1eb888a82c71f2ca368633241a54842ee83a90e22058c1a3883b0d3e219a629c1ef18a62dac64dc3cb25dd31561c0904526aa26f43a5935a98a707bc5b587cb07024d54571cfeb16c525c6364883e83df2da40f781c712e200ec6648b3b15c62c8430a8849152a4fdc5ae85b3231640dcac24c4f989e2cea628c5b32315313e5b38e9d152907be5b4803b199207bc5908b5907ae0eec81485b9229644ec0ae85b30b7a2d847ec8c51189e4964ac24c5182ae0da46df8d191951313e2fc85b907ae2d846288b5716760d74a9c41ef96d22d9c01d8cc9067e2c8430a85f90b6616f42dc8c4f07922d641eb83bb147e06bc0d884d102ba03947c0815722e631441b491b71b7e066c0f78ca5011f023c6134c5196ba2d8c2a78157206e415464d87a52431313e30a85f916b20f5c1dd925d09a231546278c53206e3142664cb6b1f7641ec66485ab18b6330a83dc5b316c532ce56881d11965408e2fa8b609fd716ac5b04fd980760cfa7e1c51b1c0d221644287469f772ff47c0cae316d13dee39380d711ed381e0b2899086ef0ddca4b429996ce14445af403b853200ec0e08b588c9b1934a674299853200ec0e08b6e85db068c9e6824b05d933fe5c08b3d1d3a2df247cc52711f1011611a80452a490a660df8298869327f48c793c6853307041a4803b053200a42d98cff02ae2e943e88ef499ff0a6401485ab17390d260e0803b1c0e0d2414c8d30840b08140824349869233fa703c03b05323f64698d57100510a6631283f10346189c0e0800d1a620b5c70380e30532151431d90a49c0f070469ac4151b9d34c620a81c1206603940bc91cb001a18940d185cb14f6373c83e8f370c762a6c5d38b4111522e62684c62507e2068c071936505324c9a67fcba717462e6c1978b4099f7144c07584fc99ef2ab45498aa1065e2aa2678cd310b6616c469a4ceb9736142c5cb4ce78b5616cc5ec4ce39bc62e72662caa9155a1af45494c65a2a2378a01dc1bf0075287e21b8435143d31763ac86a90b3d22ce06b871f2b0e22ca0a8d17302a204fc82a4c4da60e508258ec5b30b7a)) (q (ReplayFast.packedGroup 6 0x16dc5a58a81168512e663e8615021a327464a8c9d07021854aae8d1915024a9425c832518a53276086955d069a4a14196918b0b562af264ad18b0b5632365eb8e9d17b531f60868c7d0702054c59785ab0b6e462c640cb29150351dc40190c91502274263ec1532b4931de3078ce717c131265a485b916a1311e3098b2c89732f4425c8b94987f16cc5a84bf18bf22d4a582d55d17e216e45828d8e97e3557455e8d7c960b1efc1ed8b92957b1efc1ed8b8a93f716cc5e747cf989255445f847bf8a2603a48ed479d82ca4ea2324c2e11ff6030c1a2c1a71dd9054e0df8153070207641a280fd01fe030c18d86490452210a324c153070231f41a2c1d907020fb47be818b063650a41a28649041e089415984c3107d192615782a90eaa08541a3883e83b31efc3e7415382a60704313938101fa028c04d8c47187e00a42d985b11901054e3ce837d079631dc0a98c7d1efa062c0ec93c70eae1d543248abd06360b9458241d99efa062c1e593ef296e07646468cd113f61922646c17502de0fb40d1892313ba093479541d9879618941f6946703b22af23cec37d0f392aee2d98aba990316ac6b0479da6ca31dc0a993ef18fa3df40c58c8101c627443e2879d19a250a482a959d1246037c05a4c8198fa3df40c5817526ca31dc0a993ef07da23ac668831b2852248c63f80e3231e320410a8225055132063138c8108822c042a3911d21f2442c9768e729903126c24e91fd09aa26aa63fc2c1201931f607e80ff0186552a63bc2e102ee0da47fd8f7d2a9603f40614c5da95e1e120a9c17902a6311e8e59166987f4f74491802d01224b7a13dc5f917dd05661f793cb07920ae40ac8dfd1fcd05661e482470572035c06789e504f609d40ac802c8e771d4c3038621010a203440986512756282c3ec84350e7530e61a68b8c98372e4c2628be083d3306c59c40cf849a03dc25480cf0169056607c8a3881330354016843702b202640f44c3397c64e7c5ca4c258c2248a2610cb35183727ac5964c198dfa409a5fcc6072b76571c27185510ca11f3e3e78bf393a2038a101c2030d9208ea588cff70b12442a583c5df24b52c160f589d0957b0fb40d18edb0c920c6250fc54f0346181c66c84a7143d27ee101915493cf0f0c9f449e58572091c1e492f293b301f41a449ab849a3dd24c7c6df04791c0e2038bd086570cac5c8437781ae468a047c377011d192e9478b3125ea2ef20b1d48320be32d4746408f82c6023c01d81ef03da2cc4224cbdf16960d845e441ed82c607b422481c7007607bc381864a8fbf1b7424e464b838e00343258c5b13ca5692224c1ef03da17dc22492f522f21f7c0b14853a2a233123efc1c7154111260b181ed0076071c224464b95222c7c9508b388893003425780df0c4e4edc2a28ec718922a420f6c1ed06ef0ddc0b143799166356a0f6c163038e07b213fcbc30b722eea0f6c1ed03de09fc1bc956717fa55ea1bcc379160e265c58243799a1a224213fc16303da07bc01d827e865f16e4555427f8c4227ec4eb800d06f2189c083832f0a9e181c0ab90370afa37c413f89891602151c32584a708461b846e58e031c22039c4169346865f557467b92a5112109fe2a786211be2282c62e844883db058c0f7803b13ae09fa04bc09703d909fe0e38377165618844fd827f12e200345808c210c261f7c315427f8c4227ec59c800d206e09fc429832f18651f7e4ab91510d87329c59a427f84fe2c7a2afc7890f161b0c328437787860dda197cb39065e2cb213fc32f188e16e461c416382c607bc01d827f166217dc8bc8bc884ff058c2af8bbc82c7058c62a827e8e0717dc8bc92f51541172e1c087d12126055c36c80a10a7636fc4d5859d093909fe13f87df03de157c0b185cb0e06263c2fb9179179e16f455e498f8bee45e45a3885bab66216a381c5f722f230622e5c27f0fbe07bc2af81630b961c0c1ee93a7240a452c49e8d6f24b216f46ac48b391fa48f2381d3a703de0f743818889a29624f45dc4703920e4e1c63f902918f901a647d89af1252269c382914b0e0603d428285bd097a490c792865b00d22c323efc55f1b9e2ff4aa1827f173207bc8bc8b9a8f6f2e94226c5bd172d09fe01d81ef02c6157c22687b70b9655143ef83bb07aa09fc59647df8abe00ec59547b78b962ce22afc16303de1edc2af87df00522e7c4c7888908120cb2444cfef1b0a3fbc29a893d2296241c665871f01ae0b3c459909f1aaa46044ec47df8abe1edc0b181ef111200a44f38b11189e14d41ee86150fbe0eec5f988b7229645444aa90291bc618ac6c1850b1ac52fce49e8bc88fbf14d46c28c57191a359438f87de96232c442048c9c962336742dc8d9093cf0f2c6c54889973e157e0b18c550abd211e07a80e71621157e0f781630f6e2fcc2e58621239634645fc83c9060a1c7c42380d7059e35542af909f13ce14d4505817d28023edc4444bf987ba2fe460d854f0c0e055c81b857d0f4a3094aa08d8f0b7a357a612c0f5127a54f445b914b0a164544483944f270e31da60dcc1b127a339260dd55507ba452c4839387183640a45a84c1b991616e464a4c01958616e45624bf9833a173c2fc8bd1172a517c5a94bf38f6e058c0f785cb1b9e328c81b8bf31a8e16f46964bf387ba03d467591da91670eac1d0884706091ede0b181ef0076) (q (ReplayFast.packedGroup 6 0x274c516815d035e22dc8a59151120e4e1c3e28ba6863f2e745d68bdb24ba55045eb87a5291d09fe17780991fb2097e17781250702026404783c307ca102c0e385ab04be080c5518abd178d08060f582ef0132001c1ee8125011e18442c2820114ba20140ae81af0b62452c483825f04fe55541fd427f87022c74a198c6a84bf3a641e194c304360022100c2ef01320494047820113a616ac5a4420183d60bbc04c800707ba049404786110b0a00ec31382010b62097c0ab87d104fe55540e68a2d02ba271213fc4b9271631aa12fc5ab0b0a2c746458ad118cd0806177812507020264047800707e60f0c1f2840b038e16ac10082038fa25374a204201958628ac64341eb824a07ac2f9946c83d704944ef812519720bbc04c808f024a16ac64d8fef17162f5c7e18bba824b04941778099011e00ec2d98b368313026401d8b1e824b0bbc04c808f0b6607ac09280070312080c1008ba4840716cc6ab8c571b1d080620489fa83d7071c09282ef0132023c00385b304f60f7455587bf179d06261778099187e023a092cc5b024905a64af888f270e2c9a0a9c93d178d05469c38da904bd0496177809919ce023a062c5ef1e510266313815304fe026406283810fa205a44d081c7145a027c15f87d904022c9c0928b1f12e22ce4592818907a6054492e9093166a1b7c4d292e31b5504961c081570d7e2ff44f18fdd145a0804abc40c5813209fc0ab815313422c7c59b80c51672308459686131b2a2cac39d956c813309fc0ab81530c2a268404c83810fa25104516819103d60afc3ec815d04060804092913b229625540b485cb03120544ab390930c561b7c281941082d3055c41f4125934209fc04c87d9057e51040f58a2d0fa20e040e3815702a604942f98ca322ae172a092c27f134202641008a2d0fb20afca2081eb0702055c3e881c702a605a409285cb031205444e98615063e4e6c3154201857e0e040ab87d1285203e4100924705520ea451d45cba9723f741d482e324da28e2092ca2d02ba18540928c7d0c5505a613f89a1013228b40ae87d903224d840e38c611322140c0928c710b624a5c63581690971049634e85cb273502664d087d91856289409283b904fe268404c899d0bf2291c5f08b9302ca4e7c4c888b70a0616c48a88bb511f6378c5e14a4784fe26846158a25024a02644ce83b907ae40a48a5913b02ba28b24cecbef0b662f8a04cc3b907ae18548e58a2d02ba05f489d93a9116e452c8a8899d205223ec5e180cf013104964d081250fb22cfa092c27f024a28945a88c5b16a62d1caaa861507ae40a48a5913b02ae01d40b2890f169624ac39d8a46945b027c96f4a2584fe26840e3861502ae0df404f87d916822e0cab983db17fa066c5d3815d035e22dc3db9151296a23ec5cc49658a4214445d547c58d7a2e8a172cb83273e2e7a092c27f1342071c0ab837d013e049406287d905ca0f5c3e2819b02ba55fc89d47c587ae1f144b2913a8fb30afc1be82e103fe53247fd951b005a03dc126921485cb328c30a82e5063e18ac2818cf1033605743ec8a25134e452c0d783db1a1e16cc68a4a25878223ec35e8de31a751f666a985b31aad0c7e4aa895718fa452c8a8831f0d7a344c9cf8d4e863f354c0b28d1685cb31d42d98c70818b0afc1be81570fae52e49b8831f283e50a41d482e505c607ac4e88a2d15160312092c9a1013e0df413f815717fa28940cd815d024a0f5c89d914b13921f1651f8b52824b26840e3827f17fa31f42a7861502ae328c315812520aa4e6a092c7d90f8a18840924c7d8c2a25548a5913b035e0f6c5c14c738b624e2cac949a186fa054c31389a1039931be8a88c6d972a1af45c849a187862682615cc5b04fd2fde18785b3161218aa3e5cbf7185512e66398c6118da3f0c638427f84fe12e43e54b1d98de16ac63847cb9892054c3e5827f097256923e5c27f0f96277c3e58aff18ed279e3a98c992b951f2e30a827f09721f2c1eb89e717ae2f64a42890f12564ddc5dd80ef1639279e1dc85f50b7231dc5f580ef20862f0a3e5c9e7173a054c31387cb021a31f23e5c27f0972373c2dc81c7155512e61f783810f9651b43f5920d0bba50f4436427f82a609fc25c8b1e948f291c5a244b984fe12e4617cb490b722d441a68c018b562d2a25ccc2f04fe12e45498b4f038e2d045258b4695872b0c6008abf18a716ac4eb8aa4985f09fc5a94c2198422ce258bc7530f1120fe1c09477100643243ab875513a24d6ca5d883e84ff054c13f95a5165e0e042d585b719022cc24f5caa90f1b27ac550431d8dba1e3213fc61509720fbc13f8381063a0d34942832d26a250fca168801068e29bca2195b5148e36544aa914b18650c761c0955d162e314c18e8ba717b60f5c2d585b7185e2a045db431d8702314caae831d1929314e6298bd7150229de2d58bde84ff185425c8877146e02846728c7722363654652827f0a7629da652c9eb194929de3108a77101a3c5c32893b2994b2fac2dc8bd6992b0e0464a85ab0b6e32945408d4113d6353a652cd2d13d634ca64ecaf713d62bc258bc1c713ae2a942d58b0b162e27ac5894c959a9227ac69f4b05a73e462a25cc4b9160a312263ec9e703992c1608684b919ce462c57f810d0972339c8c58d1918fa55746728b0513d61efc1ed8b9089730e0425c8b490b56) (ReplayFast.packedGroup 6 0x18940d184e31efa03f407f87b50d7e05d419e8f4f132a038c4c493ef23f2214c2a9833b013a3d420bac9c301c5051e0a7818b19d900669b281eb003206fc0fe8201157610ac0ba8f7d14f63d441ec88bd27ce46d40a384a712750f663e280191a1105d621589fd0032181c1f88625034605dc0ba816f296e4fbc32b85eb032227cca33849a84034d944fe83f10c4a07ac1008f7d01fa03fc3da86bf0fa61f044e8928103ae519c1ec842b2966126c049c55301250f660f58019037e2aec0fe4201a6ca27f40f580190c0e0fc431281bf0346189c0bb817502de52dc9f786570bd627cca3382010856126c9c080fd012508069b28625034607ac303801902ee4fbca5b817502de195c2f589f30d5e0fc4a3381bf0f8a00943138547036a064c0c5819113ba10dc11c914926964c0a022c3f1037e07ac0d1802504020f3c1ec850326ca0ffc34e80451efa543c53d87d51135011601281eb07e218940d1817702ea05bc9f586570aa2064c39d94b710320f8ca3387730089226e3e58f5109cd1a7601281eb037e08041ec936526d20ffe2818b0108562294071845314fa506a1f1c607034605dc0ba816f0cae0f8ca72910687b3009410083cf037e16040fe861103d64d941ff869d07b23df4a8787d52b7d214e9f389888fab0fc40d18a291e4e038a1ecc03b0c2206fc0f581930c56257c44785b307b21cee6e989528d3b00ec0df862b12be223c3ea869d100a1cea3eacabf193a2bea3e5d4b72a3251fa1ffc201037e07f4312929707fd1afe303857d0afe154c21b8cec87ff06fc2c0861107fd138e30381a302ea05bc09e86571db60ecc2f5824d0f6a248c21b857f08a652c46cf84e30086547a1ffc62b10a6255a100c1bf03d61f141008503160210ac9b289fd19a50fd60ba8191257d0a260c58155029e33b2100c1eb0f8a00640df858103fa18441ff86bf1efa0394315895512b2257c46f8705231a223c1fa803b05ae1cec5788acd15ee1cfc144876b0f8608040fb86b315da0dc49dd47c58e36286a1facf7d0c4a03fc07e87b50f8a1d441fa881519da4eac0eb89608f8b3df407f80fd0f6a27f400c83f10c4a52dc20594b32716154c0eb8ced0126519c97346bf837e07f41ff89fd03d600642c0861102ee52dc9f786bf007618ac4af888f0f890f661ec8af88d7f05bc0ba80190c0e0fc431281a3036a064432b85eb13e6102ca3392e713b90ffe0f58019037e1604308862b12be223c35f83ff00761f1639d85b315f11cee80983d8840318ac4aa88df0d3a2afc566820115c90ffe9e38f7d03d603fc07e87b507fd1afe9e381eb037e1604308817703160ffc54d869d804a4ffc56588ae8caf181c2f884a91b0d0ffe3ab875511d2075c1d1857f1e1a10d44e843ed87da195c2a7862302f216847c38079020a0ffca5484a9015626546cf43ff87da153c31181790b42181c7c38079020a10ac296941887db153c31181790b420fb46118f8700f203f41ff46578a9e188c0bc85a11f6e1ab40d18f37094e075ca5495bb1f0e4d24a4a83a11c0117be328801e8b9716cc5e144b982aa10dca749148813b181c009801102aa10dc6c3819b0bd6010c04e889b09c9103e356905a84bf23e412f440b8b6616c458143ff8f6a52ca1e1c0e3279a1ba46ec43978142103a18fc7c901421f54215852f28961c8453642e98a3a359a0f5c1eb063e0ba40f58397078640cc0728b4900762f645b0835f1b8246421e1c397037e339c0fe439785d207ac0df8b4915462d845e39387121e24ac48688a723364e0c1ff8bd71776280caae42e983d60c7c0df81eb072e009481982b1081603940bc8b7716922f641748bc70c26144c1fe8d71120e242448780b701821c148a8892b17764a8c1e1862b17b620342e688771a5e40bc390842d088a4f9c458440b804a160456e8b1516160d7ca04936916250e5e0df81fd0c2231dc0f581bf15464da45a48bd71d3a0e5c5ed92b917750f6656b83d5270e522456241eb87b2070469a81eb007606fc1ec903301ca102c20a8977097113261db895f111e0ff486a835f16d112e62fa829107fa243c49583ff1351102e5498a9507aa4e1c48388df1ee61cd432b832e83d706fc2fa83d9206605e420581eb082a0ba41fe890f12560ffc67242e986ae0ba414841eb804a2cf45ba81eb0772184c1ff88af12be0f4c4478b6d07fa0d5c174440b804a2a5c5509369082a2aa4555913d06be565a1ecc1bf038216ac01443c382f22a8c1f68c23178e039428983ff0b9a2484817431f83822e72148c35906be2e4a13fd42716b9097e1488ada84030f647b941eb952e144c5ba4189989a2832092cccd2b4e22d407040998f2e341a012c2ef013200ec09281eb004a17cca368970804b07ac1778099011e00ec2d58b2f05de026404785b104be08040038189048207ac09286110076055c3e894412b3a274c0ed802507aa0ee49c388af10c2054448485030dea02dc25b915109921f2c92e8c2c804b307c60a80252716305a12fc2ef0132023c2d58201031207ac092803b000e2cbca2094b903b61bd44308b26840716ac5974201878607ac177812507020264047803b07ca503c2d58203165d06260f582ef031107ae0f582ef0132049404782012aba559c0ab87d118e508060f582ef0132001c1ee81250702023c308820104be16c42d5827f063e)))) (q (q (ReplayFast.packedGroup 6 0x2cfc5a88a2716a5060e8a58c2f04a62cea0a9c3d705e2060c2fa955d02a6241c9c3948916c228144044153a29608040a94183910a0bc41eb86150c56060c1878907270e29a4a448b61171636b45ec430fa2960c3c0a9c15316c10c3e29a82c5178e142c5d6875303fa4fec5ed8c6917b1060e17885b9061e241c4d3938714d249d40c1430f8676185444285b70c5616e42d582f1004a452c89d830f270e24248a8927519ca280c5e8430f82ba12bc3ad810d0a5224e44a38639061d0cee1eb957f05e20f5c30a8025227606c449e815d110a18ac2d585b90b6e13cc4e4830f87ae06741878b6916c62d6c50188030c42028436c8a6b055a20e495d8e83075a1f8a187c3b9058a0fec484915124ea40343a98183047e37e490f42f187ae00945bb89c922962dd4012893d03de16ac2dc8b79069a2dfa12dc1eb04b655ec17883b7061e2d148218b4e861f55ec30a8885031218aa178c02516fa2dcca188b3c84b707ac178825b18922d3c5a485f5168e44f42038957167645443f5927516a5096e0f582f1110a0c3c5eb87471212454435e8bdb120e452c89d815d121a46348bb91d30e0a0f5c30a819d178e2c6c89e84070b9a173c81187eb101231dc310825917164c7440b873528ae169212cc35f076e0b6c47f823f06761cd43b4876b04b60964413928c86770fbc04282b30fce07dc179430f85e2221430a85f50c5616ac1db83d7061e0a641fd8449120e24248a59151227624f493a815d19ca2f4440189bd27c60ab482483a10d6d0c3e2dc85f50e8e24248a89275061e44f45f587eb17d90c3e67287eb17a10bc60128b7d16ee2cf42fa83b906ca14445ba42d581421b641788ebc83d70c3c00c8b2b004a0b540f593be861f0b5400c8025165e56942db8b29014229ac178cf6d25050b5600c814706f605be00c8b35165a05bc89e4253927a2d1a0f5cb1f12ae05a48a88b2105aa31fc0f58bf484030b140fed00d03d70e944f3418fa50a2d820c1c18317262da40d58bee8307280c5b59285172905e61f5835482df006458f895712be45444478ca714d24e1c1fe8b2516420d7c2788b36828f009459140ff82b6069484e409386ea54c41f382f1005900660e08018808b037c07f4019808a0fc431281bf03d6068c0128019206605e463d854f0b42060c53d94f500f241f4a8c810519b202c43048c408033011400c81bf03d600940fe8147079e05bc187863b0126543c10092dd0b660fa456b4093803206fc0b7830f0a0607f406f81eb0c4e4e047be819313b21cec049849d29a251acadf416f803206fc0fe8147004a0f3c022803b03d605bc0c7950f04021844ab3862b12ae45442e584c926f908063ea9364831f06fc0fe816f0032037c0f580250c4e4e047be81770326276439d95bf031e51ac2d88e5729a2127431b418f9d86511a0b7c019037e0114313854505ae42920a3c045003218940df81eb034618240a3830f0a72286c071936514a6215c38a874f13e630ecace818b1ef9051e06f81471462286c071877101ff03fc763414781be189c2a283c305ae3a9c07fc5b3016b1d0c555409d9e9e55a42bf4045a6d2011400c81bf0c4e151418780e329ce4292022d3690089024eac8840a808b06fc313903303fa18447be818b02ee00640229567004a0f3c06f83f103d6068c2a2830f0c56255c4af888f0b62024c0b784330862248c071824d13a202d41d9879b2b39024e0128b71172e29a46378c62808b00640df80df03d6189c30493690a8a01140498433013a063c071409d8c4a051c1f8903327023df44ec8923093a0934a3380b52b3a12ac0eb409383d606fc00c862726d21514187809d012603fc2a78f8681ff07ac00c8609008a4da40df86270a8a0c3c04e8093031e4f1c07f80fd0f6a080402389c1087e53249f74201837e07f430880930032552c1ab8bf712be223c1fe8cf0831f18940d18c3b0be2154c2a889c108722742049c019037e0c3c313854501be009481993811efa07f40bb81930816395c2d88636808b06fc00c862726d215140f58609008a05bc07e80ff0f6a3d4c2bd8093257d05be81983f51ef901160f5804501fa03fc3da857f0fa61f045f9404583d606fc00c862726d21514187809d004a40cc9c08f7d03fa05dc0c586110afe2fdc3e987c112be27444478045278d02761f884130f924bbc0fe83a301c64d946ec8ca113a227f433e8dd31622063c2bf4045a7de0dac9728b96803307040f581bf004a189c00c841307da40ca00cc1bf03fa0fc431281eb004a011400c809d0a06148c2898201067605bc215801f0e2e4d944528f4f28ce2fe2100c09d254a01120b7c5b31ab902760128019079e06fc1f8862503d6068c04e820106764d940b78f7d2a1e29ec7a887cb102a203c27386511d86094c42993e72b76195c229804f26e9094e0f5843512761d2c071416f804a07ac0df8019079e027410093650676181c1f886250346189c0bb816f027a4faca5b93ef0f963ca41d9938113e6094c0c99467002607d411c433b92a60e246e94201813a00640df81fd03d64d9416b89fd0402342484c81770b123f52100c1bf05ae189c01281eb26ca0f3c1f881a3100a080419d8f7d2a1e29ec7a895191e520ecca778d9e867710ac0c58191180a4e2a100c6272999027601280190c4a06fc0f58627252e4d944fe83cf07e2) (q (ReplayFast.packedGroup 6 0x6401282c50ea6054c0bc820184b256920b7c019163e2cd404080e502de2c841ea9387120e237c94c8b2c82df00640128b2302de0dec178897082f31c6c3c441538a6a0b143a993510ff6157a0a8c0a10c51020600c8627039a05e430a8153010205440128b6f16822e6c1de8257173217dc8bc8d9516b208045d342579736185429a8869174e328c12b8b5904b624f45cb8c65116d095e29a886919462e9c1628753130e4034179824f19d6095c3158a61174905e600c8b2702a709ec0a981790102054417285f70c2a09fc8bc8b4710b6215451889fb179109fe2fb802504fe2cec315924b12be2dac44787ff27090b965a28b5d270e2224483427b82a605e400c8b1f165605a65908169277d07f62fb917882a705e404081510ea60b141f792c902a6028429d813101c21b7443a4153858a4034127825703fa559c00c802504b218540a981bb0a0618ac0d6888518d22d4212bc753252e17942ee82570d9a4b6c3c24253963e2cac5968d95167107ae44389868377009459e8b7316ea36545c0417981020544012853510d23164172830f037602842158397040e0bcc95f849f0932512c5fc807d0d9e1e9422987dd2a061544a59814302f207ac4ce8291122107ae01281ef16ea10245c041bb861e14d44348615004a0cec0dd81eb063e17e413d8b6b04a62f4218fd5850b7a096c5e741eb83de2dd40f58b80837706ec2d88c4f063d0cee5ad8bab08122eda18fc5b116c6096c5e4430f8a6a21a400c8025061e0e5c12c430f803225c417dcb21165a2ca41ea861305f50b96012808102a214d44348019058a1d4c05d82e502a60bce050842b040e24fc24c4153858a403412781530ea602ec0fb8025110e2aec0d692f718d22f8460d8621215a1f9c17942e5858a14d4806824f02a621a412cc97116462ce459b87ab0b66272c1aa425381ea27a20f5c5f904b502060408ba301022d0412981eb01022d641b08b9a84a707ac30a808102a200945b78b4117460ef412c8b990bee1c0428d84d126ee2e9c4aa89570c12452c477892704a62e943db85b301422e7c2a7862118f60afc5cd8b831bfa12f41ed82db06b6336420e92570dde1b2cae3425997464e8c1928ba7051e21ccab94253856213c417241eb84a6020618781eb01022d9c5a7883b270d02060f5830f01020542103c0a10a5e0e420d9c1a70cad02060408b3b080e2d1a040c6150e8e243c495937701022d741b08bb881031d1c483914b2276057448491510d7a06cc103831f0a9e188412c833301420cec01181a70cae31ec459808086672d6c1b08baa84b3116c2de82592b090c7e2248b62840f37441478be283671d1c48491510d7a241c8a588df0b6616c49cf820703662da412cc361179d06ce1eb861506ea0a3c4028b6b03662f42103cc6d170a0c7c5c941eb840e07ac1878b4f1782221446c8bcc81272014049420783d60c3c1eb8151004a2d3c5be820717be153c439833317da31a45f54207877216cc2d88beb17661fac2978bed0bf2378c8b4948483d70c3c0a882070c2a009412c8b45167a07ac9bb42598c2a1d1c487892b26ee2dcc30a8747121e24ac9bb890922a21af45e2890d231a45dc8e9890707720f5c0ce818906ca173c1ec8bbd056231ec3108bc304b22e1a1ecc5b3028a2f0c2788b868787153c1994207861e0544012820707862fc459e81eb227a2d1a1e1c7471212454435e8bd10e8e241c8a5913b02ba24248a886bd121e24ac067913d0786313c6e8833b03590f0e06785850b6616c46198bef176e0dd440280930a5e12e2103c151040e0a3c439836b987e2d2a103c151061e1d1c483890f125624348c687050c2a081c147887317922f8489e85110b7a17345d780a1085614bca258499093e111435984f70eda1cd437a928113050cee050842b0a5e52d424c844f0f69081e3a38907229644ec0ae81510b660594147820717250c3e0a88019061e2cd419d802500322c8c1db82d5163e2cac590851b148a17542eb86110cb20d565988c7b16490cee00c802516462c7c590938712124544361828f166e16cc5988c7b02de2c942e785d10cb10c3e1878019028f0b540a3430f82a200640128b23061e0f4c5928c7b02de2cc44b885b3051e2cda187c019004a2c8c1db83fb1212454436182f1851e21ccab742d58bee2caa0a3c16f028d07ae1db863282a305440f58b9c84b70f7407a850b23b507ae2db815103d600946e782d5172d094e00c8b2683d707ac0a8801914b62c9c5d18ad316b107ae0a88b9d0b56373c1588b9e82a307ac0a8825a82a71d4c76f8b170ce6095a0a8c02502a22d242db8c4905aa2d0a0a8c15302a22eec44288d9178d060e1ac879c82a3054c0c19387120e452c49e83b92af616e41b28bb902a2076c9418bce82a3054425b88608307060c0a9957b07ae18540128253116e452c8a8890712aa29a4a44862b0b56140c1788c1b1b5a30e2129c3d704a62722178cb5d270a4e245138b6884a744ec0ae86150306054cabd825305e209fc31542f187720f5c4af888f25d252241ab8b69013e4a0c36d8e650335094e1eb81830772054c0ce82c5110a16ac2dc900d03fa08fc12988d905e20b6c47f884517a10bc660d834d1a41094eada834d1785060e0a9802516e6221446c8b7482a70f5c012853502a62cf45a48183120e269c534948924ea) (ReplayFast.packedGroup 6 0x527a05fc081002e514c0c781630c2a076c0d6812726361e943e687bd1452275c05f85ef10164b74315895512ae452c8a895ad1865049e0b181ad03b602041c38017031e185400c8025254a049c2fc8e9d0c562f344ab87bf22a20f6cad68b9103d31e94402883c824f514c5f69453070e2f44074836116d60af479795271ba607d409341ad83b6020400b9453031e058c2c08aad035a4c6c3d295ad134e452c51489d7160a2a620d6c081002e514c0ed89eb1559063e0ed8025035a07a454e8b71031e2ed495189b112563b5c5d5418f83d2020400b81ad02c618540ed8a9d27ee2ea42fc818f004a0e1c16986db1082268c42194df1ba61e9435795ad0ca2269c43e914b24762d6a0f4c1ad0bf2063c0ed81630c2a020401281e90706080c4aa89572296454412b852311220b0c4a68b69179e35cca4f81ff17250b0e0f78d7316ea07fca4f8b6c84af2a5c4a68aaa840718ac2918e20835b063c0ed8163010206b454e8bb729ee037c5d485f70182095c1618eaa835b063c0f481ad01020b4c1c181db002e009431383c729ee182442e929b0f82197436394df22ea15020f4c0250102005c0ed818f0c4e0e1c00182d30db62104a6f86af0f7237ec3a58c5c831f076c0b18615031e07a40c785f9109202041c181db02c6185401289bf04062aa4291862b12ae45444a695ad17d61e94001418f81020e0c0b1818f17662edc1f082bd0665063e04081db02c6005c00c818f0b7a0e0c5f58aab17de148450e83e1066e0af408390dd179d063e040801703b6063a0f4cbb31d3a2a720b1c1e903b6058c0408019004a0b141c182d30dba028c11e8f6d093e14b459c8a91165a4dec59542c5802e07a40b18081004a0f1c304885d25361f0432e86c507060b4c6ad80a30d6246e411e41e9803207a4129c5bd165107a60ed801916522cdc0408017031f514c4eb85b12315058e00c8b3502c600640f44163802e1824040945300322cdc511956c802f058c00b8b4882c7058c00b8c4882c7005c04089d71801005e0c78017010200640128b2f02c6094c162955d17b22ddc5ed836d178d0b16a7b957b05d222445e38b61128a2af2129c019002e2cbc0b18615191a005c040818f17ae094c5ec85f31446183a129c081078e006400b8b2f02c628aca2e8b60831f005c0ed801904a62a8c59782c52aba2f1c2898abd1122063a162c6151919094e00b8081003221241e3816304a653dc26d8b2f2af62eec97a888a84a702044eb80190102005c0b18b2f0c2a21245eb8bd30a4e094c8a589550c56202c3f58bc706c2222a129c84924764e7c44584f11715058e00b81db1545005e0b18253058a005c93a89b112563b5c4d44017802e058c97d42c5804a476213fc4550b49094e13f816383b6005c04089d70b56462a00bc081002e094c2fa81db058a0b942dc816329ee0f1c5e192f528ba2da20b1c5ab01020e1c1a1931b0f2e1f1c04083c709b60e1ca7b80df00320bc44eb816285e330d48f642e5858a076c00b808129ee0f1c2fa8a9f154245e4a2e8a94858b094c00b82c50b72006459b85ab010253dc1e3838706864c6c26d879705ca0dbc403865d2536177c2ee837885cb00643258bfe802f005c17285b917d50b962dc82e505e217d45158081002e0bcea438b6885e3006400b932485cb076c00b832e858b076c00c8a90802f094c0ed808105ca005c16289d714ed0b1630a80810bea28ac293862b12aa452c4eb82c516c64e7c8d5880516ad005e0ed802505ca00645918b350102006400b89d71849005e29383bd0102094c1e385f5003218ac4ab91d323565134590824104c62cac400801685cb314c04042c581020f1ca26425384a621da13fc1db146d094e129808084af2d6cac8889084a716dc2d589d7175d080e67f8a9683b7071c04041ab84062cc20b8c9670b8505be33d87dc82a71044476414799f249d46bd403f807e073c82391e0824f1b7c52740f787de20146c940818102006419f40818032051c59386151682020407280f71732049c0a98b9b0bee14148bc91db16b20f6c0d58b8282a72e9c6ca8b9a82a3445c87784bb1d89049e040814700322c9c07b8b991746146c2fb8615033a03945cd84a326ee476c6a8895507360f6c38289011706196c586858d0e6a4c745cf40f7828e0094040812702de2e9c6518019164e18545b78b9b01ee2e5c675825b0c562d644ab815322a225345d240f7828e2e6c01280811682049c0b78ba7194614d45b783bd00322c9c07b8b59127a22dc8a8817081ef03dc07c81531b9e1ed4a5a815082df14d44348a0302dd05c693a8ce2824f051c0408b4100322c9c5d1861501ca00949d18b9b064a0d845d38b590c16027c15f817106e207fc970811f024e08cc0ed8f6d0cf2450c272812d117a179c04241718fd62e0cab983db10e6296c8ed416f8a6a1c6c29c8d8b151a0e84960811f144105a60b88750828f006431381cd04ae05bc00c8b1f1656051c0b48b2b004a2c8c596861311b2094c4af81ab111e4f0a0a3c019028e05be00c833f04ae05ba13dcb9524ea2e2a12bc615010203941eb81b12296241c01292d3278905e65c880b917d505be0b78535003200945918b1f02f22c849c3890922a2095c59b85b925462cbc4348b3884af2c7c59093871212454429a83b9004a280c4b88b3917ea378c17d41798a6a))) (q (ReplayFast.packedGroup 6 0x1a46518ba7138e023c30a91611732033c5cd913d12aa255c8a59151129a49d44278ba5173a1e940f49031173e4e7c0498b8280d300140df8b27000601a4047cb5917462e6c9d189970e7e1734093406984d24f4cab94007800a06fc59386151746000c5b783c9000e2e642fb851b26ee25544ab914b124e45440478ba709a21bf41c5884b23b606bc3d280e502ba02fc034939f170629748f58dce817f0f2415c824724e237f45cd8d27204e02dc13a408f800e2e645b78003017e07bc3348b9a800f2dbc001815903de0c8c7e88ae2800b001c00281bf166a023c5f68c6901a22f0407981f116cd03ce5e688d912be223c534817881a30edc0798b67179a17e449e825b116e2ecc8a8852f01a103ce6348beb0c2a0edc0798bd703d22f7c0c1817881e7000c2fc85ab0f6216dc5ef89cb176643244018b91280205fc1ba80f281a3378c93a8bd6811f00140df8b35000e000c04785f7129e2f02047c00303562d9c4a781f117810016003808f031217e400280d10e062daa068c007011e062400295672aba034462781e9040e4c3a068c5f9000618541db81830f462e52002c007011e06242fb800503da03449ca400580060f342fb85cf0be60f5c30a819d076e0ae412388e52af64bbc0028b0905222e1ca4493a905b6060c484815d251e0a343108fb70e463b520c4c615076e080c0f9824904ae0624522425796d645845ae424983e6080c32785110a060f5c1db829912ca2f4426b954112121ec48a88de3178d07ce10183b703e6000c15c83d70c2a035c32785030a2225945e880a1147e273a101c003076e253c0f9c18906c906ae1eb8615076e0ae41238269000a2394148818926bd023e04781ab037e25c20d5c08f0bee06ac0f6c94f0005023e003808f076e06fc5908afd165906ae0df8b2a811f000c15c8247037e023c16a88e512e1023e00181bf076e0bbc0478b39165a184c89e84d112ae257c5959151111e033c4a68bf5289e29a459b87a5164a40c4049408f848e0ae44728b2b000a2cb49fc8b24800f001c04781ab178207cc001808f029a2df20d5c08f000e06ac5f68b7d000605640f78409179906ae5be800303562f040f681f383de07c60fe8bcc83570f2406b87271a36516c5f580bd8b6601a2047c0070c2a02f4047851b26ee255c8a890e3170206ac0f78669124906ae0a68002811f02f4003808f1702292c5ba408f817a001c0d581ef011e101c1eb892517722f4428189650bf2281caa086f50f4a506c19641ab87ae185400181592ace4e9c0c488ae817b001c05e81ab03de19a45ba80070c2a02f49bb81ab03de19a44aa914b000601a49cf834f171106ae0038615017a4ddc4aa914b0bee146ca9e80e50006105c0f68b6d273e4f4c5bc40bd800602f45b981ed03de03462038bb8817b0f3406b872728b607bc20388f716e9001e0df8b35164607c40348007011e18441ea80bd12e22ce41dd84d12a82291459587a50a4206ac9cb8b28817b07c4034861100063dec595937712be02f44478b3707fa0d7406881f3164907c600181ed16720eec0ac8b2b188e13420f6c003017f0ae41f780bf279607c49f287231bce37f48b641e98c42153c6e8817302fa06ce0d98d8683b7255c4af9151111e29a413d41bb86d219220d6c61319f5063e30389f882c70f54143415f8c2e1f0a093c61b23bd03de300898481a70dcc07b40d186fa2b5205fc0d313c9023e2c281ec81031ff4965406985de023a022c0d10491001e1778006807b0eec814401f8bfa3b7200cc1a51491005e01e8a348007007c0408019008a076c05f8127163e1854034801716a6009459e8a93077e1474315895722a225344278b510f4a0e1c98d8003168502fe00c801f002e009458f8615024e02fc5a94127803e01145a240bf967a45845a74017802e1824040801f14462d2c040801728a6007c61f40698bee2d12022c01f0102009459e804516a601a45a892a3136224ac0e38a931dae2d1a034c01f008a2d4c5f881db15262d1c0408387003e009459e83bf00322c7c76b87bf12ae0f6c8a88b3f03d2213a022c01f0102005ca29860714460daa00fc0bf02c61854012804503b6049c42485f9003e063c03492dd037629843154069831e17e442489b704ae2a7c55089a7229656fc8c58aff12ee2a5454c8f2502be01a20c7c61515564fdc5e1401f824e0f042fc884903b6011405f8017031e020400f852d1bc61c5c38589b112564cec8c585b315563b5c5e7412783b6011405f8163024e06b45f79567178a2ab497a8b6b15fe31420d6c081002e01140c783c70c12217494d87c10fa61c240e2874f13b61abc6ad412783b6011405f8017031e0204a7b801f17de1c5c385933b18a101160ed8045109202fc0b18017004a049c5548b7d17d616cc951918b134e31ec8a58b91293e2f32093c1db02c601143bb878c808b01140ed8aad024e1cbc06f8bc524464a72093c017008a076c0128b81017e063c0b18bd1155a0ef45f781ad18f652d4a548b9502861e9409341ad98a22fba022c0bf002e02043048a23038e01140d68beb0b662f7a022c62701be06242a280451d8e47b455241ad8102005c0c780bf038e182444187a5143a17945118163004a52cc0a181ad040616cc5bc8bc908920ef40938b630a022e32101cbcf06c20bca0d6c0bf2b79049e1ad82db1a06) (q (ReplayFast.packedGroup 6 0x44aa0ddc7a5103e3bcc41590d8835b135490041ab9c8241cc08a8ea082f30f7c6254177904e20ac83a4153876e054a015c003005505d61df83f71f1617446bf415f87125232091c75307de0b040ff837114e2555c1558815049a06f453740f380060c2a068c00315e9023622d808c80f70f548ae91ae80771864959402595ce03a468f400d848e0f9c360874d05760f9c10580d0800b234c8344003800601ec0fe93690075000e0798003004a0fbc9e58111000a003412383c903fa068c31293f302460e040ec93b919da062c77a4123a6ca341c071411187920da41a281bb05c246dc7fd89fe800701ec5be8005000605d4088807b024613b4182861101e6097c315895722a2242c1dd932d0df207cc4af888f12b246344aa870511ae0ff41e9815f21be2db20afc07b04be038c39a876b105233e466b94a502ee039414d82a71faa057c0fd903482eb01ec5c08123800a03cc03d800304d206b45bf411180f605e45b740f3800a01ec01d81f280f707f407980030222254ca2a936900f504460fe8111000a000c18280f3024607a486f817515522f345c8926f1dad05d607981e921be00140018305024617e417781ab076e1844312862722c207c42938647265a18ac1e986f503b62e1c0f681752062248c10041f195422a64937913c83d300140018305024617e41db861103d22aa45b392a5148907a60028003060a048c2d585f905de03cc0d583b70c22189c0f481f10a4e191c9968a4507a61bd412b8b5703da20140bb94a506ea08141a841f195822a52091c2ef01e6000c00281ab076e18443128bd117da2ab48cd8b6b21be2e541e986472aba559c2d881750246564a0f4caa303d22d82088c1fd02f20014001830503e216ac17780f30356271c65186110c4a189c5d193a315362e6c5ce9161265a18ac5cc86f512ae07b48a8884f0f4a40c4491811116b2080614486be822318443158959231a229c4aa87050c0e18940d18179022216c412441f182f20bbc0798003000a2e9c0d5c3f128aa0f3413493650ff606aa0f7ca9126222c820c1cab90306301a0acd1cf02b107b602280ab11c107a61ea864683a3129c50540f3800a000c0f980f303a207a43e2820317d6080c0e880f303d207c4393916304022f3c8cd92ab16d107a6079800302f2080c5d283b703de00a458481d10c1241340f6895f111e29a486a81e881e7080c0bc8ba501e6000c0e8860b040641345f58203060a2aac30883b710120744323852707aa0f4c315895f111e07a2079c17904062e940f98003040605e40f780291556184440481d105de0f3412c8beb26d2228c9b280e30c5603cc39a8955294a2f3c38280e511ce2c34658425982f207bc0148611076e080c40481d10eb60c440f68a4512be223c53481e987fa0d5c5b481e91725094e07293ae849310ac5cb4203800a06b62d981ac83fb00140f941e9a8a207a20f9c179067d07be006800283a307cc0f78179000a000c00680290b6618442fc81f103a208045e1851d22c218ac5f5895f111e29a477f8b9283a307c40f981ef02f20014001800d005216ac2d983bf0bf207f45ec8bcf1dae07444ab895f166e4544447862526ca21444278a690dea1e945c993ab02ee05a449d828919da10d406c94a083fb05e400281fc840305e40fec003001a2b7a0f9c1f103de05e40028003001a00a42d995bf16d20f5446b851313f507c60bc80050006003469841ef80062fbc0bc8005001a2b220f6c6110b660c4431541e9a9fa07fc09641ad860a000a088c73f022206b43b480b709421bd49f385f083571894176418999be060e07580e7186d05e61f289ad0005059e027819a82b3211c56c412385124e2a079d05d0e3a1e5c998881881a30aec8ca40bf9006210205ec3b7297d020615683a901020e8440189bd0d6e3a0c3e3885c812724fc11d408f80221fca034c651230100f6a388755145d002637a8166800f200c1b189bc800b000c00281bf038e001c5938b9b059e00245d2921d285e2d6465181fd04b62e6449a8b96801300242dc88d9173a2e641bb844c80130b3c4aa89572296454449e8b59048e3bc48068b6f023e4a8c4968ba6800f071c0df8003000a0b3c034853b011e02fc00482471de248743a9900d01ca080430a83d7036222dc8a886dd276646f437a8da1000d002600280690a76028401e86d928760024567403d8126000c0028069059e14ec04780bd24b200f205fd55d06ee559a01ec03d179e2fbc5bf81fd127a2f0c45b837722a249d45ec403d87ae02fc634803d24162dd205fc3d70c2a2f445c080f5024502f65b481ef18d22daa049c003000a0b3c034853b011e06fc590809316720f5436c93fb1e021d3c37a8899281a4b62049c003166e023c2dc8b2f24b20962047c71d063901a60df8005000601a4778921d059e091c806809307ae185407281b1229636e497b4069837e000c00282cf00d217342f985f9209a25c4ac9956717a22dac38f85350a16049c39a878880d306fc0028003011e027c4f686db25063d34443891d08e201a2047c0bf01a2023c5e7825b1769023e05f80d1000a023c05e8b7504b62dc2047cc69011e16e418f8bb710aa2eb2068c31f16b502fe0df809384a62cda047c5b32b3d01a65ad8bab165207f45d44007aace2e9c5e28b391b462f42002c1c7000a2e8c0df8b27000e) (ReplayFast.packedGroup 6 0x31ec5c2854f0c060c0c5d983ef034617c42548a1f14e626243d28143027237d40a986ff16e245b45a143ed87b60f9454e884922e203141ea84d7003e24245d6915107c62ca495985c9289e2a3c3d292b516e10fa641a85a287c7070c06243db975e03141f283db07c50f960e480c487bf0f7c1f1c1c316510f7e5d583e5170a0c5c5d4830316b624f41f188bb176e229c1ef43e586062d6c30f897700422ebc39a8bab0c3224f445d91d506062d6c0e48317153a295c5d443e387ba186c07a81b12296241c45d91d5114e22dc493861f03922a7418b8ba929da24cc39a8b4310f221b45cb83ab28e629a416580b722f62dc21efc1c924a22a749c1828881df2a745d5861b01d2365c5db83df0eb6452c48389771c322e142a18a69129e2dc414480ef06c22d6a1f0c90722960f7e54e860d17550f6e30c83bb153a453c0748baa824f128c09341c7887e13bc21e4123838e048a1ecc02b038e09621e7c02b04b10c96ab289d080f301e48c7417982f22f643d88bee82f305e40e5832482f30c941e781c302f10f3e6858cdb07760c940e4814715c10e6e5be839b1b4a1ec46cc43c78bfe306448290e28783183412b43bf83d20edc14342af87420aba1ded0cf01ae45ea1d1c3ef13a239b207dc02b01f609621cecbef0f5a2f6a1cdc7ab0f5a366a1cbd0a70ebe42a21c9c3e71d2d0e460059582870f0e1c7ca438d8d2e42521c5c32d17310e1e53980512b1d0e0e73d875d1cf90dee3639340865b030414442e78aca0cb214cc2bb05320d641734379808e3ef21bbcb690cd22f3a1bac37508fa11ec2328e6686df0eec1b7437593e21204235910486e74b4485c42cda186434425a8eb0857307240df82b9040a0b6412b82cd050e003c204830486df324c85a436d87620e4a003c00706d7177c6e2424b83922aa2123c61f0756091c1258d4b240d0da6228922f0d52009a1b2c7d12b1d0d6e8f28f7d0f6601f486993c685170e741c688e305150bee3ad82fa863b0dfc42042fb863a1cbc29f911f0a1a145c17d4355ab9a11dc235907e862314ac0f8428986222c7c0e1828886230a241888b4106b62d445a3861b06d62a4c0748d97229e2d4c1db835486b70da41b58a9306b60d921b5c1c905110d961888b4105120d9459d83ef168e21fc0748d9716a50d961888b4106ca0a221b4cb3d06222d0414481c924660da45494365a566283c1da955506ba0d921b4c907229618345a343659aea2cfa1adc61b168d0d5609b8b3c8623072c144430b904a44ba174c82d05d106f60de8178841706942f485ed034e4d6401640d186220344188830b062203cc105430b86ba03cc185434f850e0d140f4835f04b50d16079825886870eec92f433f8812095a19dc00f06090cce249804708810cbe416830e865b11d448991b105e50b262a786050c3a3bbc50c863f0be21bac5088a0b13de009c35490ac8007000c164400f8006003a192c00314cd0c8e0018698863f000ca85431d8006323a188c00319a90c3e00189168617000c574430580062fa217dc0031ad50bce00185be85e3000c2e042ed80061712174c0030b8d0b9e0018d1c85cb000c69442e180062f7216cc00316650b560018c28859f000c60842c58006302a161c00318390af60018c428577000c69c4299800633ba148c00319b90a360018c908513000c5a6428780062e8213dc003142909a60018bbe84bf000c5ea425b80062f9a12cc003154d095e0018bca84a7000c69142498006350a105c003163108160018b648407000c667420180062f920f2c003186104b60018cf481a7000c6c4400d86e207fc00694fd056a034c9de932f0259034e15a800d29fa3bfc0f2932f03fa0e8c34f80d30dc107960068eff29fa0ad40fe83a303fe0dc48d6411f8a3214245d5411d8e324f62025c0ab023a53aa006c00d074629940258c851b01012e08f8a64801b299405582b529fa091c1f381e5001a09dc709804b0e9a0374a7c93e4801b1c646fe800c83cb0ad4a7e8a6503fe091c0f280f91bfa15d41738fe683cb02ac95e933d1e2653ac29981e5219e19cc11b41fd848e45f48c441fb902650e20f9c673219d07c6302863083b7076c0f6c3ef240d076e26192a8831f0e847d1417580062e3a0b6c2cb19c23f248bd412380062e8405cc0030392003c5f480a1800607245bd80a1039206fc00183bb17ba2ccc0b68b8e8143028405c8003037e07245998bcb08122d92062c0031761028600181f3000607c405081c9037e000c00781e9018a000ca03835f17d22e3c3d58174818b07a40628003001e2fa459983d727fa048c5f240c580060d7c007818f018a000ca858be916662e3c5b288450fda0594478418f80061094001835f17d23d7c5ea40c580060fac212950b04aa003c1e7800302d20d7c00783b904aa2fa45b2884527fa267c120949117ca2efc8b589070a6a181c37a88ff031e0b6400880c5282a1d02050c00303e6000c0f8800303b607ec0f681c9037e000c1648b4d1666028400185b517620f5c29794171dd5028600186190b6a2ec40508a8f2466505c48380d72296094c09841fb83922fa20f9c1c917cd07c60e48bdc83db000c0e48b7a83d3000c5bd41db8006072400741bd837a30243d48c0e83b30f5c9fe41bd8f5630f20a3c3d707f6241c484914b22a218340a38d8e837706ec77990d7104a))))) (q (q (q (ReplayFast.packedGroup 6 0x221c03984830046033447e8079026202ac22180e102d215d2070c0cd11fa3db434280530156110c358807900fe1a4c51640ab80a64c5c4438483041e008c358807300f204c403f821501ae035427084df1eda02ac070855712e90386807937f2a9101e603c825908261a140298f15110e120c31840cd804601e4029888709061a143588073041e07fc066810501c21ba409281ab04b104963428053088606fc098934b04e628b40ab873119060492070c68500a6083c443848300f2008c0668105088608443588073029e04c49a582731bce038424186b100e604c40df844303fe049496f40e1890604c498b84cf01c22a2c1d081b51ed2108c18c41b58b324b7a0a7c20f0046053c1f792c8829f01e412c84130d0a014c78a9317110e120c1078023019a0414221807f005a154c085d2b70be10416358807300fe138426584dd026226ac12c810b005903363428053042a083c4438079020a0a9414f8483029e07d406681ab9e2a104c31840cd804601e40298887090608443588073041e01fc12c8131019a15d44ba826f11961c3a0a7c68500a64c5c35880730422221c03c8215041e008c08282a5053e120c03f83070336053c098918f26fe164c2ce900f064a110a0a7d37f0906096478a8630820b120c3c380fd04960802055c0fd099a1042011c07900a6221c241820f042a041415380ab0f0e03f41008aa927ca01fc03c81c9004503f678d8417072d008e01182590386040a055c6b120b602ac8fe84dd020a0a74151807900a64c5c10886850d6201cc068814f0bca03f40d581f504e2470a0d5c2e3060e4a7a0a7c4dd099617c42aa87251eda0c1c0cd410b92ea104c9584105815647f41088053262e1ac434288fd020a053c0d584cb036a401c0858623237617c493381f48217014c98b81b5015647f40d58105029e23f4358810b016206e4138872507d61b020dcc053262e47f4265900711fa08447b683eb23cd06de0e48200836b1ac482d41ab8d0a221c05591fd020a053c24186b120b623f4358807f24120606583918109d2168c2538810829f23f4358905b102e3a0a082c8fd0d6201fc34940d18b2616649a440ab815615b4082805300f203440a780fda62e01fc01693e50166096420985f081a301fc0299317020a02ac2b68fbf0d6201fc4ba80b319b102ae10886b100e6066c02993170d62041403f81b5015603f406840ab8422014c44386b100fe02ac47e93e502e625d2082c053110e01e410886b100fe18042b98259020a4f944ba81731b7d041610886b1110e15cc03c860104b223f4055cdbf02fe416a03cc053262e221c24182110d0a1ac4039820f00fe0434055946b00f2110c08288fd02d200b405981b70302414c0d541b780a601e434284430d6201cc4438483041e02ac07e946a835717c40dc8106820b4c5c358807f01fa06040cd814f0f6a27040598f69082604120c0c18b036a0344300810587b20732068c57d23fe034207ec54f20b5034643d842280f31a1402993170d6201cc4438483041e02aca35810d00fe01e47b680f31e2a104c06885f112ea129c254887b038a00b408281b7036a0bac14e830681a3014c44384830d0a1ac4039820f015601e47b680f31e2a104ca3585eb01a24ac482d40d180f23db402986b100e6221c241820f015651ac108807f005a03440db81b501fa25d447e859123cd034602993170d6201cc4438483041e02aca35807f005a02c403c8f6d0422043406883070546041a068d46b0336164c82d407980a64c5c443842b0d0a1ac403984830422083c05581ab28d6078c0688023016202cc0ad81810bca2c1c39282710aaa1e841d9807905461fbc47e4181890651ac08686b100fe07e40c08599033506069a485f10a66180c1e2954b039903463588073090651ac086807f005a07e4081810503020a9c0ff8a63137603420fcc48320b651aa055c10d00a64c5c358807f0d0a1074055802d083e500c0fc900f064e25d20fcc5570ab201e40fc441f821a3c4a20ec8870906083c35880732609105e78d87610ec642c2209c6b100fe26e2208c787040225d430e92b0881729d49a38ab6825f04bc24f8080880f145c0404405896e29421ffc00f06890fde48e91f5077b131c79b42b983c60ae41d483ab26ce32ac1de43f5888e02020e0d3190ca103460e181c101a1031624e80c487e30b3475684b31d5d0fb620f808087cb187c21443e387c644b4410913487c7209c40f912e87c320f48e6884087bf1c0493b4111a79604421edc61d0809068e1c481a2874b2a5c1968b7283471b6c0d143758c0a465c42f87bb074a37320d1c84110861f1c29c8346830b1f3c548415388e202020a1ceb5027311d404040ef8d2a4f52062c375010102f61aa8081818a04e45db860501de2ed409b8b7107c62ca40e581c9172e2a741eb815322fe37145c2814306b202f40a28b5b120e2ebc073914b24fa02020a1c7eb0a8503be0628139176e072c0e181c9172e2ca40a181531766316c5d685af01de2eba0a9c3df0189050e06281cb172e2dc40e18b2903920f84919413982722e5c0e580c482730f6c09c83d307ae2e140c28b28827304e45ad83db07ca03141ef8bb307da2ed420a80ef165104e606283db07ca21248b8830305622ecc5da82c707f6007c5d48909175a454409c83e1165104e61ed80c50c3a) (q (ReplayFast.packedGroup 6 0x479404090851f8a3c84069828d0cea42240458f79057a3a8c0ef88c30f250af635184b1003a0df481c428d906a409479091930eea02ec843834d05063a8c10185310a7a4af2069c035210a3f14812908b0cd60cc434d8129119e23447b8894b03c228f43fb82ef21121e3c33a88370fc1021e1b286a30962015c44391ef06b6479409883550a9e394c04082bd29ea3a0c805808723c63f147909025211615e4198883701a5021e8058e830aba161413c82e5010e0a3441b819722ad021e808803504ba3bec81691331f9a043c0438ee502510b9674d8ea906d23a4a15ec35506ca04c41ad8e530d4612c4008801b202202a41728dfd05790b9604080350aba16148428df30cd60b9417889431ee2077c6f293331d450b9641a854f2b763cdc33a8797094e0dec8c942bd877a2752069c0d3057a0b9407a839304050da6178812911a62522098c3650d4637f41b495c306de405c098436f86de0a6404b8e4286df391c040908082630dbc7c7813086df29fc1b5861d269255621b4c6730d461dec907435586aa08c41b2ce5304e242621b1c3631c8e09c4847436384960a64722435b9ca60a648524131a8d604c412c43558462394c10e80810532206c808908d214a40d47f291e323ca317c3bd8eab1e5e0d363c9889511263dc48af81df035642c219dc61d1e6d0cce023843f0c824502193c36b15090c9609483311fe10b467d68fcf05063b9a15fc84310820c043c5411187ce0442095c00f060a0b4414381bf057e04aa18ecf151b890c063cb830086331a9c17c43138e421a0c42c430780424fba17dca9b06de2ab217bcbb9179a0b1c5e842f3978e2f3ca9f8bd085db011c21e86010c790bae841821121210ba6137907e85c72f3c5e38f9b17a10b561e082d8859f44541089102858b116c17942c388b60bb215dc45b084d0ae622d844a810311dc04042b188f20202156c50f01010a9e2868080854b16ec04042a38a4a020214fc47301010a762108080853311f404042918b6a0202139c5ad010109c6235808084df11a4040425388ce0202125c465010109262318080842b1184040421188be0202107c45d01010826240808083ff11fc04041fb88f602020fcc6b9010107ce16583e481430fcc05041e58bfe30620e6c00306d106e624082e881730fcc05c41af871237520d5c0630719061e244835a83071dbc0f9411d859604720acc5950ab504de33b8332825b18840fd40f990fe0ffa06ac13707fd033e1e982f6819b3ed4ae1812e80ef19dc3b2400782b2060a001c003055a0eb41d082b11ad2001c310880300ee033431883990d3e3f7c3ba875910be1bbc1c483e0819b000c6b486211006177c741859f00fa434c36f91dc80ef000c15683ad056235a4310880300ee18047eb854f0d560dca04bc46f0101000e00183ce811313fc2e984fa800702244018007000606ac09680f913ae0efc19d90c90e6a0d3410081bf021a061c0f291c705aa160c1fc8f7f019e03541538097019a04c20c3c3d7000e0cec0f4880313ae0efc31083fb1212454493a8257120e452c1eb861b035e50d412f412d93ae0a1c0c3833b035604b41e181b504be1cac0ba4187800e07a2096c9d7000e0cec0d590c90e6a0d3410081bf0c42200c09690ad088a061c0f4941704d2438c4d389b311e607320c3c2c30522092415d861b0a0e128ca78902109ed04b619d89d7000e0efc0d590c90e6a0d34100812d0492471c15d412d8676505c0d590c90e6a0d3410081bf000e18844eb8803030e0a6487189a7039a0d6416281b90259073612982cf0373186c28392c4830f0ceca0b800703d2097c37d817481f3061c07c8209072506ae00781ab060906d62fe825e835702240df812a8113275c14340078702001c1a289d7000e0a1c00381bf011220fc0d541b382ba26d20d5c3ff02d1022600383ff13ae02245408345037e0a1c0b4c3050257081419f82d8817f3edc2a792628113001c3108803137a0ac404480bf0eea3f7c29f854726aa0d8c898812b27cd022615689bd0102001c1ff880318aa210441e820100561a7c898935b0112096437491ef05723a0c89b82fa800f1884401816919fa1b7c003880302d233f462a86df1ad20ab41e88415056245fc4eb81c90a0604dc2a18603020e020435584af0e6a51dc177881b06fe0c74364883d0d663f7c0e287a50fa20c4c89886e30dde13ac05b818b0b4a065444388f500ae568412a81b303de06aa0d9c107036a06cc5c18b9b294e2a6a0dacaa91806236c30d8bcc836706cc0da95410bfa2d820daccbd10c62b620d9c173108e06cc71184771e1d06ce0da81b31dfa414478341b3a66e06cc4608ee91dee457c78141b59e6241447a241b38ce24cdc46088c522be23540948707226506ae77c8f091e3a3d9c71491c91e8d05cea0e84d682d30ab41d683a1075231541588d6928ee1884401817302d2180c8d286310d5602041bf831d0d920c540e2822907ee4b441aa8593033505a640182ad07520e840b4817386fe0c74112831482d30ab41d083a902d20e0418a416986ca200c8fe837f10821b7c114808106aa47bc0cd414f80524a6c8c541258a9e35b47db8173036504163fe8a8881c316242c38fd2819b14bc295825881573f1c2c5909680ff180c13c859b09d101e6380929c80e74a1c040402380a61a1403f86b1041e) (ReplayFast.packedGroup 6 0x1b543218641045e45040da81b701b61aac9e6802110da29d4379959906be0d740388c9681b719dc11781f70ce60fbc0b182a9075e0934048809b032a064406d802d27ce05020dbd06f042241c20dacf2104223c8a036c6d10dae04342a381f7066e19cc2a1860302ea19e433b934510da1aac14d82a1046601b40e18f0b10f613aa0d9c69b06490016198800483630da472e827121cd05d611682310cf21b5c00e4169a00e48ba0b1c3551c2505360408e7081331b440a682010cee19d436b86d50c82058c55482ad1b1a02642288a73054a35e204cc1690daa19dc368814d0dae058c55482ad1b1a19d42818175045a08bc04c8299105639520bac24b20fd05a636b809682c71b440db814d801e072436b82a3054e2a82095c059262502e63b28f690c8202e400d84b0800b1fd434d80051335048e390843506261f4c6e4868682030fac07c40fb839204aa04cc099221239c412490f481e7069c01640eb89ea48bc43840d7873a2e02067d1fd090a08e204cc09921d6094c7304099853e0262063c2cd080a0fc205cc643086a12b2053c3b90511028605090f90532398a050c097010239ca01cc419220100ae1fa84f8801f028401c83cf00560a240a683d9050e003c0b440a181420f3c0f48977014d028605c820504ae0f3c1ec8287001e0c141dd817500720b6405083d704b60d7498540b987b20a1c1e7800f060a00e416c80a104b604ac0158289029a07a405c83ef15fe51c41008755018e28bca809417151d031e12b83cf001e0c14015828907b20a1c05b80d7078e09a2050c3d9050e0f3c0078305025600ac144800305c202841c081e3013e51044c7827304bd00e60df83ce805700ac0ba803903d20d1406387d90409031e0df82d907b20a1c01c81e907fe0cfc182403980720804015817507b20a1c0638205098a033c16c80a701d60962067c0fb2949031e1ec828707aa00ac0ba80c704b2033c16c80eb91ba095a067c02b02ea0f6414383d5018e5154a528625069e03948c887350041031e17783d9050e003c05c8305000631ec12d81b51dd500e61e7803904b60f64143800f037e0c140ec82d88073031c01c8258818f000c053c2ef024500e601c802b28aa05d201cc3d9234100ae0158349060900ae1ec8287018e096c1ae80a705b200e412c802b04020f4c1dc80752a7e241c484825f229645449cf88fb05c209a4310820704ae186c20493a9036208140ae80e50ea607ac91f40c78006029c16c831f0056080442283d9050e0b8406381e905b60d6492986590fce4d4410240c780560804170803904b204ac1c089d304be09cc17286d91bf650fc15f40a7807206fc12c403987b20a1c07981e914d2241c8a582d501e607a41ec828706b200ac100936901c6095c075820480570f64143802b06b207a41a283d9050e00ac1ac81e907a606fc16c8039036a497201cc09f03664b7a015c6ff07b20a1c42283d3077209ec9b68343120e24242e885ff282e06d446f91d322a221340678101040a16a41208a43050a00e447f81630cde029c16f87390e7a456c44e802b018d04063d283d9050e0f4c9b6890d231a241c8a582610e6a04043b3802b04b609640fc94a9048509861ec828707a64db4483914b28e20f3c121c1bf05b24e7c17040cf87b20a1c1dc86ff07a64db44849151109a24348c689070e0a0d0c0da94170b92173413d81f727ea0dbc10280cf047e090c130916b13ea1ebc3d3825b11a6258c4b4897902020dcc0fb83ef0e920aac159812b01ca096428a806b09f10dce3b4876707de0aac095825928b20a8a080c7350ed21d9c28186b30eae000c12b8101054d09861ec828707721bfc1e9936d1212454442687a5121a46341a181b5282e07a413087350ed2095c9cb82a684c307a4067823f04f60f64143836f040a07dc1f782ab02560d12067c27b07b20a1c37f83d326da24348c693f5077224248a8884d23a6241c1a185d10b9a21147a180cf11fe098401c82df0cde0dcc337827b03c223048ad873704ad0dce9fa890322b647021b7c6ff07a64db4486918d27ea0ee44849151109a474c1a185d10b9a241c42285a9233a0904521803911fe19bc16f81e11182456c39c86e68693003c1e742eb93b227dc1a44203840609c417543699ce6092488540eb8e6a03ac8c8435b898e3da2175ce6b04124432174c2eb02720ba21aac3a120750d367ea858921310c36799808c85cb14dc29d83ce857b3afc1378ec4851b398c1088e6a850739dc09c8e62841f083c79e81391e95083e108826f1e81080e73b826f1cd5077e040827104123cf447a8f4082933a1c09c8e888287050c76082111d71050e137814282633adc09c8ec481a7159c41587e8811f47d4ac0808f04650266734820f1ce1021e0f68099255100761b295c30b0a0d941ad81310d460d5480884b123de0044043958101a6390c7188041003a38ac2b2813302920bc200ec0d30d4612c400895811c8619c402088871c7647bc7188e4b003a47940e781df040639441468e4f061a056a101ce3b1c4a20d48c987751c9a02ec1418203198614c41f68cb083bf034c35184b10022560472191ef0cea393c2b182bd03bd0a362b183310d361e4451e89930fe2262c4b186f70819077e7258e43265e386c25d825d18f2322491293e707d1034e35184b10022560444391ef0b0a))) (q (ReplayFast.packedGroup 6 0xda6542800e85db0bb40074367a306003a19dc33b001d0d66209800e80ff01fc0074355911a003a1a8c7e5001d0d3e2fd800e83e707cc007434986d6003a0e3c1c7001d0d166e1800e86870e1c007433f87b6003a19bc375001d07360e6800e85930b2400743118622003a123c247001d07c60f8800e83b7076c00741ed83da003a192d0e1001d0c7e8d2800e862f3bbc0074027804e003a189cd75001d0c16769800e8607371400742f3a016003a0b0c161001d03de07b800e85c34aa400742df862e003a16eca7f001d0b6e8bf800e85b348c400742d5a012003a166ce19001d0afe2a4800e8557563c00742a98b36003a151d36f001d0a86928800e853f3c5400741d583aa003a14dc879001d0a36497800e850f187400742858c02003a141c61f001d070e0e1800e84f714c400742758a56003a134c631001d0986317800e84bf18b4007425b8c0a003a12cc603001d095e10481391c8503b61f780ec84a719042204069801e4dbc298806883d71b6c2a14141828207ac54f41538936054a126ced928b109267f085892199090e01286e0807b0fbc01e4241846e23f4062421992e600448a9420784124242102c895011908062ab8a8483ef42340408e5283d7101c0a08aa883d308240fd8e4683bf392414c909a831f40448558f830dca41e2071c18f01c5034e86d80d31f310766889826f2259074e88982112201072e1bc958083930a0c104808121f906fe14c824b012e396a0bacde102fe221c40b8174836b00948c9418f8532025c7304189831238441048db283130a640fd8db482eb0dc41a841638392003a09dc21905d1049e7fa858b222904368768139221a036c1188025219a464c41282ce81eb03b401283ef232604ec43340f187a637b2076c0251301039e01581c3030901ee1968bb880eb49440d180b4805700ac039c303001d01be0868a74805706dc0ba82e50a0600ac03780290c3201d407483f500e601ec25184f9126e22fc49e8b5880f701cc0db800f0a622e62039c1b702ea01bc01482e500ea0fd401580e90c32003c30f85310a06183445d88b923aa471403984f90e6a1764251886700421f9c2c78165170d01d600785311772003c0db802b02ea01bc0148b9b05ca3ce40d4810716be0f5c30c853105ca140c07388db1f4e0cb4041925117a20b2c1dd816300f60d5c0c4406f805606dc00785310a06000c4bb806f17362ee45af83d717122f3c1ae8075065a49441798bd10bfe2a3c4178ff316e901d61ae80e71ae101be0078977000600ac298806f0c1a452c4838075170e29345e140758056003c037860d2296241c45d91d5116e249c45f80e90c3625dc00181a902ea041c30f8531033a140c25194ed09f21cd4222886d07420eac07683bb1266176c144854b0b4205f40788b5700ea2da2078c60d1176229c1eb80e90c360b9428188db278202dc0ef891d066903b6007861f01d2140c251934f1026203430688bb23aa186ca76873510da0e8407888a707ae2dac9c188db051202dc16580ec81e3181416e406f836e03c45ac80e90c3606dc00785310a060f740378d3d24a20e2c46d406f836e003c30f8503024e01bc39a881310da0e845d38605037d03c6074861b001e06dc30f853105ca140c5ac8b99127a128c2ff88a9024e22dc45d82890e6a249c8ea82cb10da13e407680b7042212fa076c61f07420eac0c782750e1a1dc45058866805706dc0ba8a9b001e187c0da8735004205d42988a9f01da494455681cb001e187c0da8735004205d454c83bb001e187c433802110da05d429881b707562a7c076802b154224f48a5890700ea2aaa015c7e7001e05d4172850301e2000c3fd802911324e7c99088bb23aa00ac6708ada8057186407a84a30055072e0ba8a9481db06dc0ba8a9b152a05d44db8aa105122a6449e85e301da0d7455681a3155506d62818175001e14c40da41bf8a72074a0dbc1cb001d06d654f8a95024e2a820c4cd0505ca24744ae88230479061e1f6910082eb14f4007413b8d3e1aac37040e18ade04ea055c0e10155053626380511ed256020a0c2a3023e2f0207dc2112035038e0a690f48133410487981ab1e7d01ae8408211211d009604c802500d603ec852406b8132009433b86d7079e01ac10f8887036101ae012817501321b4436b8679203a19dc33a86410cbe43e483195b900820784460915f01c61aac140806b2216450405040e3a552038c891810703563d6a012c0250dae19048a0822f0cee01c684682112131009636b8025110e050201ac03523e21d12012c6d70cee036c01286d10c8205d436a86d725ae03ec83686730cea465c33c86772b8647bc53981b500da33a4acc836700e202042b18e5910562c52038d04b218e20ac1948aea80db39fc0409100804b19dc36b802500da01c20b1ce251e420924791407180e2221c06d40719c7e0204825406d8dae009433b8641043e4504825821120ad009601281750dae01c433b806c821b0624379953f23ae2cba036d0c701023962012c07100da1b4436b810d0a8e072c3398675232e05d433b86d502c6570c8f7818712ee04342a38a73036a0ca40db952d054a009459741b7982634ac68a92691a4906d67f480811c69058e36b8071028319dc06dc28d04e20204876407180da1b4436b810d0a8e07dc0e583370cea150c0ba86790cee) (q (ReplayFast.packedGroup 6 0x2ec08f90c7105a43f208fc1a704c2047c25d80c70caa02bc7c28211021a401c09c830b21b502ee0e3810b06de018405d8542826343b413790fc823f44a409c90fe81773e1406f80b5057e263407e40b1813e024404d8199032a012c05181c7021605d40c881c302c602ec2a1877b0efe02c406f80b500562cbc1f68ea281fb041c20581488177012c05181630a86012c0ca80a30136071c08581c3005602ea063ceb3105a3b2a05dc2a5165d027e04d81950146027a058c71904ca078c1e4816d280a0c546f38f18815b058c2a1409f838e0266085809880c308a418d927904fd012e0ca80a30136071c08580610096000c04ccbc3054a2eea030c003032a028c04d81c7033206dc0b18a9f00c20d1454f810b02ea025c04c873319d2027c8624099828200540e88f8501be0262030c1950216028c0ba8199036e058c03090bf013f2aac1528ae706ba2bca04cc09703f643ec25b8eb880c3027c02580a307da2a8a025c0a3095e254404f809b002a047c04c822f045208c480e81cf21020a741f680b104aa09e499b933d29d6012c05683751182231c052827702b624641e680bb1e6a3e240c880611fb502ee2c282f1103620ac39991248163028c04f84af023e026411780df065a3a9a04cc0a3012202642578951023e02c486981f48163028c2578951023e026404890ef0422434c88240998146047c257895102ea00540ee80990162012c0988151065a03040fa8139110e486c87990f1208243dc3ae80c7044e088c85f878706550266051811f095e254404f80bb203a026407e888703ea05c6108910481fb12bc09c8151223241647aa80df035609542cb4099a1e643c487781f5110e486c04c90f722be20840b840bb8146047c25789510426088c3c380bb139a03f466083ed21010776051809101360a1c01683390aae003c90d85a2818f1d7480e827d04f20f1411582cb1746031c0ee8b9083eb09bc09c90e683a3074435182dd03ea4cfcac041f5814211540e8c1d103ea52ec0c9832683eb082c0e882dd03ea0a1c1a4859e83eb0b348e581b506fa37fc051817d03ea1262105c1d105ba0054143834504d20d2419385e10b3e064c93c8a0b285245ba0fac2870b2a49e418d91fd007a3d820e8c18b064d07060b781f503130b2c10e41838a2a2f02068c287046d01be15382ad155101565558a9b155a0344551403d84b2069c8c34015850e08dc001806f050e005416e81c0802b060c0db8b99036e060c5cd818300de06dc5d18055036e060c00a86730cd200f45ac401582c606dc03781830312000c00a8f2d174906260c48a9f1782145469b418983122aa42838af08313147c2848d44830701541eb800300de1bd40c182cd03120bdc074861b0c1a22dc45d914b22a2475448394ed0e6a15845f783fd06ba4c745ca418987ae4e9c1fd890722964f3c17b418382c62a7c0378aa900aa0f5c166818280ab070c0b18a9100aa01bc0e181b7059a2c9c59a8b3907762cac163923907a61cd498e8b2480ab070c0b18a91031209641a4800300de06dc0b1828704d619cc155820b089e3f940e885a300aa17c41aa83ad0762467c6fe821b25aa09b41598a17142629f202ac1c302c612a4267887b00aa0894a3541d180de000c1358349031219cc155820b1fca096400a81630dea0a1c084819b055e07442f842afa65237a2105c259050e126426584e1085e082c2f842ab850e064422a85a084d706241a480a3050e04bc270842f2692082e1058da683130a1c1a4800300de08f413582a303124d2409742a3850e486c99c426b86d20644062423d850e090c0da934c81e303c455841c183e23ee2068c3d7003d01be03780a301a1042e2a7836681a301bc0c8828725d609a2037c015050e01bc0e0823d018a062406882850a9e4d24085899881a3556493280d106f108f6143877d05ba0a8c1cf41c18dba070210ec23b004608f2085c28700260de42c9810a838303140378015050e0b7413482a306f647f40cd817f02df08e411e82c111f904563998cdb01c501be09786dd0141005600a826b0dba06640c9826b022a0054143812f018a113c03792cf0ca23d240e0406f86fa066413583890326045400a819706ae070c0db816300de087444c406f825e19f40628345050e191450b816f0556110ca93803d10da09a41e885f3055e01bc7b293ed02f10abe6748fb3153509ae00a819904d60b74097828705465562135c01503320a1c3be876f05ba0a8c1c880a0802b0a1c00a823784b209a210ec2872abd0056001801483070b1c5564015859a005208ad32b2981035e12181b5061100561be8199030604bc33e87290dda433c39781970386058c90b82ab0886549c00a82b5055e100200ac1c30332060c0b1812f0cfa065c90b82ab0886549c00a93db23fa1ca437690cf018a1cbc0c98357036e1bd44bb88fd046e09ac06b8a9f155233a45508a950a0e1cfc89040d7850e369c68883d100de045466d81bd043a48dc06b421d8b92290208ace8b1eb204547134183a34e06640e181630ce6060c394822d043a194c1d18107260a2a7c5548aa1152a141c4e6437b80a237da1bac0df015a45121b9c287084501ae035824b012e41fa100c4bb1781003e100800e81cf039c007407580ea003a1b7c915001d0dae8cb800e810f021c0074327864e003a18ec31d001d) (ReplayFast.packedGroup 6 0xb742a78055002a24740b1828706da01dc1a88343031619042d08fb70962052495e83a7066901de143854f050a0db416e891d0d022574508833480eb003c2a78055002a24740ba828706a201dc0c5819702de1682005c43b0c8210f400884b1002a015400589510405015600a8055001e072202ac00f002a01543c081f680ab01d401e801502c60d14061800f014a23d48f781b70386074408a87332a6a038c0cd8179037a33a41ab82a500a9030e007812e80eb042c0ab82850a9e15e400a828700ea02fc42a845280eb030c42a80748187042c622818d02a501d60858157007a0a142a785790c9a00541439141096205a4097801b1ada09ec7a78f1f200d00f600a803d001e1b6c0c988410212080a01ec00f0712066c00a817502be1b6c89880d102a60b2c027816e802b00541c4801503260b9419f81b705ba003c0e18163007a01d403981070de61b7417281b7025e06fc9f68ba480eb01cc00a803d05ca065c16e83570386058c0618b2f020e0b941a280750be60ff4484915101e229d4913800681e33b842b3944f1671030e00a803d05ca0b741ab834500ea17cc1eb840305c501565ed83d71bde241c8a593cf178d00f60b18003036e0b9416e8345038625dc55180550079005636e8014807b2ae455980f1156d005600782e5018a04bc00a819b02fe030c01e805302dd030e17280c5025e1a140b7403d850e0b9414f8268802b0b941a4800f05ca04bc028818b018a113ca608015050e071c12c842d007a00b406181a5201e06040e041c792ee003c172812f05ba47f40b780c4837f1a041728f1705f214e447540ef9da2209c76540cf819e0314097845710360f8c077837d2581033e062893f025e033c22b41bb84f6061415f4183837e06ec0c18a9e837f2f34550851f177106ee2838509155106ae0d581b384b20c0a0d8c5510f2e0d420d5c95103470a1418141878d1a1aec76c812882e304bc13a81c882d70b5c068416982d208240408e0882d336d409c8dae829b32ec55b414784f225bc1444017802e39ec138910e8283053403b4017802e020473d401782e2005c0b490ff0282221c83282591c2e058c14c9117098e051c899816b2426053c2c58ff882d71a6c70b8585050e17c42c98ff9066204a44688f9d129605ac51e8f972262449a0a0d0ff028205c2082c287020a129c36a81c482e3385c87f80b99f3e0a1c05c81c70026004425889e10c8210ec211834282db371c19b4169802e397c73a86770d46050499f843e8283096433b8e172b8623d4143801108820cec2638268802f385c1048e5f02c607ec73780171cf244c4716816904b2131c0a38887226638f40a08585050e17c42c98fa51c6505a63408a09087e004c0088f9f13c20dca00bc1fb1cde385c00b9133015302a40a3814882a3098480341498d5a48bc05c84b10022071a0a3c259098e05a200bc1fb1cde058c70b8791002e096426388871c7a05042c282870be2164c09d8e328283053c909858b1c65005e4138e17123a38dc7bb855d002e38b47cf8287017104ee40e811e817302e422c4137a316096c0a741338d3e19cc04d8fe2826304c414c8271221504c6735824b1ce5047e3c881b2821b42cc857875d216d03f632086d5048503ee34f824281e703cc138820681e739141378e4881db0d1c01340e788462162069c02703da412203fc25b10bd018603f806081a3095c84180811c91031e0078fb481770294035c22f00d502960df81b0813f06dc014409b8506076c076407f80fe0844860407f888a085404f4067850e0ce42ca803c80c30184865406380c64142030c1392179012e02581fb03e9012e025824b012e43a2025c17121dd00fe098821102724432007c191032a028c00784af0096019c01f85a500fe206c04c8229043e20c403281d300c219b407d891f0082078446488ad0ac6103204cc13104223e4c187910c80ff035c09882111f264434086830e807f028c033803f14b2486c01340678146024404d819100ce486c25882f304a5019e048809b01460264033800f09aa0a1c3ed83f725e2131c0258259032206640ca81c3036e058c62281371f6221640528c2700fe0ad408340a590860c6c62c81d9037a336c674839b0176051a04cc0d1001d01d6143826880970b7c007403f802a003c0518191050e428415185a0801f028c048809b032206640ca81c70096003c03a88431082201c033802d0132486c01f935b05d21dfc3bc8250807f210490d81a3014a210c0858a870d0604ec01f40b1965e33cc0748adc813f09bc85e40678322027a01fc131042204e48658fed1f22413c80c813300ce00fa03ac00f0096028c0b181ea80c3206c0328f8d1fd2412c2b3802585fa052a007c04b0146024404d819100c2009406b86c70ef61dd4258800f005a0944742406180960654051809b038e06640e1816300c2026415080df00ea039c06340758542037c1438075252e03f204cc0a302c6150c025406180c20654051809b038e042c3998099016205e40c38bd881630654051809b038e042c0308733009606640e181bb016207640de80bb00560e6a05dc1f901a502c613080a30122026c05880bb01e6401a04cc195013102ee2f582a28163155c151409f8aae0a8c007406180960654051809b038e042c04881910332070c0b191cb005a027c058836f00c2)))) (q (q (ReplayFast.packedGroup 6 0x6dc02487e703360d5c7b780331fea017c34780971bbe376c3339203011a209c44982f5200637ac7e082b90b0a0d02057c06b1ffa008c7fb808300363fd40a985772006209c05792031f5502be0358ffd00463fdc041801b02a615dc8018ff512b601ac7fe80231fee020c00d8153055215744b5891903723f841108fd4812f01ac7fe813904de08247f48ff5066638d2035c0231fee001c0b1806b092a150a035ce3500463fdc00381630a863f540db806a80933fd40b1804880d7008c7fb848f1fd200dc2448ff500be001c0b1821b044a02347e08fab112a25b43388f71050222046f24049a00a16942c380288047001c01181630305008e18f802304963fd2011c049063e008c7f4850300af23d4ae1801105ba5602024c31f03f63ff2011c097063e01aa00dce35041209842418fe9003616140248e9500460b9c7b740498036377405d9005200e161471a84831fd200dc13a80b901663be402c810f0ff204ac7b788971232065c161882d1fc1006e05d90050d5a38d42418fe9006e09d46ee893f12ea3f0400d80570d22169c3fc90031ede1e5c01180e11d2a02e401ac2830be1008e01180c31f8224fc71a820904ea02ec80281630092377406e80af02a1008e71a86b31fee07fc09781971fc203347e0835900460d3c7d58faf0aee3be4801811300b200d2066c1971fc2058c00386b3025e38d47fb818303fe02d42708fff0cc21d8c31a8aa9200a044c2078ef8818738d41048e3509063fa4252882d032e3f8205dc4891ffa208424584831fd21a34332945912d6246405d8fc1127e161416140bb9c6a208425240b9800e0a5495b90011ffe1d7410040b5850e0d3a058c16302d502b652f8f0506d602ae26380a59bae1a042f8842307090276052826f013902966da82711c1902761048db081330eec5ca404183d2077a01cc27502c6219419280f90b0a003c01c82c512861fc47b88041202a44049638f8c80830aec02080371c71004e0ca815b02a6004c14a90068073037c2b483a5016a1eb401c407786d60c943964075861a5162038c58b02750156051805502c606dc00780291f6a01c4848858903223f2a038c00f1f6a09bc84c405582c606dc02a8585091a06441a6406b82c6001c0c14055801e00a2027c05502aa0a1c027406985f62a42033c1b501f6009a030c6a304850156143810b086e013e0338124809709d424885770335011e00385428043001c05640158392002eae180da800f001c01086d905ca002c051801502be0e2409781891082042449f819b009e06ba010c021000e0b941668bef008e0084003828302c20b9416685af17b500860258055008e18640ce8845000e0a0c0b0807305be06dc0108b9916b22e749f8854d117e4d8c5cd4055808e012c003828302c201cc01083bb00aa00ec2d78b6080ab011c0258619033a2114003828302c201cc16f802117862da45ec93f10a9a22fc9b18bce8097001c141816100e6070c597828d166e489c4d9888f09ae2c82023c00b036e010e0b180288043058c00382e5036e028c36e812f0042010c16f8a9f050601cc0b091fd008e037c0258aab000e0b94097800b019e06fc077404b85122bbcad98a9a808f01cc00386dd01460b940f982cb0481010e00386dd05ca028c09780150016057c1c481c31082268c0c48f17008601a4ad0897480871a042bb819b05b6333418e402180422ab2015c1b71535008600382e50599005600382e501461f7a003c01502c6002c003877b026e0a440158015000e09ec01081630f021dec48e91e30016570c36d814707ea2c3a015c015000e09ec01091530026058c0e1801102061e0448e877b23c609e48b2800b2b8600ac7528f2280570fd4138807b1c350086003800b002a570c3c08070800f002c00a827b000e3ed47cf81c8800f058c005809f038600ac005804b002a0ba43bc8027050600849f7886d07a20e841d4816300e6041c107840b0efe0b4c101827b04c206540cc885f00c2001c1118043062a007c1af809d016100ae00a802b0506070c101804b04f6002c023891d087e1a040c88195033201543bc8307004d015618d80ab1ed640449f78321031e05dc17f8c0c8097002c0258389108248bc101404b8332005413d88430096011c927404b80163ed440d81950131010e16580df028600f61c58a9a802b002c00a803d03560664021804b06a62102021c6db002900f6005803d2b8604c201ec0150016031491794fa802b002c00a803d0332064c02195c3025e228422884f51f3e00443c182d524ca03dc96f864c808700f40cc8130807b06dc01e8043001625f445084512b863ed490980110c82062411c819b0882055c7b6404385be00f402180c5008e015400581630052005421f811d052202d2021c131008600f202ac01500d601d4114821f045e015203ac2bd049607ec760406b80d63afc1388e1e80d70a641258e1c80ab00f4119823500870b7c8b2403d8016033405d804a802b00f400a80430096065416f834905d9010e01e804300aa560400a806a80ab00f416f9165032a0d241b3403d82620056005801502c6381200ac00b002a058c95e88a0802b1c7c00584f52b860b2c3c3400b85be015400a800b00ee0b740e18055002a247401e8163050e215401581bb266a21b403a922b01720ea41d0833d188a064cad74077850a) (q (ReplayFast.packedGroup 6 0x6d436a86a105b60e240ed82d7011e02f200ec00f000e0a0c01583f3002a000c0208259003a06d42ca8045809e031200ec0070006007407d8202803b0a0c0b18007005600541f9808505ae03cc05e824323ea1a9400e404182c6001c1418259021201f48f785930962434c096887105ae0eb400780410be2131c0684015863e0054013c0a9021201f48698026802b001c00a831f04b201141818003048e00cc04486d500d6076c036869f2092071425380db050647d4ac583851dc609f2044c28304b200fc08c809d015500ce18f803280db298c076406b8daa1c4c04480ec808b0a0c003831f01ea02e200ac283000e005404d831f01e90056141816301360c7c03680bf04b20e2401381ed26ca21ac41e80890d3e041c1d687b9008a129c64f842300d6154c06c802d0122005204dc06d29f60a0c015831f00da027c4a780bb04060bac07583d107de026c8a58907015e0fea04dc163154a0a4404d40bb9f6a02d204fc283024901b60038163063e06cc281809f01721acc0da806d05b6000c1a381db154a298c39a816300562b2c18f894f0152057405d81c300dd02ee003816315524e7492088ba813f0c7c9178109013d02e618f80b58066080a059c16315222aac9198a96815f058c96140a985060d3c002406f800e058c5548ab515722abc39f806f02e502861c495c3245e2102027c153013a47ca008c00704ea003c001804f188a035c008402b82c600aa04fc0b50009026e0b1814c812f0a0c0b1804d201e0372046c25b02d901ce039809a8117121410c40898ede04ca043c2851155020e14281228103096c5004077836e2e62038c79901c101b600380fc80d709642754065872a0a2a01ec1630079017e5cd89310e0a249c8a8897f00d62e6c5ac805f0e7e01945d3406b87de01ac1448325174e0794a7880b7195e2dba035c06107bd019612d870512fe147c1ef82890f2a2a0a031c28d02c60b6c5c188490006462c0038ba30c324e7c45d91d51736147c25180e90d6a13f45ac80618e6a0b8202fcb9b10de2d6202ec163095e2c9c87189af12522cb40f2886f016e06146578b2080af001c5f64039800e2f3200cd39f02ca22ec45c934323aa47142ec80890b1e1cd43f380268027006400982cc8033001c5c887010511004e0b18057095e037c0db80070696096c00384af03da0fbc17087550026371c18080768027058c170875503da1a9c18283cb095e015c02d83170506096c06f803910ae0be40eb80871d923aec2c2801905ce004c747403982c60b843aa830507960fbc0f684af00ae016c0038543062e0a0c12d836b00ee4c0433f865f27de18fc00c80130071016e0b180070a86016c0ed87c7052d016e0b180df036e001c1a5405782c61a22028c87b0be101261dd803a808f058c083403383220012008c28704b209a400281c90b26131c00885f0804b00148f780da803b007411940238146001200bc691065209347d44005800a008c00b80c7007d005e0028455000a087c0118163000a003c04f8025000e06d441881d30452066400b402580460b3c2c381268047058c00281ab000a4bc4130800f029e097c0cc8195008e131c7da80230552084c2ae801b052216241248e0f1f26415c05280252225008e002800f008e3ed426392f104c2053c12f8199032a006c011821f0b12005c70780a52225008e2c48e0f20363e4c052808b03b1005e00d82730522162412490570242406a002c005001704c405080570016447414c8e76801708240fd8e72800b00140058203002202a40e440119b6e082470a400b800a07240b1801b0046162c04f82870b4a3edc1548a5f035a005c0058fb10022221c86980331cee38fc1c186611042061a019c209203e3b2c833866b04ba0172005c0230b160f8c00540239d020824897400b910e002c1049067023e44b2005ce771cfe01c471f4005800a111406d800702c6006c2c4809f01ae169462288350395001600381630036001400580db00a2014c7c9901b006606dc0148127004606d2019c01b01ae1694011c8310116444a005c00500223402002c023000a020400582870b0a036c8f28e29000e018400d8033106e20c47db92bb1d0606847408e591036018c34d82ef1f4203fc71740338102002c00380db00c216146db881b0d46058c00d806d0ac60bc44a0915f0a86221c12c81051c7e401c0948e808047001c0b1867722a6134c14f802300c2035c0da8127029d008eac0855d0cee0a7c8a984d302c6006c40d81cd1c1e31140a781271062019488990990436089412f90572036050448f814a800b001c0b18543000e036c030881b0036398c02d86a31c16096444395c3209616140829007000a440a00dcddd00463fdc003801b04ea00cc7fe80491fea1a8c680806108aa570c0088e35050e041479b80812b023fa2024c0231fee006c13a804904e238d2024c03301923ff2019c0231fee006c13a813904de08247f48ff51c6a003c243401b80663dbc00d8e3500d63ff40118ff7012e12447f4832f03323f82019c01b032a38d200dc06b1ffa008c7fb808300363fd40578f6f006601248018663264501260358ffd00463fdc041801b015e06dc024815300be3eac15481b1188a066c12f8f6f1bba20cc110842306820dc47e08819296e067c353951305a1017e0358ffd00463fdc041801b015e) (ReplayFast.packedGroup 6 0x3acc072823f0e6a0fbc10b40218a060b3200ec1d517a1006e14d82d9078a29e415b80d11bfa03040158fe68033001c00bc81b0007070c00140158946036c063400b8e6a037a001c0030016001e054831f0322001c01382028017000c5e18015002e0f5c00e82c700062fbc0058289079a0c141bb401780062cda005c01d010e0054a428701011224244868927114e4634260808100fa037c3b680370cca0ac402c868b00e9000e001801507e6002c00280170032008c24f401980161b7c0024017800a0c0c12c80170da60a7c1bc8019090a0c9a00cc043011608b41a64017860609640d1838906f2568c421400b8006064c0c8800b002e1b7c18182590346125c2ce8840802f0c0c12c81a30016005c24b88410d5a41da00bc6df0015000e00a801d002e09d405481910032009413a83f30152064400c91ef06ca0e2436a818b04c2140c26a84d3098e000c010801b107a1a840568a6323d2093c02d401b898e134c1c480af05521b2436a808d003500860d3902b013d006e04880b1038a106c8f44003815247bc1b286b30e6a50741c486d50152027404f8225003620f40018066803700d409f869f10620564056903106361bc409e8f75005a05ec0ed886507660ed41fd90d52ad62fea00cc389016a1ecc42040178042005c00c801b013a1244247848307120a5c09a804b0632418437781af1a9a014c0578095013d006e248848304c237f40198389052e263c18c91fd0ad6026a00cc021002e12442478483003a00646fe8033021a0e2414b898f0476268c8fe86af146602ba00cc021002e12442478015003a006c017838910862104025868105b60d1c99a8019227e094404b8049070603743ae8f6300de3b3a017c015002e006c01083890922123c2418261003a210c420804b0d0226ec0be859504a200fc19c802f009a01241c180dd0eba1984236911080370e240108491091e120c42188410096006c170820c80370fcc00d805b04ce06ba00dc843056a06bc6a680730fae3db200bc0210082233400a801d07e60104001805500420114027897b0916042420786ad127e02cc024809f003609841c48297035e268c0cd80ab03ce099c03881c5006a1bbc1c180dd0eba198400b906a80ab01540a983890125004e02f801280bb017400940a5a4d2004a033c2830149001e003806680f701ec00940e1800e0bda06fc3df00250376766801280f301e400940db865a004a06cc8dd0025035e74f8012807700ec00940d58806004a069ca0f0025034600381fc819f136400940cd82c607ba064c7cf0025031e48d8012818b4e0c00940c38c1a004a060c163267902fe1318012817b058c8c540bb800e42e205ccf57002502ce0b192bc81630a0c3f140af8506108a056c28313e502ae9d08012814751cc00940a190c6004a04fd465002502760b1931481370a0c968409582c63c42048c2831bad00060008012811f03a400940898182004a043c51f00250216141886c8107058c06f40818236004a03ec117002501ce003872e80df043c009406d800e2e42035c00716f901a60038ba280c7001c5b3405b800e058c16b40518a2a004a027c1630026037c0278055288e103c0a9404f82c6001c16b838901460a5c0a9897b0212059c04a4049802639dc7ae810f1d95011609a802080831b7c010403f82c60a0c8cf80508067394c84c83232175007600a801d006500a6003801317da01245b3401d800e007459a803900262374144401d807a058c003801307e6000c00e802900722fb407493ac807b001c59a4033800e2faa00ac1b7002900ae3cf9528802b2e940b180150056000c014402b850600740f8825b0b0a00ac010800501420a3c0c880db25fe17b4056402b850607c4188803d00b50076141894f03e200cc010401180220b7200cc163052500560b18013174a2c9c00a8b9904b2000c18182db063e00a42818b831736185c07483f5003100560098063174d004e0db81631536070c00e816300062a9416d802b01aa00541668021153e00cc009805b030a05141d240338102200409a401d803a058c555402b8386001c0b18aa9002a2a7c1f98068803b070c00381631552005454f8a9100560074003816307e6005454f8aa907de03e4034402b800e0a0c0b1881b15222aa400a8a9f152e02cc1db835f121224348a8918d252a2ab4166850300562a541f792a7064a1cd42b882888057058c9868aa0803b2a543348aa0802b0a0c1a7801500560fcc019801d00060734020803f00da1b540ed401d800e00ac1f98015003a00cc022854f021608f40ca81c8808b001c020804f2b8606d407d95cb00d900ce0d9801d086a011400880330506058c00383ad00560fcc00a80eb013a01cc16b8dfc808b0a0c0b184c7003a10d41ad8087154a00cc0228027016901160038163005600541f9801d008a2b1c359806700e60b6c1c48acb0386066c037815d1d2101161418259062e0b3402284d3098e039a022c04505920102022c083008a013cae1807300d9013e003828302a602c41f780ea808b001c001806702e1007600e800480833ed401f822f00a9007600a802b07e60074909819100820114027806b03da01b60b1800705ae02f2035c163000e0a0c12c867700e60e1416b8dfd23e60d8a027c00701a5011600e92130322080a020c28304b205640228163000e))) (q (ReplayFast.packedGroup 4 0x7e40038051011e186c061914f11760ed48c6876b0e6a0074182800e8003006c003808f0c3600041f7802101b20f5c052914f051202841db8325016e32bc5c0402180020fbc00d81b7063e01dc00887350109000600e801f0036001c1ee80510c3619a41b080d72b6e02840008031048a032c44f8204803f06dc5ac401d8006006c003808f0c3602948a780d5071e0edc1ae95b716aa2d5c0808b6a8037000c00381b700d2036414480c32296241c919806b0792006c03683131a32044401480bc8037000c00381b700d2036414480c32296241c919806b0792186c1ae903f01a6015c182806280270a6c39a81d5000e023c00d8289010601cc05c807917890046003808f0c36004c97e400f800629048a7835d014e53f404c40078006001c42481b717360f5c070801f178e00445e4831f0521001e5e88007002e00740074017879a0a22007c003002e003c5e4861917362d7c069835d06262e2200bc289079a0c12007cb9b05120f341828003079a06a45af804712ee01fc0678b89001e1c44391826d06ba02ec5058a550155001e0db8bd100422f2400b8b9b00720ee43a3803b121a2d7c8c6800705c2002c5dc4021973600840018747121a4634453890923a60ee412a8039059a25dc00c8655171201ec5dc8eab06ba01f405f80df00b6) (q (ReplayFast.packedGroup 3 0x4001803d16724f5c00284af252a26cc447800716422cb402e8015164600349e14007800200f40018b3927ae00149b992948007000c002c00100322caa001c001000600f4043800516460d7c1fe890d231a2cb40048b21000e209c89c4009860a0b840058016800f000c00084af16420f5401e800516460d7c1fe890d231a229c4849177120e1c141db8087165a033439f80a3018a49fc3b48065016e032400b8008800b000400183cb060a0c4c02380cd164a0d741be8f3a8003000c007801b000207e400380510022007c39f876b12fe452c792815d00090046007801b00c2006403b80130021003e001801b0002) (ReplayFast.packedGroup 0 0x38606dc0008b27036e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38515 : (runProg 6 (evenMask 217) (s38515,get4 s38515 0) p38515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h84 h103 h108 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3030 127),(R (R Z7394 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u84 Z968 84),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1638 80),Z5230,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2356 109),Z6494,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z139,Z3326,(R Z7644 u24 24),Z139⟩,⟨Z1148,(R Z4632 u103 103),Z1148,Z1148⟩,⟨(R u44 Z1838 44),(R Z5482 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2556 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z347,Z3591,(R (R Z7767 u64 64) u128 128),Z347⟩,⟨Z1329,Z4864,Z1329,Z1329⟩,⟨Z2003,Z5635,Z2003,Z2003⟩,⟨Z2750,Z7086,Z2750,Z2750⟩⟩,⟨⟨Z551,Z3827,Z551,Z551⟩,⟨(R u76 Z1455 76),(R (R Z5125 u14 14) u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2187,(R Z5824 u103 103),Z2187,Z2187⟩,⟨Z2885,(R Z7234 u24 24),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u44 Z3060 44),(R (R Z7560 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u84 Z1026 84),(R (R Z4176 u14 14) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1725,(R Z5269 u103 103),Z1725,Z1725⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6730 u64 64) u128 128),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u76 Z185 76),Z3375,(R Z7664 u24 24),(R u76 Z185 76)⟩,⟨Z1190,(R (R (R Z4760 u14 14) u78 78) u103 103),Z1190,Z1190⟩,⟨Z1871,Z5527,Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R Z6971 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z382,Z3642,Z7812,Z382⟩,⟨Z1360,(R (R Z5059 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2047,(R Z5681 u103 103),Z2047,Z2047⟩,⟨Z2777,(R Z7108 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3861,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2237 u108 108),Z5864,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2939 113),Z7309,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3103 u108 108) u128 128),Z7589,(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4236,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5303,Z1762,Z1762⟩,⟨(R u113 Z2506 113),(R Z6818 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3488,Z7691,Z263⟩,⟨(R u84 Z1234 84),(R Z4805 u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1947,Z5568,Z1947,Z1947⟩,⟨(R Z2653 u20 20),Z7003,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z455,Z3725,Z455,Z455⟩,⟨Z1395,(R (R Z5091 u14 14) u78 78),Z1395,Z1395⟩,⟨(R Z2078 u103 103),(R Z5726 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2806,Z7131,Z2806,Z2806⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z3998,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6070,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2978,(R (R Z7331 u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3209 u125 125),Z7610,(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z4430,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1821,Z5443,Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6845,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3538,Z7730,(R Z298 u78 78)⟩,⟨(R u93 Z1281 93),Z4835,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z5606,Z1969,Z1969⟩,⟨Z2675,(R (R Z7052 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z528,Z3765,Z528,Z528⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5108 u14 14) u78 78),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u44 Z2140 44),Z5771,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2846,Z7168,Z2846,Z2846⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4136 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2315 109),Z6350,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2996,(R (R Z7352 u64 64) u128 128),Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3034,(R (R Z7500 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z979,(R (R Z4163 u14 14) u78 78),Z979,Z979⟩,⟨(R u80 Z1649 80),Z5240,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2361 109),Z6546,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3333,(R Z7649 u24 24),(R Z163 u12 12)⟩,⟨(R Z1171 u24 24),Z4694,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1850,Z5491,Z1850,Z1850⟩,⟨Z2575,Z6895,Z2575,Z2575⟩⟩,⟨⟨(R Z351 u103 103),Z3615,Z7773,(R Z351 u103 103)⟩,⟨Z1342,Z4873,Z1342,Z1342⟩,⟨Z2034,Z5648,Z2034,Z2034⟩,⟨Z2762,(R (R Z7094 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z564,Z3835,Z564,Z564⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u44 Z2198 44),(R Z5829 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2890 u128 128),Z7240,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3067,(R Z7570 u24 24),(R u65 Z31 65)⟩,⟨(R u84 Z1031 84),(R (R Z4182 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1737,Z5280,Z1737,Z1737⟩,⟨(R u44 Z2446 44),(R (R Z6747 u64 64) u128 128),(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R u1 Z200 1),Z3397,(R Z7674 u24 24),(R u1 Z200 1)⟩,⟨Z1195,(R (R Z4764 u14 14) u78 78),Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z5545,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),(R Z6980 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3675,(R (R Z7836 u64 64) u128 128),(R u80 Z390 80)⟩,⟨Z1368,(R (R Z5063 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2053,Z5699,Z2053,Z2053⟩,⟨Z2781,(R Z7113 u24 24),Z2781,Z2781⟩⟩,⟨⟨Z724,Z3874,Z724,Z724⟩,⟨(R u93 Z1489 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z5958,Z2241,Z2241⟩,⟨Z2958,Z7315,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3158,Z7595,(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4318,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1788,Z5308,Z1788,Z1788⟩,⟨(R u113 Z2510 113),(R Z6823 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3495,Z7697,Z270⟩,⟨(R u84 Z1239 84),Z4813,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1953,Z5574,Z1953,Z1953⟩,⟨(R u84 Z2663 84),Z7022,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3732,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1406,(R (R Z5095 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2082,Z5734,Z2082,Z2082⟩,⟨(R Z2813 u63 63),Z7137,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4030,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2297 45),Z6127,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2984,(R Z7335 u24 24),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7626 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1135,Z4462,Z1135,Z1135⟩,⟨(R u44 Z1826 44),Z5449,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2528 49),Z6853,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z309,Z3563,Z7735,Z309⟩,⟨(R u93 Z1293 93),Z4844,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z5614,Z1974,Z1974⟩,⟨(R u113 Z2708 113),Z7057,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z535 u12 12),Z3794,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u76 Z1442 76),(R (R Z5112 u14 14) u78 78),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2156,(R Z5790 u103 103),Z2156,Z2156⟩,⟨(R (R Z2864 u24 24) u64 64),Z7175,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4142 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),Z6414,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3003,(R (R Z7361 u64 64) u128 128),Z3003,Z3003⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3041,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R (R Z4167 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z6606,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3341,(R Z7654 u24 24),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1178,(R (R Z4751 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1857,Z5500,Z1857,Z1857⟩,⟨(R u49 Z2579 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z357,Z3619,(R (R Z7793 u64 64) u128 128),Z357⟩,⟨Z1351,(R Z4881 u103 103),Z1351,Z1351⟩,⟨Z2038,Z5658,Z2038,Z2038⟩,⟨Z2769,Z7098,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3849,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1471 29),(R (R Z5134 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2229,Z5841,Z2229,Z2229⟩,⟨(R u49 Z2895 49),Z7259,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3080,(R Z7575 u24 24),(R u1 Z36 1)⟩,⟨(R u84 Z1035 84),Z4202,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1752,(R Z5287 u103 103),Z1752,Z1752⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6767 u24 24),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3422,(R Z7678 u24 24),(R u65 Z232 65)⟩,⟨Z1199,Z4772,Z1199,Z1199⟩,⟨Z1931,Z5556,Z1931,Z1931⟩,⟨(R u113 Z2617 113),Z6987,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z402,Z3682,(R (R Z7847 u64 64) u128 128),Z402⟩,⟨Z1380,(R (R Z5067 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2070,Z5711,Z2070,Z2070⟩,⟨Z2785,Z7118,Z2785,Z2785⟩⟩,⟨⟨(R Z748 u16 16),Z3878,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2247 44),Z5994,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2965,Z7322,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3182 u64 64),Z7600,(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z4352,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),Z5422,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),(R Z6827 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z283,Z3503,Z7707,Z283⟩,⟨(R u84 Z1244 84),Z4819,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1961,Z5579,Z1961,Z1961⟩,⟨(R u84 Z2667 84),(R (R Z7035 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z495,Z3741,Z495,Z495⟩,⟨Z1410,(R (R Z5099 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u109 Z2115 109),Z5740,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z7143,Z2820,Z2820⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4122 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2301 45),Z6182,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2988,(R Z7340 u24 24),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 (R Z3263 u125 125) 127),(R Z7634 u24 24),(R u65 Z117 65)⟩,⟨Z1139,Z4556,Z1139,Z1139⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z6860,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z3574,Z7743,Z317⟩,⟨Z1309,(R Z4851 u103 103),Z1309,Z1309⟩,⟨Z1984,Z5621,Z1984,Z1984⟩,⟨(R u113 Z2720 113),Z7062,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z541 76),Z3803,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5117 u14 14) u78 78),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2179,Z5807,Z2179,Z2179⟩,⟨Z2869,Z7206,Z2869,Z2869⟩⟩,⟨⟨Z927,(R (R Z4147 u14 14) u78 78),Z927,Z927⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5213,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6451 u24 24),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3019,Z7366,Z3019,Z3019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3049,Z7533,(R u65 Z23 65)⟩,⟨(R u84 Z1021 84),(R (R Z4171 u14 14) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2395 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3357,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u84 Z179 84)⟩,⟨Z1182,(R (R Z4756 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z1866 u108 108),Z5516,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2589 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3635,Z7804,(R (R Z378 u16 16) u24 24)⟩,⟨Z1356,Z4895,Z1356,Z1356⟩,⟨Z2043,Z5669,Z2043,Z2043⟩,⟨Z2773,Z7103,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z3855,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1475 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2233,Z5847,Z2233,Z2233⟩,⟨(R u113 Z2927 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3099 u108 108) u128 128),Z7579,(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),Z4216,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1758,Z5294,Z1758,Z1758⟩,⟨(R u49 Z2495 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z251,Z3463,(R (R (R Z7686 u24 24) u64 64) u128 128),Z251⟩,⟨Z1230,Z4782,Z1230,Z1230⟩,⟨Z1942,(R Z5562 u103 103),Z1942,Z1942⟩,⟨Z2645,Z6995,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z440 65),Z3689,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1386,(R (R Z5071 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2074,Z5720,Z2074,Z2074⟩,⟨Z2791,Z7126,Z2791,Z2791⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z3978 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 Z2254 44),Z6030,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2972,Z7327,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3205 u125 125) u128 128),Z7606,(R u1 Z89 1)⟩,⟨Z1102,(R Z4390 u103 103),Z1102,Z1102⟩,⟨(R Z1817 u103 103),Z5432,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3531,Z7721,Z292⟩,⟨Z1254,Z4824,Z1254,Z1254⟩,⟨Z1965,Z5598,Z1965,Z1965⟩,⟨Z2671,Z7043,Z2671,Z2671⟩⟩,⟨⟨Z505,Z3761,Z505,Z505⟩,⟨Z1414,(R (R Z5104 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u109 Z2128 109),(R Z5753 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),Z7149,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4131 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5175 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2306 45),(R Z6246 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2992,Z7344,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,(R Z7640 u24 24),(R u65 Z127 65)⟩,⟨Z1144,Z4602,Z1144,Z1144⟩,⟨Z1834,Z5474,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z6875,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z3582,(R (R Z7747 u64 64) u128 128),Z332⟩,⟨Z1321,Z4856,Z1321,Z1321⟩,⟨Z1999,(R Z5629 u103 103),Z1999,Z1999⟩,⟨Z2745,(R (R Z7067 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u76 Z545 76),Z3820,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1451 76),(R (R Z5121 u14 14) u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2183 u108 108),(R Z5819 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2876,(R Z7228 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4152 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5219,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z6479 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3024 u63 63),Z7383,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3031 127),(R (R Z7396 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u84 Z969 84),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1640 80),Z5231,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2357 109),Z6502,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z141,Z3327,(R Z7646 u24 24),Z141⟩,⟨Z1167,(R Z4640 u103 103),Z1167,Z1167⟩,⟨Z1845,(R Z5483 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2557 113),(R Z6889 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3595,(R (R Z7768 u64 64) u128 128),(R Z348 u103 103)⟩,⟨Z1330,Z4865,Z1330,Z1330⟩,⟨Z2030,Z5643,Z2030,Z2030⟩,⟨Z2754,Z7087,Z2754,Z2754⟩⟩,⟨⟨Z556,Z3829,Z556,Z556⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z5127 u14 14) u78 78),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R Z2188 u108 108),(R Z5825 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2887 u128 128),(R Z7235 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3061,(R Z7567 u24 24),(R u65 Z28 65)⟩,⟨(R u84 Z1027 84),(R (R Z4178 u14 14) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1734,Z5272,Z1734,Z1734⟩,⟨(R u109 Z2421 109),Z6735,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3392,(R Z7665 u24 24),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1191,(R (R Z4761 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u45 Z1873 45),(R Z5534 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),(R Z6972 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z3644,(R (R Z7814 u64 64) u128 128),Z386⟩,⟨Z1362,(R (R Z5060 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2048,(R Z5682 u103 103),Z2048,Z2048⟩,⟨Z2778,(R Z7109 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3866,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2238 u108 108),Z5866,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2942 u125 125),Z7310,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3104 u108 108) u128 128),Z7591,(R u65 Z62 65)⟩,⟨(R u29 Z1051 29),Z4238,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1763,Z5304,Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R Z6819 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z266,Z3489,Z7692,Z266⟩,⟨Z1236,Z4806,Z1236,Z1236⟩,⟨Z1948,Z5569,Z1948,Z1948⟩,⟨Z2659,(R (R Z7008 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z459,Z3726,Z459,Z459⟩,⟨Z1401,(R (R Z5092 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2079 u103 103),(R Z5727 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2809 u63 63),Z7133,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4006,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z6098 u64 64) u128 128),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2979,(R Z7332 u24 24),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3254 127),(R (R Z7611 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),(R Z4438 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1822,Z5444,Z1822,Z1822⟩,⟨(R u49 Z2524 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3540,(R (R Z7731 u64 64) u128 128),(R Z299 u78 78)⟩,⟨(R u93 Z1286 93),Z4836,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,(R Z5609 u103 103),Z1971,Z1971⟩,⟨Z2681,Z7054,Z2681,Z2681⟩⟩,⟨⟨Z529,Z3767,Z529,Z529⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5109 u14 14) u78 78),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u44 Z2150 44),Z5776,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2852,(R (R Z7169 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4138 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1582 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2317 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2997,Z7353,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3035,(R Z7501 u24 24),(R u1 Z11 1)⟩,⟨Z980,(R (R Z4164 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1654 u128 128),Z5242,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2363 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3335,(R Z7650 u24 24),(R Z164 u20 20)⟩,⟨(R Z1172 u24 24),Z4696,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1851,Z5492,Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z6898,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3616,(R (R Z7775 u64 64) u128 128),(R Z352 u103 103)⟩,⟨Z1343,(R Z4876 u103 103),Z1343,Z1343⟩,⟨Z2035,Z5650,Z2035,Z2035⟩,⟨Z2763,(R Z7095 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3843,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1468 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2199 44),(R Z5830 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2891 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u44 Z3068 44),(R Z7572 u24 24),(R u65 Z32 65)⟩,⟨(R u84 Z1032 84),(R (R Z4183 u14 14) u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1749,Z5281,Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6752 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3401,(R Z7675 u24 24),(R u65 Z221 65)⟩,⟨Z1196,(R (R Z4765 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u109 Z1917 109),Z5546,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2614 113),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3677,Z7840,(R u80 Z394 80)⟩,⟨Z1369,(R (R Z5064 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2067,Z5705,Z2067,Z2067⟩,⟨Z2782,(R Z7114 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R Z745 u16 16),Z3875,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2243 44),(R Z5981 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2959,(R (R Z7319 u64 64) u128 128),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3179 u64 64),(R (R Z7596 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4326,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5310,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R Z6824 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3496,Z7699,(R Z272 u14 14)⟩,⟨(R u84 Z1240 84),Z4814,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1956,Z5575,Z1956,Z1956⟩,⟨(R u84 Z2664 84),(R (R Z7026 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z483 u12 12),Z3733,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,(R (R Z5096 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨(R u127 Z2815 127),Z7139,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4034,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2298 45),Z6138,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2985,(R Z7337 u24 24),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7629 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1136,(R Z4522 u103 103),Z1136,Z1136⟩,⟨(R u44 Z1827 44),Z5454,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2529 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z310,Z3564,Z7738,Z310⟩,⟨(R u93 Z1299 93),Z4846,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,(R Z5617 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7058,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3797,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1443,(R (R Z5113 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2170,(R Z5791 u103 103),Z2170,Z2170⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7176 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4143 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5187 u14 14) u78 78),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2322 109),Z6418,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3008,Z7362,Z3008,Z3008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3042 127),(R (R Z7521 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),(R (R Z4168 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5255,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2384 45),(R (R Z6626 u64 64) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3351,(R Z7655 u24 24),(R u76 Z176 76)⟩,⟨Z1179,(R (R Z4753 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1860,Z5501,Z1860,Z1860⟩,⟨(R u49 Z2586 49),(R Z6920 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z360,Z3620,(R (R Z7795 u64 64) u128 128),Z360⟩,⟨Z1353,Z4885,Z1353,Z1353⟩,⟨Z2039,Z5659,Z2039,Z2039⟩,⟨Z2770,Z7099,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z3852,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1472 29),(R (R Z5135 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2230,Z5843,Z2230,Z2230⟩,⟨(R u49 Z2901 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3082,(R Z7576 u24 24),(R u1 Z37 1)⟩,⟨(R u84 Z1036 84),Z4206,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1753,(R Z5288 u103 103),Z1753,Z1753⟩,⟨(R u49 Z2490 49),Z6774,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3427,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1200,Z4773,Z1200,Z1200⟩,⟨Z1936,(R Z5559 u103 103),Z1936,Z1936⟩,⟨Z2628,(R (R Z6991 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z3683,(R (R Z7848 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z5068 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2071,Z5713,Z2071,Z2071⟩,⟨Z2786,Z7119,Z2786,Z2786⟩⟩,⟨⟨Z750,Z3879,Z750,Z750⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5153 u14 14) u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u44 Z2248 44),Z5998,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2967,Z7323,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3183,Z7601,(R u65 Z71 65)⟩,⟨Z1091,Z4362,Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z5424,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3506,Z7709,Z285⟩,⟨(R u84 Z1245 84),Z4820,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1962,Z5588,Z1962,Z1962⟩,⟨Z2668,Z7040,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z499 76),Z3756,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1411,(R (R Z5100 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u109 Z2116 109),Z5741,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2822 127),(R (R Z7144 u64 64) u128 128),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4123 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2303 45),Z6190,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2989,(R Z7341 u24 24),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,(R Z7635 u24 24),(R u65 Z118 65)⟩,⟨Z1140,Z4570,Z1140,Z1140⟩,⟨Z1831,Z5460,Z1831,Z1831⟩,⟨(R u113 Z2549 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z318,Z3575,Z7744,Z318⟩,⟨Z1310,Z4852,Z1310,Z1310⟩,⟨Z1987,(R Z5625 u103 103),Z1987,Z1987⟩,⟨(R Z2731 u125 125),Z7063,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u76 Z542 76),Z3806,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u84 Z1448 84),(R (R Z5118 u14 14) u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨Z2870,(R Z7215 u24 24),Z2870,Z2870⟩⟩,⟨⟨Z928,(R (R Z4148 u14 14) u78 78),Z928,Z928⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨Z2329,(R Z6454 u24 24),Z2329,Z2329⟩,⟨(R Z3020 u63 63),Z7368,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3052,(R (R Z7538 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u84 Z1022 84),(R (R Z4172 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2397 45),(R Z6719 u24 24),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3359,(R Z7661 u24 24),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1184,(R (R Z4757 u14 14) u78 78),Z1184,Z1184⟩,⟨(R Z1868 u108 108),Z5522,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2590 49),(R Z6959 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3637,Z7805,(R (R Z379 u16 16) u24 24)⟩,⟨Z1357,Z4898,Z1357,Z1357⟩,⟨Z2044,Z5674,Z2044,Z2044⟩,⟨Z2774,Z7105,Z2774,Z2774⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3857,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1476 29),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2234,Z5848,Z2234,Z2234⟩,⟨(R u113 Z2928 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3100 u128 128),Z7580,(R u1 Z42 1)⟩,⟨(R u84 Z1040 84),(R Z4222 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1759,Z5295,Z1759,Z1759⟩,⟨(R u49 Z2496 49),(R Z6806 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z257,Z3464,(R (R (R Z7687 u24 24) u64 64) u128 128),Z257⟩,⟨Z1231,Z4799,Z1231,Z1231⟩,⟨Z1943,(R Z5563 u103 103),Z1943,Z1943⟩,⟨(R Z2650 u20 20),Z6996,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5088 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2075,Z5721,Z2075,Z2075⟩,⟨Z2793,(R (R Z7127 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z768,(R (R Z3979 u14 14) u78 78),Z768,Z768⟩,⟨(R u29 Z1504 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2256 44),Z6034,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2973,Z7328,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3206 u125 125) u128 128),Z7607,(R u1 Z90 1)⟩,⟨Z1105,Z4404,Z1105,Z1105⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨(R u113 Z2519 113),Z6839,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3533,(R (R Z7722 u64 64) u128 128),(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),(R Z4830 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,Z5601,Z1966,Z1966⟩,⟨(R u84 Z2672 84),Z7044,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z510 u78 78),Z3762,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1417,(R (R Z5105 u14 14) u78 78),Z1417,Z1417⟩,⟨Z2133,(R Z5764 u103 103),Z2133,Z2133⟩,⟨Z2840,(R (R Z7151 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z883,(R (R Z4132 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 Z1565 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2312 45),(R (R Z6289 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2993,Z7345,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3322,(R Z7641 u24 24),(R u65 Z128 65)⟩,⟨Z1145,Z4604,Z1145,Z1145⟩,⟨(R u44 Z1835 44),Z5476,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2553 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z334,Z3585,Z7754,Z334⟩,⟨Z1322,Z4857,Z1322,Z1322⟩,⟨Z2000,(R Z5630 u103 103),Z2000,Z2000⟩,⟨Z2746,(R Z7083 u24 24),Z2746,Z2746⟩⟩,⟨⟨(R u76 Z546 76),Z3821,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1452,(R (R Z5122 u14 14) u78 78),Z1452,Z1452⟩,⟨(R Z2184 u108 108),(R Z5820 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2878,(R Z7229 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4154 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5223,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2334 45),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3026 127),Z7386,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3032 127),(R (R Z7397 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u84 Z970 84),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u80 Z1644 80),Z5232,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2358 109),Z6510,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z148,Z3328,(R Z7647 u24 24),Z148⟩,⟨(R Z1169 u24 24),Z4656,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,Z5489,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6890,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3613,Z7770,(R Z349 u103 103)⟩,⟨Z1332,(R Z4868 u103 103),Z1332,Z1332⟩,⟨Z2032,Z5644,Z2032,Z2032⟩,⟨Z2755,Z7089,Z2755,Z2755⟩⟩,⟨⟨Z557,Z3830,Z557,Z557⟩,⟨(R u84 Z1457 84),(R (R Z5128 u14 14) u78 78),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2189,(R Z5826 u103 103),Z2189,Z2189⟩,⟨(R Z2888 u128 128),(R Z7236 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u44 Z3062 44),(R Z7568 u24 24),(R u65 Z29 65)⟩,⟨(R u84 Z1028 84),(R (R Z4179 u14 14) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1735,Z5275,Z1735,Z1735⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6736 u24 24),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z194,Z3393,(R (R (R Z7666 u24 24) u64 64) u128 128),Z194⟩,⟨Z1192,(R (R Z4762 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u45 Z1885 45),Z5542,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2605 113),(R Z6973 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3647,(R (R Z7816 u64 64) u128 128),(R u80 Z387 80)⟩,⟨Z1365,(R (R Z5061 u14 14) u78 78),Z1365,Z1365⟩,⟨Z2049,(R Z5684 u103 103),Z2049,Z2049⟩,⟨Z2779,(R Z7110 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3868,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5145 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2239 u108 108),Z5869,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2946,Z7311,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 (R u29 Z3115 29) 45),Z7592,(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),Z4242,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z6820 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3491,Z7694,(R Z268 u14 14)⟩,⟨Z1237,Z4810,Z1237,Z1237⟩,⟨Z1950,Z5572,Z1950,Z1950⟩,⟨Z2660,Z7010,Z2660,Z2660⟩⟩,⟨⟨Z469,Z3729,Z469,Z469⟩,⟨Z1402,(R (R Z5093 u14 14) u78 78),Z1402,Z1402⟩,⟨(R Z2080 u103 103),(R Z5728 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2811 u63 63),Z7135,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u80 Z813 80),Z4010,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6118,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2982,(R Z7333 u24 24),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3255 127),Z7618,(R u1 Z101 1)⟩,⟨Z1128,Z4450,Z1128,Z1128⟩,⟨(R u44 Z1823 44),(R Z5446 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2525 49),Z6848,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3542,(R (R Z7732 u64 64) u128 128),Z300⟩,⟨(R u93 Z1287 93),Z4838,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z5610,Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z7055,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z3774,Z531,Z531⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5110 u14 14) u78 78),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u44 Z2151 44),Z5777,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2861 u64 64),(R (R Z7171 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4139 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5183 u14 14) u78 78),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2318 109),(R Z6402 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2998,Z7356,Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3037 127),(R Z7503 u24 24),(R u1 Z12 1)⟩,⟨Z988,(R (R Z4165 u14 14) u78 78),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2381 u78 78),Z6578,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3337,(R (R (R Z7651 u24 24) u64 64) u128 128),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1173 u24 24),Z4698,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1854,Z5497,Z1854,Z1854⟩,⟨(R u49 Z2577 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z353,Z3617,(R (R Z7786 u64 64) u128 128),Z353⟩,⟨Z1349,(R Z4879 u103 103),Z1349,Z1349⟩,⟨Z2036,Z5653,Z2036,Z2036⟩,⟨Z2764,Z7096,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z593 76),Z3847,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1469 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2204,(R Z5832 u103 103),Z2204,Z2204⟩,⟨(R Z2892 u128 128),(R (R Z7256 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u44 Z3072 44),(R Z7573 u24 24),(R u65 Z34 65)⟩,⟨(R u84 Z1033 84),(R (R Z4184 u14 14) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1750,Z5283,Z1750,Z1750⟩,⟨(R u80 Z2470 80),Z6759,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3413,(R Z7676 u24 24),(R u65 Z226 65)⟩,⟨Z1197,(R (R Z4766 u14 14) u78 78),Z1197,Z1197⟩,⟨(R Z1920 u103 103),Z5553,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z6982,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3679,(R (R Z7841 u64 64) u128 128),(R u80 Z397 80)⟩,⟨Z1370,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1370,Z1370⟩,⟨Z2068,(R Z5709 u103 103),Z2068,Z2068⟩,⟨Z2783,(R Z7116 u24 24),Z2783,Z2783⟩⟩,⟨⟨(R Z746 u16 16),Z3876,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2244 44),(R Z5983 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2962,(R Z7320 u24 24),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3180 u64 64),Z7597,(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4332,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5419,Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R Z6825 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3498,(R (R Z7704 u64 64) u128 128),Z276⟩,⟨Z1241,Z4815,Z1241,Z1241⟩,⟨Z1957,Z5577,Z1957,Z1957⟩,⟨Z2665,(R (R Z7030 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z488 76),Z3735,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1408,(R (R Z5097 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u45 Z2084 45),Z5736,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z7140,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4038,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2299 45),(R (R Z6166 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,(R Z7338 u24 24),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7631 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1137,Z4538,Z1137,Z1137⟩,⟨Z1828,Z5455,Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z6857,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3566,(R (R Z7740 u64 64) u128 128),Z314⟩,⟨Z1304,Z4849,Z1304,Z1304⟩,⟨Z1976,Z5619,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z7059,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3799,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u84 Z1444 84),(R (R Z5115 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2171,(R Z5792 u103 103),Z2171,Z2171⟩,⟨(R (R Z2866 u24 24) u64 64),Z7182,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4144 u14 14) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1593 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2324 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3009,Z7364,Z3009,Z3009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3043 127),(R (R Z7530 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),(R (R Z4169 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5258,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z6670 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3352,(R Z7656 u24 24),(R u84 Z177 84)⟩,⟨Z1180,(R (R Z4754 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1863,Z5506,Z1863,Z1863⟩,⟨(R u49 Z2587 49),(R (R Z6931 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,Z3632,(R (R Z7796 u64 64) u128 128),Z366⟩,⟨Z1354,Z4886,Z1354,Z1354⟩,⟨Z2040,Z5660,Z2040,Z2040⟩,⟨Z2771,Z7101,Z2771,Z2771⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z3853,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1473 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2231,Z5844,Z2231,Z2231⟩,⟨Z2916,(R (R Z7271 u64 64) u128 128),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3087,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u84 Z1037 84),Z4210,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1755,(R Z5289 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2492 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3460,(R Z7683 u24 24),Z244⟩,⟨(R u84 Z1228 84),(R Z4776 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1937,(R Z5560 u103 103),Z1937,Z1937⟩,⟨Z2633,Z6992,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z421 1),Z3684,(R (R Z7852 u64 64) u128 128),(R u1 Z421 1)⟩,⟨Z1383,(R (R Z5069 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2072,Z5714,Z2072,Z2072⟩,⟨Z2787,Z7120,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z755 80),Z3881,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1500,(R (R Z5154 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u44 Z2250 44),Z6006,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2969,Z7324,Z2969,Z2969⟩⟩⟩,⟨⟨⟨Z87,Z3201,Z7603,Z87⟩,⟨Z1095,Z4370,Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z5425,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),Z6829,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3527,(R (R Z7711 u64 64) u128 128),Z286⟩,⟨(R u84 Z1246 84),Z4822,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1963,Z5593,Z1963,Z1963⟩,⟨(R u84 Z2669 84),(R Z7041 u24 24),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u76 Z500 76),Z3758,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1412,(R (R Z5102 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2121 109),Z5744,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z2828 127),Z7146,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4124 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2304 45),Z6238,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2990,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,(R Z7637 u24 24),(R u65 Z125 65)⟩,⟨Z1142,Z4578,Z1142,Z1142⟩,⟨(R u44 Z1832 44),Z5461,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2550 113),Z6869,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3578,Z7745,Z320⟩,⟨Z1315,Z4854,Z1315,Z1315⟩,⟨Z1996,(R Z5627 u103 103),Z1996,Z1996⟩,⟨Z2734,Z7064,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z543 76),Z3813,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1449 76),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2181,Z5811,Z2181,Z2181⟩,⟨Z2872,Z7219,Z2872,Z2872⟩⟩,⟨⟨Z934,(R (R Z4150 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1627 u16 16) u24 24),Z5217,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2330 45),(R Z6458 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3022 u63 63),(R (R Z7369 u64 64) u128 128),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3054,(R (R Z7545 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),(R (R Z4174 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u109 Z2409 109),Z6722,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3372,(R Z7662 u24 24),(R u76 Z182 76)⟩,⟨Z1186,(R (R Z4758 u14 14) u78 78),Z1186,Z1186⟩,⟨(R Z1869 u108 108),Z5525,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2591 49),Z6963,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z380,Z3639,(R (R Z7807 u64 64) u128 128),Z380⟩,⟨Z1358,Z4901,Z1358,Z1358⟩,⟨Z2045,Z5675,Z2045,Z2045⟩,⟨Z2775,(R (R Z7106 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3858,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5141 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z7307,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3101 u108 108) u128 128),(R (R Z7587 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u84 Z1041 84),(R Z4224 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1760,Z5296,Z1760,Z1760⟩,⟨(R u49 Z2502 49),Z6813,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z259,Z3465,Z7688,Z259⟩,⟨(R u84 Z1232 84),Z4800,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1945,(R Z5564 u103 103),Z1945,Z1945⟩,⟨(R Z2651 u20 20),(R (R Z7000 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),Z3719,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5089 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2076,Z5723,Z2076,Z2076⟩,⟨Z2794,Z7128,Z2794,Z2794⟩⟩,⟨⟨Z776,(R (R Z3980 u14 14) u78 78),Z776,Z776⟩,⟨(R u29 Z1505 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2259 44),Z6046,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2975,Z7329,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3207 u125 125) u128 128),Z7608,(R u1 Z91 1)⟩,⟨Z1114,Z4412,Z1114,Z1114⟩,⟨Z1819,(R Z5435 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z6840,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3534,(R (R Z7726 u64 64) u128 128),(R Z295 u78 78)⟩,⟨(R u29 Z1266 29),Z4831,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1967,Z5603,Z1967,Z1967⟩,⟨(R u84 Z2673 84),Z7045,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨Z1420,(R (R Z5106 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2136,(R Z5765 u103 103),Z2136,Z2136⟩,⟨Z2841,(R (R Z7162 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4134 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2313 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,Z7347,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3324,(R (R (R Z7642 u24 24) u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1146,Z4606,Z1146,Z1146⟩,⟨(R u44 Z1836 44),Z5478,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2554 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z3586,(R (R Z7758 u64 64) u128 128),Z340⟩,⟨Z1323,Z4859,Z1323,Z1323⟩,⟨Z2001,Z5633,Z2001,Z2001⟩,⟨Z2748,Z7084,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z547 76),Z3823,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5123 u14 14) u78 78),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R Z2185 u108 108),(R Z5821 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2879,(R Z7230 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z962,(R (R Z4155 u14 14) u78 78),Z962,Z962⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5224,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3028,(R (R Z7387 u64 64) u128 128),Z3028,Z3028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3033,Z7493,(R u1 Z9 1)⟩,⟨(R u84 Z971 84),(R (R Z4162 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1646 80),Z5233,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2360 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3331,(R Z7648 u24 24),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1170 u24 24),Z4676,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1848,Z5490,Z1848,Z1848⟩,⟨Z2574,Z6891,Z2574,Z2574⟩⟩,⟨⟨(R Z350 u103 103),Z3614,Z7772,(R Z350 u103 103)⟩,⟨Z1341,Z4872,Z1341,Z1341⟩,⟨Z2033,Z5645,Z2033,Z2033⟩,⟨Z2759,Z7093,Z2759,Z2759⟩⟩,⟨⟨Z558,Z3833,Z558,Z558⟩,⟨(R u76 Z1458 76),(R (R Z5129 u14 14) u78 78),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 Z2197 44),(R Z5828 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2889,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u44 Z3066 44),(R Z7569 u24 24),(R u65 Z30 65)⟩,⟨(R u84 Z1029 84),(R (R Z4180 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1736,Z5279,Z1736,Z1736⟩,⟨Z2435,Z6745,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3395,(R Z7673 u24 24),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4763 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z5544,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),(R Z6974 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3672,Z7834,(R u80 Z388 80)⟩,⟨Z1367,(R (R Z5062 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2050,Z5698,Z2050,Z2050⟩,⟨Z2780,(R Z7112 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3873,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2240 u108 108),Z5954,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2953,Z7314,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 (R u29 Z3125 29) 45),Z7593,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4244,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1770,Z5307,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6821 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3493,(R (R Z7696 u64 64) u128 128),(R Z269 u14 14)⟩,⟨(R u84 Z1238 84),Z4811,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1951,Z5573,Z1951,Z1951⟩,⟨(R u84 Z2661 84),(R (R Z7015 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z479,Z3730,Z479,Z479⟩,⟨Z1404,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1404,Z1404⟩,⟨(R Z2081 u103 103),(R Z5729 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2812 u63 63),(R (R Z7136 u64 64) u128 128),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4012,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6122 u24 24),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2983,(R Z7334 u24 24),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7622 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1134,Z4458,Z1134,Z1134⟩,⟨Z1825,Z5447,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z308,Z3543,Z7733,Z308⟩,⟨(R u93 Z1292 93),Z4842,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z5613,Z1973,Z1973⟩,⟨Z2705,(R Z7056 u24 24),Z2705,Z2705⟩⟩,⟨⟨Z532,Z3793,Z532,Z532⟩,⟨(R u84 Z1441 84),(R (R Z5111 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2152 44),(R Z5789 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7172 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4140 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2319 109),Z6406,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z7359,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3038 127),(R Z7504 u24 24),(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),(R (R Z4166 u14 14) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5245,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,(R (R Z6598 u64 64) u128 128),Z2382,Z2382⟩⟩,⟨⟨(R u76 Z172 76),Z3339,(R Z7652 u24 24),(R u76 Z172 76)⟩,⟨Z1177,Z4702,Z1177,Z1177⟩,⟨Z1856,Z5499,Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z6912,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z354,Z3618,(R (R Z7790 u64 64) u128 128),Z354⟩,⟨Z1350,(R Z4880 u103 103),Z1350,Z1350⟩,⟨Z2037,Z5657,Z2037,Z2037⟩,⟨Z2768,Z7097,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z594 76),Z3848,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1470 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2215,(R Z5835 u103 103),Z2215,Z2215⟩,⟨Z2893,Z7257,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z35,(R Z3074 u64 64),(R Z7574 u24 24),Z35⟩,⟨(R u84 Z1034 84),Z4198,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1751,(R Z5286 u103 103),Z1751,Z1751⟩,⟨(R u80 Z2476 80),(R (R Z6763 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3417,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1198,Z4770,Z1198,Z1198⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6984,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3680,(R (R Z7842 u64 64) u128 128),(R u80 Z399 80)⟩,⟨Z1374,(R (R Z5066 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2069,Z5710,Z2069,Z2069⟩,⟨Z2784,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z747 u16 16),Z3877,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2245 44),Z5990,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2964,Z7321,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3181 u64 64),Z7599,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4350,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z5421,Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R Z6826 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z3500,Z7706,Z277⟩,⟨Z1243,Z4817,Z1243,Z1243⟩,⟨Z1960,Z5578,Z1960,Z1960⟩,⟨Z2666,(R (R Z7033 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u76 Z489 76),Z3739,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1409,(R (R Z5098 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u109 Z2110 109),Z5739,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2818 127),Z7141,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4042,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1552 u78 78),(R (R (R Z5169 u14 14) u78 78) u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2300 45),Z6170,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R Z7339 u24 24),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u127 Z3262 127) u128 128),(R Z7633 u24 24),(R u65 Z116 65)⟩,⟨Z1138,Z4554,Z1138,Z1138⟩,⟨(R u44 Z1829 44),Z5457,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2531 49),Z6858,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3572,Z7742,Z315⟩,⟨Z1307,Z4850,Z1307,Z1307⟩,⟨Z1983,Z5620,Z1983,Z1983⟩,⟨(R u113 Z2719 113),Z7060,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z539 76),Z3800,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1446,(R (R Z5116 u14 14) u78 78),Z1446,Z1446⟩,⟨Z2172,(R Z5793 u103 103),Z2172,Z2172⟩,⟨Z2867,(R (R Z7187 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z926,(R (R Z4146 u14 14) u78 78),Z926,Z926⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5190 u14 14) u78 78),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2326 109),(R Z6449 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3015,Z7365,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3044 127),Z7531,(R u65 Z22 65)⟩,⟨(R u84 Z1020 84),(R (R Z4170 u14 14) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5259,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2393 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3355,(R Z7658 u24 24),(R u76 Z178 76)⟩,⟨Z1181,(R (R Z4755 u14 14) u78 78),Z1181,Z1181⟩,⟨(R Z1865 u108 108),Z5509,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2588 49),(R Z6947 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3633,Z7803,(R (R Z377 u16 16) u24 24)⟩,⟨Z1355,Z4887,Z1355,Z1355⟩,⟨Z2042,Z5661,Z2042,Z2042⟩,⟨Z2772,Z7102,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z3854,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z7278,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3093,Z7578,(R u1 Z39 1)⟩,⟨(R u84 Z1038 84),Z4214,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1756,(R Z5290 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2494 49),Z6801,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z247,Z3462,(R (R (R Z7684 u24 24) u64 64) u128 128),Z247⟩,⟨Z1229,Z4781,Z1229,Z1229⟩,⟨Z1940,(R Z5561 u103 103),Z1940,Z1940⟩,⟨Z2639,Z6993,Z2639,Z2639⟩⟩,⟨⟨Z429,Z3688,Z429,Z429⟩,⟨Z1384,(R (R Z5070 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2073,(R Z5717 u103 103),Z2073,Z2073⟩,⟨Z2790,Z7122,Z2790,Z2790⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z3977 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 Z2253 44),(R (R Z6026 u64 64) u128 128),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2970,Z7326,Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z88,Z3202,(R (R Z7604 u64 64) u128 128),Z88⟩,⟨Z1101,Z4384,Z1101,Z1101⟩,⟨Z1815,Z5426,Z1815,Z1815⟩,⟨(R u113 Z2517 113),Z6831,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z289,Z3528,Z7720,Z289⟩,⟨Z1251,Z4823,Z1251,Z1251⟩,⟨Z1964,Z5595,Z1964,Z1964⟩,⟨(R u84 Z2670 84),Z7042,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u76 Z501 76),Z3759,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1413,(R (R Z5103 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u109 Z2122 109),Z5750,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z2831 127),Z7148,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4130 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5174 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2305 45),Z6242,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2991,Z7343,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,(R Z7639 u24 24),(R u65 Z126 65)⟩,⟨Z1143,Z4582,Z1143,Z1143⟩,⟨(R u44 Z1833 44),Z5471,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2551 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z3581,Z7746,Z329⟩,⟨Z1316,Z4855,Z1316,Z1316⟩,⟨Z1998,(R Z5628 u103 103),Z1998,Z1998⟩,⟨Z2742,Z7066,Z2742,Z2742⟩⟩,⟨⟨(R u76 Z544 76),Z3818,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u84 Z1450 84),(R (R Z5120 u14 14) u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2182,(R Z5817 u103 103),Z2182,Z2182⟩,⟨Z2873,(R Z7227 u24 24),Z2873,Z2873⟩⟩,⟨⟨Z936,(R (R Z4151 u14 14) u78 78),Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),Z5218,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6462 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,(R (R Z7376 u64 64) u128 128),Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u44 Z3055 44),(R (R Z7556 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),(R (R Z4175 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1723,Z5266,Z1723,Z1723⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6723,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3373,(R Z7663 u24 24),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1187,(R (R Z4759 u14 14) u78 78),Z1187,Z1187⟩,⟨(R Z1870 u108 108),Z5526,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2602 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3641,(R (R Z7811 u64 64) u128 128),(R u80 Z381 80)⟩,⟨Z1359,(R (R Z5058 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2046,(R Z5680 u103 103),Z2046,Z2046⟩,⟨Z2776,(R Z7107 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3860,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2236 u108 108),Z5863,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7308 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3102 u108 108),Z7588,(R u1 Z44 1)⟩,⟨Z1042,Z4234,Z1042,Z1042⟩,⟨Z1761,Z5301,Z1761,Z1761⟩,⟨(R u49 Z2505 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z260,Z3467,Z7689,Z260⟩,⟨(R u84 Z1233 84),Z4802,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1946,Z5566,Z1946,Z1946⟩,⟨(R Z2652 u20 20),Z7001,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5090 u14 14) u78 78),Z1394,Z1394⟩,⟨(R Z2077 u103 103),(R Z5725 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2797,Z7129,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z3982,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6058,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2976,Z7330,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3208 u125 125) u128 128),Z7609,(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z4426,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1820 44),Z5441,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2522,Z6843,Z2522,Z2522⟩⟩,⟨⟨(R Z297 u78 78),Z3536,(R (R Z7729 u64 64) u128 128),(R Z297 u78 78)⟩,⟨(R u29 Z1267 29),Z4834,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1968,Z5605,Z1968,Z1968⟩,⟨(R u84 Z2674 84),Z7047,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z524,Z3764,Z524,Z524⟩,⟨Z1426,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1426,Z1426⟩,⟨(R u44 Z2138 44),(R Z5766 u103 103),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2843,(R (R Z7166 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4135 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2314 109),(R (R Z6291 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2995,Z7351,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3325,(R Z7643 u24 24),(R u65 Z130 65)⟩,⟨Z1147,(R Z4630 u103 103),Z1147,Z1147⟩,⟨Z1837,Z5479,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3589,(R (R Z7762 u64 64) u128 128),Z343⟩,⟨Z1327,(R Z4860 u103 103),Z1327,Z1327⟩,⟨Z2002,Z5634,Z2002,Z2002⟩,⟨Z2749,Z7085,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z548 76),Z3826,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u84 Z1454 84),(R (R Z5124 u14 14) u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2186 u108 108),(R Z5823 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2882,(R Z7232 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4156 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5229,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),(R (R (R Z6491 u24 24) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,(R (R Z7391 u64 64) u128 128),Z3029,Z3029⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38515 ok38515)
