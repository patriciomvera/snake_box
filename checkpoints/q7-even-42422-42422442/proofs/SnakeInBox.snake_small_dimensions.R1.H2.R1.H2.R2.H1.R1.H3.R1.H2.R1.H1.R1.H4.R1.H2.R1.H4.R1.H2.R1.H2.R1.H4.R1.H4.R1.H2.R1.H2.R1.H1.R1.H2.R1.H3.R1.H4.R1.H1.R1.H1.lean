import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s30922 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 114852565098911132447113276) (lf 6789194542823244169252) (lf 155653)) (node (lf 1302559) (lf 918841538044854318) (lf 1302559) (lf 1302559)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 6789032397843495747592) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 110511187370119) (lf 3211559) (lf 134152767569976) (lf 110511187370119)) (node (lf 88859811084653856798556166) (lf 14362001475) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 499739) (lf 1008905279020580916) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 8560172030501967134728) (lf 1827027) (lf 1827027))) (node (node (lf 5436219407) (lf 3359067) (lf 5436219407) (lf 5436219407)) (node (lf 11745468587) (lf 6198817663272125448220) (lf 11745468587) (lf 11745468587)) (node (lf 4362543137) (lf 1135030259721961550) (lf 4362543137) (lf 4362543137)) (node (lf 1990891) (lf 9003056020057410568204) (lf 1990891) (lf 1990891))) (node (node (lf 87421443301511) (lf 864776894858919964) (lf 87421443301511) (lf 87421443301511)) (node (lf 8781505959233624260750) (lf 7895990176750040891422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 107756703186971) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944442740780) (lf 828744798566613014) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 1335443) (lf 794689) (lf 6789194543922755797030) (lf 1335443)) (node (lf 2214846489) (lf 12080144436) (lf 2214846489) (lf 2214846489)) (node (lf 135802505322663) (lf 1008900880974069804) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200348022960848916) (lf 6051198663690790535176) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 13624270987) (lf 3391797) (lf 9003083072441500418116) (lf 13624270987)) (node (lf 22542605918217) (lf 85772107743256) (lf 22542605918217) (lf 22542605918217)) (node (lf 1466539) (lf 8265060179407863906358) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 8781713103371979554824) (lf 6241755165) (lf 6241755165))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238057828838834188) (lf 6420241642551826022428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630403) (lf 792718755695558664) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 6125057700878335901710) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551422750854) (lf 1135014318951071772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105564995961004) (lf 109961766567966) (lf 105564995961004) (lf 105564995961004)) (node (lf 1053954476615417994) (lf 1062939682415673380) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911023) (lf 882795691481792544) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000375941) (lf 3358987) (lf 9002947947960004640806) (lf 10000375941)) (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 31339772715033) (lf 864786791201767470) (lf 31339772715033) (lf 31339772715033)) (node (lf 12617996332616565440534) (lf 1098953083653980168) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 918828891447050372) (lf 3440961) (lf 129757942218856) (lf 918828891447050372)) (node (lf 57727649128457) (lf 8264916047727113371672) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953559197) (lf 1135012667535769664) (lf 12953559197) (lf 12953559197)) (node (lf 6376054863) (lf 738667307118886924) (lf 6376054863) (lf 6376054863))) (node (node (lf 83418980840616371656237074) (lf 3178881) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 6936768500368374268044) (lf 864776895597117468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412634141899923931268) (lf 882790748511567884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 107761669537806) (lf 16040927463) (lf 16040927463))) (node (node (lf 101715094462613) (lf 1008893184392585246) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579221) (lf 94569274638376) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323533) (lf 1044931880975925296) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664461493) (lf 1062946276330831904) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9597689991) (lf 3473693) (lf 127555160834096) (lf 9597689991)) (node (lf 95119098552453) (lf 13691805772) (lf 95119098552453) (lf 95119098552453)) (node (lf 101717107974297) (lf 117659421818926) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 9002758780282980319240) (lf 778333) (lf 778333))) (node (node (lf 96217938911367) (lf 3490125) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716168319113) (lf 864774696573861912) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575607) (lf 9298122893429356281928) (lf 12953575607) (lf 12953575607)) (node (lf 15101313244) (lf 7674638245168773726220) (lf 15101313244) (lf 15101313244))) (node (node (lf 7822122132367603810436) (lf 1008895936929988632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524510351) (lf 117658213859356) (lf 97318524510351) (lf 97318524510351)) (node (lf 8486466154191170060422) (lf 891797947900542990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 1098959680723746836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1269907) (lf 13087604776) (lf 1269907) (lf 1269907)) (node (lf 134702322573461) (lf 105564391079976) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028197523471) (lf 13288824902) (lf 61028197523471) (lf 61028197523471)) (node (lf 974965) (lf 1044949469739221024) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1106053) (lf 139104060407996) (lf 8560118002699601379364) (lf 1106053)) (node (lf 86441664369572614550798358) (lf 11678277678) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 93696104730989123407855638) (lf 9297969755648862617644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034097864) (lf 8707493781512778776584) (lf 15034097864) (lf 15034097864))) (node (node (lf 110512261243017) (lf 3391789) (lf 7674737355146901635140) (lf 110512261243017)) (node (lf 127005338443943) (lf 15033172035) (lf 127005338443943) (lf 127005338443943)) (node (lf 1007679) (lf 116560312827956) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 108860778528776) (lf 1728667) (lf 1728667))) (node (node (lf 3288604685) (lf 3539291) (lf 3288604685) (lf 3288604685)) (node (lf 15772016811) (lf 7526983236581629083676) (lf 15772016811) (lf 15772016811)) (node (lf 106115557171377) (lf 138552693194836) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 6789077437138304417806) (lf 1990819) (lf 1990819))) (node (node (lf 118207768879239) (lf 918841536836894748) (lf 118207768879239) (lf 118207768879239)) (node (lf 3288719401) (lf 7822230222052832739358) (lf 3288719401) (lf 3288719401)) (node (lf 128107132035269) (lf 114359611818016) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590605) (lf 1107967979624333334) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 872488965) (lf 3219847) (lf 9002803832771928522790) (lf 872488965)) (node (lf 6509830175) (lf 963877534855512118) (lf 6509830175) (lf 6509830175)) (node (lf 9076653869361651925142) (lf 117659287601196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 82472499068936) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 5167620109) (lf 3408183) (lf 8781587036667273412678) (lf 5167620109)) (node (lf 57727649128487) (lf 7895918115857467949080) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575925) (lf 116560447045686) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 6051171644292049518604) (lf 16980386013) (lf 16980386013))) (node (node (lf 14161191059) (lf 3424627) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577771) (lf 8264916049926136627228) (lf 130304007577771) (lf 130304007577771)) (node (lf 46734412161093) (lf 936833943771676680) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 9002749776382260445198) (lf 16443547845) (lf 16443547845))) (node (node (lf 18143619768329) (lf 878296495940796446) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421747) (lf 9298077834343338311710) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 882796796832153638) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 1098968476816801824) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 9003056034351061729318) (lf 13221666949)) (node (lf 1351843) (lf 12885450816) (lf 1351843) (lf 1351843)) (node (lf 35737953542169) (lf 109962840309806) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038389123694614) (lf 7231862342004387381256) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1171471) (lf 3195205) (lf 135256305746036) (lf 1171471)) (node (lf 101716168335525) (lf 8264925054926368129048) (lf 101716168335525) (lf 101716168335525)) (node (lf 16980091061) (lf 8265105220901695832128) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 936825693675978764) (lf 1843423) (lf 1843423))) (node (node (lf 99516339626131) (lf 756694357796782104) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709974640019669132) (lf 109961632350236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 47834058006599) (lf 1044920335097200652) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 8781587005880947834894) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122707067016) (lf 13087522846) (lf 84122707067016) (lf 84122707067016)) (node (lf 64325255864357) (lf 6715425583125804515368) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 12349300792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135041812513849524) (lf 12348489760) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 9003056039848619868208) (lf 10134610055)) (node (lf 125906229502117) (lf 117653516173379) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288703145) (lf 8264961099116549947444) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 8560081958509419560968) (lf 761883) (lf 761883))) (node (node (lf 95668115988618) (lf 3457359) (lf 95668115988618) (lf 95668115988618)) (node (lf 128105521225897) (lf 8265042148516679974936) (lf 128105521225897) (lf 128105521225897)) (node (lf 12819292335) (lf 13690847308) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 9002803818478277361676) (lf 876645) (lf 876645))) (node (node (lf 7822230220957885309060) (lf 10201096216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403519221903) (lf 6346436652957855711262) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259987013) (lf 1062934733740933134) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 96766955749396) (lf 16040960235) (lf 16040960235))) (node (node (lf 85835946946058649289785356) (lf 878297596391964716) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 134702591025317) (lf 112161460944936) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465358) (lf 1044949473161969744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974905) (lf 16509747232) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1597573) (lf 16510730462) (lf 108862657576996) (lf 1597573)) (node (lf 855771350710796430) (lf 864790088998453300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107957911) (lf 105564659515436) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 6124958618387998687240) (lf 14430150867) (lf 14430150867))) (node (node (lf 900812294652502150) (lf 3408175) (lf 9002902928456405270596) (lf 900812294652502150)) (node (lf 6715398561535624495238) (lf 16912769148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 94905178124558540946620442) (lf 123157382692916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 8560226073697495678984) (lf 6510321749) (lf 6510321749))) (node (node (lf 5436088329) (lf 3440993) (lf 5436088329) (lf 5436088329)) (node (lf 26941055082509) (lf 6346436651858344083484) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115624304816) (lf 85221681618958) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258149) (lf 792711602964267022) (lf 7047258149) (lf 7047258149))) (node (node (lf 100615985488007) (lf 1008892084880695324) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362477609) (lf 7084369466302363254814) (lf 4362477609) (lf 4362477609)) (node (lf 1044949476249747652) (lf 127553751547936) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930598604) (lf 101165136543766) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 9002839861568947552294) (lf 2483134469)) (node (lf 53328528777241) (lf 12214362166) (lf 53328528777241) (lf 53328528777241)) (node (lf 1515577) (lf 7084360467899201519662) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 792708304429383688) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 95118293049483) (lf 3522871) (lf 130855172161606) (lf 95118293049483)) (node (lf 31339370061861) (lf 6641584554839210524696) (lf 31339370061861) (lf 31339370061861)) (node (lf 4094074925) (lf 138550679928886) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 8707502790911056789516) (lf 14832803997) (lf 14832803997))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 103915728511141) (lf 7084360458003596869660) (lf 103915728511141) (lf 103915728511141)) (node (lf 117111747322053) (lf 1098963530357309448) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 6789194530728616263694) (lf 7449944167) (lf 7449944167))) (node (node (lf 31338296188949) (lf 878307491057238046) (lf 31338296188949) (lf 31338296188949)) (node (lf 12282405043) (lf 1134993975838097438) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 1044926383417786406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 936839987327189024) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 7674728336952530599984) (lf 1006706695)) (node (lf 1351717) (lf 954873085252239432) (lf 1351717) (lf 1351717)) (node (lf 3825639449) (lf 954858784151945262) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 8781388844198808289288) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 3154239495) (lf 3211591) (lf 3154239495) (lf 3154239495)) (node (lf 97318121824393) (lf 810731501045317656) (lf 97318121824393) (lf 97318121824393)) (node (lf 9298023808193998979228) (lf 9298167925027583557696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826975) (lf 1098955282677235724) (lf 1826975) (lf 1826975))) (node (node (lf 117108525703317) (lf 864774695835664408) (lf 117108525703317) (lf 117108525703317)) (node (lf 61026184060967) (lf 112160655638556) (lf 61026184060967) (lf 61026184060967)) (node (lf 98531217785703672605851654) (lf 698140415144149006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 135249460641806) (lf 16577781927) (lf 16577781927))) (node (node (lf 101165338624136) (lf 783718705078321192) (lf 101165338624136) (lf 101165338624136)) (node (lf 93091568025198314593337364) (lf 98967321215016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 936856485035114564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 891820483057057824) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 7674737348549831868472) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 639043) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7084382990303170461848) (lf 8265006135112823734324) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 680011) (lf 101164197019656) (lf 680011) (lf 680011))) (node (node (lf 2214715405) (lf 3424597) (lf 2214715405) (lf 2214715405)) (node (lf 8560118009301034123428) (lf 112160387203096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1564847) (lf 116561923440716) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 7674737324360576057356) (lf 1925349) (lf 1925349))) (node (node (lf 30238650343447) (lf 711654507528044572) (lf 30238650343447) (lf 30238650343447)) (node (lf 131404458746023) (lf 7084306415907579953182) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729259986953) (lf 738675561106538518) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 107762072190996) (lf 16040943787) (lf 16040943787))) (node (node (lf 85837127663780156267462668) (lf 918841537910636588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9002857885867424759972) (lf 116559507521576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412365) (lf 16375513115) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852597305) (lf 6494001601647080685604) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1597575) (lf 135255903944894) (lf 134151425392676) (lf 1597575)) (node (lf 8191210140077751713934) (lf 963869282075697204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 135802102669479) (lf 7896125292435443646508) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 78074452492296) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 9597722763) (lf 3522863) (lf 9002947964452679057476) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 6641530511643681980440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1548443) (lf 8265006136212335362102) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 127552476479496) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035389081661311385608) (lf 3539297) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 90671650296583557193433100) (lf 7527028272577902870556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 581699) (lf 698136016694919176) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1044913185855111182) (lf 6778560549) (lf 6778560549))) (node (node (lf 7895918115861830975622) (lf 10940022812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 864777995108745246) (lf 106114751783081) (lf 106114751783081)) (node (lf 1044949476249747592) (lf 882795697320525860) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413527748780) (lf 127553416003606) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 108862791794726) (lf 9463472261)) (node (lf 4362346521) (lf 918839882200670272) (lf 4362346521) (lf 4362346521)) (node (lf 3825655861) (lf 7379517380278345973806) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653250196) (lf 936823494652723208) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 112711552835717) (lf 3473723) (lf 129756331606096) (lf 112711552835717)) (node (lf 57728185999397) (lf 92369177608216) (lf 57728185999397) (lf 57728185999397)) (node (lf 8389107757) (lf 112163071557696) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9002677717688710758412) (lf 1826911) (lf 1826911))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 130304007577741) (lf 98966515908636) (lf 130304007577741) (lf 130304007577741)) (node (lf 125908377247941) (lf 738675560435449868) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 9002803819577788989454) (lf 7449927751) (lf 7449927751))) (node (node (lf 10330428900450345598996) (lf 954849988058832926) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16308953267) (lf 123155906297886) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 882802294390292528) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 882802288551657504) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 114361021104176) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 963882476215304259) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3825541145) (lf 1135002771931119662) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951382) (lf 7674593206973476683784) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 25840603750411) (lf 3375437) (lf 25840603750411) (lf 25840603750411)) (node (lf 128104447402121) (lf 7084369463003828371480) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592287) (lf 13422411848) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 8560027917512914272268) (lf 6510223393) (lf 6510223393))) (node (node (lf 99516339626117) (lf 954846689523949592) (lf 99516339626117) (lf 99516339626117)) (node (lf 91277957943850287122169894) (lf 1134992876326469660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127008023044231) (lf 792718756098211854) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474212521) (lf 828743699054985236) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 221203) (lf 878301994170105896) (lf 221203) (lf 221203)) (node (lf 101716973740181) (lf 100066832859176) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523106831) (lf 1044942876092203076) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781975) (lf 13288128544) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4899151881) (lf 3260709) (lf 8560226100085774745656) (lf 4899151881)) (node (lf 30239724199943) (lf 963886874261880899) (lf 30239724199943) (lf 30239724199943)) (node (lf 864792845495894168) (lf 109963242962996) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827037) (lf 9002839845076273135624) (lf 1827037) (lf 1827037))) (node (node (lf 3288457225) (lf 3424599) (lf 3288457225) (lf 3288457225)) (node (lf 8560118009301034107016) (lf 117657945423896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4362575929) (lf 138552156323916) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351))) (node (node (lf 47832447049751) (lf 878296495806578716) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 7527046288075924013086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57729796874249) (lf 91269867290656) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 135249863294996) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 990878240020267148) (lf 11544059948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9002857885867424645268) (lf 9298167911833444024360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223439) (lf 630578716770140168) (lf 6510223439) (lf 6510223439)) (node (lf 1007731) (lf 91270471270436) (lf 1007731) (lf 1007731)))))) (node (node (node (node (node (lf 155655) (lf 139104597410012) (lf 96768029491236) (lf 155655)) (node (lf 18144022421519) (lf 107214061289518) (lf 18144022421519) (lf 18144022421519)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 7674476113383164837896) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 92919001325701) (lf 3309863) (lf 135252279214136) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 14362894422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1007677) (lf 12080234548) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 8707745983091911983112) (lf 1827019) (lf 1827019))) (node (node (lf 2214699017) (lf 3391835) (lf 2214699017) (lf 2214699017)) (node (lf 11611234443) (lf 6346391615862070296604) (lf 11611234443) (lf 11611234443)) (node (lf 4362477601) (lf 16912449614) (lf 4362477601) (lf 4362477601)) (node (lf 1925315) (lf 9003074034455920082956) (lf 1925315) (lf 1925315))) (node (node (lf 100615985504407) (lf 878307490923020316) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 8264925058224903012382) (lf 1450033) (lf 1450033)) (node (lf 128107132035271) (lf 107762541953056) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639757) (lf 10066591766) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 1597587) (lf 211114554818624) (lf 7674638259462424887334) (lf 1597587)) (node (lf 35736342749209) (lf 1135006070465912884) (lf 35736342749209) (lf 35736342749209)) (node (lf 135801968320663) (lf 11543363628) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509879316) (lf 6124985639985762959368) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 114362497499206) (lf 7453250302387237781643)) (node (lf 57727112241189) (lf 6198817661073102192664) (lf 57727112241189) (lf 57727112241189)) (node (lf 1400987) (lf 112162400469046) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 9003074032256896827400) (lf 8389369885) (lf 8389369885))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307602444) (lf 7527046286976412385308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663171) (lf 828747552714588168) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 6493992582353198022670) (lf 16443613413) (lf 16443613413))) (node (node (lf 1253401) (lf 756694358199435294) (lf 1253401) (lf 1253401)) (node (lf 105564995961000) (lf 9298059819944828796958) (lf 105564995961000) (lf 105564995961000)) (node (lf 1679437) (lf 1071946881670430756) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 11006148640) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 127554489745446) (lf 11074117765)) (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 3825655849) (lf 8265006131814288850990) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856248672278) (lf 6125057697579801018376) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 918828892453707914) (lf 3473729) (lf 134155988795496) (lf 918828892453707914)) (node (lf 57728185999369) (lf 94568200896536) (lf 57728185999369) (lf 57728185999369)) (node (lf 16980123837) (lf 8265096213702441074752) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 747674506507845644) (lf 6376054815) (lf 6376054815))) (node (node (lf 83418980840616371656237060) (lf 702645109250031640) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8707709976289488486564) (lf 8265006121918684200988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670170696942895236) (lf 891797947766325260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 108861181181966) (lf 16577798375) (lf 16577798375))) (node (node (lf 101715094462601) (lf 1008913529518686238) (lf 101715094462601) (lf 101715094462601)) (node (lf 29140480991253) (lf 783718699374067752) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 1062946279485440048) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664330421) (lf 1098975073886666784) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 129754184122416) (lf 10134560903)) (node (lf 125905692598437) (lf 1135019264605519939) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288719529) (lf 123156980039726) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 6789194527430081380360) (lf 761939) (lf 761939))) (node (node (lf 783713206178758790) (lf 3539277) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 128105521160357) (lf 8265006119719660945432) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953575599) (lf 123158724870216) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 96766418878476) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7822230220957885309074) (lf 1008889885857701912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403519221931) (lf 123155772080156) (lf 131403519221931) (lf 131403519221931)) (node (lf 1035945575395639430) (lf 936833944174329870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541313192) (lf 90169885884436) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1269899) (lf 1134999476013858856) (lf 1269899) (lf 1269899)) (node (lf 103916265447589) (lf 9298023796645367906344) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929465414) (lf 1062958374113345606) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986913385) (lf 15570108448) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1138821) (lf 1139544861982818492) (lf 8707691955289546227748) (lf 1138821)) (node (lf 86441664369572614550798350) (lf 13087653934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 93696104703966975552176150) (lf 8264961094718503436332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 9002641686692668473352) (lf 1728595) (lf 1728595))) (node (node (lf 756688309476966532) (lf 3457325) (lf 108864805060676) (lf 756688309476966532)) (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (node (lf 417835) (lf 9298113875234985246772) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 8560181037701221892104) (lf 1663131) (lf 1663131))) (node (node (lf 5436088333) (lf 3318163) (lf 5436088333) (lf 5436088333)) (node (lf 8633859947400709554314) (lf 711654508266242076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 869299194305118384) (lf 123159664394326) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 9076473702282449567758) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118209782161559) (lf 85767142006812) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362477615) (lf 8264952079822667284510) (lf 4362477615) (lf 4362477615)) (node (lf 114912455598217) (lf 262171) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590573) (lf 90170020102166) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 7674674288259443916838) (lf 1409359877)) (node (lf 53330676293663) (lf 1008906378532118582) (lf 53330676293663) (lf 53330676293663)) (node (lf 9076626847213796245654) (lf 123156845821996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319253) (lf 9002686722688942260232) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 5167751181) (lf 3424567) (lf 9002947965552190685254) (lf 5167751181)) (node (lf 31338833174537) (lf 8264852997332330070040) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 6493893502061884063756) (lf 15101304989) (lf 15101304989))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 95119232770189) (lf 94568469331996) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681079912863791333380) (lf 10402988040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 6494001589552452780046) (lf 16443547813) (lf 16443547813))) (node (node (lf 31338296188951) (lf 810734798842003486) (lf 31338296188951) (lf 31338296188951)) (node (lf 3691405331) (lf 963857187447881758) (lf 3691405331) (lf 3691405331)) (node (lf 59928551661581) (lf 891803996086911014) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 792724797103849504) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 7674674293757002055728) (lf 13221798021)) (node (lf 1368227) (lf 13087801408) (lf 1368227) (lf 1368227)) (node (lf 4362543157) (lf 9298059828740921819182) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 90169080578056) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 2080497675) (lf 3293509) (lf 2080497675) (lf 2080497675)) (node (lf 92919941079177) (lf 95667712540696) (lf 92919941079177) (lf 92919941079177)) (node (lf 12684992669) (lf 117660629778496) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 9395503116) (lf 15101321375) (lf 15101321375))) (node (node (lf 117108525670547) (lf 774708756306296856) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488437388) (lf 7822338307344378200092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 56630687899719) (lf 1062934733606715404) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 9002947934765865107470) (lf 16040911047) (lf 16040911047))) (node (node (lf 101165338640532) (lf 1134993975838007326) (lf 101165338640532) (lf 101165338640532)) (node (lf 64324987297813) (lf 7084360464600666636328) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 1044936279022436408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1103514964915290292) (lf 1044936275599491104) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 9003074054247129382960) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 117660831105102) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288703129) (lf 100067638165556) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 8707655911099364409352) (lf 778323) (lf 778323))) (node (node (lf 95668115988614) (lf 3539279) (lf 95668115988614) (lf 95668115988614)) (node (lf 128104984289417) (lf 109961363914776) (lf 128104984289417) (lf 128104984289417)) (node (lf 12819292319) (lf 1135019264605536332) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 101164465455116) (lf 843843) (lf 843843))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 96218744414351) (lf 6420223629252828135454) (lf 96218744414351) (lf 96218744414351)) (node (lf 40136939708425) (lf 1071941932995690510) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 9002803822876323872788) (lf 15906726091) (lf 15906726091))) (node (node (lf 85837127537679366701088780) (lf 810742501865848876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 134702591025301) (lf 1008898681950814248) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929432590) (lf 1071971070926241872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986815033) (lf 1099005860212703264) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138823) (lf 16510730430) (lf 9002902910864219226148) (lf 1138823)) (node (lf 999886538786652302) (lf 900827139937992756) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 135802102669491) (lf 9298023798844391161900) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309199059) (lf 6493893499862860808200) (lf 16309199059) (lf 16309199059))) (node (node (lf 900812294652502148) (lf 3440943) (lf 114362363281476) (lf 900812294652502148)) (node (lf 8486322024707362447522) (lf 16912449603) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564861) (lf 9298167918430513791028) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 8707800026287440527368) (lf 6510321741) (lf 6510321741))) (node (node (lf 5436219401) (lf 3473761) (lf 5436219401) (lf 5436219401)) (node (lf 59926672416805) (lf 6641584557038233780252) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115624272048) (lf 96767426125872) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693637) (lf 828740400520101902) (lf 7315693637) (lf 7315693637))) (node (node (lf 118208171532423) (lf 1008895937198424092) (lf 118208171532423) (lf 118208171532423)) (node (lf 11215908654132681343016) (lf 7527091324072197799966) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 936859236700815496) (lf 747687708499165220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930598572) (lf 107762206408726) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 8707745999584586399782) (lf 4630618117)) (node (lf 4362346525) (lf 13087719478) (lf 4362346525) (lf 4362346525)) (node (lf 35737953558581) (lf 8264952088618760306734) (lf 35737953558581) (lf 35737953558581)) (node (lf 990909030104334484) (lf 828737101985218568) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 112710479093899) (lf 3211577) (lf 134153707094086) (lf 112710479093899)) (node (lf 26940786647049) (lf 6715371531134182948888) (lf 26940786647049) (lf 26940786647049)) (node (lf 4094074909) (lf 109964048269376) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 666609712812425228) (lf 16980353229) (lf 16980353229))) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390243469) (lf 7527082315773431414812) (lf 97318390243469) (lf 97318390243469)) (node (lf 125907840344261) (lf 698136016963354636) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 7674638246268285353998) (lf 7047274567) (lf 7047274567))) (node (node (lf 31337759285257) (lf 918821190502998046) (lf 31337759285257) (lf 31337759285257)) (node (lf 12148170899) (lf 116558836432926) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 1062940781927301158) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389566549) (lf 11140382752) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 107763951239216) (lf 1543577607)) (node (lf 29140078370853) (lf 13423370312) (lf 29140078370853) (lf 29140078370853)) (node (lf 35737953443865) (lf 963865983540903982) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116066455) (lf 9002749773083725561864) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 3154370575) (lf 3293511) (lf 3154370575) (lf 3154370575)) (node (lf 128104984289447) (lf 8264952076524132401176) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564735) (lf 138551351017536) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 6125057699778824273932) (lf 1843297) (lf 1843297))) (node (node (lf 99516071190661) (lf 900827138058944536) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026184060943) (lf 9298077833243826683932) (lf 61026184060943) (lf 61026184060943)) (node (lf 98531217821732469624815622) (lf 85221680873486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 9003056021156922195982) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269787) (lf 878297596123529256) (lf 1269787) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 9297969753449839362088) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707854109071898083468) (lf 936856482887630916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986667575) (lf 13153894432) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 108863999754296) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 1597518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 864792845495992488) (lf 105565196386356) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007699) (lf 8560117987306438590472) (lf 1007699) (lf 1007699))) (node (node (lf 3288457229) (lf 3539285) (lf 3288457229) (lf 3288457229)) (node (lf 8560081976655523119240) (lf 1008889885857792024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1564831) (lf 9298113888429124780108) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 108861046964236) (lf 1990885) (lf 1990885))) (node (node (lf 47830836387863) (lf 878288799225069596) (lf 47830836387863) (lf 47830836387863)) (node (lf 131403384938639) (lf 756691604051656734) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874309) (lf 891797948437413910) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458493610) (lf 108861583835156) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 103914386137229) (lf 94568939372588) (lf 103914386137229) (lf 103914386137229)) (node (lf 9002857885867424759956) (lf 9298113868637915480104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436465229) (lf 16375832692) (lf 5436465229) (lf 5436465229)) (node (lf 860217) (lf 6789149506826970382372) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1204363) (lf 1024097) (lf 135250937036836) (lf 1204363)) (node (lf 18144022470681) (lf 1008905279020367907) (lf 18144022470681) (lf 18144022470681)) (node (lf 135802102669463) (lf 8265060173910305767468) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 8559928836122088685576) (lf 1744981) (lf 1744981))) (node (node (lf 11476770955) (lf 3244337) (lf 127556503011396) (lf 11476770955)) (node (lf 1384489) (lf 7084252369413516525592) (lf 1384489) (lf 1384489)) (node (lf 1564851) (lf 105565330604086) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 129751499767816) (lf 8389369941) (lf 8389369941))) (node (node (lf 10035389090458612383756) (lf 3309923) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 90673421238059478307651620) (lf 7822176177757792567324) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 614467) (lf 85221278220296) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1062927584633028622) (lf 15906709733) (lf 15906709733))) (node (node (lf 7896026205551489900690) (lf 10469531676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106114751766697) (lf 8265006123018195828766) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302231115) (lf 891802896575283236) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 747687700647411744) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 114360350015526) (lf 10000343173)) (node (lf 6509830169) (lf 105564055650368) (lf 6509830169) (lf 6509830169)) (node (lf 35737953558569) (lf 8264961095818015064110) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 9127067656) (lf 1761367) (lf 1761367))) (node (node (lf 112711552966797) (lf 3350935) (lf 130855843250256) (lf 112711552966797)) (node (lf 57727112224777) (lf 6641602569237720039448) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389107741) (lf 9298077853035035983936) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 675616912067182604) (lf 6510338135) (lf 6510338135))) (node (node (lf 29139004465157) (lf 3506557) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915460010125) (lf 9297969746852769595420) (lf 103915460010125) (lf 103915460010125)) (node (lf 117111747289221) (lf 747682759690207244) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 9076590795872761413646) (lf 7449927719) (lf 7449927719))) (node (node (lf 10330428900450345598984) (lf 963857187447791646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8929043885775664726162) (lf 138549069316126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 891809493645049904) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664576213) (lf 936845484885409824) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764852231) (lf 3375389) (lf 8707800048277673082928) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 1008918473160097859) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 94298575369917379513745432) (lf 8265096203806836424750) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1108003719927611542) (lf 91268592222216) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 25840603750407) (lf 3391821) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716705222821) (lf 8264961083723387158552) (lf 101716705222821) (lf 101716705222821)) (node (lf 4228309039) (lf 116561655005256) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600452128) (lf 9002749775282748817420) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 117108525670533) (lf 963853888912908312) (lf 117108525670533) (lf 117108525670533)) (node (lf 91277957880799342247591950) (lf 8265096193911231774748) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1035945575462789314) (lf 792711607997562894) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108541542600) (lf 9932374036) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 221195) (lf 900827139132686376) (lf 221195) (lf 221195)) (node (lf 134702591025331) (lf 7527136365566029725736) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028331806735) (lf 1062957274601717828) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577781943) (lf 1044943972181000224) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4899282953) (lf 3309861) (lf 8707800052675719594040) (lf 4899282953)) (node (lf 56628540203047) (lf 1008922871206674499) (lf 56628540203047) (lf 56628540203047)) (node (lf 516157) (lf 9298059832039456702516) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 7305793433487435923464) (lf 1810643) (lf 1810643))) (node (node (lf 5435940873) (lf 3473751) (lf 5435940873) (lf 5435940873)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 4362575921) (lf 14227767374) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887))) (node (node (lf 87421443301523) (lf 878297595318222876) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781442908838841073806) (lf 8264916051025648255006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12101424440460528091144) (lf 96767425511456) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 68726792233005) (lf 9003056024455457079316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 990895282651873428) (lf 11543273516) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1499191) (lf 138549740404776) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 6051162634893771505672) (lf 5436448841) (lf 5436448841)) (node (lf 1007723) (lf 8560036937906308562980) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 155659) (lf 139104597409980) (lf 8560081973902582349860) (lf 155659)) (node (lf 86440483642843358226989070) (lf 1008901980485607470) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 30239992635415) (lf 8264952087519248678956) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027423944) (lf 76974940848136) (lf 14027423944) (lf 14027423944))) (node (node (lf 110511187370117) (lf 3326247) (lf 8707908139066776682552) (lf 110511187370117)) (node (lf 88859811120685952352403462) (lf 1135024762163740739) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516147) (lf 1135006070466002996) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 9002893888271801679880) (lf 1826971) (lf 1826971))) (node (node (lf 3288440841) (lf 3440987) (lf 3288440841) (lf 3288440841)) (node (lf 15772000427) (lf 6641539521041959993372) (lf 15772000427) (lf 15772000427)) (node (lf 96716463925156082222497824) (lf 117661971955796) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925283) (lf 666610812324053006) (lf 1925283) (lf 1925283))) (node (node (lf 118208171548823) (lf 900827138327379996) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622125) (lf 95668115193886) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912455614601) (lf 107760394469408) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 1044917583901622294) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 96768163708966) (lf 7158066364012550996100)) (node (lf 53328528793625) (lf 100060793167926) (lf 53328528793625) (lf 53328528793625)) (node (lf 7010591510958326464662) (lf 1135001672419491884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308434414017740820) (lf 81372987424776) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 1155085) (lf 3522869) (lf 8560226107782356140102) (lf 1155085)) (node (lf 31339370061863) (lf 7084261376612771282968) (lf 31339370061863) (lf 31339370061863)) (node (lf 855787295240175770) (lf 1008906378532208694) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305045) (lf 9003083039456151584776) (lf 15101305045) (lf 15101305045))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 774704903049543708) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 882790748243132424) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 90169483231246) (lf 15906676933) (lf 15906676933))) (node (node (lf 18143619768341) (lf 878294296917508126) (lf 18143619768341) (lf 18143619768341)) (node (lf 105564995944616) (lf 7896125284738862252062) (lf 105564995944616) (lf 105564995944616)) (node (lf 42336231399437) (lf 792724804284579878) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395719213236274) (lf 1044925280483049504) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 135251071254566) (lf 13221601413)) (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 3825655833) (lf 105564793733166) (lf 3825655833) (lf 3825655833)) (node (lf 12618104419007622332438) (lf 6493992579054663139336) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 7527046286980775231620) (lf 3547567) (lf 135255500439656) (lf 7527046286980775231620)) (node (lf 89464347826477860678565896) (lf 9297933715856727310360) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12685058221) (lf 116561118134336) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 792710503452639244) (lf 6375989279) (lf 6375989279))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707655931444491223180) (lf 105563585773596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412670172895966150788) (lf 936833944040112140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 114358739402766) (lf 15638257863) (lf 15638257863))) (node (node (lf 101715094446217) (lf 10940039198) (lf 101715094446217) (lf 101715094446217)) (node (lf 64324987412517) (lf 8264925063722461151272) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 1071953478740197424) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135041812513980628) (lf 882806686598234144) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 134152230699056) (lf 11208302727)) (node (lf 99517145063557) (lf 1135019269370642508) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288719513) (lf 9298167915131978907694) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 7674638242969750470664) (lf 761931) (lf 761931))) (node (node (lf 86871016292486) (lf 3359055) (lf 86871016292486) (lf 86871016292486)) (node (lf 128104447385737) (lf 105563317338136) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953575583) (lf 138551887888456) (lf 12953575583) (lf 12953575583)) (node (lf 15101313232) (lf 8560081960708442816524) (lf 15101313232) (lf 15101313232))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524477583) (lf 9298167905236374257692) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646665) (lf 10403037198) (lf 1646665) (lf 1646665)) (node (lf 128108407095464) (lf 91269397528596) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1286173) (lf 1134999473396146216) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 7822320299542938452008) (lf 103916265447573) (lf 103916265447573)) (node (lf 100948774286038799349235726) (lf 1071965573368102982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913337) (lf 15838576672) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1204357) (lf 16577847519) (lf 9002839860469435924516) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 1135002771931029550) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 93696104730989123407757334) (lf 100067101294636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167571) (lf 639585916024897544) (lf 5839167571) (lf 5839167571))) (node (node (lf 900803497552822404) (lf 3506477) (lf 8560181070686570725444) (lf 900803497552822404)) (node (lf 100617059360903) (lf 1135030262339436640) (lf 100617059360903) (lf 100617059360903)) (node (lf 417819) (lf 8265105214304626065460) (lf 417819) (lf 417819)) (node (lf 999920077649821850) (lf 9002902895471056437256) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5436219405) (lf 3375457) (lf 5436219405) (lf 5436219405)) (node (lf 1417261) (lf 8264852999531353325596) (lf 1417261) (lf 1417261)) (node (lf 869299194305118384) (lf 138552827412566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 738668406630514702) (lf 1876069) (lf 1876069))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288703017) (lf 98966650126366) (lf 3288703017) (lf 3288703017)) (node (lf 128106595131529) (lf 1269792) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 96767089967126) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8560118003799113007142) (lf 2483101701)) (node (lf 2214830105) (lf 1008913531129298998) (lf 2214830105) (lf 2214830105)) (node (lf 9076653869361651826838) (lf 9298167914032467279916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 738665108095631368) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 42334217805837) (lf 3473719) (lf 127556637229126) (lf 42334217805837)) (node (lf 57728185999399) (lf 86871619387416) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362575901) (lf 123157516910646) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 7674485122781442850828) (lf 14832804045) (lf 14832804045))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 130303739125925) (lf 8264925057125391384604) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115941660810297348) (lf 1044920334828765192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 7674593210272011567118) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301641) (lf 864780749256523806) (lf 31337759301641) (lf 31337759301641)) (node (lf 7717969971) (lf 1008893184392675358) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947140) (lf 936839992360697894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880243) (lf 828753594659684384) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7231862348606289805445) (lf 3358995) (lf 101166881374256) (lf 7231862348606289805445)) (node (lf 1400995) (lf 1135012667535679552) (lf 1400995) (lf 1400995)) (node (lf 31339638497305) (lf 8265060175009817395246) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211661586583) (lf 8560027915313891016712) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 3154239499) (lf 3342661) (lf 3154239499) (lf 3154239499)) (node (lf 128104447402149) (lf 7084360455804573614104) (lf 128104447402149) (lf 128104447402149)) (node (lf 16980091053) (lf 9298122889031309770816) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 1044912086343483404) (lf 1827031) (lf 1827031))) (node (node (lf 86321931657349) (lf 810731500307120152) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433647) (lf 7896125283639350624284) (lf 1433647) (lf 1433647)) (node (lf 47833655336967) (lf 698139315632504846) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 828746454143238280) (lf 1135014319085289502) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93089501971846011145191444) (lf 7822230227550390878248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707800064226900869260) (lf 891820488761327684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298262528114529304756) (lf 1062950674377408544) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 7674728341350577111096) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 123151745400899) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 101716973658265) (lf 864790089736650804) (lf 101716973658265) (lf 101716973658265)) (node (lf 778315) (lf 9002803816279254106120) (lf 778315) (lf 778315))) (node (node (lf 783713206178758790) (lf 3375445) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 128105521160329) (lf 9298059816646293913624) (lf 128105521160329) (lf 128105521160329)) (node (lf 1564855) (lf 7896161338824648720460) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 8707691942095406694412) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17044108140563) (lf 1134990677303123992) (lf 17044108140563) (lf 17044108140563)) (node (lf 131403384971431) (lf 6641584558137745408030) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874311) (lf 792718756500865044) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 101165002326036) (lf 15906726059) (lf 15906726059))) (node (node (lf 85837127663781805736280084) (lf 864785697394393132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 134702322458773) (lf 11274928168) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644899552838074382) (lf 15570526312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958569) (lf 1099008059235991584) (lf 958569) (lf 958569))))) (node (node (node (node (lf 1204359) (lf 16510599358) (lf 114360215797796) (lf 1204359)) (node (lf 999903581552459926) (lf 98961281540148) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 135802505339063) (lf 109962706092076) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 6789041405042750504968) (lf 14295916691) (lf 14295916691))) (node (node (lf 1006739467) (lf 3457327) (lf 8560226106682844512324) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 16913031292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548467) (lf 138550545711156) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 8781587002582412951560) (lf 8389402717) (lf 8389402717))) (node (node (lf 5436219425) (lf 3490145) (lf 5436219425) (lf 5436219425)) (node (lf 59926672416781) (lf 6715371533333206204444) (lf 59926672416781) (lf 59926672416781)) (node (lf 106115490054320) (lf 129752774959212) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315693605) (lf 936826793187606542) (lf 7315693605) (lf 7315693605))) (node (node (lf 118209782210711) (lf 1008892084880957468) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 8264961087021922041886) (lf 97318524526761) (lf 97318524526761)) (node (lf 8560226109437932765320) (lf 792723704772952100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1067481769849749676) (lf 108861718052886) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 9002893904764476096550) (lf 4630683653)) (node (lf 6509830173) (lf 1135007169977540662) (lf 6509830173) (lf 6509830173)) (node (lf 31339772813353) (lf 98967723868206) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364884) (lf 882780298318970888) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 95118293049477) (lf 3359035) (lf 135253218738246) (lf 95118293049477)) (node (lf 57727649128485) (lf 7084306412609045069848) (lf 57727649128485) (lf 57727649128485)) (node (lf 8389107765) (lf 7822338327135587500096) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 81373255860236) (lf 14832738461) (lf 14832738461))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577765) (lf 7822230220953321111580) (lf 130304007577765) (lf 130304007577765)) (node (lf 117111478853765) (lf 698139315498287116) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 96766553096206) (lf 7047274535) (lf 7047274535))) (node (node (lf 31338296188937) (lf 86866653634590) (lf 31338296188937) (lf 31338296188937)) (node (lf 16308936883) (lf 9298113863140357341214) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 1071947981182058534) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389566517) (lf 1044926379994693664) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 7674737344151785357360) (lf 2617319431)) (node (lf 29140078338053) (lf 112155421147203) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362543145) (lf 1008901980485697582) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951430) (lf 6494001586253917896712) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 5301854223) (lf 3342663) (lf 5301854223) (lf 5301854223)) (node (lf 101716168335497) (lf 98966247473176) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362592311) (lf 112163608428616) (lf 4362592311) (lf 4362592311)) (node (lf 6510338081) (lf 6493992581253686394892) (lf 6510338081) (lf 6510338081))) (node (node (lf 117108257235077) (lf 918817891968114712) (lf 117108257235077) (lf 117108257235077)) (node (lf 61026049777679) (lf 1008892084881047580) (lf 61026049777679) (lf 61026049777679)) (node (lf 127008023060679) (lf 738675560569667598) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047028777) (lf 82473304375316) (lf 7047028777) (lf 7047028777))) (node (node (lf 237595) (lf 810740302842593320) (lf 237595) (lf 237595)) (node (lf 93091568025198314593222676) (lf 7084369471799921393704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028331806795) (lf 13154607172) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880279) (lf 1044942872669356064) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1122313) (lf 3195173) (lf 8781541992974418231352) (lf 1122313)) (node (lf 1368103) (lf 138546787237955) (lf 1368103) (lf 1368103)) (node (lf 864792845495992472) (lf 9298023803242437673012) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 679963) (lf 8707691939896383438856) (lf 679963) (lf 679963))) (node (node (lf 5435940877) (lf 3359063) (lf 5435940877) (lf 5435940877)) (node (lf 8560118005452542083208) (lf 10201186328) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1581121) (lf 117661435084876) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 114358605185036) (lf 1876163) (lf 1876163))) (node (node (lf 47832447000599) (lf 756694358065217564) (lf 47832447000599) (lf 47832447000599)) (node (lf 131404458745999) (lf 8264898036627138740254) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535120437257) (lf 10403102742) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 127553281785876) (lf 1941613) (lf 1941613))) (node (node (lf 121506572181645) (lf 107213927071788) (lf 121506572181645) (lf 121506572181645)) (node (lf 9002839869819446395028) (lf 117659019165736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412361) (lf 1062977065811017832) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693418338862825528) (lf 7231871364596804927524) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1335435) (lf 1024065) (lf 8707908128071660404772) (lf 1335435)) (node (lf 2214846493) (lf 1008905279020490804) (lf 2214846493) (lf 2214846493)) (node (lf 135801968418983) (lf 112161729380396) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 8707502788712033533960) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 13624254603) (lf 3309875) (lf 129755526299716) (lf 13624254603)) (node (lf 26940786663461) (lf 7526974227183351070744) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564843) (lf 109963377180726) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 134149546344456) (lf 6241820701) (lf 6241820701))) (node (node (lf 10035389090458612383752) (lf 3178857) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 90673421184014633310388236) (lf 8264898035527627112476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1098956382188863502) (lf 16443580645) (lf 16443580645))) (node (node (lf 7896026202252887867526) (lf 13087506460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864788446912544936) (lf 105563719991326) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15772262603) (lf 11007123492) (lf 15772262603) (lf 15772262603)) (node (lf 61030076637231) (lf 792723697592205344) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 8560226090190170095654) (lf 11074084997)) (node (lf 53330676293657) (lf 105558351306816) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953558553) (lf 100067235512366) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 1044909887320227848) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 774704907278172292) (lf 3375425) (lf 134154378182736) (lf 774704907278172292)) (node (lf 31339370061833) (lf 7084324427007554584600) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559221) (lf 1008911876090347584) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 82472767504396) (lf 6510338127) (lf 6510338127))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 130304812884133) (lf 8264961085922410414108) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412670172896167502018) (lf 792718755963994124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 7674674275065304383502) (lf 7986798631) (lf 7986798631))) (node (node (lf 10330428900450345582600) (lf 963877533244899358) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 7527046293573482151976) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 936845489918836784) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664576181) (lf 11811553312) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617434119) (lf 3391773) (lf 8781587024572645507120) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 13691543628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115288719541) (lf 116559910174766) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 8560036922513145774088) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 43433863667727) (lf 3440973) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318121808009) (lf 100065759117336) (lf 97318121808009) (lf 97318121808009)) (node (lf 4228309023) (lf 9298113886230101524552) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 6494001588452941152268) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117110136348821) (lf 963877532842246168) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957943850287122169870) (lf 116558702215196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 963880284776317062) (lf 828747553117241358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541542568) (lf 1044916484389994516) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1286299) (lf 107213658636328) (lf 1286299) (lf 1286299)) (node (lf 99517816152213) (lf 864783492666884136) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028197556295) (lf 1071964473856475204) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 1107994367903711264) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 8781587028970692018232) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 14227767363) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 499763) (lf 8265060178308352278580) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 7674728314962298044424) (lf 1810635) (lf 1810635))) (node (node (lf 3288604687) (lf 3490135) (lf 3288604687) (lf 3288604687)) (node (lf 3154485291) (lf 9298167903037351002136) (lf 3154485291) (lf 3154485291)) (node (lf 35737953509409) (lf 14362001486) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547))) (node (node (lf 100615582834835) (lf 810733699330375708) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651726) (lf 94568603549726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614661) (lf 96765278027808) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845590572) (lf 9076843000750429503508) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 990895282651873420) (lf 13087637548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 6124949611188743929864) (lf 6510223437) (lf 6510223437)) (node (lf 2072701) (lf 8707610890496253411364) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139104597278908) (lf 9002803831672416895012) (lf 77978150488493595035746308)) (node (lf 86441664234464075638292494) (lf 1008913530592428078) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15034097868) (lf 8559919828922833928200) (lf 15034097868) (lf 15034097868))) (node (node (lf 110512261111941) (lf 3457321) (lf 9003056044246666379320) (lf 110512261111941)) (node (lf 100617059377319) (lf 15033720928) (lf 100617059377319) (lf 100617059377319)) (node (lf 516139) (lf 7896161325630509187124) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 7674737322161552801800) (lf 1728715) (lf 1728715))) (node (node (lf 5435924489) (lf 3473755) (lf 5435924489) (lf 5435924489)) (node (lf 11745452171) (lf 7084261378811794538524) (lf 11745452171) (lf 11745452171)) (node (lf 106115691389105) (lf 123159530176596) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 675618011578810382) (lf 1990851) (lf 1990851))) (node (node (lf 100615582834823) (lf 918820090991370268) (lf 100615582834823) (lf 100615582834823)) (node (lf 3288719405) (lf 9297942726354516951070) (lf 3288719405) (lf 3288719405)) (node (lf 128106595147913) (lf 108862053597216) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 1098960780235374614) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1089541) (lf 3195139) (lf 8560081975002093977638) (lf 1089541)) (node (lf 4362346527) (lf 954863182198366262) (lf 4362346527) (lf 4362346527)) (node (lf 9076653869361651925158) (lf 116559775957036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509764628) (lf 9002677715489687502856) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 3020136461) (lf 3359031) (lf 8707800060372300988486) (lf 3020136461)) (node (lf 26940786663433) (lf 7526983234382605828120) (lf 26940786663433) (lf 26940786663433)) (node (lf 1548349) (lf 12214452278) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 639588115048153100) (lf 15101305037) (lf 15101305037))) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292621) (lf 7895981168451274506268) (lf 97318390292621) (lf 97318390292621)) (node (lf 1613893) (lf 891797947497889800) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 8560027918612425900046) (lf 15906676901) (lf 15906676901))) (node (node (lf 13745439023113) (lf 774708756708950046) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466419) (lf 112160789856286) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 828753601303609382) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 1062939679260966944) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 8707908129171172032550) (lf 11074183301)) (node (lf 417827) (lf 12886237248) (lf 417827) (lf 417827)) (node (lf 35737953542185) (lf 9298023799943902789678) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104422856248573974) (lf 6789140484234552836104) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 918828892453707908) (lf 3178821) (lf 134156257230956) (lf 918828892453707908)) (node (lf 97318121824421) (lf 7084333434206809341976) (lf 97318121824421) (lf 97318121824421)) (node (lf 12685058205) (lf 9298113881832055013440) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 828739301008474124) (lf 15101321431) (lf 15101321431))) (node (node (lf 117108257235091) (lf 878288798956634136) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486540) (lf 9298023790048298139676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1630279) (lf 10403020812) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8707800029585975410702) (lf 15638257831) (lf 15638257831))) (node (node (lf 828746454143238280) (lf 10603749406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638464533) (lf 95668786282536) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629901) (lf 1107982275759226928) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135041812513980596) (lf 936849882931986464) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 135251742343216) (lf 13355786375)) (node (lf 99517413499013) (lf 116553870327875) (lf 99517413499013) (lf 99517413499013)) (node (lf 101717107875993) (lf 138550143057966) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 96766150443016) (lf 1007709) (lf 1007709))) (node (node (lf 95667109314694) (lf 3408207) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716705222793) (lf 9298023787849274884120) (lf 101716705222793) (lf 101716705222793)) (node (lf 1581247) (lf 963882476215320652) (lf 1581247) (lf 1581247)) (node (lf 15101296848) (lf 8707655913298387664908) (lf 15101296848) (lf 15101296848))) (node (node (lf 7822230220957683957892) (lf 10939990040) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131403519221927) (lf 138548935098396) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120453701) (lf 1044920335231418382) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 8560036929110215540756) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143888187405) (lf 783720904101576748) (lf 18143888187405) (lf 18143888187405)) (node (lf 101716973625493) (lf 8265060171711282511912) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364581849158054887438) (lf 13959913552) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974953) (lf 16375513120) (lf 974953) (lf 974953))))) (node (node (node (node (lf 1335429) (lf 16577847487) (lf 7305793448880598712356) (lf 1335429)) (node (lf 105014031999119) (lf 1135014320159031342) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 7718215763) (lf 6051171642093026263048) (lf 7718215763) (lf 7718215763))) (node (node (lf 900812293645844612) (lf 3359023) (lf 8707755023276515573828) (lf 900812293645844612)) (node (lf 127005875364007) (lf 1135030259721961539) (lf 127005875364007) (lf 127005875364007)) (node (lf 1007667) (lf 117659824472116) (lf 1007667) (lf 1007667)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525))) (node (node (lf 3288604681) (lf 3408225) (lf 3288604681) (lf 3288604681)) (node (lf 24741897609229) (lf 86871887822876) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115624304824) (lf 138553498501216) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 747675606019473422) (lf 7047258181) (lf 7047258181))) (node (node (lf 118208171532435) (lf 963856087936163868) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362477613) (lf 9297969747952281223198) (lf 4362477613) (lf 4362477613)) (node (lf 128107132035209) (lf 1007648) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127393965) (lf 9076590800270807924758) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 8707691956389057855526) (lf 4630585349)) (node (lf 35736342732825) (lf 12215148598) (lf 35736342732825) (lf 35736342732825)) (node (lf 9076653868811560468630) (lf 138550008840236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 747672307484590088) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 81000834017453136196747268) (lf 3506487) (lf 129755660517446) (lf 81000834017453136196747268)) (node (lf 57727112241161) (lf 9297870665461944008728) (lf 57727112241161) (lf 57727112241161)) (node (lf 8389140541) (lf 9298167919530025418806) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 78074720927756) (lf 16980353237) (lf 16980353237))) (node (node (lf 14161436819) (lf 3424633) (lf 14161436819) (lf 14161436819)) (node (lf 130303739125901) (lf 95667980976156) (lf 130303739125901) (lf 130303739125901)) (node (lf 97926681115943859833552900) (lf 1062934733338279944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 8560036925811680657422) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 18143619751945) (lf 864777994370547742) (lf 18143619751945) (lf 18143619751945)) (node (lf 92487031301390908245950482) (lf 10603839518) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 11141341222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1108019665060905138) (lf 882796790993436704) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1105927) (lf 3277077) (lf 8560118009296671146032) (lf 1105927)) (node (lf 1466531) (lf 954873077803057219) (lf 1466531) (lf 1466531)) (node (lf 3825639465) (lf 112161863598126) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 8707601867903835865096) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 2080497671) (lf 3162439) (lf 2080497671) (lf 2080497671)) (node (lf 101716705222823) (lf 7527082313574408159256) (lf 101716705222823) (lf 101716705222823)) (node (lf 16980091037) (lf 123158187999296) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1062926485121400844) (lf 14967038111) (lf 14967038111))) (node (node (lf 99516339658901) (lf 819738699561877528) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941189316623) (lf 8265060165114212745244) (lf 26941189316623) (lf 26941189316623)) (node (lf 47834057990151) (lf 675618011243266062) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 134149948997646) (lf 16577781959) (lf 16577781959))) (node (node (lf 101165338640520) (lf 774711505823563816) (lf 101165338640520) (lf 101165338640520)) (node (lf 93091568025198314593337380) (lf 8264952085320225423400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 936856480001851419) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135041811574325428) (lf 1098979471933243424) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 107764488110136) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 1335374) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288604825) (lf 7822284277342989189172) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007711) (lf 7674674271766769500168) (lf 1007711) (lf 1007711))) (node (node (lf 1006739465) (lf 3391829) (lf 1006739465) (lf 1006739465)) (node (lf 6789194545579406164104) (lf 8265060162915189489688) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819226783) (lf 8265096220299510841420) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 107761535320076) (lf 1892581) (lf 1892581))) (node (node (lf 47830433718291) (lf 734173611149213724) (lf 47830433718291) (lf 47830433718291)) (node (lf 131403384971407) (lf 6715371534432717832222) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535120453641) (lf 882790749048438804) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 9002839851673342902292) (lf 16040943819) (lf 16040943819))) (node (node (lf 85837127663781805736280076) (lf 918828892922937388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6936804533563976614036) (lf 8265096200508301541416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 15838961772) (lf 1712209) (lf 1712209)) (node (lf 958521) (lf 1108016358136594464) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1335431) (lf 15973728446) (lf 127554355527716) (lf 1335431)) (node (lf 999903581552459918) (lf 954862082686738484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 7674485120582419595272) (lf 16309215443) (lf 16309215443))) (node (node (lf 80396297311661228071944203) (lf 3506479) (lf 8707800059272789360708) (lf 80396297311661228071944203)) (node (lf 8486322021408760414342) (lf 5829873772398985314328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548459) (lf 864791189248278582) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 9002947931467330224136) (lf 6510321693) (lf 6510321693))) (node (node (lf 10035244966473235529736) (lf 3514795) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 59926403915789) (lf 7084306414808068325404) (lf 59926403915789) (lf 59926403915789)) (node (lf 565315) (lf 698134917183275016) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 9529720846) (lf 7852564517) (lf 7852564517))) (node (node (lf 6715326495144419672198) (lf 1008913529384468508) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783085) (lf 100066161770526) (lf 106114751783085) (lf 106114751783085)) (node (lf 1044945627757707400) (lf 828752501791981604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930401964) (lf 114359276273686) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 7674737338654227218470) (lf 4630814725)) (node (lf 53330676293661) (lf 918839888039215168) (lf 53330676293661) (lf 53330676293661)) (node (lf 31339772813337) (lf 7084369475098456277038) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098995421161226388) (lf 891787497707929608) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 112710479093893) (lf 3391803) (lf 127557308317776) (lf 112710479093893)) (node (lf 31338833158153) (lf 8264898033328603856920) (lf 31338833158153) (lf 31338833158153)) (node (lf 4094009373) (lf 8265060184905422045248) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 8707529812508821061644) (lf 16980353181) (lf 16980353181))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915728511117) (lf 8264952078723155656732) (lf 103915728511117) (lf 103915728511117)) (node (lf 125907571875973) (lf 85221546655756) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 8560081961807954444302) (lf 7986864231) (lf 7986864231))) (node (node (lf 84626873552489231146975240) (lf 107212987547678) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12282388627) (lf 117658348077086) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 828759098861748272) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852433461) (lf 828759092217905184) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764803079) (lf 3473689) (lf 108863462883376) (lf 4764803079)) (node (lf 55528894341157) (lf 954875276826345539) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543129) (lf 11677581358) (lf 4362543129) (lf 4362543129)) (node (lf 999917328870719638) (lf 6789149491433807593480) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 5301985295) (lf 3375433) (lf 5301985295) (lf 5301985295)) (node (lf 128105521160359) (lf 9297969744653746339864) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592303) (lf 954873077803106376) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 90169349013516) (lf 6510321745) (lf 6510321745))) (node (node (lf 117110136316053) (lf 83568118751256) (lf 117110136316053) (lf 117110136316053)) (node (lf 91276186993368266130636814) (lf 10469621788) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 118210990497927) (lf 747682759824424974) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 792714901499150356) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 253979) (lf 878300894658461736) (lf 253979) (lf 253979)) (node (lf 101716973740197) (lf 8264961092519480180776) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028331806791) (lf 13154345028) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880247) (lf 1062957271447273504) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2751668233) (lf 3227941) (lf 114361557975096) (lf 2751668233)) (node (lf 30239724216359) (lf 138551552344142) (lf 30239724216359) (lf 30239724216359)) (node (lf 833265998702641304) (lf 7822320306140008218676) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825608356753915930) (lf 8781478916191355863048) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2214715401) (lf 3408215) (lf 2214715401) (lf 2214715401)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4362592313) (lf 123158993305676) (lf 4362592313) (lf 4362592313)) (node (lf 1876131) (lf 8707800028486463782924) (lf 1876131) (lf 1876131))) (node (node (lf 30238650327059) (lf 774708756574732316) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010555477762724118670) (lf 92369580261406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729259970569) (lf 90170355646496) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 134150351650836) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 846763051944411276) (lf 1008900880973979692) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9002857884217955877012) (lf 123156577386536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436465225) (lf 5239505895649074839560) (lf 5436465225) (lf 5436465225)) (node (lf 1024123) (lf 7305658340891777351716) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597579) (lf 8389402689) (lf 9003056033251550101540) (lf 1597579)) (node (lf 53328528793629) (lf 12080930868) (lf 53328528793629) (lf 53328528793629)) (node (lf 135801968418967) (lf 9298077842039919706156) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509879364) (lf 9002650693891923230728) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 11476787339) (lf 3326259) (lf 134153572876356) (lf 11476787339)) (node (lf 31338833174565) (lf 8264843990133075312664) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564827) (lf 7896125297933001785398) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 9003056017858387312648) (lf 8389369933) (lf 8389369933))) (node (node (lf 10035389090458612367368) (lf 3211625) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 90673421238059478307651596) (lf 92369446043676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1614019) (lf 747682759421771784) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1107963581577822222) (lf 15638241477) (lf 15638241477))) (node (node (lf 7896026205551489900678) (lf 1134992876326379548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 97318457409704) (lf 9298023791147809767454) (lf 97318457409704) (lf 97318457409704)) (node (lf 13758980235) (lf 1044925283906158628) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 828752495148040224) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 8781587019075087368230) (lf 13221568645)) (node (lf 6510092321) (lf 954868679756505152) (lf 6510092321) (lf 6510092321)) (node (lf 4362543159) (lf 7527136368864564609070) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248672326) (lf 1062924286098145288) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 918820095354028164) (lf 3408193) (lf 9003074071839315427408) (lf 918820095354028164)) (node (lf 57728186064937) (lf 7895981166252251250712) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953559213) (lf 12885540928) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 8707538819708075819020) (lf 6510338079) (lf 6510338079))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130303739076749) (lf 100066027552796) (lf 130303739076749) (lf 130303739076749)) (node (lf 7822338331541218279556) (lf 828747552983023628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 101164599672846) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122774184073) (lf 1008895937332641822) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638579237) (lf 8264916056523206393896) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 11812429872) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664461525) (lf 1044931877552914464) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4765048839) (lf 3440925) (lf 9002947953457562779696) (lf 4765048839)) (node (lf 99517413531813) (lf 13690830915) (lf 99517413531813) (lf 99517413531813)) (node (lf 101717107974313) (lf 8265105211006091182126) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798001593970114710) (lf 8707610875103090622472) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 96217938911371) (lf 3457357) (lf 96217938911371) (lf 96217938911371)) (node (lf 128104984289445) (lf 7527136356769936703512) (lf 128104984289445) (lf 128104984289445)) (node (lf 4228243487) (lf 117661166649416) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 7674593209172499939340) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 6641530511650192507012) (lf 1008889885857439768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122137102) (lf 9298113862040845713436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1035937878814244998) (lf 882790748645785614) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1049465172316979368) (lf 1062930883167911956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1302683) (lf 963877533915988008) (lf 1302683) (lf 1302683)) (node (lf 134702322573477) (lf 8265006128515753967656) (lf 134702322573477) (lf 134702322573477)) (node (lf 61029271330887) (lf 936857584546742342) (lf 61029271330887) (lf 61029271330887)) (node (lf 1112522164304265398) (lf 13959299104) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 79791760605869319544422404) (lf 3162407) (lf 127555697705016) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 1135023662652096579) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 499755) (lf 112162266251316) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 107761266884616) (lf 1810587) (lf 1810587))) (node (node (lf 5436088335) (lf 3539287) (lf 5436088335) (lf 5436088335)) (node (lf 3020251147) (lf 138548666662936) (lf 3020251147) (lf 3020251147)) (node (lf 4362543153) (lf 15033172046) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515))) (node (node (lf 118207768879251) (lf 864780749122306076) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715618958) (lf 7084333437505344225310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147973) (lf 101165472088096) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845393964) (lf 9076897043945958047764) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 8117414155484147122316) (lf 1135001672419401772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 31339772698647) (lf 95669054717996) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 6493884492663606050824) (lf 6510223433) (lf 6510223433)) (node (lf 8389566573) (lf 9002758795676143108132) (lf 8389566573) (lf 8389566573)))))))
set_option maxRecDepth 524288 in
private def p30922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38cc15c8e2ca1ef0924021826a8f9f1a9436f47c98f9e1bcc3e44799803602cc87b47978f321bc43cb522f8926205a445c927111548b63da87b7198d48ae57a85f315e148a617e835ca44f1cb41395225813202f2911c7a70f8d48863d387290f8d487e20a84130949487627484248fe31fc479f521b824a0662909d2131dd51fc67a687f11e9d48663f98f4ca42f236c49c88e6a42b13942874b4f81562d3a89ac7252269484e77e87f11df109661208031062e0962908c12502c9483e04c80e6a41b0264060520ba23e12943d683baa4131e9c3e5520789ca1442902d20515f608a45565205844208ec5dc429984961d4414c519fa33e08b4550821d155946a627191a8a407039c18180990691480628f86a50d4e15128ffc39b23fb12fc8fdc4e70a212aae8cc8aaaa3f3125c24e86e787361442372c6e70cf21b92455c93111552aae8fc8a9f043a2aaa8fcc221045a2c328fbd1f723f208fc1148aa4a3f347dc555822715c547de110823b04722e6a0fec1dd03f920a641491f5847e08ec11a8a9aa3e71b2c36f51f1a3e208e41138233152d47c68f88a9b043a2a928f8c221045a2c1a8f7c099017d47b60f181dd017d47ae30987aea3d302640725195a32a41828f3c24d060600928f2d0db08de057a8f1c4e30a15478600b870a8aa314642a851dfa1921fc484151dd876212923f2c7e520fd476e125874d0e15476616a874d00ca0a52495c2e10681226e495889aa3af1d5c14091d581d624728e9c015003603928e8c30106ed23c649888f0a39f2d8c10e8bb8925f1d043ae482f905e24ba295c5170a55233e49988cea39b47348e78fb5053a3e928e7c2b505523e6a8e6cf9d1f7e0a8c7d551cb848209628e4c233045a2b928e3c063011947160818111021e3b828e1c3770f45470628b870f0ae614aa8dfc7a3060212928dec329094946ee3e18806a373166c34985ae818f1b4427988168187030c00580c6a36f17f4114811aa1df13ac87751b58d9a1f7440a51b383ae13740b88208a363075c26f80dd041546be3df87bb0e1508560ef8214a35b139c36488150e92130c35488090ed205a28d5c6c9234d46a6180839706f9469e2738816a34b1b0c0eb822102e6081c8d1c643234323e4435519f95420884587519d847608d4550519b96c608b457d5199847608d41148a96905320a454f823315c520a6116823916851456359880882d3201c40487a70e461c2a0b1c163001a05a2289c249007a1cac1f482e104e1024e28a84930a25024604980090121209e0038829104d465e04e85b70181158e0388562a2530e5c8944855926221522b1c5210ca61d3c2b15195a09a1fac833519389e220628c8c71f0a79463e125841705ae0a5a8c6c71104b118b627688128c5318a4316868ca3171c743ae51898f4e106c3ef518787721292822d0430fd641128c2c3b1084d460e18683a0a303147c124804b004945fe308868c9ad735ac346517d90ea247a49ac72d00961502465c90b119521d649a8874a2f71e9c3ef51798b0645de3a2917290fb049c252482d905a21f2051c1e3014545d605480ab16551576290855ca2e714842af51718e9645be3a98378a2cb14848b2516da2723562433c6bf0d8a30820aac15510cd45ae2f29169906221b28b3c2990e9a1d4440c51658ea6157a8b1c751052d45861258298a2bf04940cb48e58c021b7a431c6ab10c5056e4728155927e24320a5c15b029600920a3c14702aa00928aec4a50f5a1f7a8adc30106f907ee35881faa2b31d3c8abc5210ac5455629087530ac5454e1258753053145462608510a29f1a9c30085ca908724ac421514d898614428a1c1dd2285249649f88e4909f249442749239256248a452c7a70f8920d641a88a4a2971aa48a4c4c91011232649a88c8a28f1d4c14b48f5927e23d2474c85d121d20c641888e8911324e444448fd922e23f247cc82f11f1451647e8917115d44de0ee9136a28713040fe51418732143289fc8cb121621ea89ec4bf2239435e35a90d6a277228c498885ea26f1adc89b513983be078c0725137899e07f289ac7690f2544ce1cc9126a2630c041bc512f8e861d6a896c3010f1a098c1a147659fc61fc47e447638ec61bbc3b2512b906624ea894c4bf0a15449e237850aa24b11ac86c512389420e02890c0b703f9447e126824f09494476180834690ff21fc49988c6a2370e3c60a5119899a1e3c405511780c2023c00580e4a22b135487951139062212408d5111917e217649c885ca21f11d47db510d84be13141a0421781c2085a450c9391141442e29185250d1944261d483d0a20f183431151058c1a190a881c0b904ce0d22880c3b121ff0c0426284a4a1fb075435181eca1f7131c87cc14f219920de41b88f50c8543de0fe81f9098e059261cc4d709aa30e287ac35d09161022879c3a9081143c60ab81d0a1df077c0c18214a1db1ca42a150eb90e603ae499887e81d303a400980ea913320d444c50e9830e073a44ac9271129223e49f888ea1cf049401250e583be085a871c6110c6924de49c8936a1c3018407250df917a437649f886690df245c43750db88d2436625e850aa1af077405d8863899607f2419c83310c543560ea80a703de434e08d90d190ba24e442341fb83ba05440fd50cf8e021be40ef8215030a060c3ef50cd83ba07ea865c08903a1) (ReplayFast.packedGroup 6 0x14b297ec72d04e14bee24e8346a5f31cb413752f7866609ba97ac0630386022a979c03d04d54a260339288a5e3168c30252ef829e131c35a90cca5db0da407348a98e6a0abc14045d3915210222e6c5cd0cfa174a975c3730e9a45828dcc37312653e2e8dc8f8aa5d31ccc48f891d1192233c8e085f30aa14b9e232850aa5cb0cbc971c76d25a94b864458490a5bf0ec41f752dd8ea20a5296dc3090e154b663178544a5af1be43c852d581360c2a969c74124c14b463a092cf8e361d72966c4ed09494b2e1b88478a5931aa440152c788220672962c03901154b0e271850ea5831d2c8ab52bf8d4a18ca442c05911094af627992bb8da243922d3c0330b4d4ae61a782808ec31d0c3b0525b89de0842923c4c12199475e2728210a37318f480d51ad8d061b7a8c6c2d100ca24e28b3c6cb042524c6033855c918f019c4984007800e231a896d1150e1e00d448f88c90a59448602c834f0e6a0a0288ac70f0ead3c967928fa28b4f169c8e04885a5761cfc1a78884a1ab1b2c8724f25a02a03fc792493f8d5607e246ac6a70dc5221646a8885050124e61b389338e9a0a522b0c7530ac124c63a28560925312dc86a49278e6a475a48dc24b22cd1d963b28fe6922f147c95c491580c24aba210c71b0841242e28f92469213017c92d47e58fc61f92483c2412319067e0da819e920b46b48d549038be246e20f6c1d503d908160eb82048417075c10549018d6a4482400c7f710010976120825c84b7090412d41ef83aa07ba0f8c1d503e107a60ea81e883d707540f5452f8a2e14ba470c433222908360eb820c8413075c104420783ae081a142c243050909f6121827c8aa714642a9428184860a0213fc24304fd085e2778216918b0e5489648b1918a22c2438c8c510e12196462886490b3231442c484b918a212a46fc917122922ee48b88e0904b22ec412482b921620aa469c90b11a5236e49388de910f249c4434849924e21223d2c9310f49228e49888a2909b24e442648419272210245cc93911b5227649f889c824724fc0914097927e025a453c93f114d001e49980068f4b24a43d246ed92361bb233bc9090ced22de4828676913f241c33b489d920219da426c9030ced124645c8490908322dc24843af913a0eba412c89f075d048e4268122812f210404b4007904a001a415c82b000d4aee39f805f0bb21542943c1dd250d1ce63a5855a80b7016c39c43f98a420fe2913c249244d096638a8258a45f1b2491751b18d8a46c2894c4e32251464628f919090c70774431430b849a0c2a14ac24b05290a4e12582928b43148c2d041f783ba07da0fcc1dd03f107fe0ee81fe84e709241394271849209c2136c24904d909be124826e8523092c148453f8a3e14fa2a2c51f0a89158629085608777093c1dd46198a4a1862135c24904d5084e0ef82128433077c10c421183be08422a0c51f0a8114f628f853ca2c701bc8b152978e9e4a5a8c7c06f231d49c61269270a36b13b48da515380e6454a49ac51f126944663599118a57316fc2a052b78942127421352b588ee12f423c52b38c221952958c17b00490d2e168808e868b0d1424b834aa55f0b9c04551d78552475a956c06724eb1d2c8b951d98ed21e42880c72524e90dc62749100852f0b54032824b23b21d341b68371052d4aae48786da910b22ec44252a98cf6195214bc297081e1292952c0612549475e121835123ad47568ea8756a54f1d243b4870aa54b022c00580e6a2c7092c2119162a49f493c3ab4419849610643a882928f331ad43cc465184961942951c90f11df24e44775111a22214128aac07322a94a86094868c8a5b145c296428384860a0a938c76d24e14a7e26484a4a53b1d2493051478496451a926c2432499451e20b9146a53701b48ab52998e1e1cc43ab5263897a1442328c75124c5192e328864aa52f148403886530ac1157e29080670abd4a5636486e2916b24fc45a8490a5270d8407452918e861f7c379875ca51f1e8c38087de8e731ce42f08550a51b1c043d1525b87fe496a945c03b01194a2629087450b0e157a31cc24b228d18de31b867b0c71150e28f8542a50f1ac40fc52858de21e8a941c71d24d54a0601c808ea4ff125c1bb52758a3e011493a527d87b649ee1b084a487cb0f941ec84a4882b104c20a8326a4f31eb425252778dfa1bfc01252758b8a1502325c64b0d1949ce3668816a4e30d84194809f061549be0e08476a4db1ea4252442185a61d7220ec41d08421292935c7430eb949a61258296a4cf1d142bf871f0ec149963b48794a4c7106414b52618ed21e8a32ec65d0f21497e42e8868a4bb0c2425241f383e6059a92dc2430e7e0a0a8c7c747231d49661a680eca4af0b9c048525589e60cde3688214864f0cdc19384a4a4a71f7c3a491aaa4a31b8c34185c8a49f233c48e524d86a20a0232ec7010f89196e32d86810cb9492e0399164a493184432c52478f4e1ca438550ed8a3e43b241fc07f085b242c41f442b8856126c216524580724832921c00d0012065a920c0090331156e290855a87f301b42af43f587f212541fa523f8d4a48f636386dea28f01cc8a347cf8c021f3a91dc5890e3e1d6a91cc679246f13b440a52358072022c00980c0a4673f240cfc1b31eb5066e0cf8015033548c691892331f4a0adc7e5523385760b0c7cf52319c7a)) (q (ReplayFast.packedGroup 6 0x174405489ee8e27078c0ef873f00be1c4a2d3c49909460d1c1648db31a961e6c0f181df0a3e14846ed8de300661cfc02f85a71b420c4438c829d2396234c43945a78dea09bc2d38df505ca1d5a469c0eb0e274ae438945a7853636cc2908de300be1cfc28f8ddb0066345425181d303ba127c2b4870f1a5e232c469852d0a56169c2a885530d32169430686c1109a239c2f480c9069e0ddc4bd80ad13d134be02f873f03c6077c44191210e270a0492c8d6885931a2c0f0867f03c6092c012851f0dea17441648d4b0e26368413782cb0eaf0414697471383ba0c4438942c98cfe1a2c28f85d10eae0b224bcd307120d1d5e18989fc85931bd4290851f03ba0b2418a871393e202a44bc42c983c207746a08d431a721c4c137829b05920b2c1668d3f1a2e3524017857700ae1ccc3ab891f12422324216852d00fe186c0d181b302c234d2a32c1e103c627a44f38024a8c7078c0ef80f901ca34caa30c173040d46ee35784c9237550de11f9436a8bf0fa4136545d815a07baa2dc5f10d2602b40f793792891516639287230c61515e45588c0a8ab1dbc3465453849a092c1bb54518d2e4e72a27d137008250a2a26c18f03260092a25c3ed2865512634993e2a88f1ef43e0870aa88b0e3403b811e832b13ac36781950429510e37d86ef0f95510634b8235287150fe27581830421084e3678185042550f62f2943b906223ea48cc6cf030a0852425c84b12310c8e34386830cb10c76191847f063950e625b80a703dd50de11a8229160d429611a897ea12b4254748856b214950a635b9428a86b1adc2678806a7d31adc9f454338e5609caa16c6b728590dfe366881486f70dfc24e837aa50f05449435401898e5002215c287085550163ee9404a86313c440b542f8d5643eaa16c14f285150ae3549294a853133c8665427899e44dc2e08514a84b207467253cd875203549e654238f6a1edc66e542189ce502a9dbc3a927994ed69da93b717414ed65d0940d2769507e2328092a83b1d44149541b898647eaa0cc775281d44ce2719132a82f1aa49de54158076023aa09c4c326bd5046260935ea81f130c404540d8d564ef2a05c4bd08d6143aa04c06b0521501e94b8561084d50160c58428a8071b348d35401829e07da9ffc72704dd22661ae88990bd14d0e39193430f294ff63d69356a7f712f428753f990de0d729f5c06f052144ae393826c90df21bc44b41f1a7d644ac0f853f78d4a4e0a9fac48b079d4fce1d48439079d4fc6273850ea7df1cac393880aa7db0e6428853eb8ef61a7c40053e9899e20229f3c4cf03f54f8644488a127c14f9624283d0a7c7166c2d853e1863e122c1e852658e4649929efc28d24394f7641586eca5cf138497353db88c6142a9ecc39b01254f5e2358092a7831aa426686c909da202440a88170f0a4f029eac7470eb54f4e3928542a7a320d447953cf8d52201a9e6c4dd0d8605e43e9820d08124f2e455886aa7931ca42a053c78e9a0a4a9e2c6c926f54f0e35590cca7831d240b453bf8542409a9dec6c90dc14eee43288f2a7730d043938270a76f08745a453b58452338a9d9c4e7097e14449d8d1370d6e0ce440453af84be0fc29c6c4bf072e4e329d6c6110cad4eae13b8406a753166c2f451ada35a173a9d3c06b00494dc63799370a74b18143724c778f661ed463b48ad912a22b29d1c3eb0f9145a68b485e8a7431b2c877539f8e9e156a9cec13503d94e6e2508342a733184431853978a164e5624e8342a51b139c364881524a61d24946539382ba43329c8c77b16cd4e3e478861ea71b138c288538b8d56491a9c4c6810dc14e1e0ba8408a70b0ea445a53838d8e1b829c0d3790b5d4dfe09e81f0a6fb33c49bdc6a50dc1226644c88eaa6f3236c43053778e9e157a9bac72b04d94dce42e8852a6e31c043c850d989c2117486c536f808e09aa9b6c28706ed4dae41885e4a6d31c8413653678d56450a9b2c75519b14d8e35581fca6c301c42ae535f89c2119428751b78156034c1c3820b236e4d76424886ca6b706fc90d48c78b0e231a0fac04102ce07740fa868ca6a701ac9a950e780d2439a9acc73f05014a7e3e587c507624a7a19bc37325d603b42768336a6af049c1dd5355a65a1292975c06b25d54d4e1b980e6a6a322441ae534f8752136c248c35d112a12429a6c4f30da220529a5c6c910294d260369274a68f17a49a2c831113d46e603591b8a6871c043e553418df64a3299fc04304dd4cf62c19176a64b1cb49925145a28a190a99dc6cf21c94ce63d483ba83e701040f95337808e1cac1f68270a66b2bd42f88afaa66723dc31f5331808a14fa018c71100614cbe396804b0a894cb63b8830aa6571c0437887caa6531424252532785b60fa413853258096150a48bc57d122d4c8e3879322a49f1cc42eb924e922f011448b53238a5a14ac34c860d0b62236c44f524d8e764932990c3e704e11c5e1e48716a2ef01c48bb531f8e3214aa98bc745262d1c5e38b825aa63b16243af47738b3a1dca97fc56525fd4c6e3548808a6330a6c3b153178b060fe23a9c75305294c5619284a4a627159c442524fa49e1542018c0310622472a988c035078e096a987c8f1116d4c363958270a61719e432c5309898a4472983c875123e1d5a982c6810dbd4c0e466882d04b54c0602f873f24994bfe38c91cb227e) (ReplayFast.packedGroup 6 0x874113898293e307740ef9436931317048f6465f8946127c0ef8747052a4b44210825923d20df22edcde103860a6c34286890bb6197c38d85871b86231a32fc5130bb6148468b865e8ec307740ef8993043a26fa2c0c581011d176e28991390a26378414d85db0ec602144f492ce8bb7144c6f0829b0bb6021432f8da1059200c232fcda51b39176e2ed851303c2078c0ef93b516d227c48c0865e8a27378414d81df010201943b085db0a264ed22edc29b13122c8c8b78d768a270a6c6f0808100c2019403387610012071433f86890bb62da432f93d30a2618d23b0c71b25a21d8424f868510310b2619f82c8a2df00f46d051218e361e526f0c6850cfe1b846c68dc783ba077c555465f9b8e197c59180ff1ace0a8c6ab4dc7a02a355407f8d769b4b37b41518dae964735e41518d908cbf36b41518de88bb31a140b586890cbe127c25183771b7a35646dd8da51b8a371c2ec83550c7a314a2d3c5a71b822c8c6d24dd58e921e8a6d0c33527fd351639593269a8701142df91ec9a83128c24c81dd03c602fc0618043068534ee02080bc9a7307840f1824b00e6009269ac36901d1345e0f081e322dd273e6de8deb249a36b22ebcdbd0bae36ea2edc9f100ce2da22ecc5db0bb237923a9c0730ea5269e45f8504931335ec6c882a91af116962d2889c8ebf1c6c3af425984b200c44c48d3d020603c469080611ab12626087810901fa345c0308d3284b300c46bd8d3701e604146a980611a3500c64d38031139e02240ee81df1b4247c46c64031931200c40848989006203cc89c8d52806334dc4c481df276a00c412c931c806300c44d38d4513e2273c251849f1a720df41bc80ed1a6934e601889a71a8a27c44e784a3093e44e493a83771a6b0b646a08d490ad2350a5b4cdd51bda15a46f049f18e4a00fc2c589f0939f4ae44c484a309322da4124824b0682169c4e78d35062244e41258d3b093e514c699834f13a134d60ee89750492029c69c4b69934e2624973803d1b1a2da40848d3896d3269c9738499094600f41a093071b1a2da401d898922420c4469a51219b1a4c1c24c84a3134e4b9c01e8341131207748908d46a63b03f46994b6983ba077c5b4821d162144861889120a60f269c973803d260e262415a8d391aee04244c452e7a60e4ae44d3898903c207740f181df004a1bd44f082bf056a0aa40458391263a4b9c4c1821d13614b9e4f48499093e4494973827124d2169a98ec9e91aee35e46bf827108c249a2983d2b91a92262489c80f31acd4ae66a289a724ef163c3b15259a27e14aa5dec0a917790b2601e82c8a3b735dc1588d7e9beb07840f1851f007e00926a2cd45131244e46fa81011a6537d66fa8d449b67128c24f8db2a2df092401e80249a8b35144c481091b1144860f38b109beb04344c44de38e8e1d726edd1391ad5360e9da8d829b871d8432c4db386f209626d5c029005e35026d0c499093e14426b8cde10ad637526b4c0472895352e008870a9a63127c40a4d27a2720dda166c2cd0eb934962b292751a4a15dc6ea4d259a4e15a46924d299a5215dc2bc8dd09a5334a42b98d249a5f1fb469840ed8946127c0f181df01da45bc1fc4d1980a235924d3c9a72272262407c81051a65269e4c489a71a2d34563b491da96470a8c6ca4a0f9b7236f4500c72513e1262669e8d7b227226224fac70f0e2236e40258d9493e7099c1a049f18b7a15024f7c9cf014e25d24f4c1e103c649da4c4c0f11ab125ee0ef93b51af500c66df80311a9603cc89c8d68806300c424c84a3068e1a2c33f8d4712f600fc01d85d11baa0c542d5898901e626a689c8d4c9313077459181e71b1925ee4bd8988934f44e40798d189313351c0848d1a92f70414a3148d3a272359a39fcd610e7e36aa3abc1e303be1cfe1b980ec8e2707840ef81a30366069c6cb8d71082e065a2d4c747052900c601885278d0a127c40b425983c6077c07640318932128c1a3868b03c219fc0f181df0062370c69e85271b2a0c5c2d485cf0ba2147c012824b0dfe269c6d2871305361d5c12c8dbb10e61cfc02f80eb05020d3407689f301ba3562389c24b1b4a1bfc37b89cf05464c746e045a99b2a0c5c0f081e311a616a42d58dbd1b72147c012824b0dee36942a0858b0b12348417982a1139d149e69e8dc30932128c1a3868b03c2077433f81e30492460401285d11b7216ac4f880a713110b260f081e30e2500c6018849909460d1c16481e103c6149c18983151a720924012831503c607841898d39230219fc34585d11a76128c24f913906ee34cc4bd834f0ef628024bdcd3b0946126424f867f06ee34cc1a78809141d1c4e13782490dea0092293c49909460d1c16480310a4e19fc34585d122721c4a469c1e103c627bc4f880248e27128c0f0849f03c6077c1bb946511a600944f989a70e2627ba469c1df13ea27c44d4871381ba357c2d58d328b4f169c15a82a91b25169e6cf829d1b61149e0f181e10a3e009438286ff093e44e4a2987a2806312642518347059207840f18d4b1b66169c01282490dee1bfc6d08311053a273c2938ddb0eae378c4698713110221d4018875b1be9234e1248d4b0932128c1a3868b0cfe234c4f785cf0b12162c17948d383ba02a44bb4757a2e616042bf82f28a4f12642518347049236846a5831103ba25dc345867f0a4e))) (q (q (ReplayFast.packedGroup 6 0x154602882591bde159488089391bb215d46f489890012169a028c0510aa237022d3c0f911a515460878d9083a717148f6405184b201d46f781dd03c6014429085510b4e009c017802d005634e469681d3018a1cc419f90148b4f154402882590b4e175c2ee86510bae148469c8757008a20b22eec25900a215442d385d70a42177469c80451195177612c80510aa2169c2eb8def03c2078c46591810e6240546f58dbd1b5a1c442ee48cba27220b66dc873f81f2357a398c725122d175e6f78d2d001247b22d3c55100a209646f785a7001201b44c4873e8b4f169c02885d70ca337bc251849f1a4e19422ebc5a70e1e175c6df4713931237ba2ebd13901f2355c2eb85dd80aa249a2d3c0510a4209640398d390082177407c85a71351177603991391ab203dc6bd45a78e26148469c804300e61c3c16480f90bae1774398891f124244b443a842d0b4e01fc89c8d188e2701cc3ab87128e7f36f4399c0f91ac51c4e6b280f91b7d177e6b680f91a99177694c85d78d161a1433f86891bb5169e389813904b515462a880090226154e07d916c8aa3154412c85531bde07740f18113017a177489f85de8aa747b412c455180a2148412c80751bde07740f18027005e00b40158d3903a617142a841d39b3235bc39385a7067e09cc1f382f680a3096403a8def03be175c0e98051004e00bc01687330bde1cfc2e285528e7f07740f180c5067e36642cc91008e6737bc0ee81e31a5a1546062833f1b3901461648def03ba078c0288113017e262405e8733061a0cfc466855120291cce2d189831a59154e2ca8d8280a337bc16480090082154c41685a300a223244c181131a59154e021804100120b24186805110ea241c0878d7680a301440f081df1076234403f80f9021e068c6c387330aa618ec89c81991a9a069c6a8405183c6077c02b805500a21cfa416c1dd0185074e0e98dba8bbf168c2e085c51b7a47046dc45dd859237bc186833f120e36520e9c0571bde07740f18d23059237bc0ee81e303a602fc4c480bd0b4617146de830d067e36e48e08d95119a1546416890683a71ccc68980a50592074c0ee8045008627d46dc8d950bba030c186890710e621ec46788cb0aa2154c295859b0d8217cc99145dd808a36e439982c91bde17046de92e92229175e12c80751bde24746dd8dc500ae175c01385dc8baf37140ee81e3017e26242e285d70b2a33622eec7331a2602941648def03a60774022804313ea36e46ca924f1b7a1704061830d120e21cc43d88cf119615442a985df0bba4c8a48ecdef0d161a1433f868901f2044c697891d1ad637ac68e8988923b1ccc1648def03ba247469691ed0186009c0228043061a36643888978923b1ccc02b80a50592074c0ef802f25321c3c48f891d1192233c29585510aa6168c2ef85dd23da4c8c00491e91a2134be1648def03ba37946ef85c11312350c0618027008637341868d9b253245f44834d2d8b8217146e84d23804e00bc0168db91b2a1714690c33f0189347600491389a2f05a43428d3093071c3c295405b9aaa016c6d149399b8215dc6dc46518ed21d2c3d145db8b7a24d2164cdef0bb60a6c32882c91272260c6e082bb1b29260e16082b31b3d0b2632882c9053609646908d2d0b4e0ad468e493984b2169e02185a68bb737bc32885da8cbf012c6d046518e360a6c342849f24d64b4440c45db9bde0b2414d89830bb61c9c19a945f0ca2197c6978d2c8cbf37b41578dae8ca337bc2ed829b130636840048685093e194449c88188bb7176c1648d2a8bb70b242898d171a460024035865f01de176c6a44d238592144c68b81dd1af2197c07780fb1a9237a468fc3390b82030a68bc2bb1b39260e1648d2b1bda0b0c6e44421884234b468f82ad1a45176e0ee81e30bb5144e4c185131a59197e6b382bb1aa91086210865e936303dc0818d329307260c6d882a11b3d260e15782bb1b25197e6e582af1b4d144e68f82a31a39108616182ab1b610b2614d81df0842197c9da82c90a26092c0328df522ca2da23afc18b0395144e3a3875e8593197c4c1829b059245bc28989b10ec6345a32fc98305360b248b784210a261a1433f865f1362345c2c786df1a7e0a7c80a8dc7010244e407f8d549a7f19fc34286df1b5a371c040913901fe355a32fc4211a7e197a6bcc1e303be0d940714d3f893e1264289850e8cbf019412581e103ba078c0ef91f10cbe021401249838a26078c0ef898321c235724c1c4210a260b240ee81e301e234fc01c85db867202f2164c4210a260b2403085db1b6e03f46ae45db8592019403080090842176c12c80ff01fa25ce4c48dbc8bb7355c1528d588b4f1c9c19f826e859300c401c829b0592108424f85130932142c0f081e312e6009412585a70bb6023a4b9c421093e144c24c850b0cbf07740ef89728bb707840ee86850cfe078c0ef858f0dbe27c43b080251306270a210c65f0bb635e43a384210bb635e40328513053635ec01882c923b5176e2898d7f05360a9414f85da9a2f367c14f8db0936326c415c82ad1b2526c66cb82a31b4d197e289829b1afe364415c82bf0bb735dc8b78d7a8a270a6c342868903be37840e185130bb6092c3288df50cb2197c4d8856116d24ed46c649b1849607840ee81e303be02144f4802524d211946c68973930626c411989729307) (ReplayFast.packedGroup 6 0x1ac40a54d79815635d62f993e291771dec45d4d71860a1dca6b7c41b042935b6361820a9ad703248724d6781a635960b882049ac71e7c3b94d6181aa082a6afc4eb0949357602192f69ab3035c1ae4d11898e34426abc1790d8608226aac6a328713546250834887bb0f741a4431d84a20c7245dc0ab063d223645d888c9a9b223c45e4d49898e43326a3c25f05f1350e18083429a7f02aca224d3d89be46da19bc06b066d274e4e889d29a7312dca2d479980161e62699c6bb220934c627694049a5f17c4a244d2d84625142694c6c328c1349e26693b09a4b12cc9ce4d23898a4eba690c12b258d048e0ec8122875f091c1d747a58ff21e9204bc1db012d2096123882485130e5414449b1896e26c243dc4bb10f5347601b931e9a33017c9ac4d1789864fc2689c06326b5344635893929537139486a4a97a3be1f8c3f5908092030774480421783be085a507c4c103f50cfe393833e8e630f84398470f8e521c3a500c04b25f11586261931a80e701cc2b049f58096489a4f8c4e7234e4a9c40a49d38da2031c9a690ef0e921f7a4e8c4e512310a2627887a1051244c24e7d3f5063126c6350945c93531a84888945c93131b2c3704983926a44041a0497b83fa513c060414ba19a07f404c814a92f31a6c09b84bb03d925ce143921c92731b2491b492789560e3c28249218d3a50e22e1c6a10b85247e1b980c6923b13742228171040a21b44358895115643d2483d1a30411234e105935d0239234636181730411233e274936c9197060c27584249153128424a825f068522161bc837d01324e9a43fc4c527360fc243dc6a303dd20fe3c785148b8702a40f743fd8916135428283fd06ad16e62798210869701941a5433f80860cfc139440d8b72170c346440b881a1214205473f8d8a45ac103448d891e123444f44818906120444f47338d821834a1e86408e63049c99c471380aa22a2387c04925b1197601b87190a591946328865d05820abc795465d9e6e0a9c79746519c22384c1548e1a8bbf384414e8e0e8bbb3c8c79582a11c2517667a787ed1e99175e391865c8b4f26c469b80ef1aa514ae8ea828081db1d0c40c4029805203b469541d388de0bba076c5d70062077c8f485d700621c4c6f7873f0b4e15948f685c50a56078c0ee80bd061a168c4c482c90bba074c07645d78b4e15943898def00ce019403082590bae47b439f85c50ca23c922d3c2590e2637bc0ee81e3131202f439f9101061a169c4f4804f00ce019403080631e4a19445b487410e86177c2ec8d748ca3078c0ee80bd061a47b42d18def0e7e0b2429581d30e1d169e6f7871303c6440439f898903c21a1433f87330b4e023c04686510a4234e401282f108de1b7c3988d8c8ca347b46f781e303ba02f418685a30e7e0b245b4852b0ca2367c6ec81d38e32074a2d3c71323da37bc0f181dd017a1e1c186873f1312013c033806500c22da42d385df0a551cce6f7871323da078c0ee80bd0f1a1d6a398c9f10ec11c4e004803900611c3e6e68dd11b5222146af465183ba078c05f85a3017a0c34328870f03a644e40764651a27217720e9c03703a514ae6ca8db9006e14aa2efc2c90ca237bc0ee81e3017a0cfc2ef46518d161a1433f86891b6a37746f58de5262635aa2efc0ed0bba016c43980eb249a273c0808d568bbb37440808d5e81db40540808d5480b700dc38c91ca80a307840f189d113a60092014cdef005201442b285df0bba440412c405184b2016c0768def022603e44c48d6300da44e2014c05b00521c4c12c4029805203b402881131bbd169e251849f2385014602891390e6603b2028c0ed00da1cca014c6510052351c6f7805100b619442d3802d01da1cc46f7805b0e7f07740f1833f0179169e016802f03ba078c2d38dab1b321704690465180b637bc12c89890ca20964076873f0e66077c416c06b23d11cfe251849f03be0de407487328ca309640768def00a21c6c3b486510f221e4c2e0833f0e6237bc2e087410ed21e8c1a6873f06e61cce08987328e7f37bc2e085a300ae0b240898dad1a5a4d6443f931e8e63044c80a46519bde096402d81dd03c602fc3c780bc8aa700648f040ed9bde03b42a9452b859237bc0ee81e3017e02f42d1830d067e365438c81d38a5644fc8e540ed8bbe03b403a859304b237bc02d81d28bbf37bc02d85d7931209622a9c05b01da36ec2a9897a8b4f162450045538aca15ac2b78a0e81db03b40368d5900b637bc0778d3d01f625ca02dc05b1b7d03b60288def01da154c6de405b801200c40218045004e014416484a3093e169c32887470bae1cc4416837d052a0b5c465805710f6177c0d9873f00fe20fc41c88cf00b5177e00480310082177a43dc0f91ab920fe2a881b3107e21ea465c0f91ac120b6004803103be47a211bc23704562a5a3abc21f15351cc60048031008a35c22ebc0510ca21d1c00480311bde1c6c3b485d68ca31cc400480311bde014438d8651001236cc07c8d568e6300240288def04ea1cc46d980f91ac91cc600480310e3619463b487410baf175c3b4800f0022126433f8d168bbb17742b585751bbd17766e6856f1ba1175e3c880b90f25169e028800922f2044c6f345518e324c42076c7450e36160c3ad405180ea37bc12c80510aca440449c85510ae215dc6948dcd0e26002469280ed0e7d)) (q (ReplayFast.packedGroup 6 0x1a4a3a548395f6318c656948180ee09dc717547f84ee32b2a3ec84910ad51ee03b84411c6551e63ae892f0e86204aa3bc87b21a2045aa39d473056e0aac7cd54739c5e0a7c716545da8ba51ca1d9c3b3094951d69309202a8e751bc1d1547185723e6aa37d3230736333aa36c79b102d51ae031819ca8d31114571546780720d02a32c4c50a2121fe134887ea83b4f1ca0e8812a8c723bc429546186fa0ddc3a6945f80ca49a2a2ec4c50a1d516e1cd90daa8a33b8c73380ef1e69512e00980be85330be4178806505310a2e1458426a893115c7db4df589e237d25f5c07717d5328662682771941511627790fea87b02d41a0543782d60862a02c171081150060b58214a7ff01e40de5153a83a454c148806f0cb5319640e8c6488a74ffc229843d17ad4ffe56d843b156d246e36884f312354fd61d9812507dd32be21e8caea6234c4465750f58da2031c9a6821521ca1e6c3e8816b019243d29f1c0c725761e6c064835ca7a7115c57e53b1895a12ac59453af9aea33fa3c0c0e9175a368a3bfd11103d11ba63c086e90efd4c9e9938b6288ff11fc28253a7830a072a9cec7a1232537d63d0879f1be90c7618e814f28524c8a98dc2891fc14be62f98cfe880b0354889436ba1ba034c202866f04150c7640e92f92636343c230939d076213241b5831d177233fc4348556a73b13241b8883f0cfe35fc40484ff1af61dd419c839527370b2469b8b1d01522f9a1b5c4e903be060c46584a506d616e298dd2f926464c6c23083b1099234c49cd8c63063a342c5dc88691ad94e6e27681df2727031c9a684a50ee2375298dd2f926462d8c23083b11a62132441f916f095a4c6c6318d0b177233dc6b6931da4be170a98dc4ad09da132423083b103be060c46580c7269a1b4488f84a50b7209d43a8879b0ee20bec8dc935b04be348c34783ef288e04c450381ed09ae470c1ac52f9903a4c6c687931d16c611b48dd8d9108624be29add10b02d14be62568cad25f24c7a98ecb63103a4c6c68784c9107e11b46c88431264d4c6e98d881d263a343c9ad8b62a6db1e843cf8168a6b712b46cd8cad063a13544d3535984ca0fba99cc4f10f420de46a6c75110310c76444885d0992366c6158b63263e029c6a687c302ae0c7298ed31d26464ce46c88d4315164c6c14487850f1613c46bf8df4a6734c6c5b184c5264620fc993c4ad195a33dc26a91110b854c8e40e8d0ea63b4c7440e916f1b86343c5b184ad2646217445f931b0a094c8e8dd931f985624846834d4d8d661abc6a6431d90160fd43ba831ca63b2d8c262916f1b862074687883f263612b428288bf10ba170c67b531b887e32b298ac0d51d4d4c4e0a983ee9ab3141449384ad165135362568b5b0b86248460d4d01985a34046a689269a0331946168d0105fa3562988cbf904ee3192983c67b0cad308603080690391155e26c8d9c82870c1c25241418312155c32d4001828600040a0486796f6219c6104fb1849e3ec297cc4d522214bde6bd8370a5630c14252440583ae43744478405116906060c092b0a5d3018404752e7985635545b14de58176379296dcb0d01a62cb296cc4f301924aea889d11310d94b1e95c85490ce2192295cc5f70a92179289cc0e91e211e760e881cb00c6023a3bcc4df04151cee0f083b321fd17560709138875b099c0a983f487570bc403282f886af035465e409781ae136c17e838709721fdc0ea86a3014e24a46aa885b10c2223c45a884911160d5c1ae83ab075a045c18f83190e7609e43ce85d50ef200b404b93dc9adb034c26f8d6ca54f222c430529981d22eb4789524f819216e291bd1e12801489e59685c31899487613391eea3c3439404c8db6a3bf1b4487751dba1ca027c6db51d58f8a0fca8e1c88f10b547060a48159004946de01181989ac3115c21f8ada98432dec6b08c20a347115422b8ab6a3031a7c3bd8d78a2fb007c072517989ae13645c1491b923601ac95d516f8716318a8b6c6ef250945960ba81b88947128424b84a31949456e250849707e144e606f8024a25b16642de85968f5f0ed43d7511587e20fcc023826e9fc32a1c545870a9f630ecc0124df5898a43fc88f83b50e1537ae8d884df27f110161ab8405040937a646d8d751979379635a81fe9b071f6c6c14de1829200926efc391071e2efa6eecfe1202a0a8c7d84ddb9e1e3c341518f18994b447c96d84a4972b329406a8b949bb3136426a8b949ba30e2c1c78bfc9b9b329406b8c3a9b87135c6e14d6189b235826e5c06b24d137260fe90cd008248326e3cc4317be0e247888bdf18863264a048dc584ee0e247d54da39e1a3c6415d82a31c1a368c7874dc389aa30ea6e0c1071d8936fe00f80e69b7b13c48ad4cef876a12925adcb5b0b8633ba6ddc6f30dde1f7a6a8cd5107ed36e60748db89b2f13146cb4db99e222eb65d68c5501aa2e0a5d6c0d301ae2eb26dbc21521ca01a40734db5811616526d9d0df0a090f5e26283d7262936c600d819c9b5f0e441c58bc49b5b20746674daba1d6096a6d4c7ab0e15369e2e086069b4b38c47d58da380ca0a426d0c48b06b1367e04f830a9b3b0354362820a9b370e3c6154d99a69a37540634d97868636561eb84a49a8713141c1838b1b22318c12f8d4290331b4427988189b271e843854d9187222fda6c3c3d70691360e3eb870a8297) (ReplayFast.packedGroup 6 0x2d94264929f2376201440387750d664a9c615539b81863b3a953c4b7014e0e1c17e939b185b4a9c18f4b65a77e30b45b254a79b3a31529eec43d0a0909e613d827927b9528e0348196a93f116403b81bca9271d1c8b041b7888201dc0db547b89ca502a94fc293277e4a7c5a1831d1ba2512654f845707423eda5b2cb43103a2d9294fd3bf052630b426487c30f7a1f041d09449014e4f64667916f1f6e35ec7628d61018613b494f946da5c61452a24c2930742303c18e916f28922b02616d3bf052651b41d08c631c863edca3d8f11185a029c7629225008200e47ab8e3103662beaa40c009244930b6607881d185951ee06492bd175931966328c42a8db0c74a25cdad19a14f7e2228b3ca78f11640dd53bf897a4fc29d7c4df21ba223c105835d0d7251b29cdc4b712422d6a98dc7d30c1a05e432151399aaa216c86e8d6d1a15390e1c38c2a927b219449e4dc5814e51da6a1ce571c860ae472e4b7b96f6029c5864bbf91160c623c0c781070e0e245df4781978a0e345fe4293a78e1e04149943495df06f456443ab81620ce41d5802485274f1c262829304be2bbc98d837095df4f1c3c08aef1b8a350c9cd496588ae25926a1d139278e1e0435b81dd05261314276911f1a86259488584570da24a629cdcdc522de44e49e387811ac2349c7db4de98da2442a6a1c3b1098a0a2c27692b081db1d040764be78be6035c08d4aef87d650a23c0cb63278e46ec9e38be727361dd41498395098a0c0412f8341014a1e046a1911922722bbc43088db19ee1a849d74be7a78e46ec3c093c722de12b46a1911922720a4c577885d117e512c69183b127bd1e069e3939b0eea350c88c8781227232dc35080a91bd2526c8dd8be69bd337a4430539ba78e4e6c6a1d3c7277e350c149931b8f0a1f043de931aa77f4f1c6a1878f0f8644e43c08ccf22de4efaa25c45f27bd350e9e3829304be13141b8883f1a850a2e27683b10f82511c6c1828a9a8737149e387c32272350c9df53df9ac2370c28253bf98c62bec5b184d708ae12b48888aeea73713144024ff18fa627c630683db8d86241a1b8c301072a0d0a149c781278e0a4c4f88ff107b61dd43c7833907464e6c1b893d908f13fc6262942907d64f7a5f3cae31fe22d0a1edcbe705264f1c2628805098a0f6c27890ff0cfe2022965d373037927ce34e89f297cf1e041d189f095df12b4577869d16b527c65f3913905261e044f8877500524b2a6c8cd91199d27c65f3830122720a4c3c093c713e213a423c5327a8520faca1a51a3a58a00e4a25500595c640145a14be78f022f9c7de500587d61f0c7ab8ff1826e330a6e3cc432926371a722ce45200a4efc7344e459c8a0abc15d8ff085274f1c262883f0526468c89c93c70f022fbc6e28d7f06e20e0c27890ff264e1314a1483e127bd2bbe2568b5b03da170c09b8aeea7bf1adc89b833910154f6618e8ccea5ef137446951a38f020e8c149445388a6527c5ef4daf8d3a12b44f9c13703d90af61518fac85271e041498daf227227cc9ec837125ee35fc68d82bd23462f7a9ecc2931b5e44e44f9878127b2114c6c88fb6a7b32f7c571947b193127ce18089f300c201941bb5139863a37163c08cce9b5f13c4149450b830e4f7a149c78117ce0a4c2858fb7063a468a6cbc4a107be0d0a6b3d34d018e1b443a4935a85271e045f38fb705262fbe8d18bdf08b22b8a149c78117ce3edc14984eb063a310c5cd80d322710a4e149831d08a50a4e5f38bdf188632641498dc497cf36bc5ef838918851e065038780945b341c57d8b63088a1a740de937303d5281e23493d88f034e343c049f1898a365c1a1867f07d2202a3c0c781178a528c22e8bd709b611ac55b8431278e13148dd883f17de2f9c34c89f10706141c6938b1d026e02a40f5885b21ba223c4538d6721ea2dd24f8c4c523f51e06a51845d294e141ca0e93c72946529ca4e850708ba11ac26287810eea0ca416484a5223e0ed41ed88070cf227c40088019140d1e06a51846b08ba529c2838781278e52742628805281e1ef41ed86790cfe4ac440a911f0e921c2c2a98011140f281c5168965011652023c0d4a3294e141c9e3949d28f211748d380c70d0a0f5c3c054a1a9422bea722ce4505463952a53c4e7229a4f1aa52c137220d50f626282672879519e262826728cd528e68b93c6a9432d8c09b8d06a93f110c22c8ada83271b3c0c98218a93b13143e0878b1009526e05481eaa9330e2463154978976170aa4ac2bd05820a9c816548ba91621aa9e3d3c709ce5222a49c0d7197943f625d90fca9231b34a1853c7a6464f1c66749f3898a4b144f9546581aa51da9e3d3c7072e5192a47c5691d0d27ce4f9808aa91b0ec4212548b90aa06ea9e3d3c729134c8c667493d927a20029e3d3c728c9521e10a806921c905662628159016a07da6d2c1711b49041e7098eab020e3ccaa41ce131bfe03d4732546f87122fda9fad3f500c6065a784c92f01da1d726d2c4451e110a4e13a82931b4a1d1c1618fbea8bb00e4046450b898a142c66753c7a8ba51bc16783a3059e106422e93c7102551bea2e946f08be11741d1546fa8de2fdca2e8d0f074611aca438bad29122454a4154899aa60f5c6ed94790e361c7478d87ff1e39245603080e300162452a43c4c503be1b449a680c707ae521610a90e50e92)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5a067c39d000e219c516831d05262fac26483b109d21f0c22986b30a2a201c3c18b4f1afe34dc067896508ae25841454b4f97d6132422986b3100e14543c18b4f073a001c43383b112e60c74274911f094a0d8414592bd236a00648db4b4f85260e740038867145a366c27483b1063a2fac26487c304b23b1488f925d169e033c3598fb70992201c4b2828a945b0e6486c4867863a0a4c57e92c317dd114e5f584c9073a001c274829307621f0c229431d85260e745f584c9000e0ec427487c310ce44cc4b99313063a061c0be8a451482033c0128d370285219e149839d17d6132400383b109d21f0c9af829315fa0e9418e80cf1d891f0e38980bd1af6078c5b24713808601041f742db89924c9c2874007873a2fac16d94b5000d0b6e1ce800709de2fac26481df223e0b6c94c845385260f865a7817685b70e7400384ef17d613240ef911f05264a64061400785262fac0039137077a0e741a693d9145a35846cd82db16f6033c26c8d59117a43746ce83e10526219a1f0c0a716a90b6e7638ec508f20b6c16782e905ce0a6c7608ec31d9a1c4c6fc41778c0e4be476440cf981e029c5a14007873a2fac51687c327b2358427882931b3650a40ee845309924c9c9f494351f6e1f041f0925d094a1e541b085a30b8217147898fc7295a3f145ca85651772145c06580cf01f638cc16e93f51f3e3e0412080371a3a05dc00351118c0e4be47e347c397d6132414980c30d66201c1498a2d27b235845f587c31b36333c5b1931f276237648884453a7b228b4149946d08f2114a516d453258628b4149839d17d611a489b84c9100e201433c86b3169e3b443f6943125a23b32516c29317d6514c89b8a2ca8a72fac961932705262fac26480c30d66201c5f58293145b4f6496184690f8628b29ecd45327b12d960a18b649b271e7c6c954b78c0e4be482554b583ba132427794b3a23e4a9a0dbc1b7195928b66158cad16c6029c51654b18012058288ac4c9222a202a69dcf451dea03bc7474b659a762d92416c37d105a0de297cd2f919ed52be0098009018152b66719076945b2d8c9ac8d07145a04dc57d5481803e004405e4d7b9af602f40f184a4a62709949895477a90247a21a5c03906952faea448beb073a12f4a34d2bd09de51a42884ce399c633faa34c369018d35866b0947697d7343c5f5948897df0e945f78fb697d70e745f5944b89d24f7e25e8dab88ba143a5f5cbeb1b591c4e3898711005a36aa5f5ccad17d60a4ca56846915fa11ac25e81b697d752b45dc846908d60a4c57e93df289603545f5445388a60e947db4d619ac251a2a56d2c31b5951de6b08c98a5870e7425e92c2836f2bec9ac81b6a8a70e74271940aa8970a4c5dc947718552fae5f58af2a6b34d6457d41b797ee2ee467f84dd02e2371c36280d510d64bdca2588550be602940db945319ed52ae38d947883230644973547796c6029ca3b948381aa33fa6cdcd9b199d51b66ef933fa67e303aa29c6b5026207faa25c11726ba0812a24c7010df21f7aa1bc85510d54f7e57d8c2b16c6029ca3b935980ee2fda671c5f719c54cfe1c68bdea5c750c440986cd0ea31d443ef5259849a092c1bc500581ca514a0c8c85b19fe43746e3418d832206340124fb98f0201bc1bb4dc789ba36726e1d3df153d35ee2508307017a01049ac4afd97ee2bbe1c68c2a8f030df41bb874d8e9a49a21cecafd28924c9ca2484c905262bf43c08dc308ba117c1ce8d7b08c20ec427684a51b8e3b145a786b315de202c3c18d9f06163c44005801301de022c7184aef85262bf43c08dc308ba117c1ce944908c210c43e1900515de4ec426b92590a09371e1498afd0f02370c22e845f073a512426483b11af613b4252946d0185370e14994491f7244dc57e8781286e0e847628b4f0d661324403943705260e8457e87811b8e51247dc913708621f0c8028dc31ab2496645f885d263e2d8a7dcc29315fa1e04a1b83a11af651242648fb90d6e50a41f583d910164b8c25284f31b713ee657e94371b8e0a4ca24847905360e843c080c3267e38c435985a309920ef428a88070b8a17041f48fb91f763e7401787190aea496412d533f85262bf4a1b83a10f024cfaa24d437291145fe356917ea86f12f4273829315fa11a41cf8510a72738f471782a31c594e1e00480e6a67f00e491292bd1b714cb627392629837030c7628b4f969e2ca40548c1a9dc3027c9964dc795fa0a4c18e846d073a371a3c0c78108d23742083d483020e03bc07d8ee0a54f1adc0ee93e91ace1da406352998d6614543c18d66969f029c5a74bfd819250da577cb2d17fa2b245e28c5b00ee04dc490937315dd37863e993869a0321ac480c85503711e6668884c703ba1ad497789010f3237846a44caf8f6204c48834b65a7a64cfc1f74afda8920a4c1d08afd16ca50d49f48dd1098e077489b92e3199e0c74a148fb707c24b346b04afda8924a9c18e82931ba22d9494c80c70f364e4c40e8dc315fa32bc680539383ba131c27983b127254f4e1f7872b07e54a66953831d253220749e952a7a892512a6afc3b11abd37466e892a7188552a63f48f3ea8932d9426393f0a7f346d461d511587e21c9c88a53bf8f364fe294fd2e309492d96149929f16522cb41c38b6516860c74a244b659a2e2d92953c38b070e303a94fc29318c6) (ReplayFast.packedGroup 6 0x1442015c02b1855014e0b981b880572fdc5b180a7078605dc0158d9b1d8a51dc5dc94831e2100ae0bb8059014e0f0c0d9834d000e366c9a687d104fa068c6678cad09aa071c21892bd124e032446188490236045c67185651922029c25b84d5124e22fc42e81e9005622f445383a910ce23840998407048a0bfc029807f107620e441380eb0dd60a020e3c007038e324213ec4751ac23eda0e3c4331f6d05de02c83c30f4a333c6ec8cad165210cc49388bd21ba2d9209dc4331959016602c80c3014e05da04bc6071d9101660038c91012e06cc1e1813b04fa029c25b8d9b1afa3b1402c890128ee333c46784d905f6071a13ec6b3000e324427480071b3609f423386d111264d3213ec1df050e3edc06588cb0da2031c9a6824f092a442c9b6413b800e32443d28383014e12dc1e180590896333a065c44b08a22b8a02cd1b503660a1c1fd834d012e001c4af84671f5a3b1c1218a9f1eb204cc09d94771e26016413e88811772032c06a8a6d104d0d5e1ab8b9a953f520435984e90082489405e801b003a0c1c0b383810f421e7c8d78807100612543c48d83084d257e4af81e9026a2bea4afc85b10ba437445f895f1ab213645dc495f97362b8c6648cbd120f0354694490188962e6a3d2c1b30cdf031c1b492bc87c31a846ba43c3812e06cc5fb84e309864fb2091c13302450f0688f929886d7138c9f641b398560f84003895f0366310c5c18c3309b231546ce90dd06d50efe86e94a6838f029c0ea83c08367257c6e883e1000e0bf40d98b0d166e4b6c5a184df0962071c1b5c8bd0785071e26f836b275e13b459e41b387c2257c17e8dd1000e12dc05387a501a6137c1df8c710cde211442d88bd022e50e40f4892700ea19843318131036610c421f87e915a631a40e391b502d6241c646466f89be034c003836b275e13b463443bf89be034c05384b703aa0bf448088670f3621a445f820b0d7219843378817287213b442d83bf06d6141464c47a585fa37440038b8b173645e43d243c38896249a1e0c3c3117e249c1df83c0932313849ed495f9322257c5b149919c86318a4afc0071922257c6314963827a1edc1e8495f87c2257c26f8bb892bf2eb417e8867120221a43cd8bb9234e1ae410543e187c230aa480c2fd10ce4d423d2c867117e12dc44843e187c2374400383a109e61b443d28b1d166e2cb45a182fd09ae112c4938fb7117a4af444788a701920d743cd88190fa2224c2338b3d28022382449cd6f08e91e960038c910f4a318a448c44b0a09219e053885d0786199ca1c47a587c237443d243c1814e12dc0ea943903d2199c1e047a58f4a135c66747a5818e1e6c17e80a70f4a50e433383c311224b641ae47a585fa13cc42d888f27c50f061e383c125c20c621dfc4b1077d0f8604b84c303be139488f929901860f823bbc6af0f950f0e25b81d510ba222442081e903230f0c18c40979a1e2d8c61580970322355442d90dd177213646b44191812e1ddc5dc819119591dde04b8bf7199e118c8da877704f2318a3bbd1391771025e04b94888ceb240442f466989aa249a1eac36f1dc1025e04b8d0e877f216c43088b511160efa04bcbf7012e2d8c6158a9f04f2355442f88a310aa216c44784b918c60e1c17e8b290f6a1b4406390ef0f362bec228813507a206e4242816b249e0d721dfc48b077e0c620edc0412449025e5fb8c2b03b6001c43381db012e139436880c7269a07668678dd4812f076c0ec8adb167a114404b41d983b60f545968991132a370c0ec43d58872025a13cc3990125076e1cc8a9f012507663da8b55070e035c26d83a905fa12e43fb80c7269a1e6c3e8835d1122224c4508937108222ac1e786750cd207640ed840704aa095c3d288010eee09e204bcac1018e1e6c6aa885f1146216c44780a709721ed418e83d5026a2b6c4af89631592025c57943d587a20f54245848507520c4c61d8dcd06b92a7e54f8b29800e324254fc43108de118c5608b291d862a7a594c43108de118c5608dc515f52b060038b291816301456084b316f604d41d487b50f853b0e5b18dc59aaa217c45184b9026a1ed41e883a9195935fe39082709af73554430888b10b6437405384bb0632121c5dc8d699b3a33fa1afc38d1b890d6e1af848706b5355e38e875d0df61f1a649c7210689303e5d680e91e612fae5f588e096f71a8c5bd4bef8e8e372a5f5d4570a09219e4338c68972b12cc34e813d03d92dee6928d5515812d965dc8dc719fd2d3e26e8d56945b1bbc3e34a1b82560eea4b0c4b512c235524b2c04b25f9258609a885f11460f3249ec1790d8610249e5820890cf001c6498a1b143a2cdc4338c329277004c1854867980a025c64048338e3a1f1a21dc43b18d2111c64c443b886a10ec63847c3a2760f42229c93b106634921cec00d002a022a18ec6a3097624f443d4293868e0d0c021930c8517161432b4149a8de52645e240cf803a003c05f400797d6033c993829317d61324067839d000e13a41d881dd094a0c1c92e911f051625cc143842728520524a2786b7099250d46b48a8b02d200943a1806305e90a2e1498beb019e0e74003942d051651b45f742bd857a3f2a145c4e905b5033e0038beb0526033c22e846108be366c1d2831d0d6613241458806863b001c067845f052611741d28d9b18350a2e8dd83eb2942)) (q (ReplayFast.packedGroup 6 0xe5c273802b053636b414b8da910262eb407484191b4536a6015829b052e25841cb84e7283a36b46e68dd128f21d0c37986f10fbe1b346ec45d1803600540714415a21636a4346429792c200ac5948dad072e12fc273829b08ca105440a88130d0a2eb40748dc51c1a0a5c6ed8419a8f21d04942441592c200ac5948dad072e139c14d84191b9a3744a3c871f1bba1c6c33c86830d0a10545d685d11c87181c97c8f149bbb00ac4b08397165236b414d84191b9a374427394790de237666ea91a69ba32eb46ed4dcd92c20e5c6d680e89b8b01dc57d4dad872e12fc273934d018e1b44a424d4ba81e201433c86af0e56482440a4b298056001c4b08b2929123244203844f2221154e2a9801f01c535166a2872b1a95368630392f91bb92ca64b08afd897e4fc24b0cb2915fa25826bec5d51ba9347e17882ef01121d6a63ec3c9078e3daa60dc66f07412efe2798dcb25752586594802b05360e940038d9b12c2306c3598c9118fa3e749ba912b10050f060ef83c096532efc8e784e712c2130c594851096c7139c26194790e3a1c6c4024b2998562584261800700560a6c62f8b2904a6347c76080a716c5347e4b084c3000e00ac14d8c5f177e030ca3b85151a3e3c925dfc4e712c2130c0ef934d018e1b4468b92bd0a2208545df83d515de12945968d0f8256273a5dfcd7d177d25864b0948898cb2f7c1198b1c84a30944667426588da099404182ee95fb333c1198b62939f1eb41dd496192c2139ca058c911a1e31944e791cf15fa139c4b0940b018e1b4495e8aef042a46e404981c313a61bcca3c826d1c8a2fda632cc65185535ee3038ef698cb273c4b0846f01260e641c184b50fee2d8c8e78c6303aa031c36892bd05fa1e6c87780c9269e32b249ec4dd12792bbe337839e939f00ac577829b000e343c5b18c91185632044e78093073e19bc6bd49cf886200ac577829b000e343c5b18c911856319464084bb014e218442f87b51116228c4e749619b4213d441489609b43333c6d08aab12c300ac0038afb192211344b04da1a336139c3688215269a00ac14d8dad28d219bc6d080929b8700341354dad80560a6c27386d1042a4d341cf80930a22368620d92b49afb104c20d84a506de16e25dfc4130836129477085b892c300ac577829b1a1e2d8c57d8c911856319464084bb12c2029c430848b177d35be259869d26fd2e6e13b84431b424eaa5a1c83f073d02de35a814d016d2c365a18233044e2c325a1cb43043a2e6a59ecab7045a2c72596c46927f52b26596822d15912b6e59e822d15b5359e0c48061039d35662658de49993349c5c14cbd83fe4cdc1a04cb785463a4264cc0d311a532365968277167932065fb8c7d84a630aa632d2e71a1d317e9ba912b100913ee27a84fa84a3112c64841f9899602ec6f28341026209441e640b7816e07e262dc339074104ee09d8c90989b52bca2e4c338bf6047a605c139220d2fae43588ab16c92e2e434884185fa12c44204b838982481a5b2c3a9086e5012571cd2707412b4e2378092951b133c1e2483fa7d250d426781dd09ca485489b94290a22118c398839907364a7a1e2c4e108c6143a18dc88910820f1418d402b80562fda375c60725f23eea27dc0cb08ae2b4a1dfc7a91b2500ae1df802b15c61bac6d68a8d072a52245dc84cd107e136430392f91f7613ec5b18cff19ee2d6e98e8d9c96ab007400b9004951b001c6388b4319a22e6c65e835709661334362883f196e170c42d90dd124a371c1228c990f3620ea375c3bf00562b8c00386ea918b077c1ca84f106022312375c0c70f3e4d340ef828909e20c04a4484cd094a1eb4375878b1fc1257e88f84cd1519224626684a490731334a4443bf877e00ac2668b5a8d5b10cc5f543c38d5a17445aa85ce877f2d8c1e18839170622445b29179095a00ac41f83be91232d941e18b8b15c622421dfc3bf244d20e65c58b65078620e2448cc6510730e2c6dc43c396ca12b4015800718160f0c619883918fa0e2c4af43c3895a4c8c1e1922710be23c462686a108962bcc3578c5b027a1edc0e3910707524fe462f43c3a6462bcc35783c3095a135c1c5885d117e2242634c3410ed21c9c3c841c78966071c5ca4c558c0e3c52621c0d31aa530ee00e801701c52e2e5b18b5b00560e0c5718007171630cc63884ad107e20e463e895f92be170a5c5cb5b00562e2c5b24c0b805620fc5ad4b8b98c6135c5c54c058f0a1e2c6c14af389e6077c88f8af310112e2e25983830896141445f885d0b8620fc67b4b7b803600540734b6595c6333a5adcae329112d562988608918b12943e183012672031c9a6879f0f5a1c2c1dd88c504c6006c00680bf06811b9e25f86e6966f1edc8834af38f0a359a571cbf723fe00aa560c7490f4e1e8c37887c6953f136c9c2495f90c221245f38c80920344ec69248e1a23e12941a187c30f5a098c38548c3899a1e3c149911891272d9465648678772109a1e7c3a9079d20ee1ca828709d244c241ccb37015231f218ec7b506391f0e383802307751e9600d800d017d1dde00d80be8dd70dc4402880904c61ea43bb4407899a20fa1dfc3bf10b50f0e2598b9516b50bfe124824b05e109f68b78cce848b166c2f985e8838f04f43e141b384c202e41a24177873612fc4c8413389ca449a08dc27506b5045e2728059897e) (ReplayFast.packedGroup 6 0x4ee0ee8960825f05cca454027852e00ac0ee802707062a2c13e8d9b09e22d542658301094a04bc003873b04be4434a1e88a923ee2314416846d1bea1c6c1d5412f804e2a2c13e84f1005607746cd84cb060212941d382971772061c1c18c91025e205440986b90f36333c4af889319fe04ec254886910da0354450883103f2091467b412f84fa13c40ee8d9b09960c0425287c319220a241c18b5517721eb44e7801b024e04bc8e98de51b7a4be4303880d0f3e364c47085a10e461e2c34686b106ae089c67f80d510710d5e1ab8cd119861ee47a54251967a32b20c3c027070600ac0ee84ed019609f46cd84cb05120c0441d84a50f3e0ee4a44943527d21c8c7f040cb89824f6a013c2970056032c5458187178a009c088c14f28525222013c02b03ba0a5c065818704a2133ca1a93e90e4610ac23a8a8b178a068c14d8111069a13c45aa8813077e1294180836d0d5a264c79d8f2b0aca022439e8e1300aa0a04441842d00fe009c01694331e4504465d689930112384c5d68db9226e04446d38f3288eb03a42788b5515c6204a215c02b04a250d49f48723099e2a2c0c3829701962f3c5e24251951652220c3ca8b052e00aca4484cf0d6e061c23a8006830f00ac5459489286a4fa439184ed03ba133c88f86b701960a5c5eb846704a20a1c5f5862d08564adc4338d93030e45f44674beb88ce1c8c3ed87d71a3e1f2c19f815103fd094614b80cb15162f5c2338251181d2f5e8fb8fbc979f1e9c0fd87ca978b47dc6b08007221d2b8e1b784a5077f1f0c1df4a8b819600ac26091fa92c31adc9ad47a989ba2faa065c2970056258426786b70196001c5df8475a1f247da065c02b12c250d49f48723099e07745e280cb08ea13c4409876906c61e8425287a91fc111d6571802a81972f140158961286a4fa439184cf0f4e1f2c69383a1019607ec27884cf03ba11d43ed841324ba3f82065c02b12c2133c0ee8bc5286a4fa439187a70f96349c1d084f1223e07ec06546ada9062ee2065c02b286a4fa439187a70f961f4435b829703ba47dc0659111285244dc3c185bb0c561a343668a8b1b061ab25e2c02b12c250d49f484cf09ce143c1cc839b099e07742319429226e1cc494f4bbf89ce2cb259ecbb919224edc6854b1d8f421f7a4b0c96107325222586c72b0f8d25864b08b0d08de5222586c02b15b652224b0c961052e48145d68f1695df00ac56dc4c127e12b2683b87ef2179291690c8f3e9387118c23483ba8aa730ec2a9870a932f01a40cc49938c12338c7994961852e03a24afcccf044e2ee248ac3ad094917462e894a2918b270c1138a449073435c72146ad95f632446568bb91a160ea421b893c89f7006c1db93548923318ca3f8bf6852f00ac14b8b832912107e27981dd099e52ca14bc29709e600ac0ee841f0996447c9539488883f0a5c60d43ad883e343a065c0cb09f631c217dc4d50d590a5e9a680c70e9213cc368802b03ba130490a92bd290e19bc0c1846915de0f5ca3a4183a69a130490a84f30da2085420d92bd018e077468784a507aa0e6c193926f03ed00ae4b0802b052e20a4586934d018e1b4427992bd042a1d24877891925d605ec17d8419092220e46328d91219e1f7c6be86f328f2060c594847304ce39120c1c02b052e2c34279883912c220a417d8419092231946c886d121de4d34063874912321f7c37994790f4e4af410a817b219e35f41d68183291120e6248802b052e106417d8b0d105213cc368821502f643bc06392bd25d64d344b090cf1afa09946ea88391189232e8e28e0302123992248c02b052e2c3441484f30da24d34063866f03b110664c9823314810bee4cb823314890a5e01591cf0056258425f84e70a1e4e34288838308624d3406386d1257a08543e8879b019205ac20d82970832502c17d441995b62b24207c27706b622b420542fb92c24d3425f84e70a1e1b4410a841b018e077c9c68d0f081d0a5e9a684bf09ce143c368821508364af406480c70f364e34288838307362cf45eb8b1d178a1064a058d1b03aa136c5fc8bcf05f61fdc25d83a9092100ae4b0802b05360a5c48a8d912912101c375418389e6077c3fe895f099a0a6c9a680c7177e060c21d9021209e0a6c15182af2002398c01e8d448307101c26680c7269a0a6c0c188cb0b7212846a5834325a232826a5c4cd1a8a00440218c05068d351698682710e4e2012650ce45068200e48f74bbf8e9213cc3688bbf2372108c10c4c8d80164e1a594c1c30429245614b91fd12c1103e9588dd48787002c00480e4866b1c84a3c429780560a6c003896116520a5c1d18473060213c4a4487fd099a101c30392f91b12257c2528413081e0ee440992390f421e7c40388091a8a4b446d04297800e258427384bf052e0cd46a58961052e0c9419a833316520e5c25f84e700560a6c0038915283a11dc6d1934d102a1a0c5d680e91e1e3c6c7538c8d262202a43ff8ca11e3a0f0c3e44da38536139c0038d1b01d2368c25287ad0776003413886ef0de21f7c6ea92729a37139c0ef927913a524564b08297064a2ca41cb84bf09ce00ac14d800708ca24542528413269a204c5d680e91b8a383401e916d04e124564b08b29072e00ac0ef8dc51a3624546d1cbad1aa510662738815234e1d2425f81df042a27444e991890f5a46f4402429792c2))) (q (q (ReplayFast.packedGroup 6 0x23c3584bb99772424c2b490b6977315b42b3909a8c63008c008851f0a4a18c40b24b7582e205d44de46b18a3e14845dc8e6316e918c631886b102bd39d633c91a69ce7170489b4bb98a3e14842b286fd0dea2ee43ad8e989cc7159472fc6fd0dea1d6a72ec577291d187630e889c9caf13bc10a4e5581524e02726c6c9221500060f381b100012c6e833863d1f191be637786f90f2909fe200835104fd2c4e09c813516352ac65e68b13026e2ac2725c1c328d5391e74c8e4b056a399a721cfa31f7a0acc71d4e199c86386471d80f91e2d386608780fd1c31390e79a8e6701ee3ef271cc633279218d2718c6c90c11384e3548dda873b0e740b24df984761b6a6f2c04726411ba63ff86e89bbb4c94300932e9bb7130c4034dd98626472a6b0c6a51ac10e4e27f83929ba31fb477e42cb80ca00f4165808e8e6b13040fb452b8e6a14aa6e6d39305760abc7cd4dc5826e19d44f94dc38466170a6e0c6cb09ca08526dcc171236610dc6804db1898a43fc95887a29b5b3e7c7d682a11c65097601b825c9b531ffc7294da3984e1dec6784da189be034c35f88d298cb31949404d9b897a2fdc2864d9795e2365656180ad154136466c88e4f1cea0a7c72f4d919b220adc1558ffc9b23402c150902e9b0f0054a584d7d83d635a647486da9ac71a9c9284d61a71218c26afc4c31009354634886bb220e4a8c36d4d4b8d4a438a6a2c4c504be35426a1c4c50942361a696c4ef0da24af410a817b0ba9349e27888129a371d142ad47738f061dca687c0dd22d109b6135826d00121bbc9344d078d864c6a67fc6a1293531c61118c70841b13741064cf389824852671c3091ac533463528988999f12cc6964cc3805a4052442d259110932d625893e0935312dc4d44ca180e2501a577c4c723823ec41fb4aa5954a2bba43fc71d10fd320600d816083df12dc0f74c7189b223423bcc0d30ef103ce08380f901e60404701410d822604346fb4c658026002405e4c1b98364162607d451181e38640828eae98c7458c32a4c2b85760a8481e4447888e306c0898e189837111c7a24bad96ea39fc5d68e98960f2c1c74c82a91cb5303e07980f91c092fe6264880a97ef126c24983f0825304a40b04bc584922f125f5c4c5068648741a34bdf897a478a5ebc09f09492f3e7188fbf055e3eaa571c1df1abd1ab657186ac96eb2dd484d856b21592f16126834297732dd473f8bad8ad23a225bac5710aee422a5a9c6930d2232d259ec775005125ee35b9137013225ea584c71d0e420fc2583c2a70582410a581c13703712a8e2628d96919708d41148b008e7b1324a23880a8dd708ec1148aa282171bac46591c5021604546ff46eb8e7a1baa577d003204a0a847334ae3a92a2b8c15482bf1cad2b8ea4a8e5d054a39ca55ac4c71f620fcc1f8824923812a965528e5b053a392a552c2b3054e3fe22e4c6b50b912a2e0548b02939f0ec4276842493271a5434b869316a50af615e8f9e8eaf2064279929704291c9685190b70ae23a3a11bc2370e4a08dc5528231160d08de11e82368e4b08943ab453d8e4a14f24b0c067007a023a4afc1550411238605580a71611231601e92e8915b0f8c6ca489387624b3241dcdbb114920e6559843f15690b0e41c82c310760a8c15d8d42858720e416182ad1a8520ee72382af1fe520e641c883b053e0adc6a1483ba05a0a847394839a0123fec1558e4c901b203441c82a30576396a41cce4b055e3fe2406d0171d320a8482147c38e521f1239ec73d1d92041471c473d821a044c6fc46eb9f76370471846ad8d5a408481382c31ca91ab63568e69055a398a356c2af0556413a248c6fb0c3111d634a86931975111e07c81011d1d10ee37d86ef0f8910b6216838b07222daa216cb7f07122dc2215c6950d261a4467943c18da647da1dfc3f30f4e0eae9e991d486b71aec31f43579e7e39c40778eea866f004c6d842978e0e1bf43ef427d802a00240b3420d8d8605e410642518e0e1bd43e541f989e60f020e3d43524ca4fa20dbc4310a1d060e33f94190591052635791af100d04463db81c68057060c5c14027804e00ac14b8149000e04448fb4027852e06dc27880270292257c1d18d911b7106de01381491b220a5c01581b706ae094486b827d087607e497c860708e6412a13ec1b700560d5c86b8297004e052412888c523ee0774265911f1b224be430381f904fa0d6ca4486ad286a4fa4a1491371e6652ac6029337038a0704058862d066e39121abc02b036e009c0a48d9103f20d5a1adc02702923644a448407296d0d5e86b86ea83f300ac0db8d2703f109f6227845518e109465ef822716e907e60a49488836f009c0a48297199e2fdc5dc895f192230ac26c8447124e22f486e8d6882930a5c2738149000e502c902414989ce00ac26081490a21061e87b936f03ed05265778431030e139c0138297177233fc06a82510d9a469c40a879b0fa206dc1cb8148836f139c14b8187177233fc06a8aef086200ac2608027070606dc12886cd102a469c6488a0f1a0e1edc0ee81f9223e0e7c640879f0f420d8c09d84a50f92273c6e18f28836f48140db41f981d234d41b091d32416204a0c3c297004e46d4577843108ca48149ac8bb919fe2bec68580d5025f04bc69441498292318c5d68bf7177212446568c9109be0d6c1d488ad2755) (ReplayFast.packedGroup 6 0xb041548e2e852f18f47ec4011867e0042071c8f111b9008e364881080230044529401f89da205a00cc6d1234d004600880e3136e009c9d98a948023007c95e896b003e139c0ef88191932004400c8dbe8023038c25f896b0dfa008c00c80110e0e0e5c8d483010a46129420e83bb24d2443445485c723dd007e071896b0032007c4ef89b70616251401385cb12d614848d384e701c612fc4db80270cf21a14366829723fa143c2098a95094a0ca440445218dfa1c0c38386f50aa625ac2908fdd1e3e17847f7499d88ba46124a2c7d112d609d2291c4e3072e44c2071c9b7004e148c4e484c301c617bc4b584e7018e26722e6c45d1a2d172e11d82351289172625b89f28a47272435b84c101c61c0c37a88091ce61e5228fcd2109490c2e4db8027152a345c232896b146509d6273881281c7038c4e6827481c729cc2e58a730022007c05e830b0d9a09d46da852314e6147c2e487030dea1e4c4b586fd286a038c27183991026032c8bd45cb8a46147c2e589fd0b9939d611889f2939326dc4e44a738e061bd43ca89b712d6272473a940e9497138c8a04a038ada15e473d49b792d646aa2f0c5e1140626da4fec7030dea292c3ca49c9952a009a4cec5110706267453989c913fa03545464a9590362a52731c9c30f0136d637e86f50a420064008851f1b69351e1cd8d4694a7294c0134db58eba36d24e6c5210a3e27326bec3971cc5292e359879292d70cfc013896b149608a44e4496b867e009c52586d1047635f44b54a4b8e061bf43d18a4b06d24af453989c901aa3c5a525c7030dfa1e8c278833f004e208440d8a4b229a2a524e6c9cd0b25294e4108a4a84eb09d452949cd8dfa1bd4290851f139a16424d2c697134939ae4748a289cbf15c473e4e4d93e604dc9654e4b8db6391e46d89129bd322e46974da5899a202264cc1df1bd1269611889a4951b1a5c11a89289467139c8d388130d9a0a5a505c6cd0cad269636d88e9199d20fe0aa86da8617077435a910a84a304d40dc40e39c8e101c128883f134a006400f80e30e060c2c35b84cf03ba008c4e48a331416034c54690fb264e065c6d2896a951b008c38383bb13c3139c25249a59c8e2a34128429589be3262128c407286a1adc37e86f5003200441cf829517060944045875d13c2006400f80e3134a1942128ca0f21f60942723d3e90e061bd49d987949407034c5014d7da1de35f49a64b378d3a2cda70ecb951bd74eec31140dd85fa03746f54dad899e07fa1f9c4bd07e535f637e87070fbe2dd62798918927b0ea421c87d312792da68038fff054e394a58dc8a91a450fce1d8845d07e52a0e1d8845d09c2109253bc245124a216a535cfe71f920f247d14a65a8e636b2530c231026e35f2528c16b034e08640648118945308d436d4a1381ce4af24eec9db1d9d26f617282708a4b1a14370433f8dca26f4300852513ba0cfa4efc0e52351277635487030dfa1bd44ef849f0d0a12644ee8809224220542938dd5072a1d724efc6a91c99277600c801123da00c24edc9db0206043c77349db9cd6042470449d981e203dc704495d9c3a040c758452593b225744ce8707046608b42928a4b13a625aa4ecca95277a1a9c53087030dea1e44352895d133a0044383801f017e02a476787ff0f8a3b424ebc39722792736044875c937b397c19f49a18d8e195219fc33f282e26824aec1dd12b92686525881d152925763558e4c867f0cfc00c801f012626844ae8a9a934318c400c8011003e4ef435486ab017e03944de89cd14ca29dc4d080a901aa087475349bd8a42147c4a3859700ea4ef43558631067e024c1c189bd14c22724539899d015251924ded3bd0d5614924a3c9470dc926964e480d3141518c63728601128d14964e4821d13390cfe372852100221c1c28f833f0a0e251c2cb852505ce4bd4232863124a64d2a4aed2ed2355251e30286a71c621b82292c5210032004428f92af0b2d0cfe37a852100460064008851f0a4a0cfc2cb89a5011611a423189471c96065c36384e50caa4534911802b12d62574116899c92bb3f8c3f68fe6928f0064383801f1b8218c40729253128e257451489bd14d62dd411080d51e0d251e51987d313ae05d40bc894693af3e3c7c480fd1e152696218870708de11ac23281c31b8218c492989db134a27644ee89df279a275a4edc0190dfa49a437a801104e214845418953130a3e2c8084985856a0a7482149539636415a318c5210a4a15863638656867f09d437e86f50032004419f846f08d611944ed827124d247349da86cb09ca2ca4406433f9d864cb413a8953067e276c03b86f5002209c4723433f8dfa1bd400c870708d2118c4c293670d56130486686310f8e15848a6833f09c64584179498584ea26144a98023002211a4509815f026a2da41288a510f6e3dda761c01900220232748c4e52675398e27191d09bb31b2c5dcc6ab0dc12da628f8525257d1c5638a8dd884eb147c13a8b691cc62ee25b4ce6316d1347e189805a96d3147c2908b690aca181430486a71c991ac6277891884eb1ac42908e9104ea40e416a907305b23b0a13ac5211d9a3a443588565003200440468f2520e63b8413a86fd0dea0e0c68f4f258a420b9c23790571fb2140c5254ee1a0ae0bac7614ecd9d221ac417282e10a4241cc761c7f321593a4600880190aca)) (q (ReplayFast.packedGroup 6 0x27b44cc8ea70ec302a42d3c0a70b4d1066a0b80268497106411f90a4830713c4252405193c626a4261941700a2138c88f824b03061d82125c051119600841cc800f003a02f426184e3223e1bfc37b824b049235dc69b89ef0eba2c8a465c4e3072e2cf2028d417004e139c02845a794ba101c4fc4183846a08a44b740518986447c4d48c3b001e005c06781830a22143c2d38d2b05ce01444658c4313452a46054894a94834fa40674a09948e2714504838b129528de1c380d7151927b67b589c493d712cc2e149e389ce3ca24eac0a7015227b42038a36937f1b2440b40bf801e00741c189bf018a3db405f49bf849a09241c189bf018a13341a049bf849a09242618341004126a60ef8f5492ef25dc4d6823f137d25de1148227148125d62fe8a5c929700c406991128a4b19fc292410788be041a188c3111d9e2d5476083131d89252635f91b28a430e14282435582f23fc21a9c4d713510c761aa835320450c5640e8a9085531adc6d640c59f02291a018c6bf04521de2010c4e7001e093400b824f003a00842618f29094a00a401887750a2a0312010c315097a13044fc80210dee1c243e38249063a287c154431d801e007405e4315849a093c5e284a485ff08b47b042a985520c5c18a900685533b6c1898ee883a73b746ff82a11da9057e5b48e2520520a84736408b9ff20aa480b40218052447c26084bd001e008400e80bd1f163e6c04581d302be0c7417f89ef12ea27547928948863b0084007815f049609241c6894b12ee01dc710829d1c45074e0e9831d071a27e20e9c24b0492074a045cf9b05fe022a18ec9ef12ea275418e89e28117003c00b808b098212f438489eb071a274c29049eb801e007405e89ef1bdd0bfe260800f003a02f425e8f8f1ebe0bfc38482491d9e3f347d38311106627ac1e48fec9ebf130425e800f0042092423791e51d9e3d7c18889769f371c1437b87931f813e2e014911f097a1304007801d017a1bdc38487c71f1e3e2c0848a1f1e053e3e38286f70f253e2e37b87090f8e287c8354bc5801e005c00e81dd017a00c259ec24d049e12fc5e28b3d0949287e50f87b515213db63c784cd17893d5627284c3223d3896159829d1cc1067e0cf8e71036238920cfc19f035e3db20d4cf8b035206bc7aa4f8b9c4a06947144f898d4e46b26e6cdcd27263ed41508fa49f030e3c4fc49d9938a08744cc495d93b225727b5c0d314113d5e03b8e269a031b0c0b98d00819f003c00e80bd080e033a7a5c6a913113cee30086e49e530774267911e9427005c00e8a1292ef27ac4a5813512ed3c9609a8eb29bdf27544f186f70e121f1c3da8ed086232d547d383111f812d5618b83151f39279e6bb83171bdd109624984248a430e441c489ed13ce138c5aa43b7939218b21bec4e906020df40ee84cb094a0edc1dc8521016202d4012410d810609841774107850e4612079c10701e6043470b81051d593c7e2fc8c229e171b4c99a8af09dc334b43c04ec38bf22eba696c013001202fa65ac17908721f4c26e90f28d0f1a94298914f0d0e18ca656c7f70d3621325a1c4ef21a929de53b85c28bd71b042fb85490bd51dce1848772880b36742fc840483f7503465681fb15bb208464d401189de0042517c71d1149212e271839921b50476425811c83f728bc76181fb0e1632b20fdcec3286a50a43988a2f16862b7435b90fb098207ec89b943527d207742738511094a510c9728363061205a46934b4396862e5c1148ec3226e0294a1481310d7e50d43d893e90eea1adc26084e71a2e4ecc28882db1a5a10c4606838318d632d44344d2d945e34b43bc8cab187a1b34a188ecd96262052761ccb1281a206c6564b439d6228bc6f58cad1ce61394260851119922d0a6f5c4c10d564d8c6f590cc9d631304a34414ba1ca521c0a54e7b8f6e188a739c81b196138763ec87d50e0d37d68dd8ca89bd737045e58a9a9b7f029c61694409b6b17e4653452186020ddc88e85210681364e22b8dc49b071b242738814842f1b2c10b40118d96435400882149a5b34a406a8ca69a2b1aa43704d018446136468082089a1f37ac0f64ca58992201a64cc6c90d522054589881698ef343c8d8433d8d3a04f470e432d865a0cf42524c058e861eb43834081810a02040124bcf854e49325e5c099008200425e4c6a90d96133c8669363289e435410a809900212c4e3a488090ed205a2577c06d0ab9257e10e94968e7f03542cd85f30e7d1cde36392b2854b1afc4af86da84ff1cdc152827e956b224c3ef409d8ed602742d040118022439a558c0111a592a560088ab494e70044577473d80221cf2529c0111f610526008814894670044602418d802206320c0c011030127f60088d928f3300443cc45d5802217524efc0111be927360088ca48947004425149c98022360a0a5c011029522160088884937b004468a49b7802251320a3c011028d25ae0089446928b00449e049058022479a454c011235d1c2e008890482d300440b4470780221c2a012c01100491c0e01e89bc885300fc29f4291a5ba10a414846fd992a301c3bd8c7e8deb0d348c145e1979210fc5e5408d8076018c0df808c8b97508c63b8c7a83d704dc0f541f1897602b40f845c78096280498492fc8a472c4c558452180221c9c68a433f801a4902185cbcf061638f41538fb48617) (q (ReplayFast.packedGroup 6 0x27449fb895514ae08b44bc4ab1a3561e6c2f7848f0a2e146428d8ab10d4202a42d788d9124a179c0648a9b138d2ac65588b9b891e271a558c967133528962ef8a48929f133c4b5489f8a2e146c4f786a11ca919de28c851b0d8a45ac6ce448fa82e123a2bfc5190a3617cc2f2448f8dca18042f7857f091e2954362889e891f1b9430085ef0afe123c33b86c514e11a7ea06898a8cef1a7c3fb81d70a3a146c4a786770446136443888d123663674512473f8d86075c28e851b195a2ac22bfc6e50afe2a145cd848f0a3218045318a750e7e05c48da8a3497370884247415d94fa0574510484d83ae147428d86c3109a2ac647b8950944b29a48da8a24913f503444f494f8fee075c28b851d0a361a7c44e88d90b5e02945249367113d25364388d9c92871a9c47247e38fba196a247c48f12862a14363894d0dc21aac3f1494d8a2e14647ec8fd30afa1b924a1c943091e20743fb81d70a3a146428d894d15621b942f78601173628f451c869f129d2e6e507889f913e1a8c34f8986913f1fdc0eb851d0a3619dc44f886510622e6c52a895f13152e6e28c851b01aa1792558c6c527ee29a24a7c0d526d6227a4a6c1d714e229f43628ab09287123c0eb895b12da4fdc4ac8ab10d8a255a247c6c30c76075c28e851917361f4c26e81790c7e0f6c47b88ff116232d4247896d129e25343fb8d1113fa1a8c4a1448f8a3a1b0c28c87d30c7e23fc4588cb509ba05e447b81d7091e2f144fe448f8fee123c5118409284210fc5264b9b9736075c3618a3515624f145134b9b8d86075c28e85190a362f142bf87f7173515fe3618bc503ae4f1453f857f281a1f8e10e899e8aff145c28e85190a36363c7ec8fd3109a22dc2bf88f711e23f8c31f87e30c3d2f1634793bc9737213447b8b9b0c7d2ac634d8ab097371f4449c4b698d86254447f887118e223bc0eb85170a3a27f43fb848914fe29344688621043604c49c5899e96271ecc34d861e9563145c28e851b0fee1ecc543d38f116d254628e851902e619024a7c51d0a32256c4ac86c312a223dc31f8d070fa224e44a7495183ae145c28e851b11de32b44b68a870d3a250ca148131044e18944a887b11c252a1e28d851d195a25b435488ef0a2e187c3d887b7194a2532539c5ef0dc928ce22e948c8c4f12f48ee46258c4a198c3134985930a035c0698bae930b315c06a8b8481172614045432b8656030250fc077037651f408f49fd8a36147442649f980821ddc0b048cf872a233a4f6c6cb031a08524f3c5bd0a79092601b824892f71ff41de87b50f923f3a446c4cf12f512e61c382fd2302223425c400f89ce130c359800e93b3011c6bf424d8936448a007c00f04990c560078314880b003c2024419801e10622d3c00f0b4d27260078bca876f003c1db4081801e02024dbc00f1c3926660078b128023003c008496b801e32621bec00f06f9052e007814a92cf003c6f54945801e2ac2485c00f14e51cf6007873c882b003c20a4149801e052209dc00f027522a60078a32831b003c0c64181801e06023ccc00f13f91e4e00787988bab003c2ea470b801e2722384c00f26b51c1e00789b6828f003c0a34705801e25aa37fc00f12891bde007890a8cbb003c45445df801e1c2a0b4c00f02d1154e0078706804b003c01242498cba1c6498140c5a4da201a05fc6790429005e2ef82a705663c82007c00f002e02fa010d1b508f1003e00791fd004100762628892801f005c05f800f0e1200745438b9b1332276411686cb1b82259c877818524a6360a00ec23517362662007c017017e005c37b800f0e12007406284bd098212fc50f87c7133202f44fc80a71da1031600b87050dfe1bdc38480c503be127c12483970aa627b45b4424983ba1c1437b800f049200743c980bd13f2279c69b4b9b83ba130406249bf89e226fa5b4cd53223d2d96277889086e3098c1b84b558c72318a529c26714a5083e034820f0ba12cfe3968de4841f039c1078bd6967b15f41fc4b3781324d4a591c3e926192bce0068009033928de2fc8a3686ab13741aa41eb8d3a07aa0f8c6a103e129be09e8b3694bb077ca224a478ae639724a5c6bf1295015602a8bce849f093c6024a419e522f2251dc22f1b5d2676270899c94271a949cc4a0985d649da12ec71904b927be2568dc293c71c7491144a3893a128a2ddc1fb167d02762dd809c8e071c8438149d58f0e35c24e2c585255926b626d90f4863712c418d49a989b62e6a4d1c6c1258d0ff623e83fc89f7078427d497f899632f24bbc4f125c50bee25482fa92eb11146f0496f888a459245dc6c1257112e625c88ba929708a469e47578da21d5a43fc71b10fd032e27080ca919713745b24761899a2bca2d3c6cd23261dcc70e44198d9a387440a44058d9a0c5626184e7049b3b348d3424b870e252a067cd1100550316126824f13c102fe18a8a4680a31dd49f44017802e3ca42799417002e44dc01380a51e5201444bb84f1017e435c4ba8a08817f014400b913714823ca42788c5b1876505c4bb80c513da3c4200bc999001e007412688cb002e13bc12781df094a133405e8051282e092c05f866f0ec23b1200bc41900a2505c12580bf002e27144cc8a6f09b212b45ad85a70809005e02889ad12fe505c1258017003a033c4ea80e5262a28ea465ca131876505c028824b019e) (ReplayFast.packedGroup 6 0x29d42fc86768167060405b80b3139502de0c08a0f080602cc40f89ae816702dc05992868303100c35d857b08661ad42f389b9016e207c51f9143016702cc0c092548bcf100c35d857b08661a5435d86b50a2e147428c851b25de02dc40f85e7142226ac9239143026202cc3178a148bcf1aec2f387b90f9237c2219c6b5139629fc97790d7016e288c4ff861f146a18fc526823f071e10cc33488bd09e6251444788a7135a283231fc0b70d221ad428b851d0a32146c9239143026202cc53a862f8c4206042fc88ed23ae249406485e48c3f1a4428b851d0a32146ca1f8a75019217e42f288e7106223bc48986210db604c411f9247149915ee201861f14fe08a434881d70d7615ec244862f121a43746ce8a748c5f191436d457b8d221aec28b851d0a3615ec44e88ed1885187e0eb86bb0d6a1fdc34a8ab102f24bbc3fb881f0c3e13049af9247144e04c40db461f947e179c5084403891e2a3c24784030d861d5c4e04403891e1ad4201873e8bcf1fdc28b851d0a361a6c3dc8a868807123c28b851d0a32130450790fb26be433453d8a1d145604c425a87b90752189447688f311ea20d4320863f08060f4211ec0cf091e009c35d823d0b8b2084524423da7d2145c5079429226e509c09885c5047a179c0db8a7c8bcf361436c8dd2847b360436c8dce836f145c28e851b0d2230ea067c0cf12d1057628c851b0bc6056c36d40cf819e05ac0b9815c817f139405f415da4aa271a067c5e7047a06dc30f815d138e107c30f81b7138e033c40d8a7e82bb08f42f3861f047605721fec3fd0811057628b869f28520574a1a8a3f0c5e3f4a0aec5190a3a1aec32088ff10b250a409881b90892057234fc8210d7629343fb86951b162ac2322c5f914e9187e0db898d0c3e20844c0461f92e21b442f6881b133d17b63578314840f1b4400741b78a32147435d864111fe216443881d7180a0894104848915621a3c4cd82250412134c103822501aa28f492384c1026206dc0dc45e7891e1d5c4e086c302e6254447f88710442081c06a8a6c82971304272814a87e7139405f9246847b179c247869f047a08ec4e0423d8d3e0fcc92a816b0a3214749a687d10c8a23ec41880c70f361d5c95e80c90a32146c35d823d0bda28f21f9d25502d6146428e934d0fa2191447d883111ee23bc063879b257a032430d863b0a2e146c39986bb0d2217b4310861f026206bc3d8898b257a4954034802b0e6a1e4c1f94733891e265420f8b13151d0fce04c806907e62bcc54a890b08d24cbc9628e7e8d3f179c34f848f132a1a4435d85e712e2145c28e8519269a1f441ad88f711f223bc48886210db604e44be8b13133e13240fc89870be2262a34fc69f0e66271c40d8757818e1e6c9a687d1091e147428c851b14da1b0431f88fb10624b642f6473f903a290a399c9cb091e2a3c34885170a3a14649a687d106b623dc47d88ff11de225445886210c3e04c409c87b114461ccc4108a4c8e67131c063879b269a1f442798b83165a0fcca34838313ca28d44d48a0c8d3f107c4e345e7891e147428d81d70d8605cc4a8873f11ee23fc47c88ef10e2179c1048489116e1a4401345e7891e145c1128995151e50a409894350f621892247c48f0bcd038e28b851d0a36038a247ca73109a46ac6c1879b0fa21d5c247869e8bcf123c5fe940d131d123e3998957091e1a7428b851d144a179a4abc84d091e2ff409b813d12b6508450c45e792ae1ccc5fe884d23561e6c53988e714d2146428d85e70d8a032495e89ba92af1ccc5fe884d0bbe2a148d5879b03aa29cc247851d0a32146c65688e70bc629a2399c7330d86123c34e81d5109a186c28b851d0a32177c6c187d10c7e15ec47b87f711de2da44b68621284204f4511473394e621344ac884d15360324247851914e6146c6e0816b0e661a7428b851d1b061f4432288f711de188409b813d12ae508450a4959a356360c3cd87d10eae26d2426cb9b1491123e5cd8a49278a123a3abc51d0a32146c36085e3287618fa2bdc51d0a3227f2247c5df1b061f44a06898d178a07542bd9421142e29fc3fb8bfd14f2147428c87c90f6a123c4dc86c313f9123e24785190eae42ca2bdc5df14fe1fdca06898d178a139c364848f149e2ff453c8959109a15ec4dc4c9984362342631c4e127bd316e2708daa81c71a642d780e30c412c4e28b851d1625310e3f0861e97fb2ff437285a3091e18125fec6c70dc21a9c52f4ab18a3a14645584bd78d4e26225cdc6311736297a076c0ed0eb51d5e95e93490ead299ea13942a91af1a9c370457b94f2299c2fb86c10a3a146428d857b11ae249447a85e517fa190233bc9cb0cee29d2431c213030a4924308865701631d3c1fc40118996218c05890cd016a004233bc0d50ced27f64fe93328af7145c28c80790af52e6e24785a317362f5a61dd30f0c4130163618951234231c25cdc6052855127e24f849912d5227e278896a891f2e6c372848f0bde180452f889f133613cc5208bd7903a2a4a5e7c6ab0996218c4e490cc867b1edc19e4bcba7ca14125e4c3b108c234c25e2c6a30d3a29fa558c9fd11ee1902247c48f0dc929669dd89f2944b23bc310495591ea23b2247ca25149229c48d5879b0c0217bc24785190a362ac44d98a6312ce2a6c3fb89870192075435185e711ce21744fe86c114b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac17d4381883a0e0230cc7ab025a18623d7c78b0f0a154a1aecc6116c233d41ae8bb683b3009c4108cca8237343408d81d90f5e20ac1c18ad3109920ae4158c288f5f07641c191fd0f5d21661d48439022121365fa838d185120d6630838718511d46630838917e9107620e87ad0ea120ae1c78cca8c6351246ea435d845217f454841d99a1a0d7431881d8904f018c0d04803807e07420ecc1d910060d743d784bb23561e6c67a8bb719fa1b5610e86d48f5334b48f441d986ba2f5c0ec880303ca0d7408d87af284219bc9c68cd10f521f2406183fd1dd107660ec863106b90766401835d03b233d40548c61176e034c10e881f94e619120ecc7af06ba076408d4133897e0e6c09941d989ca1b2c8d581d91b05200e1ae940d16c11ebe40e8cca8f531ed43d98c868eaf11bc1cf45ad8d7e16b2028c64100a118fe31f8b8101ae2eaa39fd25f28811cce192833109490ff61fe80ab01522c9a1fecc19014e2d321aec81b1a15046e08d8d0c840b0ff410287d110da43740118895117a1e6c1ae43fd89b210f40b8820510da21ac86e8895115622f41fe411b903a046a008c6ab00211bb62628d4507460d1a324cd431b61014602886ec8c830144415448b80a2209a08dcaf90c82332c2bf811b0d4e2d842458bd70d9246ac6c187a111ca192233bc39908c6264424a89728c9308b466f8bb719fa01e406a85f70cee337c03c8bb709c612fc8948397060210c43248135191e178c86c84690052066c655917b01221ffc0b88e2a8cef30a46aa80a70ced122e08d8b610afe2f5c353822d2356360c3a48dd524c21dbc24586010b9e2edc052887b10b6437463091b119f9122e6c191ab1baa512411686a3176e18fc6308cfd19be137c36291b100f217dc43488d310ba0e0c69290d9191d07c63ba8d7482372d8411684bb0afe046c67a91ab1b0602a43cd81f10e922a6c6e08369271a024c3cb80c323123b3c3ff8ed083e31ccc5db411b96c208b425d857f23561e6c67a84e7292e1cfc42d885f21ba223c4518bb718c2137c069820502d605c4655811b191e04d43da845103e20f44614848b097e4ebc1c1838913222fd208dd0d915060e0c08d473f8152139436581df2356360c3a491e11baa498438086f10ee2512476786270ffe1f1c768473399fa1b5636280d514ed03761c380dc8d3f487c8ae4677a1a2046232ec0791865192611690fd26e64ffa322d0d310f51906a06857e8c7f034c06a8c528c5f0e6c065461fa6ba0462076c71b01d91236263848c8a6314c42c8447f8d4634921aec47f06b9179e2348d468bc733bc55a45c58bf233f22d9c5fd19e916b635e8baa8aff1474013457b845208ec554451d9036343228dc1710549146606984df00ee0e24469451789e6077c261801913a60f5493c934c89d713bc5a1821502f61752246c6ab26c6433402084eb13da026486a4481a852272489b41b7899a25aa0c0c7a92365038e3a7848c81671b3405940b78d9a1844357880310121efc059c49309321064a2a881680a3038c028823514e202dc3cd805101c61a5c35e80b2816f02dc28c80e300a206dc273801904ea10641db87d1138e2a04518821f030106de0718051046a15fc28c91a704ea19e43669449281e22a43ba878301c6014452f8a711a7227ea05bc57f0a3215ec02880e30d2e145c28d851d036e376c6af86790eea469c2d6879b11b2249405b41b78de215fc3778519098605240718a7d00a2075428b87050e522884240813d0daa375c0db457f81c6206c549457b94e217e4071451d8a32038c52f881b1526130c3598789101114662e280e2891f1abc32e8802891b455c2b1806d0b71060607186bb0a3a14640c0448180a2147419e44338d5e201c40184950f121e0c38583b723d61e62201c6170f5d0fce3b5880886b704d42289108847b029409882a8817f139436780bf1d2106060bc8b4f234219220aec0990392308401c802482a3518c0dc405180a2038e2478a8880a30604549805113361adc20285c4819f1b3c74884e5226e50a405fc9c9042901460288a80816f29c428c851b0d7a178a059c5f902b901464cd80cf016602fc071805127ce02da028c48f14b6147428c8051124a23d453686c10afe190406480d501ae05ac4e0925b1409014635b85170a362364476815107e601420a8c48f0a2e147409881510c4229ea071c0cf016602fc07194290d7602fc28b851d0a3204c40a880b714ae188447688ef11ea243c320816b047a1b6c11f8229147226cc664888d23ad038e06780b30d7602fc28b851d0a32146c2fe8693285204c40a8814f226e02942d780e311b2237446d8a1711ea228c240848d06b650d43d887e907a10fce24780a5015607fc26589f6847b17e452a40bf817e0606247881b004d02fe24785170a3a14645318a8f0bfa1aec34981810262054453f862101c623b447780a5015623d448789ff0c821b6c265816b047e08a40fe8a4d017e272a0c0c48f151e1a4c35d85fd0a2e146c0c08735149a08fc36d890f117216bc05589ff099607da0c0c48f151e1a4c35d85fd0a2e147428c851b014a16bc46c88b911ea243c32086db02d608fc1148a4d07e6272a05bc48f016e29ec34c8a5a816f1a443498a5680a301442d940b3819e08f420181810166283c40f8a48816702cc1008181141e100c526822909b2) (ReplayFast.packedGroup 6 0x2434488892510aa284406485b902d62d1464d8cc5088a2c0a1e0c821016a0f048fa823b15be2b1c55e8ae10972107c57349d7988a0e1c608427387160e3c5ff4047820a38ca021c273008e010c1544983952e430a49ac4bf09ce47f41eb850e8ea70c94134920a868f24d44c18342816b02749c680b4866b356405d8346818b4fa435b80c4855716fc39740b5813a02d48fe42779e6a03ec73340b593da101c05a838313ee286413b8075055636840fb42ab942a09de4f68407013a28644fb89ff06fa0e0c05a827701d2275c0fb86bf01a6137c46983350ea63c4c1558f0e866b101c1be850708ca454c78782a1055e3c3419a8f18943317e450bc81b1a0509de04e89ed080e27fc748837d13a2283403b89f7016a0654a048276942b02744ff89d1254a3a4213bce2f032a09dc7394951902a254440b49ed813a27b4a0140c5818a1eba508c6bd275127b64f6809d01d2139436781df16f612fc1bf91b5102a1f643b489510c9313940ef84bf0a1e47843244a0d90362bfa502c4e7083127fe8ff809c93fb3c8c79b82a31e5527ee25f89fa93af275c0fb49fba3f20d0a4fbc81b18cd27b604e80b50da6181c3a88e91130a3c524f0c1c3038227824f2c81b1a112786026835c86ff37541bf49d78d7e206c57f851918cd274e0c08c9486fb206c5fd428d872e35f4146837c92b70e5c18084bf12b500a601482590eea35024e5c7b717691f8e06b8b728ea71d4c8a9818b0fc5271e34b8a6093872c7c0f58bf0938306b47cb49bb8e36324a4dcc67b0cf2195a2c9c5990b261c7c49749b59e7a412c07c8e6e936700fc01d8632935f018c03393ac85ef492c17b496d81124c9217bc96d0e8a0bda4b6c2f712da0bba4d6cf1d1f8603e47204197a48634b40cb49ab84c60bca4adc9d712b60d0a045c08b2006409415190608eef413483082ad2049065e3bb8196935307443878596857b0af44d482ad28e126a67d2829f1f6925f680a897d05720a7c81e497da0f20a8c81547878f0e25f24cfc397060212fc9dc89d6933748cc71d49958dde4b5a43ec1e110f9263e35f883f00610d1e1a08de5068e1c9c1a0498d903632ea4c5c24502b637e24c0c81b19811bb640d8c468c2f206c63a43df8d2e39ac73a409d813a0f76203834990420f7a04ec0b50da6027441088b707be1abc05b87610f0a1e2c20c84f10c0e260204ec0b50da61d44303882107be1b3404e949d07ba0d244c08d8913be50c21eec3df16a61d440ee841f27d21bb41ee409d904246d41ef80b51316185c26686cd03ba1adc9f4868d013a07f21a4c1df018e277c1a441f191b607c4402457b930a15ea1eecb9d07ba261a4c5cc73198a2d1442c8c9a87bf206c66943dd8d7e20fa1a4c1df098a031c9a692bd09e636643ec8c8d23de36c4182876906920f741ef4987988a00c45ce498181d21c1c78a497f8bf232fa383c97f0e0e2e624bfc0d501ae2dfa4bec4c522051bb636687850f16277c4db919287bf0f7c37646558c221954038924892e30e2c1c88bc692071d1432d473d8d661cf230ec69703aa1af42e180a90b3633fc241861d12051c263cc85a687e70fcc384470781a6310230bc4cd0cf6185c4038707101125b6390875a92d30c045b245ff8bf217fc66c495b808647ba4acc03f009207224abcf1701de3b2a0c1c301030525463ea890507764ac44db49058dde1bcc37883bb237d23ce06980d518a11dbe3b780a10b4123b66ea881691cb316406a8b868f1b46e43c648dda45a31d43d98c6e916f17f465c48a9888a2f52448c67b26150f7625083dc8f1b0ec421747878f1a1e1c2a9488d8f66188a3a8c5f90bfa33a239ad095148e397c84446598c2e19621aec18906b91c1e3c587ca82b31b3c27790e5042a063c2ea40b5816a0564240c23504522c3a1aec17f0049056605a815904524ecc0fbc81b1775056605a823f04522e7205ac1df0d9e06541ae84cb21ae1cd4277830121ca085406f84810e0e02d40ac81f7008e0d24252937126ad1cd63a884e506ba132c287802b0d9e139410a818f290e077c0ac890523c20f9439a475196ea08fc11d8ae48dcf01b4012469fa6ee49221aec35d16ea47d21aec9d12339047e0ec938d04aa076408f84e70dce046c203875106b9047e0ec84e503be046c261934d018e1d2408f83010d3e44a208fd34d018e1d240ec84e503be046c261811f23be274ca0d917b0f5a46f46af411f8236076412a8b610ec21abc36984070b662234448838307362fd457c8cf51a0a01dc22c80a9026e047ca3e81bc912307642d9811b098626443a8860720b1223608d87610d5e076412a8b61269a031c3a484e503be101c26187df0f4e1eb46af84a506520cbc0498cab19ea341442c80a9191e3b8c23487508af703a478a42558236076412a94350d6e503c3918a0f21f61f2c3d3942909864d7c398914303ba15ec2718511018a0d8c13a457ba5ca278212ac1d902361adca07914304aa177c01385c51b4e15ec7ef4165802a00240b2487b8fa206021cec03b0739049e35b8ddb09c607742618397060244a444880c5024e1adc0ee8891138625fa2d9c5b31a1517162e28d0a90cf0a1c23388668eff112409a877e909b112c490811110ba12144d341d983b2505c08d482b89de290212ac41f0235064644484a909ae0bf40c8884080a3095412b805085f7)) (q (ReplayFast.packedGroup 6 0x120e5db89d7161e1aec34986db134a24344878b8d10ba23bc8dd8482869f1a4c68b811f069e05cc2188a4d00a611740cd8f8280a717c4540885f10aa014c09a8c82869f05cc35f84310db60a94487847b09be137442e834f0b7629fc6e28df4869f11749c6834e94f72a1453d8348950b08c41128b0e94f729ec2158a850a392a2634986db121e21744d289b1180d2a1651c81f7142e2a12543c81b16cd2a1635d86930db6243448790dd10ba26c44838a3494f71b4c5558a7a950317c43498a4d1a4a320a53fc5bb1a4a31aa53ed1b3194d29ee215851d14f6285e2f88a168f1b217440d878c94f707dc0b98693054a137c9c689f694f304d433a4a7590363212538d4491a4d120e5878483176529b66088d79197d0cde36884f323b50c0e6db801d8606007419b4a6988ba4b7a531c077278d298623d85c294bf17c467e489d8d761a4c662860d113a166c65f451f8da213cca439255257a077c26180191a2e0f5428f4631a69a18c40634a5b8862345a3c6cc95199e2d9a0c6c25f098a2b8c18184ed0762077c958826904ce1c2c0c688190f1a16e2241c1d50c1a27cc0f58137090528a63db8c0a944f1d242f14621860e28522d2c3b108be097c1f78caf1a45120e31084830b49197609c8d508a6f05d43e9864280a70894029442b813a033c115c8211971033e04e822b085614dc32e80cf141914de215822b013a08d454e442b847608ae115809d15e10f7e03b8441037508ae115809d103602d43678c1d1452289c5a88cf10ea233a425b86bd07bd08ae04e8ba7103646d465186bf236621a442e8a29016a10ac5a8813ba872307204ec5fd0456274c115809d027614dc506422b8da6181c09d822b1442107c4148fde94af20845a24a51904232fa512c821182119b63579459016d08ae04e813b016a08ac29bc4c328d108ae51c80ab04763ac43cb86d30c0e1a4c0618ef727221dec4d88d0310ba1af495540878a6e021c3ac8596827704ec3368aac827719b409d822b15ca1b4c5068993155504ee336809d0da61b3427880b50bfa524440a8a0d0f3e1e84303813b0186365c76449d390422b924c7cac313622a8234ac2530d2919b611d80b5013a1b4c33686cd09e2524440a8b7d03ee1e7c3d087510c0e02ac09d8a248cdb02d404e86d30d9a13c4a4888150f3e1e844c78a21027619b24c7c09d0da6181c3a886cd09e220543e891b5016a263c4e98993018602ac76449d393a612f45288d3f06fa11a45254a518d7e1a4c528498f813a1b4c3038751292213c405a8a391326130c4c7851101aa0da478a40978186025a52ac0a9138d266e418899a94a3212448986da94572df43bd8bba933703544cd42f5850e0bd24c7c0c30c0e263c7644a1589d247724ebc5f1175d262e35b93e90df20f02336c66d130320845ce466d846e46d433686bf0d26208411b86d7916e1b6a336c6bf0cd91a563db8fa88cdb243448790dd10ba46cc511414b844a07da04ec09d029646744c9823b14191976114823b154d092611a8a988297052c62786cd013a052c3498249080a17b435b8acb016a275c2fe8b2f14563172124c9f70297027412486650d1e198434986950dae1b348d3840508561e6c0a58ba918ee33aa124c09d016a092452184050d6e30745a88a3719d116be40d8c1e849302748da86cd131617b420286b714a2092450a8b5684930e1c05582fd136228dc25b898110c21dd44458d5f06321ec457a89b110ba243c42f88a310c2236c42480ab0bfa34fc32e8df9145619b465485af06b60922528c4050d6e1b342f680b5184e2b0c5958a4f8bfa02a4515c137138e07ac336866b10c2217c46d88f11455262e04e86cd234e1e6c05a898b129607dc5278a5100562e0c5df839e94a302d43cb80ab0bfa1b4c06193911af5293e4a581f7070e17f427386cd1ad62a3251ac81b16b1262e51a85fd1036309435e80d7131528ae2d88a2b0c4528562fe86bd142929362f88b569493309c42c8c0c94571dd45154a43903633e251fc9b1015a30b251ec6bd0db528e640d8c2e93a71afc40d89d3196128d640d8ac49463206c60449938d6e10120a5c6cf029510ae34784051325052e067814b085528a651486b719f128ae3d88d5e9453101467c4a278bda33e21a8c0ab15150d3e61a8ccf165d0c761a7831d1e660d447964a2581863b22511c5bb13623032128c45104a128468ba8ec893af02a40558b20931f02a40558b24869f417481f834f1e910cd626583348bbb08a44c74127824e0aa228cc2210a31005e00b85dc84e709cc4eb499b8be228420cfc19f13350d6e259835a90cf13a4433462789c2189a510c3492911155e1138556823f02d408f48cf8602233a083c4e9020d28761cb8bde93db0694528424b8452092a4c6c21d16b5260625b8dbe8a47068c29146ed8d2e28a209dc4cf027511d626b84d917090276410809c878313243828806813b22dc4108475013a0f0461f8ac716fe1a4c8da8c3709ba146a23ac82119721bb41e0809d15ca1a4c8da84df0d7e0a9436d8171121a437423a46ed813a2e7223acb912362325a1c2c3851585027641089ed130227b44c689ed013a1bb41e0847510361af46098a158db6244c42480ab070e2f9a4f6c41f13da32e24ffc4c90f8220124f6cae507824d3406387d924c202dc65f80c70f3646d434986bd0db6) (ReplayFast.packedGroup 6 0x226444b866511be1dca067c5f901ae04743b940bf819e1ad492380bf03f920de596839e89a31344384480b8bf2320a3e6c41f00311e362fc8b5686070c0c92a478b8ee6056c2f547738bf228f2384c1df09e6031c9a692bd0e1249522e9c3a909b621042e942af855e3c8233ac6751ca6407c1578ffe8e7b003400481a08e130f5448a46758cea0a8c15d8e608ceb41241508e9e8ccf199c33a82b9053e411a33ad01d055a3ff2333d08520160a8c8174649a68245b43e645a78e92154a293c67f0d0a19d4293448980de073a212c495084910ce0ba8488837304d40dc84330a3d145e22e83b116121d746f18743133913ee28b92bc891304d44b787d30d821484219c48910a10fc634e83b125be0fc409887b11a1d100e0b884451b89066627d893b033107b626a84ab0a0a07b445f4317862e10cc3c187890f761e641db41ed83aa07b21e6c4c903f107b609a83a903d90a3e2648999101226f48c241078d6611841d8828f17f244543938106851f132427887c1051d0c6e53793d10c910c5e6718433091e1efc0f7c7a1076d064642e81ef03d2199c0c8430f861e1e0c3c48709136e1ef4201430f8d662fe4671873d0f821e842d341ed914221740f681e9079a0f443338317061e0c6a385c86f24510a3e3de870b0f3246143b9828f0e091c2e35989990ee61c2a393c7830f121c2a36bc4571a0110be252836d085d1a663c4873c8ceb266440a4043899e1adc9f78042846f08dc8d8466d84c2059a324c4b312c512e66b793bb14dd0cf6a21918a828b05140a98024862b1844336418f8c1a0cf2045c315004e022c57886750d3206546e087272356360c0c787d50ca651a433781590f321b9425e80930dae18120c7c6c71b82063c8d58d830fb219245658af509722b0a324c4e506fe1da40ca81df0c911c9e35c8afe8daf021c23b4649897e19244a846b98d8e345234cd19f0cea1b1c5dc468fa42e460233acaf10cea5034668919e8ceb177c08d940d233e2a6c0648aff0fee2a840ea8af70c1a1a648d5879b15ea48ac2cd86c1268d18d6306888c8be3099c012408b862a17c40458ae515fe08cc20f8aa08be3022c18a8027282e2b9c1138aae870b0e1457245b3899225aa241c6a50c6910463d98800865b0cb42ad4315804e505c18a43fd899a227a149caa305250e06266878b0e3a202a196caef0e96492c1bd431595f62bc4146832d0f2e2bfc561877b01560c5455683810d5613046e48f1b01aa2bd21c0c0c31b2a3b3a196caf1281a2bfc25f8aa101520cb455684e5153603242888383103d0cb657f8aa1292e216c86e938d159646c457a431592ce4e6a146caff0117207457240198476049c115812716a20e0421581270afe120c20886d1062a1a3c9a680190e92077c26184e7194636eca2487df02ea1e9c3d6828d1abe129463f8795140e0c04194832d283a51e40458be8870310ac093857f09061b442f686d3023e16cc67683fd0702271a208c6d1062a1a3c2f6841119ea31fc692885f11e228a46784483824e2d442bf8d17024e10ac2f8819b0cea120c7c14675823e2e9464f80c307fa05c475d45f18d2e10c422e8cf5174e31fc2e6c1730a3d15fe0938a428a4310dc28fca791a490a361468d248913198c41b448382ea05cc5c9441189922b8c00c845d269a1dc43ed870b0e0a27fc393915a87031af4673434f89ba1f4c1ed428d826a114433a41279042049a11bd0df029712ac26b8520824f014c093841f0295049e14681270d2610ac5a28ccb182208c435d8236851b052c093805308562d1466586bb0ec21abc66285fd14a908de4d8885d121e1b5a0a5c349024f014c0ef84e5024e130c0a58cf319924fa4a1a9429226e513c391920d0f2a08443b684a508221cc20a5c23b0856049c029851f023e1aec9a687d10da217b406384e50d26052c5ae85fd1bf2243448788f511de34cc514816b02ea2ce42dc85bb140e46e4519414b823e1aec36885ed09ca1a4c2fe8df90152293c4d2890f12262444644885d1092215450389c319fe27b4531412780a610ac093814b098213940ef80c7269a4af4015874907aa178a0a5ccf309ca077c36880c7269a495401594870e92106c00e8af3231224d44854127824e08c454341278856049c0a586bb0d2628e454389b110ba243c50b86da829734345b08c290ef634e467e41278ea21b4c215857f0d761a4c36d890f0856014c25f80c7269a1d2427281df0f1a178c2508db080a7014c0a58127173a014c0a581270d7e4fa43ba86930bfa37e489b890f014a37a4528412784761d443698607046e1a4c35b83150d721b6c48788b927d21dd45d78d75014a02ac5be8127130a03a47a242378856095434986b7062a1ae43a886db121a43740b982a509ba34a406484e727d250d439184cf03ba07ec4c2828d0f2a1db43b4925d070209d20a5c14b03ee285c215851d0d7e1a4c36d890d21ba206c4838d0280a729ec0298237173a10ac5a28ccb116e05cc35f81d70d261b6c4d282a5121a31cc24491bb1139014e542842b090610ac1a789d714be17c435f8a4d00a646ec2e68a7d10d2217451189b106aa309a029ca5b00a5297e0b986bf0d261b6c152890d08f6437452f890716ad297e34986db121e217454489f3136246ec61349d788560d3c35f869316c230a44d8885d121e297c36d434f869e))) (q (q (ReplayFast.packedGroup 6 0x21f40b3406b80d605121f4c0d519810f3e2588253079d0f7626793e90f0605221e7c435079d0f361d48b8a8783059c0f092a0875f143c3ab8510870b41ec189904a86cf136c1d486bb08721f4c2e984090ce645121a8c4ad071e213218dc3a908720c6a0a9c153010a074219ad147231e165a195c7a716390b6e2738d1708d60b6c8cc43218e7e35b213bc3b112e506761a888e116f1051631c92690e8e166205fc3b10a160514029c1e30c41006606f80e10655003e1de800f0032014c9c689d280a702fc00c83dd00a502fe00c83bd271a003a02ec663234900ce2208f908033017400c857f1419006602e83bd001e132401983b1289613c4293925d13a6262c00c403380ba10ac01983bd001e02fc4c581c714e102fe00c8277155a1afc78586db121e21740ce405d80660ef400786d3066a0e0c02e81f71442283451c86bf09c6212c1be8a1900ee4f7c73984dd1292146c97b886913ca035442e8d11288228d202ec033077a003c26485150d660d9c3c183c100ba274c1c2898080bb1acc26488070f7a0ef40078367066a00cc1a684e30a1e212c9ef83e9061e51e4190819b1fc63ecc7d180bf1f061c44151856500ba14aa19ac033077a003c369833513a628844c084c90a2a1acc1b3878307820e1618787a1076e066c7c1817302e232aa1b9c6bb0b590d9e37786f10d3102fe3698609017d0d268e98996866b138c931432186ce25da147c5af0dd909de34b8693153904ee997813a848f45c494d420b8ade42b2104c44704ee306a0fdc301066905b667d813716ad04ee02483f6806705b4019863b077a003c0fd84bd09de077c063934d06c604ea0fdc6d313a628841e687cc82db00cc31d83bd001e13bc0ef86d302da031c9a687a1257a0dbc2f184c9144105b61de800f09de498a09dc7a10bc502fe2ff8fde806700cc215825500322be2019c033017e081c08d40bf823e00cc0b680bf02760ef4007884b28060da451c837d14320e3482c40bf82da00cc25e80bf023e0ef400785ef027603244258a3906fa0e345468a8683330dcc6a68dca82db00cc25e83bd001e1acc7488807097a13bc0ef850f24fa144209dce910065036603880e2806707643698a21079a10aa007c00f003a00cc06c84e7097a18ec5068527155a345ca0d8617177e11741eb949d283a51e40cd8fa31f663f8c7c182a302f22aca06dc4b7147d036601984bd18b6003c181801d0066036431d819b02e603a40698f0681b3318c31d819b1f0602760ba8b9680670d244e98033080e014a019c349003a00cc0078303013a0e8406d8fbd070a006435984ed099218ec06c8d8d1126202439387830332204a06dc63b03363e0c0b9817910422b6206ccfbd1f0605cc1c2409d803a2602019c4c9001e00740ee86b7130250d49f487c10f7a00cc276889325ca1db415483b707d60a3a019c63b033600cc7c14053824e08aa019c17903f5003e007801d176e08a408f8303003a1e4c0078bb7006650842d184f500a6252c55f40338f26508400e83030f26003c5db851d19ea46ec25e86b30a2a376c3ba87b104aa2d8461486970d7e2be46828cfd01b200ca007c00f0f26168ca10809c801f21bc11480db10de1e4c181800f016a11ac56d813b10b64374018413b96a21a5c09d40db8ef221ba06cc6bf236217d441f4033896e0bf426f81d7026e172442d886110be437444588f1041608248d986250c46036406d816d0ce6183c45a8825075e091c46686411a3a00cc19047798f261de4181488d870e48a23bcc2290856003e366800f016a137c35f8a3928061de406982fd070e4efa437c793003a2e9c366800f03ed146e348851a8f270c0c00e898110421e4a41bc0e91ab51e4e3698a2123763314348897f0bb91c4e0bc82a486070c0c61a434f89da1e8c40943038f265084181432b828a0742112c179069d026e23083b1099207740a782a911260fbc389809b0655055611281548f271e4c61a415582aa241a3c9c01d06062b2c27a879300a6313a3c9c9f7080e185a0aac1550ee50a461488a828c2f139c3c943039042311200ec01d10420c0c61a947b18890c0e181801d1596185c0938c4e8c2f1b4400789f68b5f23a4a204303803a20843698c3106062b1c0938c3e82b71bec516401d803a02d40ad80c7269a1d248ef928e803b056c00e8821106e21bc4e886d1018e4af427d87090f36032408d84a70d76225c53a888d146e08d453b85ae8493524c17741fd8152029c601415b84920074410861703fa047c35d80c70f3622745668a990d2e206c56b820715a22b3c2cd815a913b185c00c84071133206c64a4249803a20dc12488370da200744108019112f21bc0078a75111a28dc518488d90362cea437cc01166228dc6364837803a208430bc02b083e185a124cabb153228dc568423b8f662cd20fec23b0491038e07192c11031007641b801d16ea13140fe4837803a13cca05801d10421b442799237168a32fc51b8c1086070f34510401d803a1b4427981df106e02d4181415b9082056c3b948418bf2035c2f4483789e61e4e25e88370a2106764c78af0803b1b4427981df003a47d495e9255290e0cdc263879316f6224c215819c803b1b4427981df24aa36dc00e83a104e63ef20fec4f303be031c9a68dd50e920c142f1401d816a007208ec38705fa1af406b85f92452) (ReplayFast.packedGroup 6 0x1c242529271016a46246af40cb846a2a1a028c03300a2081c2d680cb019a047c27d842b15f103360198051040e130c9a680c70e92077c273863b289236ec3ef87a70f5a357c25287950652506a065c03300a2081c2d686d10bda0ef401591df236a2a842908af880a300cc02880cb147212fc1cb9206819700cc1de802b150e1a5ca20885d121e206c3b98d0280a30ef4019802b150e4d3406387490f361b440ef84e713ee032c739891b00a228e405a84bf023e36ec3ef82310f5a04cc90a84a523fa0df4a3c8b29064a3732028c4db075212cc0ea9441014e0bf41c3885b10c22a7c447888b0ce61fe43fd888d06b20c6406480cd01a2090c13d85b900a205ac09140cb877a00cc0158a8723be46d4506811b0d7628644d24033819600cc06793b30901033e019938d019600cc20386d30ea2181c2bd403389ce032c24c84c3077a00cc68b941b019e120435b943527d2433489b87230e6212943b692d506c60dac13a84770f4e283c3e540cf8db2130c369935f078a2aac3758b6318be1adc9f490cd226e369c3108091258a019c1ce8531246900ce06583bd030e033c06e8127161e2df476181511d86032c4c98255286a1ec4556865d172e05d40cd8373069a0ef45d785ff17660f743dd87a112ee06ec064837b073211dc0198b7683771f4c0ba8437096206ec3b986650cc614dc47b88fb11fe23d44508831116224b49f983cf0bca22ec20587f504ae153c29541bb8fa612c4486890f1222249445388f5114220bc20589a30c8e4fcc1e787f500be095c295415590d6437447c890d0c4a14da093c0cf030e049c0654151a7d250d45079343284e3f7a093c5bb127a049c5b08b57080a500c6e386b30f3621b44cd8b5081bb033c0c380cb0986139c06e8b0f16fa2e5c4c983af04aa066c556817501d22e144c28d4f06cd03760678187019616ec49e80dd024f264c12a40dd965e2d84595840512961acc5a840cf830e032c8da80cf01ba2c3c7619435282209543d88aad0cba17fc18b8bb2823b1b4c08e40dd819e46d40c380cb0986139c1de86d301ba504412a81510bf203540aa811d1586049c60e415195ea049c0b9845119d20c5c0a88cfa82ab5044065943527d21c8c1de804309ce126426186d30bf2035408e8607038e4d0c37c901504ea1eec4e682530826292c5f4812715710476a1a93e90e4646d424c83170f061c9c3e583b70772461c21783d5067e48447a28da705510376369878d0376181c5a880c31421033e0c380dd161e2df48da825528222ab4065943527d21c8c3ba87b1096211445c28985175e17fc17e83870f061c9c1db834f0f364b4c3a5811d090a033c33285f511ce2224450831f047a0f42067d3e90f16033c5d08075225903768da837301d2061c065898501ba09545b040dd8da603743cd91a704ea19e4a0787270ea2181c7a240dd81ba2cac6118f1f2822055206ec0dd282207ec2fc815483f72bd462b8d2909be0e1c385415582aa19942e985e9159623ac438852682ab17740aa8aca81bb2d5c06e8b2e830f061c5be944110ba243c34b8773175d061e06586bf030e1afc0fd81ff080a1abc3598a490ea20a3a0fdc93d1b6a07ea0ffccfd195630a439f8dc683f71afc49e828f1819061e0c380cb077a06ec36986070ea246d434b83bd03f607fc1478c2883ff063c1478c2683f746d4273849909861abc6ed940f0f7e1eec37c89cd09461e6413a841d082609341bc8a4b01920e0c5b18c5f125225f45e041bb89ce126426186b30a2a0c5c3c487831bb61f2c1db918706c6506a0c3c18701960ef40ff81fb06e606ec5be8ec3051d07ee34b86d30c7e07ea0ffc4e7080a500c357837f26561da46af41fb906a17144948c28837724f461e821f1819061e06584c328360f141cf41518d2228a409c8150819707dc0658187141a2864114851d0d7e26945438d59026236e4739862f06fa14644fb9129072e07ea0c3c0cb09ce07dc114811f0d7e28640dd9129072e11948a88e73150e061c5a741bb943207dc11486bf0da627dc074803101a6061c54390d718a9061e86e890d0dd9032e0fb822909ce28e40c38a0d0d322a1c26082a513ee07fc12a81bb06fa0e64065893d1ce507fe11486bf236a1b34739887b102906ee1298077071a113450c82290a3a1ad40b981bb143e21444298857014a4374450888703fe23441628131090a1fb41e942a58d322a1c114803101a6137c4368895111a1e6c13a940314321f4412a817307b6198c1524187947207dc11484e7077a1af454384c1141e0ebc89987c913ca0df40c386948d7b28e40fb86998d7e28641474635871e24a2312c6630ee5188685b901505763a3a30ec76f0d19185e4108c728a43063c57b4231941a39cc54382310d2e1482307c451037115762ae936100da0842290c1750a41182639e89588bff2ab40938ba6879b137c1e64419a9221e7c20c4321830a072210fc21f064102fe23080be8beb1af4420451783523d6a250c4bd0a2d0a4e25082928bc71a6c31a45d38d8a31da062c4cb01890fce34183f28b931b3c4314199833250222d7c69d294916b60d187cc8a4f088448344998932149a2bfc1df12d114760d1857e824f168c093451b846a1872288c4ad109903160ee80c487e719f41f9441d89421072220c6130f8d10d604090e900490fde06a85ea828b)) (q (ReplayFast.packedGroup 6 0x2e3440e8c7313a2323c30682531536026c59c81d50d361fdc36586e10d4e31fc06380c90f36320c360859b268a091205bc051171a33441294051846a2ce410e82530456323c02893f7191102ce30886a90d8e127c05b83150d1a1dac05989b70292008c3a592b280a3094c12b8c950d5208ac64786c7046a2ce411e8c73095a136434e91b518d610fc36e85ef04ea30d41c580d30a0a24a445f8c0710ba101c028427584a608ac64786c704ae32543548235167208f463986dd0bde1a742788c83036e035431a8c0684af08f4118c81d18e508ae11e8c73046a2ce412986c9046221a442e89ef18fe235411a8b3910d221744f78c7f10d623e4436883104a61b243008c8318f20354115879b0046007c3e88c6b02f2268a118c23d046231ca115c86d10620fdc641408b81a6137c11591c31119003e007808a84ab003c4114253801e3242126c00f15d1092e0078ab6847f003c67b423d801e32448d5879b0bbe32546c186c9046a2ce411e8c0723fa4e341c18c3501a6235c0078c910bbe325463f80a9103d08f6641800f046a2ce4351822b10c2236c42d892521ba324436480d51b8e46046358c7f0fba1a9c64786e30bd6180463c4205887a05c426c838b01a6081211ac00f281a3242118c557190508ae10e9438845308548f8422385720ab47ff421fa092407c14f9086840f26fc51041ffa136016c80b41fb968a088c58741f9903a2d9a0fbc30118d244720f8c21d01362d1a0f7c7d927390776363894283af2f3c92a40ab83ae2c440558b1883af029c5de41c7895a26320ddc4f12695061e39082cc808f3edc0238ec68267124c97d40dd81ba04ca0aac6ab1a91054614b8fe8829f053c5c487b3171d053e3da89ca826739b479c80f71359049e4c187b10fca2a5c86241238b7e4cc208fc00f1bbd0476007933e820f26d408081131c2903fe07f8bf30f6a2f3207fc7b30f6e2f4a06ec10f01fa387a06bcf31209603fc7db40d1a0ca043c74e40cfa85e009a066c6cb09d5032e3f690c4818b2fec40e8be0817f17041554007801e001a03fc56500fd026ea068026812f0e2c26b82271b6635b202eca67004f003c01340538602131452e8a53068101464f78c7e808713142308053017e0ec496f850b0be100c61c78b7c8057239406b80d31761007623b8092801f0144021800f006200ac3698a210c2e260452b823f0992007406381f90d2e12b4528879f0f4208ac2e18705015207c443040438086014600780310da6288420f89808087003c018802b0da6288430b898114ae132400e80c703f208d43cf87a104561c1405488050eea010c0188cbe801f00c400785f914a1003e3698031144200ac30b8229001e0144115869300ba136404b8a570136031456e8a250e26047a04bc4d9006212b44c68a5080bb00c4028822b0d261b4c510802b0c2e08a40078201012e0774a1a93e9029e1f0415480c500ba0ce419785dd060613c44ef882c818b1b4c0188a210056185ca1a87bd27d2077411584c9061a252c4c581c70df20c0c1849491156a349a04bc0310da62884015861723763314028822b0d26132411486bf14ae02a404b805d023e177436d8303121a243c278830121ba217445c8499142a2d3c28d8c96812f1b4c114830d012d014641086d3006228840158617080e46ec114800f0d7e3314348805d051e295c0a782a9014a092c181830f020e076402886da80bb2894018c0c50062017416d9421001d031606281f700bb00c425e802b00b9031627380310452502c0074051921a243c86e885d169e16eca208c0c8063014425f803100562e3402ed4690039014602e803100562e3427d82070b5a2b52018c031271a00ac018880b045201742618051132609540a88ad5018a292c23182290d7e320c63581550a4d03160158ad5045205cc6418bd10a4e02d6a1b8a6280a302d40158b3910161afc147403180ba00ac1818031080e31fc2fe86930bb900c6015830300624374486886d112a21a442e80d309be139c02e84c30d7e02d4a20888d16721e6c4c98255075e09d44058ad50fa2014205ac02b180d0176015889880a301746fc40438d2634bc72387728067035430f8dc6805700cc369802b1442107c0218a57046a047c34b8a2528822174487877314a1010e35d802b0da62884019841f14ae1a5c11a8043080e08ac2fe8d6913d5010e35d802b0da62884019841f00a2295a019c6d30056288405a943527d21c8c01984f1008610640ec4043806613c4369802b144202d4a1a93e90e46260411483bd104224f464d804306021e140f780c4808725fc3698a2127d21dd44c082290d7e010c11586931c9629b2021ca250da62884021898114a203544bf84f1286a4fa439184cf03ba0c5c08e87270f96349c4339187074a51e45f083d506da0e344fe40338056260411480cb03b2047c8da8273074226044108033188a034c41b40cb805626043698a210196101c11585fd0d2620842ee8c4481971b4c0158a21016a4fa44c08229104224f45128987188a326c4a5886d01a6137c11588950e4e22343cd862c816b00ac52b86d3130208a435f8a21016a101c115875113d6217448786ec816b1afc028c82112fe0a3c51240339302075c4108c9b144a261c1e68c4480570ef4273803303be00ac9a680c70e92014492a92bd075a032c2618d172836) (ReplayFast.packedGroup 6 0xd4e01386ff01b60de401384f509da16cc02882ab189230542258352870312b41bc84d5087e07b41c582fb8a0a22fc42e89ef012d07b606d8c48823f207462540db89e2009c06d894f2849036e5a4811f19ca009c27885b318f20e0406d84d906f2112c49388bd21ba155c66c411f823e17bc06d838106f20e3c053864501aa336208fc81d004e50ac67240db89e2009c3648381061a0de440b88150e921e7c3e88ba122362074672882b0b662d2463c851105f6112c66d8aeb03da123c08f8c9d0eea121c39380db012d0e0660a802709e206dca12437f860229741da878686fb11c47194379813608cc5a440cb86f21f840654379a1861f9c864437386e61f843f68f7c86e73dec3f38f7e85f74e8464e82fb24a9047e88d811e82eb05d421e8dc486db45d4599436ba2ea2d2c0538c1686d306a400743678d061b821b1c36301362d221b1c4d9095a263466c435f851e0d845718af286bb166c2e9406f80de1d348b18d2727d50d6687687290dee18a42ce854085230ec4270829086ab12f4534433f867e014218fc81d197d0c5692a80692579047e0538314823b047c08e41d592020d6a0c8c1d50952064217cc45100a10646053819084171c94105831f1d110bbe17c93d505dd04f65b6813d16010d3e8b8917286831edc5af433f8f6a1edc6844339812e2f043bd8bfa85fb014409a82fc865f4aa437042af861e2d5a150c2af1c363cbc1508f26855f0abc70882a31c1d0abe15d82ae863f15b474c4319a02a30ac65b8e58841715e4105430f88ea12b428288bd117e437442e8a3b176631748d88cfa861345b4497423f8cf64c12102c457115107ee81882a3043d075e3548380816702cc39a8a47140506e60fd822f04362e720d4c1a90a2e38ec0d38f8282ab20745fd40b38e6a02cc2ba85671d1502ce740856f2119025e059800f047e50345a8809700a208b40aa40b592aa441204bc097197208fc05a8a9b019237040b58d830fa21b248d3879b09ce12f45df926318c651a42878be90706328c6278431081d055604b8cb9047e50345a885df19f21b24059800f08fe217c451815519460d6c3dc937c82ab025c65c823f016a37040b5940d16a2360c3e880b3001e46d467a8451037102d611f8097197250345a88d830fa2177c67c80b3001e2e9c10d80b500a211fc42d88a71196328c8da8cf50d8605cc30740b5812e32e4059800f047e50345a88ba70436177c67c80b5189e212c6748be901aa01dc1af938d183902d65d3815501a602cc007823f012e32e4a068b510436360c3e886c9234e1e6c05a891d1945055604b8cb9097a139c1c183890a1a11a45f440b5847e025c65c940d16a2177c67c86a30d92469c3cd808b183a137c059800f043646d486c8cf5073632640b980b517d1025e059800f047e0c245a8820519ea0c3c62784d703ae014422b8155174e31c404b886b08fa12ac25788ab12ea307467c86ff1945075e11f830916a212a41878c4f040a33d4059800f0892025c5d3838b047213d495e81d707423ef2187c30916a208fc278894f061d081610291b5194508161848b510166003c11c823f103a33e4267889f083e313c1028ba68613207467c8309095a02cc0078239047e46d465193f719e2100c42c8ba7062f0cbc028430999ea02cc0078309174e13cc11f86c908ae079411c881d018e4d3467c87d10d521d842d98c1d01860144053838f03720c540b584d70432313c1b48ee2861308fc059800f0d920c249be40b381660c5ca10805081670c6467a823f062e0144a178b51197208cc18f8ca3016633c440e835519f22e9c197c4f30b650c7e11f831700a213b42d9830e863308fc18b8051285e2d4465c8233095a2f2465184d5087e207467c86a90992262444f8ba7189e0e2c18c4317877a0c7c18b809b04662d4218fc23f06721b1c18f8bb916a10c7e65c833913a22e9c10e823f06720ef4197831f194621649fb8cf0867308fc19c940d16a10ce611f8cb90d924df411f833919464e845d38cf5043a063a19cccf5067e2e9c1188b5106360ce4678433f927a32d445788fd1a0e33c4507821d16a10ce6668823e865f08fc0288439194646d467a809b16a2063c9e28cf0863f0c5c65c941319f21194028897b278a08fa18bc051047e13d404d8b51062e2e9c9d08ca3016621646784317862e112c25484d90633141445e90dd1b3a33a218bc23f071e0e2c60e8c4f09e206dc1874315895a1dfa059ccb919462d4418a80510466207467c823f19a22e9c49e80b319e90c5665c91bb061f207467c43058d921274180830511da4d2a184c1370dad0c0e40e8bba85fb014409c8b5c85b713142d241b98372198428f42cd819a2d0c0418018858b1aa46524155898e4d8c0aa92bd13924952155cc49071632ca00ed26300390aa694691aa854b08bc2568d9284ef117c13b4297a8be1224934428f83be0d841d985d484f729942d4923081df257471f8ecf01de3c6a13ac6a70d19095e26f80d30e1635b2129ca2b174d08f6595939116a102760b9809c846b0784342868903c600941ae806d0cad08c64b380268457435c41441498b1e181205bc6c924021b7a028c25300a2505c64a405184a601445c680b702922ce205bc25300a22e34365937b03ca02dc56a87fd19121f240b187b3026e0bfa0a4c967046102de05b8c8900a2)))) (q (q (q (ReplayFast.packedGroup 6 0x112c1e68233161d1036662839117e108fe91f823f0d8e103429e44b38c02009a0acd42b004d039e04c91e902b2039a258c6c722fd12be377855e895702240e244a381d2039c0348dc089333e44839863d21050b5616a82d70415092e03d80790495078636881e0808713a402144918e02367a056c0ad0ef616c21edc7a70b4d0f163a486f6877312fc9af41e1a4aa031c9a692bd07b618720e2c1c3004e078c23281c5271611ac17d81e12356177c6c186e50d920f143a492530c024dec8bd87ad2682025c19f83b922ea030c77e447d843a0462230cd83004d10f69e28026878b46ac37293bd138a19ec2b042fb928e009a0f1c0270386078c17d9167087a4ba217dc1e309220bec1e284431fc510b61bd880f28c1078e01381c308720f1401381c303b2078c23e815083c7070c92a82fb078a026c013846108e6505c3648943085a041a0f0c1e303c20202216c4c50d921494182849909e210b41d18fbc8933289c40b41078186041a230c2fb078a009c230849f26f61b843548498893f1b240134499829e1f247f3449185f60f1401381c3038a1d8c2c3858d0b1e08fc2b081d902a24a449418461274218dca0b814f1fcd0bee01386e5004e1b2417d848f804e235c30244899fc63f642018fd2890f4e0c240c67b11224ddc2b042fb804e1b244a1848103b20f1404d8075090e0bec04b8119197d0bee218802701360f1424081d9090e1b244a1807505f60e4404b811917d90bee25684d905f5121e3618075168a136458f839116ae035453988d28903009c0e18438823302a406a85f30232211442390dd10ba11fe5308d9c88731b1c37286e10b0a4c1a1e2c09b08720f145878227168911d623a8b00878b10e411983c488fb16143724475844e2c5a238c6a51c71117e3728026889b22449c143678cfa0d9a225c227079911265cc82331615110e1bb8b76887f0ed45f0443d8386009c365821509de32348b342a38f2e3b7476a8ee71dca0a8c19c44398386495221bc5650a59036e2bb80da80f701ec06d442f8bf6036a215c5f701b510762ba80da882715cc06d440f8ae2036a205c56f01b510262b680da880b15ac06d44038ad2036a1fbc56701b50fce2a680da87c3152c06d43df8af2036a1bbc75501b508be8b8837682eb08bc0ba429188ba0a4212bc38704ad086e10d8402859b11b4166435184660d4218bc469062d0a4e24a829287bb1a2c1f941878e8e061a1edc64f0c310b16162802683df1b340f743d58b66009a198c3310ea50e9e1d3907687a7014458d8c10879f0764a07811a879b2d141e2c21d173905460a88f82877f25b44b243b9860212fc27184a4876f1a9c1a28ddd0b9d034e06987e316d5034e06980d517850cbe363832e86db1e5c19c80ab12ba3b3a03cc07901b5041e3cb819d04a63b3a06bc10701ad07f60fe836c876b0e441c48c44876707440cf800e875f12441d4c0db0eb6156c5d6436983920da21d3c9c11d1d05ce5ce817319950e76354802683234fa40c84377a2aa4a6c1bb434f8a92036a0c9c4ef22e20d3c19683f903250e067b78fcf035e39e21bcc7c90a4603fc7b743639a4a04d4965431b95e6471a102c20508b211542218ad8840b081441c407d80fa036a105c5990416036a059c5950166036a128cbad01b5093629480da82e3028437340db82e2036c65940438e76010a0c8d14902c505c604d8b49032205c4126817101362d24116817106364ed2126c22d049905c601381710d96235c01381711e963394128809b1692525c66a435b97ae009a18dc6cb0322066e46b800e82e3009c2ef831b04a2026c5a4817108fe33920b8cc79004e177c0cd8ba101362d241288ce521fa04c425e802702e232741d8845d077e360a0b8c19115d6137404d8b4904a2339487e8131097a009c4bc8171088a360c3e8835b236621ac42a88ab08120e9c1df846907be2f921adc6c519ad066e63180271b0646ac3a485df193a2e840c88bbf27ee4a448bd811b033605e47c387ed1f090d4e2ef802684a3009c2ef8353174209441558cd910b6437408d8527063509461a9831b04a2217c42a84e706c631ec25e8c630a1e3274218835a86c70d4c5d08cdb01362d2425d831b10be23c409b84030bc632748da811a86b7026c5a48ba319ba05c45814353804e2f5c9d2431b83222baa18bc39b04be366a128c31710be215401382510bbe0c6a128c31710be2154013819101362d243518aeb19be114412885cd02d637045d0431b804e064404d8b4915da3384128816b02e637045d1431781362d2442f88a3032246d464e831706b62baa18bc02701362d2442c87b10f6a384c9fb8cdc85574fdc01341ed81520f820c8d421032227449da80270d724fdc3e485cb1fcd064601381ed27424ed42328093282606441de93c51b0646ac3e485cb0fb63f3c3f98feb0ec61d6c1cc916c83db06440138c9d278a177c04d8b4902360c6c66d4191a84231e208fc4dd1319036e04d94251692047c06d8379004e13d4203835303b207b426b82ab182a064443488bf1ada249c5d0844b062d0d4e06d8c49071646d464e843f01b630e45a484ad06f2141445f8191823e101c60a885d06f2064449080512376336a08fc353023e2d240138ba109e62904a12435386c6025a08fc381193a036c04b8353023e27bc430884901520de41c58be719b1) (ReplayFast.packedGroup 6 0x2f6c25d811e8067026c00682170f52085c00683c3014a042c04d800d04d617bc1e680bf072201ec65f8b9d0066326a05fc217001a009c13391e9002a01b4074826d0216026c912806904d617043d0879f0d920dd41c185b706021a9c0dd876302f21a3420a8235098a0cec05f8473039a18ac0f94235868609a448241798216003411a81d917b22ddc5f68179069e35ca136c00d0136085c91291e9002a03a4180838309e22212135c217001a099c8f4806d0ec6082a133c03925d1085e085809b042e31941c180b30602098e278946084c33d047a184031e99085e10b810b001a089e1138cbf01aa2e72113c39117da03545bb42178216026c1138113070601bc0598f45042e3d0406d87631e99089e0cc8e0c842f0c042df83471a5a124c3c0419984ce042e00683830332043c07e8109028e026c10b810b04c2098c1138265838a00e43ce426384da37da130c10b0332042407e8eaf004e066408780fd022a026c085838304ea098a085c2171842051c0cc8109021e0e0c00680e9078647a42719125229a267c135826504da0e0c0e88261021607246fd8589231e355c6fe8e0b0c6e0a7407f4265842e308400691e90136051c0cc8109021e445c3b181711c0d085e00680270136085c1c180e923a60f0c2719125278a059a130c027001a0e0c0858e070c0203a41e184e3229a44941c1899f0f2e09ac4ee8dfb056a0ce210bc2170136051c0cc8115021203f40878027070609841328275828e0e0c136c1c5012509966fb82639c2e18048fe80c284c303f4087800d282a089e3b181711c35085e04d8383002a002421e93d702cd085677c8eef08063bca109c43b024d06661c18ad303320e0c8fe808683330e0c0cc809283b73fa47e487eb1fc506ce8e9816683330e0c8fe8027278a06cc23781c50706138c8a691250f92076c0cc80ff04da4da418541db801a0e0c72089ad020a30848f48ed0836711bc0e2809b0706138c8a6912526de06cc21e87c91c8226b408281db1da106ce01384e3278a066623781c5070645348928e4301fd05c6221837702bb087458f414787062b4a073c44b01cd03b674683f71d2d011602285bf23dd039e71a8e3d080638da071c1bb065626fa06cc0ff0722237202cc449044e0162068c307060202f202cc21d1681003601386cb001a13cc92a91e100b206fc0504059801a009c27986cb23c2016459480a1814238ec0828eca8143043c0848e0480b3003402c8383004e09cc05980d103be4af436584f31b6e0284352868d0c260cdc8f0910d036e4e8448d81d1219603643818b0d0eca042490940d1801a009c3658059070609cc05984f323c24e8448d80e32196034406cc2f101da0d12068c00d00b202cc013838304e6026c06880e32196074419b86cb09e64784886925501b206dc38183bf0912042419f87c91df9038e95e86cb09e636dc050809b01a2495406c91e102f6077c594810b01c6098c1718ddd0b2e0ebc13a860481c713cc3658b29036e4e8448d82f3068a1c6c07692d312862064a24879081a31b2c0ef8919030a084c6468b7b09261274068846d01c6059c0e4815d1255038e3528611275a05c434640d19232127410981850d96359c9d381cf004a039c04480a1221a12042e483c0816725c421f4059801a0e0c02c8ad3010f021c5ff838d178d021e1c3838917810166272838300b10036013838309de24640598301045e03340068b4301be085c0718087059a03440db81470f920cfc7f341478d4a051c29a8633088218da068c00d01c60b341c184ef123202cc180822f019a021c365894301062d0c06f93a103be0a240db81bb2892488c2d084150d4a0cfc06840e3870613bc48c80b3060208bc066800d04c2020c365821527420a240dd8dbb225e1f7c17782f30f561e9c0e082d509060ea430289e7036502ce006838315a60334006809b070602cc132941709a102ce48f8b4280df0c441c8838d18210036277891927421b2c0068f091b7606ea006c06f04ce4e8427789190166505c5a180df019a003404086cb1286085c07181990706165c18580450092074423980530f2e0ce47f240b3842e13bc48c806f04ce038c0ec876301661304188cbc1071e2f82059c763042e13bc48c806f2742038c5a180df019a0e0c18093390622014c1bf9467008a181405943118ec6099c239824789120124401406f80de4e3419a406f870613bc066800d1686037c365821512324e8404d83b7128602049c680c302160c440378247092e47ea188d12526d2162402681c1012501be061914d0f2e165c500831100de0c2c5e043b789de24641c1914d023603342ae876309860c0489484bf038a12241058347008a14ec2de85b5076d130e3b184c117da0d3c7ec44c1871a308c1bb834f1fb5112e2258fd5080a3f6a225c40f01b63f4219acbd70136030c08a81091dea043c084809b01862d0c06f80cd001a18140408e0484cf099c04d844a84cf026c21f8115021203f41c183cd004e13bc10b8b430d62037c36580cd042a07642608be1168a32fc1c686c118220c0402984c504ce519c02280b90686025c3ba86a10b3635d446c89250bd217943cd834f22620cd40a944c1887e0f3435881d9004e4e840668b4301be085c084805117c22d1423984b9081a051c0e8808525020ddc3b18ef888970e441198b1e879b)) (q (ReplayFast.packedGroup 6 0xba41768e18805b009c02f806905d20bb4390871f0e361c749648055005a403c848908f06261ffc61780dd1fa101569648e491d0a3a0c18987ff185e037471a402d8e361c7c034805f005a043c7eb402d8e361c74964805f00d21c8438f802d021e3e82016c71d0e361c7c390806900be05e414d802d06261c5443980eb1a3201541a681c70ffe066a0e3d16d2141066e03482e90e421c6c61789fb0716334a0bcc2d705d240cc81a8ff50626009c3ff92c9185e3ebc06ec9fb0a06334a02fc75900be1014034872120220a6c38d82ed01ba347c43b892306261c740cd90b280bf0bb474482d705da05e402f8e5a82f321cc03482ed0e421c6c38e829b02f2347c74d417992820bb47278e2d1b52140c12a405f85361d6438e871b0e420bb4034817900be03ac68c924d069a45b4728806905da1c6c14d916d1d420c4c68f88771246066e0cd86e882f3017c0bc8ea3006e1c5443980eb1a3249341a6916d1d49066e3ac92f103331c8408f82ed0e3e036480a806905ae0ba438d875905363a3c07c903b21721c5443980eb00aa42ec9a4820881f3424c7478405214503b60cd909680d30ba408f905905d20bb43ac871f00d24c5c8bb871d0e36009c83190650ffe346c36392c920a603b47c68f351f7a459c37082030d4e2ea2034c06920ad03ce325939e81db168c16b82e905da047c390871b0eb20a6c302901501e60c344dd805b10e603ac07c9059033203b48b683710996011c69691f323d1066691e8d1a81f31d6408f82ed05d203cc0eb89bb0b46181437786ab0d4a34b48b981b90eb2168c302871d0e3e0bb437782e9137634b48b980d105361c8408f9015061a016c43980eb05ae1c6c076916d06e2131419f40ed81da3a1c72c93011d2903b620280ed00aa40da079c5a30c0a1c6c37780f90b56168c30280f30332026c06141b99cca101482a40f387f245cca5780f281f3416c749819b07f203e47a3419ba14e101474941999c06101477840dd81ba3a6a0c9c023037645b20bcd013080a394a0a0c1191a11047e013871b0bde1c7c3ac842f1ac6025a08ec1f91689046640e8cc4822b379c1ef8dec822706e408981b9055e32fa089c30f16562c3c11b8b2e81db101420e90a881cf1ec416240d181a242ac74b84052131038616780e081cb0d0459d40e18d8e18e45aa856081bf025c681877b1845037620290ae81b3405466180371cf90346068909108163a12068c41d01d902ee73b907d081641d205cc13702722c12059cb5f026a02c66458137167502b67c981ab20dd029654192971339028635089b126f202b2040c0dd135901b63809357256101ae01386c9033501a6733840520a5014e83090530806415a023c49324fd00ce2e1937903d900460b18378800f003400880e9006600440068007070601bc278830100d6474c0238099105a02040368592808f003402340338022009c04d800d000e18043d481c68023009c04d8007070601ac0088601006602ca008c44700220e0c03780b302320c04216401180a60044013809b000e01ac03480631a5a1804223406980d6014c05980270136001c1c1806903ba00ca034c06b00a602cc008809b001a0e0c39e80d109e21e02029c011001a01a4023d1e900d5004600680b300d6009c04d80070706004430087a9006713c40524011801a06640358007006600448f481d900da0542019c06f01660c041c18263088d00460068011013201aa008c14101c9001e0198267040a001c00780790022011c0198478808f02847194011806611e40238033000e003c03c820504ce38cc07e82170442385403780b303e61b2c00780791c6613bc008822913920eca023c603000f08141338033008e092c08e822b000e0df2023c20504ce00cc23c804700a6028608781151cdd014e7e381131c65011e0198479016601bc353820504ce0e0c0298047017202ec2db85c1052602848f88fc881430c040ef86cb0afe297411a868d0f9218542ea40478706011a029c03308f21d8c03780b306021a9c1028267070602c43658193046a037c07080d900a602844b2817881b313bc0ef9119017216dc2ea90810d1a1cec30a80d881631d8c0198479024e01bc13382270fe202c408f80bb0b7e47c4073411f84ce047c050423589de3ee410c4047808e085e08781091c01028610b823501410816019820484cf00cc04841f3973a0e445bb4119821602cc03780330c720e0c18084f11b7a51842c940a581860c04770406b8216026c00683cd021601ac052838300de02cc08c80c4814b01ac006810b013600cc1c1839100de02cc65f8b9d1936371c4348119168a029466941198602230c3c79308814b24dc42e80b300de009c1c186a3097643f40988687081a2e5402893090eea1042035c00d004e042c04d8033038e089c0528391197e2e745a28097023217cc0548075054e3ab40358ede838f0e0c300806f079a02cc0528391197e2e745a28c9b012e13746e3898d10d2129c45c911d0eea07b2052c0b300de029404b8bd9163e2ddc5f684d5038d02961fe80a48067042c04d800d079a07cc01940a1842e39fc2018e88806700cc0504235820a036c77742179df2041474c41f3801a042c88b82271e2d047e08f8179870601bc30285bd0689047e1c18a0112ca176c98480b2817f0d1403740a597ba2c5c5b88be317aa) (ReplayFast.packedGroup 6 0xbca106c6c5069e45ac10640db9c763f8c06d8fd285631d140604299804606ec9a0428b873a2022144d0611cce103c82b4147828e41ca125c24b20c108ce7ca8f9308063e620f9c475046607ca13fce3b081e3f62131d0f1087507ce10e8b7081bb117c0338547070e0cbc04481bf22c609ac18784ab22520b3c06180890b1607cc18884e3030a502c3e492f3077e0dac06e41858b1e117a0a3d07f080641ba05dc28908bd019e13582630176019c04480830a8214fc25782b0819b087411e40bb84fe019c06680bb05ce051a05dc0cd04fe019c044809b048e017c14581850709017e044848904d60c444e8839b0f2e017c05d424784d6098a066c27f00ce02240669377048d098e1288262848f051c0e1837e828f09ac0a3808906220df20a3c08904d618441bc81bf0d3d033603380cd05c2051c0c282d8828f09ac12340cd80ce022406681c30709033613f80670112014c066865b030a051c14540cd80ce09fc8da8299019a0b66049828b84fe019c044848901360f3213fc067002602243ad87452116019c04480130eb61d140d38741074e06fc16c82ed05ca0bac14d9057207241cc8088f73216242d42a890eb04fd0a2618981db84a21812033c06703b6117a033c26b00c6019c123ca0b0cf6098a0edc1c50512021401c803b274e076c7e48eeb01e2445c79f41db838a0a2401d81cb274e00e414591b5007a091c31c865325120fdc1fc81db07fa411414f8b15080243121fecfe303ce3be20edc3fd03b6079c3f58efe87fb0ae458f43f987fa0ae47ad8f791eca10041fc43fd9efa3d747b38401053e0fe65b7821d16290fde1458ed71ec641141fb81e71f450fde80b901b055a100458a4247810a1d8c0e2803b274e00e41458085048e05c48564289811e16142c790ad038a1fcc83941f384d609a41448611135e26cc1bc81f3011d0f4e01f80670b010a16245888105090f267b98f7108063dd21e0cc11014e2d121dfcef90fe63baa0f8c1f1173d0ede5ce8b45197e12ec36a43b3867202ac77343af870621fc03741ed83da236447190dd10ca11fa06ec0dd01563bf21d4c61106f10dae1b587b703f90e9e06081a71205049e3298126872b117c189858313710e461bc94430195084e3a7821286fb157c9bb8212857f0afc849908b0812426a15fc2bf2146100c85b42bf87ee104c85642b183a618440df837c839b0ac415f9016804f073401341998332009a066c0cd004d064e0c98026871b452c0134389a592009a070c0e1004d08fe11f802681c7038c01343878872009a1c2c487004d0dfe226802686fb11c40134379a57e009a1bac4b1004d0dc69de802686cf128c01341dd83ba009a1a3c483004d0d0e1b3802686831494013432f865e009a19dcf4b004d0cd635c8026865712340134305860a009a05bc0b7004d0c769bd802686274e0c01342a98552009a166c2cd004d06ee0dd8026836f06dc01340238046009a188cd15004d0c3e4a18026860f48f401342f7937e009a178cf89004d0bbe4c4802685d31cdc01342e39e76009a16bcb43004d0b566ec802685a7352c01342cfa716009a163cdc1004d0b0670980268577377401342b59ac2009a159ca9b004d0abe6688026854f24e4013429da52a009a14ad367004d0a4e37f8026851b505c013428b927e009a144d23f004d09e63e7802684eb4804013426da356009a135c6c7004d09a6352802684cf1b2c01342638dc2009a12ac6dd004d094635380268497414c06d8e66846f268401342358b6a18a2115d22f004d06be7f281af1d3508a6116823c844f019c9604223804e132c9e142218b2e094210fc03725fd085e89f843684134d2c013420589e21062101c995259d07ee032893283e706fc14541d7a71a03a20e9c6cd2759073626693cf10121ebc3d38658838f0e2c63340dd81ba088c10f41b9829e1ecc47941a78ec6004c8974115822a34aa0c3c187058e41820cdc4531001066694e8d83074505e627983d4827713746b2411f834e3af2087c10f20063aac0e982bb17de3b92087c2c1054e0acc7698ea917de3b6207cc07904420a52050c59b014102b620180ac81db12a44298855114223045e540dd83f6403206cc13b0a89029603980a481af12f4234945b04be2fdc2eb8054819b020c06640d18e8203063b180130eb502ee84e90c1080642ba02fc23d043a094a02ac39b272d00b663e900280271c8408f8055202a00b438f871b0e3a1d64386829b004e4b2400982d305b2492c06080d101da21dc49187ff00be0c4c3be8c2f0fde1d9c4dd80d7166e02ea02fc1b920a1004e14d8759023e00b402a871b0e3a1c8480a871f0de21bbc364805f02f20364175855f021e21cc075801322da366440b80e901ba0c741398d1920a90366364871b0e3a4b24390811f00aa4054016871f0eb21bbc386829b01b203e468d917322ee284c1d386dd051a1aac0e6827d077a2fdc12d881710e645b4075801281f3015408f871f0eb203e20bcd02b0fde4102087c29b021e41b484b905121320c4c27f83c907a5043e01b805b070a1c5c82f8313217d030680a80d901a21c5c8369071080a39ba009c34d0536346400990710fde42aa009c55f07f245cc17b801300120e546b180c11a750376249939480d300ac40e870680bf00b48d5827922d901563ac8e31091d00b60cc802d262e))) (q (q (ReplayFast.packedGroup 6 0x117c17d858f09560f347e487f31fc500ee005925501360f341b882690016019c0f1805f03b2026c22f81cb007601c40fd89c500da1d246ea9341101e1dc43ef8425139e0512038c05f00ce0dc422f800b03c609a41ce867903b2076c2c2806d08be002c0f19277003e20ec3b2406d80160e8c0a8849912a613f421f406786e2117c04481da80bf019c1898547137100ae128829c8017002c22f401784c2122407882148017005c005809b00da09b41a9837128424fc48c68a0904a212fc30280c30f2e0224042839f25e62514015866701560efa015c2530672033415e4017801601b4049400b8016005c015805f00e2127c1888081013609b4230837123fa024c89a8dbb04a227d4061846f04ea00243a6810b1c8a0eca040c02b27ad01c6015941e80bf002c00b82210056024c23284e723f60aa424b822e805700ac17d405584a20dc2024c43d264900ae00b802b041612cc1108049087a11aca05932f13522fda024c3410092477c16382b309ca0abc0bd804500aa19bc6464055802e00ac10584b30442026c2a281670de6074450d932880930d0c00b802b041612cc110809b00aa11941dc935f135207440e780c313ea125c024817d086a028c074839906ca0b0c055921280ab005c0158221001611846dd83710c1209d2015c09b08be0b8c2be802b00aa0da4230846b0016456424f831d04f90156283850908ca11ac1a0800b002e0704038856322ae1bec50d84a5008a0acc0d0812d0721011604f836106cd00ae0059155002e07440e7812500e2158c8ab802b03420cec157821280571384213849526bd005e230800b002e507c6dd8ad324d5005e015941308ca477c00b845f034e12cc02282eb07360b7c3cb809b018603a424f826d28420c74324805e808b11940e7842303a2504c8ef809b073244a425082630406276406580c31b2202ac15a80ff1e0500ae0058dbb05520e64935401788be1d0c91d400b817610f4022805508d611bc0058d7f0136005c284850706820e541fc82ed01ae0eb40a1839e802f01140c2805508d611bc00581dd05ce0cf419a89d1002e03fc01581d723de0ce40674017808a061402a846b08de1194040800b1afe0cf40ee833513a2005c0af80c903ae47bc1b5810f021637fa040c747231e49a413e81c88017011402a846f08d6002c040936901af077404d845f072a030c2c489e0802f0cf400b804723f50206022805508de0bb2015c0ff0101005e00b815f037200aa02ac04508be160c02a8743065d015604d8055008a06140e781d102fe50840b34055808a01543ae8721030a073c0c58297066a0774101826303a227440a9814d00820bb40658d9101fe033e0558f0281970ce411e8253043a299202ac045030a073c0bf818b031207440ee833500aa1e5c04d80d722520e6c0b39493021901560228185039e05fc0e881dd066a032c04d84bf01ae19b402a40cb819619ec18940cb88be01140c281cf02fe07440ee826b0196030c0209197019e07d2065c335008a117c2c18237145e0a54022818503ba0cd44e8826d2842024c69a82df00bf03bc11e82530dfa087453540458136011421e806d012601140338547048e032c02f8045017601b457e804501ba0e7a065c2470852162c22f406d88de0712022c45f066a049c235806d08ca042c065813d1f7a01148348e690f9248840ad80f705d22cf479b4045866a049c235806d08ca042c065813d1f7a091c23789d1008a39b438787c924420b3c174857d02e1011619a812708d601b4232810b019604f47de809b02060aac3e48081008a3ba209ec12708ca042c0658fbd024e11ac19a89d101360aac072821d029d032e093846b08de01b44b28465066a274404d8313055619ec07080cb029e03fc072821d1b99032e19a812708d60aac3e4845f013601b47f380cb1d3e040c07b8f01008a3d4a065c9d1024e11bc04d846b00da259423283130cf6038419a82ab0f9219d47f3845f02e215f450581c107ca057409e8bb280db08ec06581c9024e0cd41108465048e11bc23582ab274618e44e8809b03661424283834106fe4ff4252929306160ca4192806d0e5e2812185c0c326de19d41b641b38196049c04d823b03920cd423582ab274627440d980808477049c237846b05560cd44e8814f01fe0c2c10e809b01cb03943da823a8617032c0e4812708ca11bc110863908d60c2c6e6850726de0d041bf93fd0e65032e093822108d60cd40e0865307521f240654127a8420aac0e781d1066a026c3e4812502ce0124093822087f3117c197933d06fd0da61b484ab03950fde084821484130e74104880887cb1fb47bb419b8d46066a1d3c4d527b90e1e1f28162842f1c6410b825c823f3ad408f8e04870b52a47a8437d81fa1222150c07b06ee3a6207ac31901ea0a820e9c1d1007e1e7207dc3a903a6023411040f581ea03ec70241b3878606ca104c49304110de62f9809682db340c67d816d16ae25e49dd85e2863f0c7c68143098bde117a059c36505ad02c605883bd027202ca13fc27f1c790bce2ce859f0aa6156401242639aae462c235826285db4e34175c30904d90b9e967899528860b02039c3b100e63284a46402381a2069c01140f384a216d40794223807247bc111924485cb1d043b482990aa50b860d881ab1ee6344c7ca41298c2204a216cd24b0abe) (ReplayFast.packedGroup 6 0xe400181a30136076421e803500761e64021850b22b200f486187c30442000404483a500de01b201ec0130e3a0ebc1d29064807700ec01e83a3087e41949419060807b0c341de84310536116c459887504be348c51787c303fd00ee1d0827320c228bc8324035876213b41ea849f003e1e6c3f487f3086213fc22a81f909f213dc280881d02aa050430689f102d6273c4b9818718ce0fc412b84c5185d00b61d2806f20c9000e012800509da0f541d8849f054e1f5c3f787e9086201ac22b831d007200b408c8ccb02e6183434d86c30c86000c47b8b4511de131c8838131075500b66668cc70c1a0fa48d24025800a1fbc3f9843123be00940bc832b00d6115c01681d900d6006e6698b45198a12ec8e4801a805b477c0bc806b06560ec40ef849f003e0a9c3ed84ed04d2334c5a291c9005a09541718cbf1b6217bc04b80a1182100b60ef82a70fb613b4060807300f2000415387db093e430c71d803f06b100968ef8016803729642d7401785f201aa002c00b00d611446318050800702d42d740018912000c002806b0002477c07e8109002e098404c8214800b000c110800100d600ec00288270036005e11080fd21c20982002c0010006003403540038006088400081a307920694119806328ba0fda001c2210002019c945806106fa0982000c0530442012c0ec8003028e0004033809105360b741108003028e02343f9822100ce4a2c030826100ca013c80b90ad21363e6482182410e3200dc48488811106232443a805b04b60c341de81650c3614bc2d1800f189a05bc10a80950c81000e03892568003017c02581d90442014c21887f31eea42b484d83f3069e0f840029017078e000c439887710f203ac421884f002e0a6c168904312120a0c7cc83fb00c60c6c04d80830912000477c802502f60162012c0250342026495e401781d6012c110805307460d34016834b06ca005a016d0ad005a34648214005a13600d411082cb05ba00f482183a3074a23140478243069a0ccc1308063042a02547cc812107fe0a12001c3c70aa2097414d830d0749000601a81e7000204fc1268003000a0a0437a80ae80bf088402981a324ae017c0a3404b8442014c005806b24ae051c025805f891206c41e4404b80a608840059257028e01ac04682c7091206ac7cc80ad05c100e61818b9c80130b8c98c8251062600e40048221041616f4259802104a201ac1e7807d1d123a641a79364809312ec669403980420a6c01584b301210086171802100920024010829b0ec6088401e807100ce1e72010c45f00420a6c2598762804300240108039041616fc11040398042002414d803900ce099425985910a6602da010c2e3004100b602f814680430024025806700e20a6c0e98017028e0afc88b81cd0bde00b4010805f80be0ae41568ff708063fd202fd017053e410a025c00b041612cc025809b079a01ec13f404b901a088410585bd0966002c14d8021017e0a22010c00b01660e8a00ac2fd00d50026171825100120c4c39c400984da0024158804b0042017c925829b12c21ab42108087074a101c1028207032613c48da8331002a49d202fc29b12c2017a010c29b0096258415880090042017e9cf87391a4e021a010c29b009625841588009004246d404d847307ce0c8402f80da80430a6c010404b8562091c025408785360e8c1da824a809724c404f40098536499c00482470e71002614d83d32496203404385b500120a6c15d872d0096259413789d50aa61d3c04e826b06ea19544f4409d853616f41e9825115de4d841e780d700160acc052806b00fa027471440d78536349c1d1408780120a6c04380d70e5a357417840d785360f4c04fd24b1019021e14d83d32496197c3ba82c9220208fc57780f480130a6c1e9924b001216f404f400985360f4c9258009013e035c14d83d324961ab448b80870576012c1378b23167e171c099834705a61a0457793610ca208644c2408781ae245c2da829b07a6492c1288513068a021c196837b04d645fc34685430c9a395c1e140879c8a0a6c04340d7a4960a6c1e9872d15490026925829b07a64d2432880090a721cb42898e4501ae040418c40d7824603cc1a2846100dd002693a8009002a1ce4135829b07a6150c179917f022a245c12c409f960e027c83040cf85820cfc0af40cd845a0392065c81d076e025a051c389036e1e5204fce6707be4162040c309005901b604d800b079a3ef2016c00b1f7a026c01691df079900b604d806d1f7a0204038905909660214044800b01961ddc0f98945005a031c8b6828d257a0cdc8ec906317d60ce2016c081010a026c005806700da3ef4044807101961ddc0f9894520b212cc016916d051a4af413891d904460d141d9402d8102022404f800b010a028c04d806700da3ef403880cb0eee07cc40c828d1b76178491182710059032e036803b010201c404491632329028e04d807100ce1d7c9d3806d1f7a0204044800b03e61ddc8a981ef052d027e038904c8103020482c806d048e24c402985bf0136002c0ec80671ed2415c771834f1f7a079c5ab40818c0a4162038c1c3007501b6005806d03b2091c184814920b101b6036863b118e026c00590571f7a0d3c02c806d01a2069c40c406d8b1e0c2482c4067837e00ea02fc00b079900ee01d805f04ce395a02fc00b0136)) (q (ReplayFast.packedGroup 6 0x3a62000c029040200ac259809700121e6c00082f701d100060008023005200ac259809700ae1dd4054800b034608740f280d5002e10f475389f901863c1402481370281005e014802b0966025c00b80088057000410e802301aa00ac1848f14805700ac1008023000208740f28379012e1ea40548ec880530004011800b00f211f403940178f3609b2005c0010046002c26c84ad131a01ca005c00b000e0b8c0008023012e015c00487750f36005c4c684a70516007a00bc4d300d1002e03580070176005c0058c9b005203440d3862c8053008c0058c9b069e02ec000821d00522bbc7ec4029804603547a68377148a119c5f0400b804610ac000821d01aa083433882248013000410e802301aa1b1436a824508f6253447540018136019400580230402467c0008379012e09b4004879b06ba2cba004c001012e019401180d50d8a08041a9826d16ce00a43cd8b2b0d1e0912000c20100ca002c8cf806b0006008c06a835308c2000458f807700121f54097811a80030194136879b08c21f44100800b233e01ac01180d50d8a00040238b2f2362137c4368895111a2cac18b817700a206042dd404780ca11843e882010016467c03580230d8a0e644258051030216ec8da867713220a1c1a480468003019413684610e920d4c3d3807d0f3e0e6442583c5161a20cc3e4805f05b2000203ec06504da11842738353001601ac01186c5165e45b4452922300be12f4234842b01f20e0c286406581360a3408e40238046026c5ab402380fa002c032802300d5019604180651846029c03f81e500be030c06f87971df5008e03e808304da1e6c0328c230006002c10e80790046340c35183630116014462b884b17da0244150407f80fa002c032821d03ca020c61184b700d605b467d8cfd043601fa041c35300f9020603c81bc80fb0a3418f407b903a319a032c065051a13d418f406580fa0192014c30504da118427384bf0051019618f84bf00aa025c03d800f043a07941008d0312be216c273846104da0c1486e8081005344a41cb81f700521ea469687a50306487c03240818402315c4c28d6d0276046c03fd1b5194d01f61a98cbe80f7002c65f800b043a1364256807313de217445f8003063e14140db838b09e2315a039c055012d01c64ab8e3a80df0b6c0ec4027893e009a036c49f290d01a624f881680cf127c34640658f5a398a031c00d0112021404089450745018624f8315058e0acc0ef91a709ce002c25e8bbf24c651a49f8820f073e483c0cc8d42800303ec000405f893e09e202dc4f5022500460d1801080b324bc110401980320b5a02bc21d03d9004e00989aa80a712b40ba404f873a0642025c39d0ec101261ce8da4808713bc1af401d80160072020c4ef051d00fe14d827a807b0ef400581630f9200f4058803f01ca3dda01fc03f077a00f405887c90016058c3db82fe807f342401ec3bd0f92002c0b1803d007e08b435181350082368c3da809701523ae402181d502ee32a2021cbf123463d5a020c22d096a1ed40cd403f96ba00f63dc8139077a1f2400581631eed00ee3cb8eb304523ada01bc3eb058900d62c182b0805f39ec31180e700a100b66e88ef8804b16248c840218252282a00fc4ad0091005e0ec8007801601aa002c041190202f2001c0030556000c13587ef0fd21fcc21880050016026c003801728620814278879b12320a3400f8a2f00261c8401a80c520320fd415b80671d39007e002800b0fe6000c00b828d09e2246413594310f36026c189825101963f8c28081f0802f0a343f987ef000a1fa400180070862002c00b8a2f114a1bc46cc80e900d2291200bc00b002e031c01b40178016203c48c8036800f09ac40890c521921c7400382990f89001e1728208800b01ac00191b50fde1fcc22c844508a20014003834d08be11841368353002e008c8b688a52185005e8b688a52186163c74e81b51fcd001e5ec8051109630f2002c44508ae000c8da8c9a8007000c002800b00d61164222845100a22efc5ec4005800600140358457088a326a002c003093e1fbc3f487f30862068c04d8005069a06eca1884f10f3e038c6dd8749218637cc127892f00460a6c044830f1d3a0c240518ac923b2025c91d8583218e427c85985ab005e015c77e807f01860c9c41e830d20ca226c1c94005893e001400388110412431438d82e4800f0e741779449000e03a44c28a44800f0e743a181690f4608aa002c0070c620012003c49f218a37b486194491b7620ec3d383db244609a40ab87df102e09543a7849b09260fbc00384b3046a0002003c09b012e047405483bf01860ccc12f800720c1001600280e900d20e12002d4491b761d0c2a987a7006d000e24f87ef0fe60a9c00f8005004a000c0108017005a00ec56090c28077278c01bc0e900d23d3a016c09b093e0a9c14983a104e6418404081a7061e03a40618c0e802f000c00b40218006005c24f801f054e1f5c3cc8003004a00143cd84ed0fde1fcc218809b005a0c340db803521861ca439587c92136405c30d826904aa0084062821f119e2bbc0004021806e008422782170c0900d60d38013061e031422780cb192900b601a80130e3a00b201ad0c30e521cac01a82f5044e02240004035874a01bc8304003804a001424f801f054e1f5c27683fb0fde1fcc21883d50762) (q (ReplayFast.packedGroup 6 0x13cc04b845f055e01a49a6883b0e9236eca2486050fbe366403187ad0cde0dbc252800b067e4192005c00906820014000809b00aa001c95e92eb051a277c166801907c6030c8ba892f0545002600091df0009001e000800d0009000602a8001001d001614680170007001c000c0010006002c00282cf0026068c0d4828d002201540cb801f002200240098005000606a40d1800b059e01540cb83970ba2467c0384009801647f4000800b000a0b3c00181a30022004c0d48055032e0a34004810680230d6c005828d000a0b3c21e803d002212f425f80c30039004600584e50566077c1468013000a06a40018011008a1294095801526e201841dd40158022002c272806d0566077c0098005033e000c16781a3002a0e6c4ad847707ae480a00ac013000a067c001801106e219ec0d4800b09ca01b40d1845f03be0acc02284a51a42038414682cf087a00f4061801d08d222b41cf8041009a009440680ab067206bc01d4011a40e002a001c43d0016000c04980110006002c00d833b00421f241638005059e004c231841708360054067852301fe3dda00ac7c90016001416781a326d200541b940118006002c08b801a80070084005801b09c201b40ca82c705660cec0ef81a30046000c25f83970736004469080450949004601387c900160014167801300220e04066803e804f10c422c80108007008c00d833b0042009c00187c9001600141678013070203941168f591f3e0f2c02840118f92002c00282cf0026148c00880ff1c4e06d47b04027801613840368195058e0acc0ef81a308c61424690927b073d008e005801b09c201b416381950566077c0d1802308c6142469084a50e660d841cf4023800a004c0cf40218016006c0ca82c705660cec0ef8005034612f422e8355076243643138043031a12441d5401b80022ecc0058005059e006c5878021000a08b47ad40218002002c00282cf0171006e631800a80131e5c009822913b5001600281a3013610f40b14005813610f400d800507d60f64005845d08d2002425e80130346361c230826d1b761d2417180d922ae0162002c00905c6068c00584bd242a006c002843d1b0e486c0108a1d05220aa2010c01b087a068c4fc800b097a48546c3921b0041001621e802307da002c25e92150036068c6c3921b004e0014014802186a60082014c2e30011009e005884b0026179c0bb839b0491008e00584bd242a006c00481a305820c5c21e8d87000a486c17180218002004c0ce82530f2e3afc70481ad1dd9006e00d800980f2004c00580031ce211a41f5876300123a7200dc43d001612f40d18d870036008490a8c6322bd00860d18d87001612f422e915f03be0acc2729207008a0e1a00dc1dd034627e4009800b058e006c1e183091a76303c01183eb0a0e0dc433d867f14160e1c04b8035060a45d4016401b80160b1c0ee81a313f212f400981610252008418491d31a76303c01a801b0046117407083eb07ce141c01b880d0bb221f41b6830101a5008e009800306ad006e0008469073606741df40138002006c21e8012803f1e5c0ce82531df5004e5d9800b01360d4c000801b00ea068c587919f177612ec009401d80160cec3e482310f2e1bf40fe8ecf019a3c0a00dc00b067608c41ad837104d200f400d8bbf00a1006e005846109ca0b1c15981a3254a19bc049841b0039002e21e800a802f000401c400b8002005c01c82d5002e002c08e40178002002c00b809b161d005e0ef801b00ba005c0058b44802f00040058407003e0174595838f08ae08e40d18b0f02f2014400a87b701da005c040401f80022ecc005841f16b9006e1ce81e0802f12cc0ac401380063932005c43d0016005c00d80130282115c11682a51476008c0b5885d117e207461783510cd2052c0288cb104ee01ea00dc001002e002c00f843d045a07940d18b9d198a334c34e813713e61ecc42d885f0006006c49288f1018e371404084f303b2188c3cd816b0422077433580c9012e091465f4013801610f40f281a300261f240b1833f002a3dda009c017001610f40098141004708b409b949f02a9004e00084570016007c21e822d02821a741528a3b1c9a05ac42f885d00ea23c445f881d177616e4063802319624bac02983a703b20e0c0e380130409008e8da806e802f002c00f843d045a214c42e89f30281002e00080170016012c5ce401780160e7421e822d00460144014869d054a28ec0c787b702d6217c0ec885511e2005c01340298002012c5d940238002002c21e8407058a0e3404b87b10f7a1a844f787af10be2154478801702f22eca00bc457045a0a9409b86230b5e05ac040860b03b21554505400b80020e7421e822d03ca068c001800b173a33141e08c1103be1a7409b81eb096e393442f8dc500ea01e4478816b005e182c306806703b20c8c50581dd060e155401a80c307ba0efc08f8493092e0e1a005c001000610f40f2800b02f20f5401884f100b5002e2568003087a08b4028800b014e309c34e8a3b02220d8c42e8485020a269a005c1a303ca10f400a8051045a005c04b800b095a000c0f4885f10ba215445188bf010207740ec84b90866309c6548927090a0f443d882a70e4e0e2200bc00b095a07942d180a9018600cc3ba838d009e0054759400b80022ebc6118cfb02f20d4402840098fda) (ReplayFast.packedGroup 0 0x3000a2dd4000400380aa002400080050682001c00192bd051a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30922 : (runProg 6 (evenMask 217) (s30922,get4 s30922 0) p30922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h44 h56 h60 h64 h72 h80 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30922 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3183,Z7501,(R u1 Z5 1)⟩,⟨Z724,Z4388,Z724,Z724⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨Z2067,Z6720,Z2067,Z2067⟩⟩,⟨⟨Z176,Z3500,(R (R Z7715 u44 44) u108 108),Z176⟩,⟨Z959,(R (R Z4679 u56 56) u120 120),Z959,Z959⟩,⟨(R u29 Z1471 29),(R Z5627 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),Z6842,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3733,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1070 93),Z5057,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u64 Z1625 64),(R Z5830 u103 103),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2515 113),Z7024,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,⟨Z1200,Z5229,Z1200,Z1200⟩,⟨Z1848,(R Z6309 u80 80),Z1848,Z1848⟩,⟨(R Z2760 u56 56),(R Z7296 u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u60 Z3283 60) 64),Z7567,(R u65 Z31 65)⟩,⟨(R u8 Z782 8),(R (R Z4455 u56 56) u120 120),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1404,(R Z5483 u103 103),Z1404,Z1404⟩,⟨(R Z2158 u44 44),Z6750,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,Z7763,(R u65 Z233 65)⟩,⟨Z992,(R (R Z4917 u56 56) u120 120),Z992,Z992⟩,⟨(R u93 Z1493 93),Z5675,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6874,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1120,Z5088,Z1120,Z1120⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5982,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z7082,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z564,Z4184,Z564,Z564⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5273 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z1920 u103 103),Z6382,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u127 Z2831 127),(R Z7401 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3361,Z7609,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1421,(R Z5534 u103 103),Z1421,Z1421⟩,⟨(R Z2211 u44 44),(R Z6790 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R Z296 u72 72),Z3616,(R (R Z7818 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1008,Z4961,Z1008,Z1008⟩,⟨(R u93 Z1529 93),(R Z5730 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2393 45),(R Z6932 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z482,Z3887,Z482,Z482⟩,⟨Z1142,(R Z5140 u103 103),Z1142,Z1142⟩,⟨Z1761,Z6062,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z594,Z4235,Z594,Z594⟩,⟨Z1310,(R (R Z5323 u56 56) u120 120),Z1310,Z1310⟩,⟨Z1966,Z6470,Z1966,Z1966⟩,⟨Z2990,(R Z7429 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,(R (R Z7667 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z921,(R (R Z4608 u56 56) u120 120),Z921,Z921⟩,⟨Z1442,(R (R Z5573 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u45 Z2297 45),Z6815,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z343,Z3677,Z343,Z343⟩,⟨Z1029,(R Z5004 u103 103),Z1029,Z1029⟩,⟨(R u93 Z1580 93),Z5777,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6974,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z507,Z4102,Z507,Z507⟩,⟨Z1177,(R (R Z5179 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1815,Z6134,Z1815,Z1815⟩,⟨(R Z2678 u124 124),(R Z7199 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4300 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1343,(R (R Z5369 u56 56) u120 120),Z1343,Z1343⟩,⟨Z1996,(R (R Z6574 u44 44) u108 108),Z1996,Z1996⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7462 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3208 u125 125) u128 128),Z7516,(R u65 Z19 65)⟩,⟨Z747,(R (R Z4406 u56 56) u120 120),Z747,Z747⟩,⟨Z1383,Z5441,Z1383,Z1383⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6726,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩⟩,⟨⟨Z187,Z3528,Z7733,Z187⟩,⟨Z969,(R (R Z4695 u56 56) u120 120),Z969,Z969⟩,⟨(R u29 Z1476 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 Z367 8),Z3741,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u93 Z1083 93),Z5064,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1643,(R (R Z5848 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u113 Z2519 113),Z7057,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,⟨(R u8 Z1207 8),Z5240,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1856,(R Z6318 u80 80),Z1856,Z1856⟩,⟨Z2777,(R Z7305 u80 80),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,Z7575,(R u1 Z36 1)⟩,⟨(R u8 Z786 8),Z4492,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1409,(R (R Z5495 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2170,(R (R Z6772 u44 44) u108 108),Z2170,Z2170⟩⟩,⟨⟨(R u8 Z262 8),Z3574,Z7772,(R u8 Z262 8)⟩,⟨Z996,Z4931,Z996,Z996⟩,⟨(R u29 Z1501 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6887,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3837,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1125,Z5097,Z1125,Z1125⟩,⟨Z1723,Z5998,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z7092,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z570,Z4196,Z570,Z570⟩,⟨(R u29 Z1255 29),Z5283,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,Z6410,Z1940,Z1940⟩,⟨(R u113 Z2928 113),(R Z7408 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z7620,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4539 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1425,(R (R Z5547 u56 56) u120 120),Z1425,Z1425⟩,⟨Z2215,Z6796,Z2215,Z2215⟩⟩,⟨⟨Z300,Z3633,(R (R Z7830 u44 44) u108 108),Z300⟩,⟨Z1017,Z4974,Z1017,Z1017⟩,⟨(R u93 Z1533 93),Z5738,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6938 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,⟨Z1146,(R (R Z5153 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1770,Z6078,Z1770,Z1770⟩,⟨(R u113 Z2612 113),Z7148,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4240 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1322,Z5340,Z1322,Z1322⟩,⟨Z1971,(R (R Z6506 u44 44) u108 108),Z1971,Z1971⟩,⟨(R Z2995 u124 124),(R (R (R Z7437 u44 44) u80 80) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,Z7675,(R u65 Z125 65)⟩,⟨Z927,(R Z4627 u103 103),Z927,Z927⟩,⟨Z1450,Z5593,Z1450,Z1450⟩,⟨(R u45 Z2301 45),Z6823,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3684,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1033,Z5016,Z1033,Z1033⟩,⟨(R u93 Z1590 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6979,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z511,(R (R Z4107 u56 56) u120 120),Z511,Z511⟩,⟨Z1184,Z5193,Z1184,Z1184⟩,⟨Z1821,Z6150,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R (R Z7231 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z692,Z4316,Z692,Z692⟩,⟨Z1348,(R (R Z5386 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2001,Z6606,Z2001,Z2001⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7532 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4427,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1389,(R (R Z5460 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u109 Z2110 109),Z6735,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3538,Z7738,(R Z192 u72 72)⟩,⟨Z983,(R (R Z4714 u56 56) u120 120),Z983,Z983⟩,⟨(R u29 Z1483 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6857,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z371 8),Z3760,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1107,Z5073,Z1107,Z1107⟩,⟨(R (R Z1656 u80 80) u128 128),Z5883,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2526 49),(R Z7070 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z555,Z4169,Z555,Z555⟩,⟨(R u8 Z1218 8),Z5247,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z1865 u108 108),(R Z6326 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2781 u120 120),(R (R Z7346 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,Z7585,(R u1 Z41 1)⟩,⟨Z790,(R (R Z4499 u56 56) u120 120),Z790,Z790⟩,⟨Z1413,Z5510,Z1413,Z1413⟩,⟨(R Z2183 u108 108),(R Z6781 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨Z281,Z3579,(R (R Z7778 u44 44) u108 108),Z281⟩,⟨Z1000,Z4939,Z1000,Z1000⟩,⟨(R u29 Z1505 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6896,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1132,Z5116,Z1132,Z1132⟩,⟨Z1749,Z6018,Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z7107,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z577,Z4212,Z577,Z577⟩,⟨(R u93 Z1281 93),(R Z5290 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z6426,Z1948,Z1948⟩,⟨Z2946,(R Z7415 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,Z7644,(R u1 Z89 1)⟩,⟨Z883,Z4564,Z883,Z883⟩,⟨(R u60 Z1429 60),(R Z5559 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2232,Z6802,Z2232,Z2232⟩⟩,⟨⟨(R u8 Z306 8),Z3644,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1021,(R Z4983 u103 103),Z1021,Z1021⟩,⟨Z1552,Z5745,Z1552,Z1552⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6943 u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z498,Z4079,Z498,Z498⟩,⟨Z1155,(R (R Z5161 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1788,Z6106,Z1788,Z1788⟩,⟨(R u113 Z2616 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4258,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1330,(R (R Z5348 u56 56) u120 120),Z1330,Z1330⟩,⟨Z1975,Z6538,Z1975,Z1975⟩,⟨Z2999,(R Z7444 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,Z7697,(R u65 Z129 65)⟩,⟨Z933,(R (R (R Z4635 u56 56) u103 103) u120 120),Z933,Z933⟩,⟨Z1460,Z5603,Z1460,Z1460⟩,⟨(R u45 Z2306 45),(R (R Z6832 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z355 8),Z3710,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1037,(R (R Z5025 u56 56) u120 120),Z1037,Z1037⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5798 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),Z7001,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z518,Z4123,Z518,Z518⟩,⟨Z1192,Z5197,Z1192,Z1192⟩,⟨Z1828,Z6238,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z696,Z4336,Z696,Z696⟩,⟨Z1355,(R (R Z5399 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2032,(R (R Z6641 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u60 Z3067 60),Z7489,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R Z3263 u125 125) 127),(R (R Z7549 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z776,Z4447,Z776,Z776⟩,⟨Z1395,Z5475,Z1395,Z1395⟩,⟨Z2133,(R (R Z6741 u44 44) u108 108),Z2133,Z2133⟩⟩,⟨⟨(R u65 Z221 65),Z3543,Z7745,(R u65 Z221 65)⟩,⟨Z988,Z4908,Z988,Z988⟩,⟨(R u93 Z1487 93),Z5658,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z375 8),Z3764,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1116,Z5079,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5958,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7076 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z560,(R (R Z4174 u56 56) u120 120),Z560,Z560⟩,⟨Z1232,(R Z5260 u103 103),Z1232,Z1232⟩,⟨(R Z1869 u108 108),Z6362,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2786 u120 120),(R (R Z7377 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R (R Z7598 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u8 Z794 8),Z4519,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u60 Z1417 60),Z5522,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2188 u108 108),(R Z6785 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z292,Z3594,(R (R Z7798 u44 44) u108 108),Z292⟩,⟨Z1004,(R (R Z4948 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u29 Z1509 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6914,Z2382,Z2382⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨Z1137,(R (R Z5123 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1755,Z6046,Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z7115,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z588 u44 44),Z4227,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1293 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,Z6454,Z1956,Z1956⟩,⟨Z2965,(R Z7424 u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,(R (R Z7660 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z906,Z4599,Z906,Z906⟩,⟨(R u60 Z1433 60),(R Z5564 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2238 u108 108),Z6810,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z314,Z3671,Z314,Z314⟩,⟨Z1025,Z4991,Z1025,Z1025⟩,⟨(R u29 Z1556 29),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2455 64),Z6953,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z502,Z4095,Z502,Z502⟩,⟨Z1170,(R Z5170 u103 103),Z1170,Z1170⟩,⟨Z1811,Z6122,Z1811,Z1811⟩,⟨Z2670,(R Z7191 u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4268,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1336,(R (R Z5359 u56 56) u120 120),Z1336,Z1336⟩,⟨Z1984,Z6546,Z1984,Z1984⟩,⟨(R u127 Z3042 127),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3493,Z7706,(R u8 Z159 8)⟩,⟨Z953,Z4651,Z953,Z953⟩,⟨(R Z1464 u124 124),(R (R Z5613 u56 56) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2313 109),Z6836,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3719,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1041,(R (R Z5043 u56 56) u120 120),Z1041,Z1041⟩,⟨(R u64 Z1619 64),(R (R Z5812 u56 56) u120 120),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u113 Z2511 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z531,Z4132,Z531,Z531⟩,⟨Z1196,Z5213,Z1196,Z1196⟩,⟨Z1837,(R Z6298 u80 80),Z1837,Z1837⟩,⟨Z2752,(R (R Z7276 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4354 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1359,Z5410,Z1359,Z1359⟩,⟨(R u8 Z2039 8),(R Z6716 u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7494 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3205 u125 125) u128 128),(R (R Z7505 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z729,(R Z4392 u103 103),Z729,Z729⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨(R (R Z2078 u72 72) u103 103),Z6723,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩⟩,⟨⟨Z181,Z3505,(R (R Z7716 u44 44) u108 108),Z181⟩,⟨Z960,(R (R Z4680 u56 56) u120 120),Z960,Z960⟩,⟨(R u29 Z1472 29),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),Z6843,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z364 8),Z3735,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u93 Z1076 93),Z5058,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u64 Z1626 64),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2516 113),Z7028,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z544,Z4148,Z544,Z544⟩,⟨Z1201,Z5230,Z1201,Z1201⟩,⟨Z1850,(R Z6310 u80 80),Z1850,Z1850⟩,⟨Z2768,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R (R Z3288 u56 56) u63 63) 64),Z7570,(R u65 Z32 65)⟩,⟨Z783,Z4463,Z783,Z783⟩,⟨Z1406,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1406,Z1406⟩,⟨(R Z2159 u44 44),Z6751,(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨Z244,Z3566,(R (R Z7769 u44 44) u108 108),Z244⟩,⟨Z993,Z4921,Z993,Z993⟩,⟨(R u93 Z1496 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z6875,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z429,Z3813,Z429,Z429⟩,⟨Z1121,Z5093,Z1121,Z1121⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5986,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z7083,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z565,Z4190,Z565,Z565⟩,⟨(R (R Z1252 u72 72) u120 120),Z5275,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7404 u44 44) u80 80) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R (R Z7612 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1422 60),Z5537,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2212 u44 44),Z6793,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R Z297 u72 72),Z3617,(R (R Z7820 u44 44) u108 108),(R Z297 u72 72)⟩,⟨Z1009,(R (R Z4962 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u93 Z1530 93),Z5733,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),(R Z6933 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z485,Z4051,Z485,Z485⟩,⟨Z1143,Z5143,Z1143,Z1143⟩,⟨Z1762,Z6066,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z599,Z4236,Z599,Z599⟩,⟨Z1315,(R Z5332 u103 103),Z1315,Z1315⟩,⟨Z1967,Z6474,Z1967,Z1967⟩,⟨Z2991,(R Z7431 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R (R Z7668 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z922,Z4615,Z922,Z922⟩,⟨Z1444,(R (R Z5577 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u45 Z2298 45),Z6818,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3679,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1030,Z5007,Z1030,Z1030⟩,⟨(R u93 Z1581 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6975 u44 44) u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z508,Z4103,Z508,Z508⟩,⟨Z1178,(R (R Z5183 u56 56) u120 120),Z1178,Z1178⟩,⟨(R Z1817 u103 103),Z6138,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7208 u44 44) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4306,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1344,Z5371,Z1344,Z1344⟩,⟨Z1998,Z6582,Z1998,Z1998⟩,⟨(R u60 Z3054 60),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u125 125),Z7517,(R u65 Z20 65)⟩,⟨Z748,(R (R Z4408 u56 56) u120 120),Z748,Z748⟩,⟨Z1384,Z5449,Z1384,Z1384⟩,⟨Z2083,Z6728,Z2083,Z2083⟩⟩,⟨⟨(R Z188 u72 72),Z3531,(R (R Z7734 u44 44) u108 108),(R Z188 u72 72)⟩,⟨Z971,(R (R Z4696 u56 56) u120 120),Z971,Z971⟩,⟨(R u29 Z1477 29),Z5636,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6850,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z368 8),Z3756,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1091,(R Z5065 u103 103),Z1091,Z1091⟩,⟨(R Z1653 u80 80),(R (R Z5853 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),Z7066,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z548,(R Z4159 u103 103),Z548,Z548⟩,⟨(R u8 Z1209 8),Z5242,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1857,(R (R (R Z6321 u44 44) u80 80) u108 108),Z1857,Z1857⟩,⟨Z2778,(R (R Z7313 u44 44) u108 108),Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z7580,(R u1 Z37 1)⟩,⟨Z787,Z4495,Z787,Z787⟩,⟨Z1410,(R (R Z5499 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2172,Z6776,Z2172,Z2172⟩⟩,⟨⟨(R u8 Z263 8),Z3575,Z7773,(R u8 Z263 8)⟩,⟨Z997,Z4932,Z997,Z997⟩,⟨(R u29 Z1502 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6889,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1127,(R (R Z5098 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1735,(R (R Z6002 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7095,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z571,Z4203,Z571,Z571⟩,⟨(R u29 Z1266 29),(R Z5286 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨(R u113 Z2933 113),(R Z7411 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,Z7635,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4540 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1426 60),Z5549,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,(R (R Z6799 u44 44) u108 108),Z2229,Z2229⟩⟩,⟨⟨(R u8 Z302 8),Z3639,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1018,(R (R Z4975 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u93 Z1534 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z492,Z4062,Z492,Z492⟩,⟨Z1147,Z5158,Z1147,Z1147⟩,⟨Z1773,Z6082,Z1773,Z1773⟩,⟨(R u113 Z2613 113),Z7149,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4247,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1327,Z5341,Z1327,Z1327⟩,⟨Z1972,Z6510,Z1972,Z1972⟩,⟨(R Z2996 u124 124),(R Z7438 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7679,(R u65 Z126 65)⟩,⟨Z930,(R Z4628 u103 103),Z930,Z930⟩,⟨Z1451,(R (R Z5594 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2302 45),Z6824,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3688,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1034,(R (R Z5017 u56 56) u120 120),Z1034,Z1034⟩,⟨(R u93 Z1591 93),(R Z5794 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R (R Z6985 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z512,(R (R Z4108 u56 56) u120 120),Z512,Z512⟩,⟨Z1186,Z5194,Z1186,Z1186⟩,⟨Z1822,Z6154,Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z7235,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z693,Z4318,Z693,Z693⟩,⟨Z1349,(R Z5392 u103 103),Z1349,Z1349⟩,⟨Z2002,Z6614,Z2002,Z2002⟩,⟨(R u60 Z3061 60),(R Z7476 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7536,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z4432,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1390,Z5462,Z1390,Z1390⟩,⟨(R u109 Z2115 109),Z6736,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3539,(R (R Z7741 u44 44) u108 108),(R Z193 u72 72)⟩,⟨Z984,(R (R Z4715 u56 56) u120 120),Z984,Z984⟩,⟨(R u93 Z1484 93),Z5645,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6858,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z372 8),Z3761,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1108,Z5075,Z1108,Z1108⟩,⟨(R (R Z1657 u80 80) u128 128),Z5907,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2528 49),(R Z7071 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z556,Z4170,Z556,Z556⟩,⟨(R Z1223 u56 56),Z5249,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1866 u108 108),Z6350,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2782 u120 120),(R (R Z7355 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,Z7592,(R u1 Z42 1)⟩,⟨(R u8 Z791 8),(R (R Z4500 u56 56) u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1414,Z5516,Z1414,Z1414⟩,⟨(R Z2184 u108 108),(R Z6782 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨Z282,Z3582,(R (R Z7779 u44 44) u108 108),Z282⟩,⟨Z1001,Z4940,Z1001,Z1001⟩,⟨(R u29 Z1506 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R Z6902 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z465,Z3866,Z465,Z465⟩,⟨Z1133,Z5118,Z1133,Z1133⟩,⟨Z1750,Z6030,Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z7110,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z579,Z4219,Z579,Z579⟩,⟨(R u93 Z1286 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,Z6430,Z1949,Z1949⟩,⟨(R u60 Z2958 60),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R (R Z7645 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z894,(R (R Z4576 u56 56) u120 120),Z894,Z894⟩,⟨Z1430,(R Z5560 u103 103),Z1430,Z1430⟩,⟨Z2235,Z6803,Z2235,Z2235⟩⟩,⟨⟨(R u8 Z308 8),Z3649,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1022,Z4986,Z1022,Z1022⟩,⟨Z1553,(R (R Z5748 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2435,Z6946,Z2435,Z2435⟩⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,⟨Z1158,Z5163,Z1158,Z1158⟩,⟨Z1789,(R Z6110 u80 80),Z1789,Z1789⟩,⟨(R u113 Z2617 113),Z7160,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z618,Z4260,Z618,Z618⟩,⟨Z1331,Z5350,Z1331,Z1331⟩,⟨Z1976,Z6539,Z1976,Z1976⟩,⟨(R u60 Z3009 60),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R (R Z7698 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z934,(R (R (R Z4636 u56 56) u103 103) u120 120),Z934,Z934⟩,⟨(R Z1461 u124 124),(R (R Z5604 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2307 45),Z6833,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3715,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1038,(R Z5031 u103 103),Z1038,Z1038⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5800,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2508 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z519,Z4124,Z519,Z519⟩,⟨Z1193,(R Z5200 u103 103),Z1193,Z1193⟩,⟨Z1830,Z6258,Z1830,Z1830⟩,⟨(R Z2731 u125 125),(R (R Z7258 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z714,(R Z4338 u103 103),Z714,Z714⟩,⟨Z1356,Z5401,Z1356,Z1356⟩,⟨(R u8 Z2034 8),(R (R Z6642 u44 44) u108 108),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7490,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u60 Z3276 60) 64),(R (R Z7550 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z778,Z4449,Z778,Z778⟩,⟨Z1396,Z5476,Z1396,Z1396⟩,⟨Z2136,Z6742,Z2136,Z2136⟩⟩,⟨⟨(R u65 Z226 65),Z3547,(R (R Z7748 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z989,Z4910,Z989,Z989⟩,⟨(R u93 Z1489 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R (R Z6864 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z377 8),Z3773,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1117,Z5081,Z1117,Z1117⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5970 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7077 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z561,(R (R Z4175 u56 56) u120 120),Z561,Z561⟩,⟨Z1238,Z5263,Z1238,Z1238⟩,⟨(R u45 Z1873 45),Z6366,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,(R Z7398 u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R (R Z7605 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u8 Z795 8),(R Z4522 u103 103),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1418,Z5527,Z1418,Z1418⟩,⟨Z2189,(R (R (R Z6786 u44 44) u80 80) u108 108),Z2189,Z2189⟩⟩,⟨⟨Z293,Z3613,(R (R Z7799 u44 44) u108 108),Z293⟩,⟨Z1005,Z4953,Z1005,Z1005⟩,⟨(R u29 Z1510 29),Z5723,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),(R Z6917 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z476,Z3878,Z476,Z476⟩,⟨Z1138,Z5125,Z1138,Z1138⟩,⟨Z1756,Z6050,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z7116,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z590 u44 44),Z4231,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1304,(R (R Z5308 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1960,Z6458,Z1960,Z1960⟩,⟨Z2978,(R Z7426 u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,Z7662,(R u1 Z101 1)⟩,⟨Z907,Z4603,Z907,Z907⟩,⟨Z1434,Z5567,Z1434,Z1434⟩,⟨(R Z2239 u108 108),(R (R Z6811 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z317,Z3672,Z317,Z317⟩,⟨Z1026,Z4997,Z1026,Z1026⟩,⟨(R u29 Z1564 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u44 44),Z6956,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z503,Z4099,Z503,Z503⟩,⟨Z1171,Z5173,Z1171,Z1171⟩,⟨(R Z1812 u103 103),Z6123,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7195 u44 44) u80 80) u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4276,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1337,Z5364,Z1337,Z1337⟩,⟨Z1987,Z6550,Z1987,Z1987⟩,⟨(R u127 Z3043 127),(R Z7455 u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3495,Z7707,(R u8 Z160 8)⟩,⟨Z954,Z4655,Z954,Z954⟩,⟨(R u29 Z1468 29),Z5615,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6839,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3721,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1042,(R (R Z5047 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u64 Z1621 64),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2512 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z539,Z4136,Z539,Z539⟩,⟨Z1197,Z5217,Z1197,Z1197⟩,⟨(R Z1840 u44 44),(R Z6302 u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2754,Z7280,Z2754,Z2754⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4355 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1360,(R (R Z5413 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u8 Z2043 8),Z6717,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7495,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3206 u125 125) u128 128),Z7506,(R u1 Z12 1)⟩,⟨Z745,Z4403,Z745,Z745⟩,⟨Z1374,Z5438,Z1374,Z1374⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6724 u44 44) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩⟩,⟨⟨Z182,Z3506,Z7718,Z182⟩,⟨Z962,Z4687,Z962,Z962⟩,⟨(R u29 Z1473 29),(R Z5630 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6845,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3737,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1077 93),Z5060,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1627,(R (R Z5839 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u113 Z2517 113),(R Z7038 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,⟨Z1203,(R (R Z5231 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1851,(R Z6311 u80 80),Z1851,Z1851⟩,⟨Z2769,(R Z7301 u80 80),Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R (R Z7571 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z784,(R Z4483 u103 103),Z784,Z784⟩,⟨Z1407,(R Z5486 u103 103),Z1407,Z1407⟩,⟨(R Z2160 u44 44),(R (R Z6757 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩⟩,⟨⟨Z247,Z3570,Z7770,Z247⟩,⟨Z994,Z4926,Z994,Z994⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5682 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2356 109),Z6878,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1122,(R Z5094 u103 103),Z1122,Z1122⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z566,Z4192,Z566,Z566⟩,⟨(R (R Z1253 u72 72) u120 120),Z5279,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z1931,Z6402,Z1931,Z1931⟩,⟨Z2916,(R Z7405 u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R (R Z7616 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u60 Z1423 60),(R (R Z5538 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2213 u44 44),Z6794,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨Z298,Z3620,(R (R Z7821 u44 44) u108 108),Z298⟩,⟨Z1015,Z4964,Z1015,Z1015⟩,⟨(R u93 Z1531 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R Z6934 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨Z1144,(R (R Z5144 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1763,Z6070,Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z605,(R (R Z4238 u56 56) u120 120),Z605,Z605⟩,⟨Z1316,Z5335,Z1316,Z1316⟩,⟨Z1969,Z6478,Z1969,Z1969⟩,⟨(R Z2993 u124 124),(R Z7434 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,(R (R Z7670 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z923,Z4616,Z923,Z923⟩,⟨Z1445,Z5579,Z1445,Z1445⟩,⟨(R u45 Z2299 45),Z6821,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3680,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1031,(R (R Z5008 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u93 Z1582 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6976,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,⟨Z1180,Z5185,Z1180,Z1180⟩,⟨Z1818,(R (R Z6142 u44 44) u108 108),Z1818,Z1818⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7220 u44 44) u108 108),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z671,Z4307,Z671,Z671⟩,⟨Z1345,Z5375,Z1345,Z1345⟩,⟨Z1999,Z6586,Z1999,Z1999⟩,⟨(R u60 Z3056 60),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3254 127),Z7519,(R u65 Z21 65)⟩,⟨Z750,Z4415,Z750,Z750⟩,⟨Z1385,(R (R Z5450 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u45 Z2084 45),(R Z6733 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3533,Z7735,(R Z189 u72 72)⟩,⟨Z979,Z4702,Z979,Z979⟩,⟨(R u29 Z1478 29),Z5638,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6853,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z369 8),Z3758,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1095,Z5068,Z1095,Z1095⟩,⟨(R Z1654 u128 128),(R (R Z5858 u56 56) u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2522,(R Z7068 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,⟨(R u8 Z1213 8),(R (R Z5243 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1860,(R (R (R Z6322 u44 44) u80 80) u108 108),Z1860,Z1860⟩,⟨Z2779,(R (R Z7336 u44 44) u108 108),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z7582,(R u1 Z38 1)⟩,⟨(R u8 Z788 8),Z4496,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1411,Z5501,Z1411,Z1411⟩,⟨Z2179,(R Z6779 u80 80),Z2179,Z2179⟩⟩,⟨⟨Z267,Z3577,(R (R Z7776 u44 44) u108 108),Z267⟩,⟨Z998,(R (R Z4933 u56 56) u120 120),Z998,Z998⟩,⟨(R u29 Z1503 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6893,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1128,Z5110,Z1128,Z1128⟩,⟨Z1736,Z6006,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z7099,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z573,Z4210,Z573,Z573⟩,⟨(R u29 Z1267 29),(R Z5287 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1945,Z6418,Z1945,Z1945⟩,⟨(R u113 Z2934 113),(R Z7412 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z87,Z3401,(R (R Z7636 u44 44) u108 108),Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z4547,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1427,Z5554,Z1427,Z1427⟩,⟨Z2230,Z6800,Z2230,Z2230⟩⟩,⟨⟨(R u8 Z303 8),Z3641,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1019,Z4980,Z1019,Z1019⟩,⟨(R u93 Z1535 93),Z5741,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6940 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,⟨Z1148,Z5159,Z1148,Z1148⟩,⟨Z1774,Z6102,Z1774,Z1774⟩,⟨(R u113 Z2614 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z615 u108 108),Z4248,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1328,Z5345,Z1328,Z1328⟩,⟨Z1973,Z6534,Z1973,Z1973⟩,⟨Z2997,(R Z7439 u80 80),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,Z7689,(R u65 Z127 65)⟩,⟨Z931,(R Z4631 u103 103),Z931,Z931⟩,⟨Z1453,(R Z5600 u103 103),Z1453,Z1453⟩,⟨(R u45 Z2303 45),Z6826,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3707,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1035,Z5019,Z1035,Z1035⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5796,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),Z6987,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z513,Z4115,Z513,Z513⟩,⟨Z1187,Z5195,Z1187,Z1187⟩,⟨Z1824,Z6186,Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z694,Z4326,Z694,Z694⟩,⟨Z1353,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1353,Z1353⟩,⟨Z2003,(R (R Z6630 u44 44) u108 108),Z2003,Z2003⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7480 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7539 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z4439 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1393,(R (R Z5469 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u109 Z2116 109),Z6737,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,Z7742,(R u1 Z195 1)⟩,⟨Z985,(R (R Z4716 u56 56) u120 120),Z985,Z985⟩,⟨(R u93 Z1485 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6859,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z373 8),Z3762,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1111,Z5076,Z1111,Z1111⟩,⟨(R (R Z1658 u80 80) u128 128),Z5935,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2529 49),(R Z7074 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z557,Z4171,Z557,Z557⟩,⟨Z1228,Z5253,Z1228,Z1228⟩,⟨Z1867,Z6354,Z1867,Z1867⟩,⟨(R Z2783 u120 120),(R (R Z7363 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7594,(R u1 Z44 1)⟩,⟨(R u8 Z792 8),Z4507,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1415,(R (R Z5517 u56 56) u120 120),Z1415,Z1415⟩,⟨(R Z2185 u108 108),(R Z6783 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z290,Z3589,(R (R Z7780 u44 44) u108 108),Z290⟩,⟨Z1002,Z4941,Z1002,Z1002⟩,⟨(R u29 Z1507 29),Z5718,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),(R (R Z6910 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨Z1134,Z5120,Z1134,Z1134⟩,⟨Z1753,Z6034,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R (R Z7111 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z582,(R Z4223 u103 103),Z582,Z582⟩,⟨(R u93 Z1287 93),Z5296,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1951,Z6434,Z1951,Z1951⟩,⟨(R u60 Z2959 60),(R Z7417 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,Z7652,(R u1 Z91 1)⟩,⟨Z900,(R Z4591 u103 103),Z900,Z900⟩,⟨(R u60 Z1431 60),(R Z5561 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2236 u108 108),Z6806,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u8 Z309 8),Z3651,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1023,(R (R Z4987 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u29 Z1554 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 Z2445 64),Z6947,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z500,Z4087,Z500,Z500⟩,⟨Z1167,(R Z5167 u103 103),Z1167,Z1167⟩,⟨Z1799,Z6114,Z1799,Z1799⟩,⟨(R u60 Z2648 60),(R (R Z7181 u44 44) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4262,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1333,Z5352,Z1333,Z1333⟩,⟨Z1980,(R (R Z6542 u44 44) u108 108),Z1980,Z1980⟩,⟨(R u127 Z3037 127),(R Z7447 u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z7701,Z141⟩,⟨Z936,(R Z4643 u103 103),Z936,Z936⟩,⟨(R Z1462 u124 124),Z5606,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2308 45),Z6834,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3716,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1039,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1039,Z1039⟩,⟨Z1606,(R (R Z5803 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,⟨Z1194,Z5203,Z1194,Z1194⟩,⟨Z1831,(R (R Z6266 u44 44) u108 108),Z1831,Z1831⟩,⟨Z2734,(R (R Z7272 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z715,(R Z4340 u103 103),Z715,Z715⟩,⟨Z1357,(R (R Z5404 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2035,Z6654,Z2035,Z2035⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7491,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 (R u60 Z3277 60) 64),Z7552,(R u65 Z29 65)⟩,⟨(R u8 Z779 8),Z4451,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1401,(R (R Z5477 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2145,Z6743,Z2145,Z2145⟩⟩,⟨⟨(R u65 Z227 65),Z3560,(R (R Z7749 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z990,Z4912,Z990,Z990⟩,⟨(R u93 Z1490 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R (R Z6866 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z378 8),Z3793,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨Z1118,Z5083,Z1118,Z1118⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7079 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z562,(R (R Z4176 u56 56) u120 120),Z562,Z562⟩,⟨(R Z1248 u72 72),(R (R Z5264 u56 56) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u109 Z1905 109),(R (R Z6374 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2803,(R Z7399 u80 80),Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7606,(R u65 Z64 65)⟩,⟨Z796,(R Z4523 u103 103),Z796,Z796⟩,⟨Z1419,(R (R Z5528 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2209,(R Z6787 u80 80),Z2209,Z2209⟩⟩,⟨⟨(R Z294 u72 72),Z3614,(R (R Z7800 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1006,Z4955,Z1006,Z1006⟩,⟨(R u93 Z1527 93),(R Z5727 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),(R (R Z6925 u44 44) u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨Z1139,Z5133,Z1139,Z1139⟩,⟨Z1759,Z6054,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z7120,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z591 u44 44),Z4232,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1307,Z5318,Z1307,Z1307⟩,⟨Z1962,Z6462,Z1962,Z1962⟩,⟨Z2979,(R (R (R Z7427 u44 44) u80 80) u108 108),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,Z7663,(R u1 Z102 1)⟩,⟨Z908,(R (R Z4606 u56 56) u120 120),Z908,Z908⟩,⟨Z1440,(R (R Z5568 u56 56) u120 120),Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z6812,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z320,Z3674,Z320,Z320⟩,⟨Z1027,(R (R Z4998 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u29 Z1565 29),Z5772,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6959,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z504,Z4100,Z504,Z504⟩,⟨Z1172,(R (R Z5174 u56 56) u120 120),Z1172,Z1172⟩,⟨(R Z1813 u103 103),Z6126,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7196 u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4284 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1341,(R Z5365 u103 103),Z1341,Z1341⟩,⟨Z1989,Z6554,Z1989,Z1989⟩,⟨(R u127 Z3044 127),(R Z7459 u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨Z161,Z3496,Z7708,Z161⟩,⟨Z957,(R (R Z4659 u56 56) u120 120),Z957,Z957⟩,⟨(R u29 Z1469 29),Z5620,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6840,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z361 8),Z3722,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u29 Z1044 29),Z5049,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1623,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1623,Z1623⟩,⟨(R u113 Z2513 113),(R (R Z7019 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z541,Z4139,Z541,Z541⟩,⟨Z1198,(R (R Z5218 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1845,(R Z6303 u80 80),Z1845,Z1845⟩,⟨(R Z2756 u56 56),Z7281,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4356 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1362,Z5426,Z1362,Z1362⟩,⟨(R u8 Z2045 8),Z6718,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z3158,Z7496,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u125 125) u128 128),Z7509,(R u1 Z18 1)⟩,⟨Z746,Z4404,Z746,Z746⟩,⟨Z1382,(R (R Z5439 u56 56) u120 120),Z1382,Z1382⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6725,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩⟩,⟨⟨Z183,Z3512,Z7720,Z183⟩,⟨Z967,(R (R Z4694 u56 56) u120 120),Z967,Z967⟩,⟨(R u29 Z1474 29),Z5632,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6848,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3738,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1082 93),Z5062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1637,(R (R Z5843 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u113 Z2518 113),(R Z7053 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,⟨(R u8 Z1204 8),Z5233,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1854,(R Z6314 u80 80),Z1854,Z1854⟩,⟨Z2770,(R Z7304 u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z7572,Z35⟩,⟨(R u8 Z785 8),Z4487,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1408,(R (R Z5490 u56 56) u120 120),Z1408,Z1408⟩,⟨(R Z2162 u44 44),Z6761,(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨(R u8 Z261 8),Z3572,Z7771,(R u8 Z261 8)⟩,⟨Z995,Z4928,Z995,Z995⟩,⟨Z1500,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R Z6886 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1124,Z5096,Z1124,Z1124⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7089,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z567,Z4194,Z567,Z567⟩,⟨Z1254,(R (R Z5281 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨(R u113 Z2921 113),(R Z7406 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,Z7618,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4538 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1424,Z5540,Z1424,Z1424⟩,⟨(R Z2214 u44 44),Z6795,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R Z299 u72 72),Z3632,(R (R Z7824 u44 44) u108 108),(R Z299 u72 72)⟩,⟨Z1016,Z4968,Z1016,Z1016⟩,⟨(R u93 Z1532 93),Z5736,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R Z6935 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z489,Z4056,Z489,Z489⟩,⟨Z1145,Z5146,Z1145,Z1145⟩,⟨Z1765,(R (R Z6074 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7147,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4239 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1321,(R (R Z5336 u56 56) u120 120),Z1321,Z1321⟩,⟨Z1970,Z6486,Z1970,Z1970⟩,⟨(R Z2994 u124 124),(R Z7436 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R (R Z7671 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z926,(R Z4623 u103 103),Z926,Z926⟩,⟨Z1447,(R (R Z5582 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R (R Z6822 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3682,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1032,Z5010,Z1032,Z1032⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5790 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6977,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z510,(R (R Z4106 u56 56) u120 120),Z510,Z510⟩,⟨Z1181,(R (R Z5188 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1819,Z6146,Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z7221,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z682,Z4314,Z682,Z682⟩,⟨Z1347,Z5385,Z1347,Z1347⟩,⟨Z2000,(R (R Z6602 u44 44) u108 108),Z2000,Z2000⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3255 127),Z7522,(R u65 Z22 65)⟩,⟨Z767,Z4416,Z767,Z767⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨(R u45 Z2089 45),Z6734,(R u45 Z2089 45),(R u45 Z2089 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3536,Z7736,(R Z190 u72 72)⟩,⟨Z980,Z4703,Z980,Z980⟩,⟨(R u29 Z1479 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2329,(R (R Z6856 u44 44) u108 108),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z370 8),Z3759,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1101,(R (R Z5069 u56 56) u120 120),Z1101,Z1101⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5864 u56 56) u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),(R Z7069 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z551,Z4167,Z551,Z551⟩,⟨(R u8 Z1215 8),Z5245,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1863,(R (R (R Z6323 u44 44) u80 80) u108 108),Z1863,Z1863⟩,⟨Z2780,Z7341,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,Z7583,(R u1 Z39 1)⟩,⟨Z789,(R (R Z4498 u56 56) u120 120),Z789,Z789⟩,⟨Z1412,(R (R Z5504 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2182,(R Z6780 u80 80),Z2182,Z2182⟩⟩,⟨⟨Z272,Z3578,(R (R Z7777 u44 44) u108 108),Z272⟩,⟨Z999,Z4935,Z999,Z999⟩,⟨(R u29 Z1504 29),Z5700,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1131,(R (R Z5111 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1737,Z6010,Z1737,Z1737⟩,⟨Z2574,Z7101,Z2574,Z2574⟩⟩,⟨⟨Z576,Z4211,Z576,Z576⟩,⟨Z1278,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1278,Z1278⟩,⟨Z1946,(R (R Z6422 u44 44) u108 108),Z1946,Z1946⟩,⟨(R Z2942 u125 125),(R Z7413 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z7637,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4563,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u60 Z1428 60),(R (R Z5555 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2231,Z6801,Z2231,Z2231⟩⟩,⟨⟨(R u8 Z305 8),Z3642,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1020,Z4982,Z1020,Z1020⟩,⟨(R u93 Z1536 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),(R Z6941 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z497,Z4075,Z497,Z497⟩,⟨Z1154,Z5160,Z1154,Z1154⟩,⟨Z1783,Z6105,Z1783,Z1783⟩,⟨(R u113 Z2615 113),(R (R Z7155 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4254,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1329,Z5347,Z1329,Z1329⟩,⟨Z1974,Z6537,Z1974,Z1974⟩,⟨(R Z2998 u124 124),(R Z7441 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R (R Z7690 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z932,(R (R (R Z4634 u56 56) u103 103) u120 120),Z932,Z932⟩,⟨Z1456,Z5601,Z1456,Z1456⟩,⟨(R u45 Z2304 45),Z6831,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3708,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1036,Z5024,Z1036,Z1036⟩,⟨(R u93 Z1593 93),Z5797,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z516,Z4122,Z516,Z516⟩,⟨Z1190,Z5196,Z1190,Z1190⟩,⟨Z1825,Z6194,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z7245,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z695,Z4334,Z695,Z695⟩,⟨Z1354,Z5398,Z1354,Z1354⟩,⟨Z2030,(R (R Z6634 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7484 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7546 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4443,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1394,Z5474,Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z6740,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z218,Z3542,Z7743,Z218⟩,⟨Z986,Z4904,Z986,Z986⟩,⟨(R u93 Z1486 93),(R Z5655 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6860,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z374 8),Z3763,(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1114,Z5077,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5954,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z559,Z4172,Z559,Z559⟩,⟨Z1229,(R (R Z5254 u56 56) u120 120),Z1229,Z1229⟩,⟨(R Z1868 u108 108),Z6358,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2784 u120 120),(R (R Z7370 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,Z7597,(R u1 Z45 1)⟩,⟨Z793,Z4518,Z793,Z793⟩,⟨Z1416,Z5521,Z1416,Z1416⟩,⟨(R Z2186 u108 108),(R Z6784 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z291,Z3591,(R (R Z7797 u44 44) u108 108),Z291⟩,⟨Z1003,Z4947,Z1003,Z1003⟩,⟨(R u29 Z1508 29),Z5720,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6912,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨Z1135,Z5122,Z1135,Z1135⟩,⟨Z1754,(R Z6042 u80 80),Z1754,Z1754⟩,⟨(R u49 Z2586 49),Z7112,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z586,(R Z4224 u103 103),Z586,Z586⟩,⟨(R u93 Z1292 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,Z6450,Z1954,Z1954⟩,⟨(R u60 Z2962 60),(R Z7423 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,(R (R Z7653 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z901,Z4595,Z901,Z901⟩,⟨(R u60 Z1432 60),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2237 u108 108),Z6807,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u8 Z310 8),Z3652,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1024,Z4989,Z1024,Z1024⟩,⟨(R u29 Z1555 29),(R Z5761 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2449 64),(R (R Z6952 u44 44) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z501,(R Z4091 u103 103),Z501,Z501⟩,⟨Z1169,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1169,Z1169⟩,⟨Z1800,Z6118,Z1800,Z1800⟩,⟨(R Z2651 u56 56),(R Z7190 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4264,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1335,Z5358,Z1335,Z1335⟩,⟨Z1983,(R (R Z6543 u44 44) u108 108),Z1983,Z1983⟩,⟨(R u127 Z3038 127),(R Z7448 u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3491,(R (R Z7705 u44 44) u108 108),(R u8 Z158 8)⟩,⟨Z941,(R Z4644 u103 103),Z941,Z941⟩,⟨(R Z1463 u124 124),Z5610,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2312 45),Z6835,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z358 8),Z3718,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1040,(R (R Z5038 u56 56) u120 120),Z1040,Z1040⟩,⟨(R u64 Z1613 64),(R (R Z5807 u56 56) u120 120),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2510 113),Z7011,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z524,Z4130,Z524,Z524⟩,⟨Z1195,(R (R Z5204 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1834,(R Z6294 u80 80),Z1834,Z1834⟩,⟨Z2743,(R (R Z7275 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R Z718 u80 80),Z4351,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1358,(R (R Z5408 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u8 Z2037 8),Z6713,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7492,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u64 Z3280 64),Z7554,(R u65 Z30 65)⟩,⟨Z781,(R (R Z4454 u56 56) u120 120),Z781,Z781⟩,⟨Z1402,Z5479,Z1402,Z1402⟩,⟨(R Z2157 u44 44),Z6745,(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3561,(R (R Z7751 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z991,Z4916,Z991,Z991⟩,⟨(R u93 Z1491 93),Z5674,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6871,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z379 8),Z3794,(R u8 Z379 8),(R u8 Z379 8)⟩,⟨Z1119,(R (R Z5084 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7080 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z563,Z4183,Z563,Z563⟩,⟨(R (R Z1250 u72 72) u120 120),Z5266,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z1906 109),Z6378,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u127 Z2828 127),(R Z7400 u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7608,(R u65 Z65 65)⟩,⟨(R u8 Z797 8),Z4527,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u60 Z1420 60),Z5533,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2210 u44 44),(R Z6788 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R Z295 u72 72),Z3615,Z7809,(R Z295 u72 72)⟩,⟨Z1007,Z4960,Z1007,Z1007⟩,⟨(R u93 Z1528 93),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z6927,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨Z1140,(R (R Z5134 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1760,Z6058,Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R (R Z7121 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z593,Z4234,Z593,Z593⟩,⟨Z1309,Z5322,Z1309,Z1309⟩,⟨Z1963,(R (R Z6466 u44 44) u108 108),Z1963,Z1963⟩,⟨Z2989,(R Z7428 u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3454,Z7664,(R u1 Z104 1)⟩,⟨Z920,(R (R Z4607 u56 56) u120 120),Z920,Z920⟩,⟨Z1441,Z5572,Z1441,Z1441⟩,⟨Z2241,Z6813,Z2241,Z2241⟩⟩,⟨⟨Z340,Z3675,Z340,Z340⟩,⟨Z1028,Z5003,Z1028,Z1028⟩,⟨(R u29 Z1567 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6963,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z506,Z4101,Z506,Z506⟩,⟨Z1173,Z5176,Z1173,Z1173⟩,⟨(R Z1814 u103 103),Z6130,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2677 u120 120),(R Z7197 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4292,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1342,Z5368,Z1342,Z1342⟩,⟨Z1994,Z6570,Z1994,Z1994⟩,⟨(R Z3049 u124 124),(R (R (R Z7461 u44 44) u80 80) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z165,Z3498,(R (R Z7712 u44 44) u108 108),Z165⟩,⟨Z958,Z4667,Z958,Z958⟩,⟨(R u29 Z1470 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z362 8),Z3724,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u29 Z1050 29),(R (R Z5052 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u64 Z1624 64),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2514 113),(R (R Z7020 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z542,Z4146,Z542,Z542⟩,⟨Z1199,Z5224,Z1199,Z1199⟩,⟨Z1847,(R Z6306 u80 80),Z1847,Z1847⟩,⟨(R Z2758 u56 56),Z7290,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z722,Z4363,Z722,Z722⟩,⟨Z1368,(R (R Z5427 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u8 Z2048 8),Z6719,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u64 Z3169 64),Z7498,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30922 ok30922)
