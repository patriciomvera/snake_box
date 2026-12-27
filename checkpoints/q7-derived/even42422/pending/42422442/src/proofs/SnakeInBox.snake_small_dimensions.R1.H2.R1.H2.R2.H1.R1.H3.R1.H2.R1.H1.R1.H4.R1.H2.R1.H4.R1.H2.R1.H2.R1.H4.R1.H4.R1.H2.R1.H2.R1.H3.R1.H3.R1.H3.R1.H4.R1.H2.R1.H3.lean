import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s40300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 1071946881670430756) (lf 90117)) (node (lf 10920724719606016802824) (lf 963870386754863158) (lf 7305793441184017317910) (lf 10920724719606016802824)) (node (lf 565315) (lf 9150395794262824747036) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 116560312827956) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140924423) (lf 3244369) (lf 7231754255613330292744) (lf 1140924423)) (node (lf 131403384938639) (lf 15033983072) (lf 8707691961886615994416) (lf 131403384938639)) (node (lf 15772246155) (lf 7527055295275178770462) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 117660629778496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398541) (lf 105564055535632) (lf 9002947931467330224136) (lf 44533509398541)) (node (lf 9002857884217955877012) (lf 10603446288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 9297942734051098345516) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 117661971955796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12684861581) (lf 819749701120606252) (lf 7305649321597894688782) (lf 12684861581)) (node (lf 2056381) (lf 13690830864) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 7896026214343152943150) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703836) (lf 738675560435449868) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335435) (lf 3375405) (lf 1130534359494672422) (lf 1335435)) (node (lf 24741897609229) (lf 13087801408) (lf 6789194542823244169252) (lf 24741897609229)) (node (lf 125908377215173) (lf 9298023790048298139676) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 9372080995515052818484) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3195235) (lf 9002650693891923230728) (lf 13624270987)) (node (lf 3288702993) (lf 1117009263874179139) (lf 7305793459875714990136) (lf 3288702993)) (node (lf 130306155323595) (lf 9371765731446508404766) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503584176538450182190) (lf 9372062987713613070400) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10182981059645083369476) (lf 139648916504592) (lf 6051207673089068548108) (lf 10182981059645083369476)) (node (lf 135802505339063) (lf 1135001672419213328) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 9371765739143089799212) (lf 135804653068487) (lf 135804653068487)) (node (lf 113038991888536552793096246) (lf 9298122900026426048596) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1843359) (lf 1135001675037114412) (lf 9076590795872761413646) (lf 1843359)) (node (lf 4094074925) (lf 1144030862041055248) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 7822320302841473335342) (lf 16980353181) (lf 16980353181)) (node (lf 8523849793) (lf 738675560569667598) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 891813891691561016) (lf 11074084997)) (node (lf 103915728511117) (lf 13423108168) (lf 8707755005684329529380) (lf 103915728511117)) (node (lf 118210990497927) (lf 136349911810076) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 8265060179407863906358) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3211639) (lf 6494001586253917896712) (lf 112711552835717)) (node (lf 16308953267) (lf 1135030264486920288) (lf 8707800060372300988486) (lf 16308953267)) (node (lf 1712209) (lf 8265060166213724373022) (lf 1712209) (lf 1712209)) (node (lf 1941713) (lf 9150539933640156676168) (lf 1941713) (lf 1941713))) (node (node (lf 10256777044239291965446) (lf 1008892084880695324) (lf 7674638245168773726220) (lf 10256777044239291965446)) (node (lf 35737953558581) (lf 900818886352863248) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967253) (lf 7896125292435443646508) (lf 8120967253) (lf 8120967253)) (node (lf 140204310323383) (lf 9372081019704308629600) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414894044026257412) (lf 963865988708352046) (lf 7674521155976508391444) (lf 88255274414894044026257412)) (node (lf 9298023808193998979228) (lf 8264852999531353325596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794719) (lf 7896161322331974303790) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 698140415546802196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 1062958374113345606) (lf 4764852231)) (node (lf 25841409253391) (lf 1008918477656555596) (lf 9076590809066900946982) (lf 25841409253391)) (node (lf 4899512329) (lf 9372080982320913285148) (lf 4899512329) (lf 4899512329)) (node (lf 15772246187) (lf 9371954895824997842998) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 3383707) (lf 7305739390291907379208) (lf 96217938911371)) (node (lf 101716973740197) (lf 864776894657298448) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 9371909846634584522782) (lf 16309215443) (lf 16309215443)) (node (lf 66528305913909) (lf 136353133035596) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1515669) (lf 10603749406) (lf 9002947933666353479692) (lf 1515669)) (node (lf 16711622839) (lf 1135007169977434128) (lf 16711622839) (lf 16711622839)) (node (lf 1810635) (lf 8265105209906579554348) (lf 1810635) (lf 1810635)) (node (lf 991289) (lf 828747552714588168) (lf 991289) (lf 991289))) (node (node (lf 127005338427527) (lf 954862087988478004) (lf 6125057705276382412822) (lf 127005338427527)) (node (lf 12819292335) (lf 7084333436405832597532) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 9297978767246163886132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 936833944711200790) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548883) (lf 3473695) (lf 792724804284579878) (lf 548883)) (node (lf 3154485291) (lf 1116992774085738550) (lf 8707754997987748134934) (lf 3154485291)) (node (lf 1614019) (lf 100066027552796) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 138550545711156) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205138888510980100) (lf 3178841) (lf 9002641686692668473352) (lf 9740205138888510980100)) (node (lf 8781442908838841073806) (lf 16912769148) (lf 7674728336952530599984) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 9297942726354516951070) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484301) (lf 139650862661696) (lf 16980484301) (lf 16980484301))) (node (node (lf 10035389090457605750796) (lf 1335312) (lf 5534662810227242549260) (lf 10035389090457605750796)) (node (lf 31339772698647) (lf 1134993975837704208) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 7527082324569524437036) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618382004) (lf 139652204838996) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 52228882882575) (lf 918841537910636588) (lf 6494001589552452780046) (lf 52228882882575)) (node (lf 2056383) (lf 1117004865827602448) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 9371765740242601426990) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 792718755963994124) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3506477) (lf 882802294390292528) (lf 1089541)) (node (lf 59926403915789) (lf 963875879145463872) (lf 8707655926492527198244) (lf 59926403915789)) (node (lf 8412670172896167502018) (lf 7896107269240841109532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 8265006136212335362102) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740152582155) (lf 3244397) (lf 6493929528659879837704) (lf 24740152582155)) (node (lf 11879702701) (lf 1144030862041055299) (lf 8707755016679445807160) (lf 11879702701)) (node (lf 130306155323589) (lf 7822284265248361283614) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 7896125307828606435400) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147990677) (lf 878296495806578716) (lf 6493992581253686394892) (lf 12147990677)) (node (lf 100617327796375) (lf 864786790262095888) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 7896071249239915102252) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775538391) (lf 9371954912317672259668) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 123158188507292) (lf 1144008871808360492) (lf 9002839848374808018958) (lf 123158188507292)) (node (lf 8389107757) (lf 1144037459110920208) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 9371846805035894243374) (lf 6510338079) (lf 6510338079)) (node (lf 8389599329) (lf 1130494775464869902) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 1071957876786708536) (lf 13221601413)) (node (lf 130304812884109) (lf 954873077803057219) (lf 8707800041680603316260) (lf 130304812884109)) (node (lf 1035937878814244998) (lf 8265096193911231774748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2040037) (lf 116560447045686) (lf 2040037) (lf 2040037))) (node (node (lf 918828891447050372) (lf 3309943) (lf 7674593206973476683784) (lf 918828891447050372)) (node (lf 31339638579221) (lf 1135043453861691459) (lf 9003074066341757288518) (lf 31339638579221)) (node (lf 1513262256791060552) (lf 123155906297886) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 130857723101360) (lf 9150548940839411433544) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12282224791) (lf 1134996726765027356) (lf 7231952416195958210572) (lf 12282224791)) (node (lf 66524816023607) (lf 1008905279020367888) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956272724) (lf 9371864818334892130348) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372063017957968363702) (lf 698136016694919176) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026919682631049378) (lf 1116999921649516590) (lf 7231862348601457147924) (lf 1026919682631049378)) (node (lf 4362592287) (lf 6420241642551826022428) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 8265105211006091182126) (lf 15101321425) (lf 15101321425)) (node (lf 3514795) (lf 891797948303196180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 1107999867945271376) (lf 9597689991)) (node (lf 91277957880799342247591950) (lf 1135019267223158860) (lf 9002839861568947552294) (lf 91277957880799342247591950)) (node (lf 110514274869385) (lf 7379472335485979164702) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 109964048269376) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95667109314694) (lf 3244417) (lf 7305793433487435923464) (lf 95667109314694)) (node (lf 103916265447589) (lf 954848888546885648) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933445) (lf 9298275992726942973982) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028083) (lf 8265096220299510841420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 237595) (lf 963857187447791646) (lf 6493920524759159963662) (lf 237595)) (node (lf 16711688377) (lf 12885426192) (lf 16711688377) (lf 16711688377)) (node (lf 1827019) (lf 9150593961442522431532) (lf 1827019) (lf 1827019)) (node (lf 16712114361) (lf 1130512367248523272) (lf 16712114361) (lf 16712114361))) (node (node (lf 1035927981061849222) (lf 1116991674574110772) (lf 7305649325995941199894) (lf 1035927981061849222)) (node (lf 17114325167) (lf 7895990175650529263644) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 7822284277342989189172) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 792723704772952100) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1130504672680280102) (lf 1204357)) (node (lf 11611234443) (lf 1144014371850010678) (lf 9076897045045469675542) (lf 11611234443)) (node (lf 1613893) (lf 9297978754052024352796) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 9371900851529957670964) (lf 1876165) (lf 1876165))) (node (node (lf 1138699) (lf 3342681) (lf 6124958618387998687240) (lf 1138699)) (node (lf 1450033) (lf 17046683715) (lf 9076680886557006659632) (lf 1450033)) (node (lf 59929625468997) (lf 9150395795362336374814) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590573) (lf 9298113881832055013440) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 116553870237712) (lf 6789041407241773760524) (lf 1543675923)) (node (lf 65424633159703) (lf 819749693805658128) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151127) (lf 8264952087519248678956) (lf 5839151127) (lf 5839151127)) (node (lf 2023543) (lf 139652339056726) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 954857689941966892) (lf 8707610878401625505806) (lf 10551960982613777399822)) (node (lf 1400987) (lf 14362001424) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 7822284274044454305838) (lf 15101305045) (lf 15101305045)) (node (lf 140204310257855) (lf 891797947766325260) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 1130517867491098672) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 1116999922857476160) (lf 7231952429390097743908) (lf 90673421238059478307651596)) (node (lf 8412670172895966150788) (lf 7822338307344378200092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023655) (lf 109963377180726) (lf 2023655) (lf 2023655))) (node (node (lf 42334217707533) (lf 3244399) (lf 6125057697579801018376) (lf 42334217707533)) (node (lf 1466419) (lf 1117010368419266646) (lf 7674737355146901635140) (lf 1466419)) (node (lf 121509793800333) (lf 9371810767442782191646) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 9371864833728054919240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670933) (lf 864780749122306076) (lf 7674584201973245181964) (lf 14295670933)) (node (lf 135801968320663) (lf 954858784151683088) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 9371810775139363586092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672183) (lf 9150593984532266614870) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351843) (lf 864786796906020910) (lf 9076680867865308987406) (lf 1351843)) (node (lf 12953559197) (lf 6346391615862070296604) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 9150503890549486485550) (lf 15101321431) (lf 15101321431)) (node (lf 1729451534465302624) (lf 1130504671069667342) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 1130512371275055172) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 1144024264971190339) (lf 9076861023945032040484) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 8265105201110486532124) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 138550679928886) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3219847) (lf 7231916385199915925512) (lf 1171471)) (node (lf 64325255864357) (lf 1144050657881211000) (lf 9076870070726705397868) (lf 64325255864357)) (node (lf 123709085556937) (lf 7896161313535881281566) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 9298167929425630068808) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 774708756708950046) (lf 9002839847275296391180) (lf 118209782210711)) (node (lf 8120639541) (lf 864791188308672528) (lf 8120639541) (lf 8120639541)) (node (lf 778333) (lf 136350985551916) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 738675560167014408) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 1144009973803499566) (lf 6789194534027151147028) (lf 1368103)) (node (lf 8523341879) (lf 7527046286976412385308) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 9150593962542034059310) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 1130494776001740822) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 1130538762238869612) (lf 10134610055)) (node (lf 105015240155303) (lf 1144026468625399884) (lf 8707755006783841157158) (lf 105015240155303)) (node (lf 14027399365) (lf 7895981169550786134046) (lf 14027399365) (lf 14027399365)) (node (lf 13429788191944845590604) (lf 9298059838636526469184) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9346855575561) (lf 94568939094032) (lf 9002893888271801679880) (lf 9346855575561)) (node (lf 103915996881045) (lf 1144000075715018768) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433429) (lf 7084333445201925619756) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576181) (lf 9150548943038434689100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 1134996726899245086) (lf 6493929531958414721038) (lf 1269907)) (node (lf 516147) (lf 1135012667535654928) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9372062976718496792620) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 1130533257969762312) (lf 2072827) (lf 2072827))) (node (node (lf 2617548809) (lf 1144013272338382900) (lf 9076545764274534137878) (lf 2617548809)) (node (lf 4362543153) (lf 9371729701549977747484) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 109963242962996) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 891802890870751259) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 936839992360697894) (lf 1204359)) (node (lf 15771984011) (lf 918839888039215168) (lf 7305658340891777351716) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 105563585773596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 9298167918430513791028) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3539291) (lf 7305550239107557474312) (lf 9597722763)) (node (lf 4362477615) (lf 963886881576763476) (lf 9002902917461288992816) (lf 4362477615)) (node (lf 100344827885064449117683724) (lf 7896026205547059920926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 9150593972437638709312) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 136347495456784) (lf 9002650696090946486284) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 11543085072) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986667543) (lf 7527091331768779194412) (lf 7986667543) (lf 7986667543)) (node (lf 69826975031351) (lf 138555109113976) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302685) (lf 1008913530458210348) (lf 7305703364793423233038) (lf 1302685)) (node (lf 4362575925) (lf 17046683664) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 9298023799943902789678) (lf 16980353237) (lf 16980353237)) (node (lf 1148555359906676926) (lf 1071933685383413772) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 1098975076504469552) (lf 4630683653)) (node (lf 95119232770189) (lf 1144019869408149568) (lf 9076626836764408348708) (lf 95119232770189)) (node (lf 12027736542807803314182) (lf 9298077833243826683932) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 9298059833138968330294) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 3482023) (lf 7305649318299359805448) (lf 95118293049483)) (node (lf 12282405043) (lf 1144031964036055126) (lf 9076689904751377694788) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 8265042151815214858270) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960177) (lf 138551887888456) (lf 16040960177) (lf 16040960177))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 7674593209172499939340) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1135002771930857488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272585) (lf 8265042159511796252716) (lf 6510272585) (lf 6510272585)) (node (lf 140204310421719) (lf 9372062999808240975958) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351717) (lf 11677491246) (lf 9076734911060837531662) (lf 1351717)) (node (lf 16980091061) (lf 7526983236581629083676) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 123156980039726) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 1130517865209397262) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 1130533261996294212) (lf 2617319431)) (node (lf 26941189349415) (lf 13691805772) (lf 7305703377987562766374) (lf 26941189349415)) (node (lf 44535120453641) (lf 9298167905236374257692) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 8265105215404137693238) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750407) (lf 3473789) (lf 8781442887394336833544) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 1144052856904466556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 9371900839435329765406) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 9372081006510169096264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376981) (lf 864780749256523806) (lf 9076680866765797359628) (lf 12416376981)) (node (lf 12416639157) (lf 954863182198259728) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 8265096202707324796972) (lf 1007711) (lf 1007711)) (node (lf 991351) (lf 792708304429342728) (lf 991351) (lf 991351))) (node (node (lf 6912663591) (lf 864790088998453300) (lf 7674737328758622568468) (lf 6912663591)) (node (lf 12953575607) (lf 8264916049926136627228) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 9372062977818008420398) (lf 843843) (lf 843843)) (node (lf 3162383) (lf 1130504671606538262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 6051162634893771505672) (lf 13355901063)) (node (lf 96218744414351) (lf 14362001475) (lf 9076897053841562697766) (lf 96218744414351)) (node (lf 936859236700815496) (lf 9371720695450234617886) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726093) (lf 9150503900445091135552) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898505) (lf 107214061027344) (lf 8781541966586139164680) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 819741997224149008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 7822203208151649861676) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 9371954907919625748556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020038606868) (lf 1144021518340046878) (lf 6125057700878335901710) (lf 10478164998020038606868)) (node (lf 1564861) (lf 954873077803057168) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 98967723868206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 698136016963354636) (lf 2072701) (lf 2072701))) (node (node (lf 3825606693) (lf 12215148598) (lf 9076590800270807924758) (lf 3825606693)) (node (lf 12953559225) (lf 98966515908636) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 7822338320538517733428) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 936838892849070116) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 1130534359360454692) (lf 155653)) (node (lf 1333091880531165192) (lf 963877534855512118) (lf 7674728322658879438870) (lf 1333091880531165192)) (node (lf 581699) (lf 9297969746852769595420) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 117659824472116) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140924421) (lf 3342673) (lf 7305541231908302716936) (lf 1140924421)) (node (lf 131404458745999) (lf 16644333688) (lf 9002839867066505691184) (lf 131404458745999)) (node (lf 1053954476615417994) (lf 95668115193886) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484325) (lf 123158187999296) (lf 16980484325) (lf 16980484325))) (node (node (lf 44533509398537) (lf 112161125400592) (lf 9076734907762302648328) (lf 44533509398537)) (node (lf 9002857885867424645268) (lf 954849988058529808) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 9371729710346070769708) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664330421) (lf 123159530176596) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 103914386137229) (lf 864785697394393132) (lf 7674584203072756809742) (lf 103914386137229)) (node (lf 1564851) (lf 954875276826345488) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 8264961095818015064110) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703804) (lf 1130493675819008012) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597579) (lf 3391789) (lf 1098969578946330662) (lf 1597579)) (node (lf 26941055082509) (lf 954868685058244672) (lf 7231916400593078714404) (lf 26941055082509)) (node (lf 117111478853765) (lf 9371810766343270563868) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 7527136373262611120182) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 6493920521460625080328) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 1135023665269669972) (lf 7674728341350577111096) (lf 35737416605713)) (node (lf 130305886871749) (lf 7379562407478526738462) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648378493627318318) (lf 9372081002112122585152) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12147925139) (lf 139646432993296) (lf 6493929530858903093260) (lf 12147925139)) (node (lf 101717107859607) (lf 1144008871808172048) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 7527136367765052981292) (lf 122609976533143) (lf 122609976533143)) (node (lf 113039213253971785714155574) (lf 9371909876321398472788) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1581213) (lf 1135001672419401772) (lf 7231952417295469838350) (lf 1581213)) (node (lf 4094074909) (lf 1117010363385823248) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 7896107279136445759534) (lf 1826911) (lf 1826911)) (node (lf 8523817057) (lf 1130493675953225742) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 936849887965347896) (lf 13221568645)) (node (lf 130304007577741) (lf 13422362691) (lf 8781541981979301953572) (lf 130304007577741)) (node (lf 127008023044231) (lf 138548935098396) (lf 127008023044231) (lf 127008023044231)) (node (lf 2040039) (lf 9150503894947532996662) (lf 2040039) (lf 2040039))) (node (node (lf 112711552966797) (lf 3228023) (lf 6789149491433807593480) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 1144037461594194016) (lf 8781587036667273412678) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 9150503881753393463326) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941681) (lf 9298113886230101524552) (lf 1941681) (lf 1941681))) (node (node (lf 10671546515) (lf 1008895937198424092) (lf 8707655913298387664908) (lf 10671546515)) (node (lf 3825655861) (lf 918833285130780688) (lf 3825655861) (lf 3825655861)) (node (lf 8120868937) (lf 8265060173910305767468) (lf 8120868937) (lf 8120868937)) (node (lf 140204310192311) (lf 9372081032898448162936) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413499013) (lf 1008901984982138926) (lf 6125057704176870785044) (lf 99517413499013)) (node (lf 1564735) (lf 9150296715071022415900) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 8265096203806836424750) (lf 6510321745) (lf 6510321745)) (node (lf 3318163) (lf 747682760227078164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 1130538759688732742) (lf 2617434119)) (node (lf 61026049777679) (lf 1008918479804039244) (lf 7231952430489609371686) (lf 61026049777679)) (node (lf 5436416009) (lf 6420241643651337650206) (lf 5436416009) (lf 5436416009)) (node (lf 9224444023324234301610) (lf 9298276005921082507318) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 3408255) (lf 7674674271766769500168) (lf 96217938911367)) (node (lf 134702591025331) (lf 900805692213133328) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 9150593953745941037086) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 138552156323916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416360585) (lf 13087522846) (lf 9076734909961325903884) (lf 12416360585)) (node (lf 12953526453) (lf 1144014369366392848) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 9150548925446248644652) (lf 2056413) (lf 2056413)) (node (lf 16712130805) (lf 882790748243132424) (lf 16712130805) (lf 16712130805))) (node (node (lf 819750800901554310) (lf 954862082686738484) (lf 6493992586751244533782) (lf 819750800901554310)) (node (lf 12819292319) (lf 7527055294175667142684) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 7379562419573154644020) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 1062934734277804054) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 792724802137096230) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 1116999922186387510) (lf 9002902903167637831702) (lf 7181033515)) (node (lf 1630403) (lf 7896026204447548293148) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 139650057355316) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004103) (lf 3211609) (lf 5460875831733246869512) (lf 13490004103)) (node (lf 8781505959783715651726) (lf 16912449603) (lf 8707746005082144538672) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 9371729702649489375262) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 7896161332227578953792) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035389090457605750792) (lf 548880) (lf 6051171644292049518604) (lf 10035389090457605750792)) (node (lf 65424767508519) (lf 1144001175226662928) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 98967589650476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 123159664394326) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551816850382935736334) (lf 11544059948) (lf 6789149494732342476814) (lf 10551816850382935736334)) (node (lf 1466539) (lf 1135019264605519888) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 7379562416274619760686) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 828747552983023628) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3359023) (lf 891809493645049904) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 1008911880586788928) (lf 8781442902787499622436) (lf 90671650296583557193433100)) (node (lf 7822338331541218279556) (lf 9298059818845317169180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 9150449851752004452406) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740152582149) (lf 3309933) (lf 7231799291609604079624) (lf 24740152582149)) (node (lf 12953460911) (lf 1008923977362178134) (lf 9002902921859335503928) (lf 12953460911)) (node (lf 114912724033677) (lf 8265006123018195828766) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 8265060189303468556360) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474325) (lf 783715955829489692) (lf 6789140486433576091660) (lf 14295474325)) (node (lf 135801968418983) (lf 900815587817930768) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 8265006130714777223212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538359) (lf 9298276022413756923988) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 303139) (lf 1144021519279570988) (lf 9076626824669780443150) (lf 303139)) (node (lf 8389107741) (lf 1135043453861691408) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 112161863598126) (lf 8523604055) (lf 8523604055)) (node (lf 8389599297) (lf 792718756098211854) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 1130534360702631992) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 963880277192015939) (lf 8781587017975575740452) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 9150539909450900865052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876169) (lf 117659958689846) (lf 1876169) (lf 1876169))) (node (node (lf 918828892453707914) (lf 3342711) (lf 8707610875103090622472) (lf 918828892453707914)) (node (lf 29140480991253) (lf 1135043458626453624) (lf 9076861042636729712710) (lf 29140480991253)) (node (lf 1513254010118275088) (lf 136350046027806) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1990771) (lf 9298122893429356281928) (lf 1990771) (lf 1990771))) (node (node (lf 14429708439) (lf 1135014318951071772) (lf 7305739392490930634764) (lf 14429708439)) (node (lf 8120639543) (lf 1116991671687872528) (lf 8120639543) (lf 8120639543)) (node (lf 1549304248285167688) (lf 116559775957036) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957968232630) (lf 1130481580922486792) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1026915284114751620) (lf 1135002774548742190) (lf 7305649324896429572116) (lf 1026915284114751620)) (node (lf 8523358271) (lf 6715389547731715719196) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 9150548926545760272430) (lf 15101305041) (lf 15101305041)) (node (lf 3178761) (lf 1062934734143586324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 1071986464089030764) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 1135019269370642508) (lf 9076626837863919976486) (lf 91277957943850287122169870)) (node (lf 14027399367) (lf 7527046288075924013086) (lf 14027399367) (lf 14027399367)) (node (lf 68726792429613) (lf 7822320312737077985344) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95668115988618) (lf 89620666875920) (lf 7674728314962298044424) (lf 95668115988618)) (node (lf 101716973625493) (lf 1008892084880637968) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 9372062969021915398174) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 9150539935839179931724) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 253979) (lf 1008895937332641822) (lf 6789068429939049660430) (lf 253979)) (node (lf 1116998273120780468) (lf 954868679756480528) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056415) (lf 9298167914032467279916) (lf 2056415) (lf 2056415)) (node (lf 136905708437688) (lf 936833943771676680) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8486322024707295297670) (lf 1116991671687995444) (lf 7674584207470803320854) (lf 8486322024707295297670)) (node (lf 17114325151) (lf 8264925057125391384604) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 8265006135112823734324) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 1130500274499485732) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 882796796832153638) (lf 1335429)) (node (lf 15772000427) (lf 900825489529700416) (lf 6494001601647080685604) (lf 15772000427)) (node (lf 46734412161093) (lf 9371765730346996776988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876133) (lf 8265105214304626065460) (lf 1876133) (lf 1876133))) (node (node (lf 1006739467) (lf 3359067) (lf 6493893499862860808200) (lf 1006739467)) (node (lf 3288719405) (lf 17047249022) (lf 7674737344151785357360) (lf 3288719405)) (node (lf 59928551661581) (lf 9297969747952281223198) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 8265105220901695832128) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 117658683621392) (lf 7231763265011608305676) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 864785690750451728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376054807) (lf 9150395803058917769260) (lf 6376054807) (lf 6376054807)) (node (lf 69827109511255) (lf 136354475212896) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10671546511) (lf 954857684640227372) (lf 9076545759876487626766) (lf 10671546511)) (node (lf 2056363) (lf 15033171984) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 7896071250339426730030) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678942) (lf 936833944040112140) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1062946279485440048) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 1135012670153392192) (lf 7305739405685070168100) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 7896125283639350624284) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 7896107283534492270646) (lf 1892551) (lf 1892551))) (node (node (lf 42334217805837) (lf 3285391) (lf 6493992579054663139336) (lf 42334217805837)) (node (lf 3691421747) (lf 1135024764781297750) (lf 8707755023276515573828) (lf 3691421747)) (node (lf 130305886822541) (lf 7527172388865490616350) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 117661166649416) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 900809546141335580) (lf 9002749775282748817420) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 963865983540641808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 7527172396562072010796) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440087) (lf 9298167937122211463254) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368227) (lf 918829992434565166) (lf 7674737325460087685134) (lf 1368227)) (node (lf 16980123837) (lf 6420178592157042720796) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 9371864819434403758126) (lf 17114603743) (lf 17114603743)) (node (lf 1729450434685042752) (lf 882790748645785614) (lf 1729450434685042752) (lf 1729450434685042752)))) (node (node (node (lf 1105927) (lf 3440961) (lf 936856485035114564) (lf 1105927)) (node (lf 8707709974640019669132) (lf 13690830883) (lf 9076897052742051069988) (lf 8707709974640019669132)) (node (lf 4899528773) (lf 9150548916650155622428) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 139650191573046) (lf 7449976939) (lf 7449976939))) (node (node (lf 17043571204107) (lf 3391869) (lf 7305703361494888349704) (lf 17043571204107)) (node (lf 64325255864341) (lf 1144052852273938467) (lf 9076897092324469669996) (lf 64325255864341)) (node (lf 14027432137) (lf 8265096195010743402526) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 9371954905720602493000) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 783715955963707422) (lf 9076626823570268815372) (lf 7896026205551422750854)) (node (lf 8120705081) (lf 900819985864507408) (lf 8120705081) (lf 8120705081)) (node (lf 761931) (lf 138550008840236) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 1130493675550572552) (lf 2039929) (lf 2039929))) (node (node (lf 3691372583) (lf 1144009971319988270) (lf 7305703368091958116372) (lf 3691372583)) (node (lf 4228243487) (lf 94568469331996) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 9298167915131978907694) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 792718756635082774) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 1099009161364930670) (lf 11208351879)) (node (lf 97318524477583) (lf 14228414548) (lf 9002947947960004640806) (lf 97318524477583)) (node (lf 114912455598217) (lf 8264916051025648255006) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 112163071557696) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854093) (lf 94562496643088) (lf 9076680864566774104072) (lf 26939175854093)) (node (lf 134702859460773) (lf 774706000279355408) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 7379481350381815316524) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 9371909871923351961676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 1134993975838007326) (lf 7305586271203111387150) (lf 1269899)) (node (lf 516139) (lf 1144019866924613648) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 9372080991117006307372) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 1071941932593037320) (lf 2089211) (lf 2089211))) (node (node (lf 3825606695) (lf 1144013269854871604) (lf 6789194535126662774806) (lf 3825606695)) (node (lf 11806208975238779568176) (lf 7084360458003596869660) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 7822320306140008218676) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 891802896575283236) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1130517866820010022) (lf 1335431)) (node (lf 8633859947400709554314) (lf 918839882200670272) (lf 7674593222366639472676) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 7822284264148849655836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 9371954894725486215220) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3318163) (lf 7674485120582419595272) (lf 11476770955)) (node (lf 3288719377) (lf 1008922875703066708) (lf 9076689893756261417008) (lf 3288719377)) (node (lf 100344827939107644646129676) (lf 8264961087021922041886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324271) (lf 9298167925027583557696) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 138549404860432) (lf 6051198665889813790732) (lf 46732801187861)) (node (lf 101717107957927) (lf 954857684640038928) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 100067101294636) (lf 65426780905495) (lf 65426780905495)) (node (lf 113039213253971786519593046) (lf 139654620758136) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 12953313437) (lf 1116987276527599660) (lf 7674638246268285353998) (lf 12953313437)) (node (lf 4362575917) (lf 1008922871206674448) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 9371810776238875213870) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 1098963530625744908) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 1107982275759226928) (lf 4630814725)) (node (lf 103915728511141) (lf 1144019866924638272) (lf 7305793448880598712356) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 9371864809538799108124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 9371846809433940754486) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 3195253) (lf 7674584199774221926408) (lf 112711552835723)) (node (lf 12148170899) (lf 1144031966183538774) (lf 8707800059272789360708) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 9298059819944828796958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958097) (lf 139651399532616) (lf 1958097) (lf 1958097))) (node (node (lf 10256632915856606773254) (lf 10940022812) (lf 6789194529629104635916) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 1144009971319816208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967255) (lf 9371846803936382615596) (lf 8120967255) (lf 8120967255)) (node (lf 140204310421687) (lf 9372081014206750490710) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3557138469) (lf 13087653934) (lf 9076861011850404134926) (lf 3557138469)) (node (lf 12684992669) (lf 86871887822876) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 136351119769646) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 1062934733740933134) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 1071964473856475204) (lf 4764803079)) (node (lf 26941189316623) (lf 954875282128011340) (lf 7674638259462424887334) (lf 26941189316623)) (node (lf 4899528713) (lf 9371954881531346681884) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 9150548930943806783542) (lf 15906726091) (lf 15906726091))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 9002803816279254106120) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337380) (lf 711654505045000208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 8265105202209998159902) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 116561923440716) (lf 2007157) (lf 2007157))) (node (node (lf 1237129) (lf 864777994370547742) (lf 7674737324360576057356) (lf 1237129)) (node (lf 136901614297269) (lf 963870381587218448) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608356753915930) (lf 9150539918246993887276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147449) (lf 792718755695558664) (lf 8121147449) (lf 8121147449))) (node (node (lf 88859811120685952352403462) (lf 918833290969448500) (lf 8707754996888236507156) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 9150359765465805717532) (lf 12953575599) (lf 12953575599)) (node (lf 843811) (lf 9372080992216517935150) (lf 843811) (lf 843811)) (node (lf 3211535) (lf 882790749182656534) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3539277) (lf 6124949611188743929864) (lf 13356032135)) (node (lf 131403384971431) (lf 14362894422) (lf 7231952435987167510576) (lf 131403384971431)) (node (lf 12175328511995280900106) (lf 6715398556030482104350) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726061) (lf 9298077853035035983936) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 98966985670672) (lf 9002902895471056437256) (lf 44533509398543)) (node (lf 9002857885867424759972) (lf 864777994168942608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 7895990184446622285868) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205941) (lf 9298276018015710412876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164998020038606860) (lf 783720904101576748) (lf 6493992582353198022670) (lf 10478164998020038606860)) (node (lf 1548467) (lf 963880277192015888) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 8264952088618760306734) (lf 1810525) (lf 1810525)) (node (lf 8389566573) (lf 639588121155059724) (lf 8389566573) (lf 8389566573))) (node (node (lf 3288637449) (lf 12214362166) (lf 7305739397988488773654) (lf 3288637449)) (node (lf 12953559217) (lf 7822230220953321111580) (lf 12953559217) (lf 12953559217)) (node (lf 1990819) (lf 7896125296833490157620) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 1130517866685792292) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 1107975678689460260) (lf 155655)) (node (lf 1333096279248781320) (lf 1008906383028650038) (lf 9076680872263355498518) (lf 1333096279248781320)) (node (lf 614467) (lf 9371756723147742019612) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 123157382692916) (lf 7315693605) (lf 7315693605))) (node (node (lf 40133315338245) (lf 3375445) (lf 7674476113383164837896) (lf 40133315338245)) (node (lf 7010555477762724118670) (lf 16643981379) (lf 9076626843361478115376) (lf 7010555477762724118670)) (node (lf 1679437) (lf 7895990176750040891422) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 136352327729216) (lf 15906676941) (lf 15906676941))) (node (node (lf 10035244958226898321416) (lf 112155286855696) (lf 8781713103371979554824) (lf 10035244958226898321416)) (node (lf 1499191) (lf 1008893184392282128) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 7084360466799689891884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 136353669906516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8117414155484147122316) (lf 864785690951942188) (lf 8781388847497343172622) (lf 8117414155484147122316)) (node (lf 1564843) (lf 963882476215304208) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 9150404811357684154414) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054572732) (lf 747682759690207244) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335443) (lf 3440941) (lf 1130538757541249062) (lf 1335443)) (node (lf 59926672416805) (lf 954868679756505152) (lf 7305703376888051138596) (lf 59926672416805)) (node (lf 125908377247941) (lf 7527172387765978988572) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 105565330604086) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3178861) (lf 7231790284410349322248) (lf 1155085)) (node (lf 4362477585) (lf 1135023662652096579) (lf 9002893914660080746552) (lf 4362477585)) (node (lf 112713566560397) (lf 7527136360068471586846) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718443) (lf 112163608428616) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295408787) (lf 734173611149213724) (lf 7674521151578461880332) (lf 14295408787)) (node (lf 135802102669479) (lf 810743593928343568) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 105564659515436) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213249465437307715638) (lf 9150593983432754987092) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1843357) (lf 1135014320024813612) (lf 7305739393590442262542) (lf 1843357)) (node (lf 8389107765) (lf 1117015860944044048) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 8265042160611307880494) (lf 6510338135) (lf 6510338135)) (node (lf 8523817025) (lf 747682759824424974) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 1130517868027969592) (lf 10000375941)) (node (lf 103915460010125) (lf 13423370312) (lf 9002902910864219226148) (lf 103915460010125)) (node (lf 1035945575462789314) (lf 139648446742556) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892553) (lf 9298077847537477845046) (lf 1892553) (lf 1892553))) (node (node (lf 774704907278172292) (lf 3252619) (lf 7231871349203642138632) (lf 774704907278172292)) (node (lf 1482805) (lf 1144037463741677664) (lf 9002947965552190685254) (lf 1482805)) (node (lf 53331750395921) (lf 116558836432926) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906513073) (lf 9371900862525073948744) (lf 15906513073) (lf 15906513073))) (node (node (lf 14429642899) (lf 1116982328255512604) (lf 9002803818478277361676) (lf 14429642899)) (node (lf 66524279136309) (lf 12080021520) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967241) (lf 9150503889449974857772) (lf 8120967241) (lf 8120967241)) (node (lf 135805189939383) (lf 698134917183275016) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229502117) (lf 1008913530592428078) (lf 6493992585651732906004) (lf 125906229502117)) (node (lf 4362592311) (lf 9297870667660967264284) (lf 4362592311) (lf 4362592311)) (node (lf 794717) (lf 9150539919346505515054) (lf 794717) (lf 794717)) (node (lf 3326211) (lf 792718756500865044) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 1062963871671484496) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 1117004868713644108) (lf 7674674288259443916838) (lf 91276186993368266130636814)) (node (lf 114912455614661) (lf 6641602572536254922782) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 9372062982216054931510) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 3539327) (lf 8707691939896383438856) (lf 783713206178758790)) (node (lf 99517816152213) (lf 918820090991050768) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 9298167906335885885470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 139651667968076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1515657) (lf 954852741804097566) (lf 9076861010750892507148) (lf 1515657)) (node (lf 136902151184565) (lf 900825483422728208) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810587) (lf 9298122878036193493036) (lf 1810587) (lf 1810587)) (node (lf 136905775554745) (lf 1130511267736879112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1035927981531652258) (lf 954870335466537012) (lf 6789140491931134230550) (lf 1035927981531652258)) (node (lf 17114325175) (lf 95667980976156) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 7527136372163099492404) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 747687708499165220) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 1130500274633703462) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1135007172595253302) (lf 9076734915458884042774) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 8264961085922410414108) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 8265096207105371308084) (lf 1941733) (lf 1941733))) (node (node (lf 13490004101) (lf 3227993) (lf 5534662808028219293704) (lf 13490004101)) (node (lf 8781505959783715618958) (lf 16913031292) (lf 8781532981377116962864) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 98966650126366) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 8265096213702441074752) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389090457605734408) (lf 1597456) (lf 6124958620587021942796) (lf 10035389090457605734408)) (node (lf 65424767508503) (lf 783720896249823248) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 7822230229749414133804) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 136353804124246) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960965571011592206) (lf 11543273516) (lf 7305658328797149446158) (lf 10551960965571011592206)) (node (lf 1466523) (lf 1144026463994478608) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 7527136368864564609070) (lf 6241755165) (lf 6241755165)) (node (lf 8523800687) (lf 1130504670935449612) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 1130512369932877872) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 1116998271643877440) (lf 9002803831672416895012) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 9371846795140289593372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 9298023804341949300790) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3162479) (lf 7674521149379438624776) (lf 24740957921293)) (node (lf 12953460909) (lf 1117010366271782998) (lf 9076689898154307928120) (lf 12953460909)) (node (lf 130306155323533) (lf 9150449838557864919070) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 9150503904843137646664) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925125) (lf 810737553593761820) (lf 7231862344203410636812) (lf 12147925125)) (node (lf 105015642742935) (lf 918829986595848208) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 9150449846254446313516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672231) (lf 9372062998708729348180) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 319523) (lf 810743601377476654) (lf 7305793436785970806798) (lf 319523)) (node (lf 12953559221) (lf 1144050653250650128) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 7822338317239982850094) (lf 6376054815) (lf 6376054815)) (node (lf 8389402689) (lf 1130500273023090702) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 891820488761327684) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1117002666804314179) (lf 9002947946860493013028) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 9298113862040845713436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2040009) (lf 123157516910646) (lf 2040009) (lf 2040009))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 9002758780282980319240) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 1144050655733727352) (lf 9076897071433748742214) (lf 64324987412517)) (node (lf 1513262256791060496) (lf 138549069316126) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986913395) (lf 9371909869724328706120) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642887) (lf 1144003926019784732) (lf 7674674273965792755724) (lf 14429642887)) (node (lf 4362543157) (lf 1135006070465789968) (lf 4362543157) (lf 4362543157)) (node (lf 1549304248956272712) (lf 117659287601196) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9150697582724241866934) (lf 698139315229851656) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1026919682161262724) (lf 1135002771931029550) (lf 7674584206371291693076) (lf 1026919682161262724)) (node (lf 4228309039) (lf 7084324429206577840156) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 9298122879135705120814) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211529) (lf 738675561106538518) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 1099008061853302892) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 1144026466477916236) (lf 7305793449980110340134) (lf 91277957943850287122137102)) (node (lf 114912455614601) (lf 94568603549726) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930162339885) (lf 8265042170506912530496) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 95668115988614) (lf 85766403489808) (lf 8707745983091911983112) (lf 95668115988614)) (node (lf 134702591025317) (lf 1116978477548142608) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 9372080983420424912926) (lf 7852433477) (lf 7852433477)) (node (lf 136905641320629) (lf 9371900864724097204300) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1286299) (lf 1116982328389730334) (lf 6051207674188580175886) (lf 1286299)) (node (lf 499763) (lf 1008911876090232848) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 9371954890327439704108) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 1130517864806744072) (lf 1024123) (lf 1024123))) (node (node (lf 3288653861) (lf 1135006073083625524) (lf 8781388851895389683734) (lf 3288653861)) (node (lf 9371810785588483047582) (lf 9150368772665060474908) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 9150449850652492824628) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 828752501791981604) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 891803996086911014) (lf 1597573)) (node (lf 11745452171) (lf 900825483422752832) (lf 6789149506826970382372) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 7379562406379015110684) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 9150548929844295155764) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3391835) (lf 6789041405042750504968) (lf 2885804043)) (node (lf 35737416622125) (lf 963886879429279828) (lf 8707755012281399296048) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 7084369466302363254814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 9150548936441364922432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 123156241842192) (lf 7305550241306580729868) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 900814488306286608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667591) (lf 9297969755648862617644) (lf 7986667591) (lf 7986667591)) (node (lf 69827109511223) (lf 138553498501216) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12819095695) (lf 963864889196724268) (lf 6789194530728616263694) (lf 12819095695)) (node (lf 9224227824150015983770) (lf 16643981328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 8265006131814288850990) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678910) (lf 1062934733606715404) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 1071953478740197424) (lf 2483134469)) (node (lf 97318390292645) (lf 1135012667535679552) (lf 7674674287159932289060) (lf 97318390292645)) (node (lf 12027736550504451858498) (lf 8265060165114212745244) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892519) (lf 8265042165009354391606) (lf 1892519) (lf 1892519))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 6789140484234552836104) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 1135024762163740739) (lf 8781541999571487998020) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 109961766567966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 123158724870216) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 918823944650850332) (lf 6494001588452941152268) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1008901980485435408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167561) (lf 109962706092076) (lf 5839167561) (lf 5839167561)) (node (lf 136905775440055) (lf 9371954913417183887446) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1400995) (lf 918841538044854318) (lf 9076689875064563744782) (lf 1400995)) (node (lf 12685058221) (lf 6715326497336932417564) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 116559910174766) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 1130512367651176462) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1130517868833275972) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 13691543628) (lf 6789194543922755797030) (lf 8707709976289488437388)) (node (lf 40136939708425) (lf 9371909845535072895004) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 8265096208204882935862) (lf 7449960523) (lf 7449960523))) (node (node (lf 25840603766799) (lf 3416479) (lf 7674638242969750470664) (lf 25840603766799)) (node (lf 33538661720085) (lf 1144052854756982908) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206733) (lf 9150539910550412492830) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 9298276015816687157320) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237141) (lf 810737553727979550) (lf 7305793435686459179020) (lf 1237141)) (node (lf 11511308769138242404404) (lf 918834384642424848) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1007709) (lf 139649520484396) (lf 1007709) (lf 1007709)) (node (lf 8121147509) (lf 747682759421771784) (lf 8121147509) (lf 8121147509))) (node (node (lf 3154436103) (lf 819754099167117364) (lf 9002803822876323872788) (lf 3154436103)) (node (lf 8523341871) (lf 7822194192156302082076) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 9371954891426951331886) (lf 827459) (lf 827459)) (node (lf 3195149) (lf 1130500273559961622) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 1108016360619688046) (lf 13355835527)) (node (lf 131403519221927) (lf 14227767363) (lf 9076734924254977064998) (lf 131403519221927)) (node (lf 13490495625) (lf 9150359766565317345310) (lf 13490495625) (lf 13490495625)) (node (lf 13429788191944845393964) (lf 7822338327135587500096) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 44531361898509) (lf 107213926793232) (lf 7674737322161552801800) (lf 44531361898509)) (node (lf 134702859460757) (lf 783713199668314128) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726246480931749908) (lf 7527055302971760164908) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028053) (lf 9150593979034708475980) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 1144003926154002462) (lf 7674521152677973508110) (lf 1286173)) (node (lf 417835) (lf 918844280247222288) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 7084360467899201519662) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 1098963530357309448) (lf 2056435) (lf 2056435))) (node (node (lf 3288653833) (lf 864791194952532022) (lf 7231916392896497319958) (lf 3288653833)) (node (lf 12953575609) (lf 7379508363183486566428) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 8265042163909842763828) (lf 1990891) (lf 1990891)) (node (lf 3326231) (lf 891802894427799588) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1062940781927301158) (lf 1597575)) (node (lf 1417261) (lf 12886237248) (lf 8707610890496253411364) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 8265006121918684200988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 9298276004821570879540) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3514795) (lf 8707502788712033533960) (lf 13624254603)) (node (lf 35737416622097) (lf 1008922877850550356) (lf 9002947953457562779696) (lf 35737416622097)) (node (lf 100344827939109294114897932) (lf 9150404802561591132190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 9371954901322555981888) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182836931262867980292) (lf 138546787147792) (lf 6493920523659648335884) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 1008900880973791248) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 8264961094718503436332) (lf 135804116164807) (lf 135804116164807)) (node (lf 113039213253971786519593014) (lf 139654889193596) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 15100797085) (lf 1116987273641484332) (lf 8707655914397899292686) (lf 15100797085)) (node (lf 4362575901) (lf 1117009263874179088) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 7527172397661583638574) (lf 16980353229) (lf 16980353229)) (node (lf 8523849849) (lf 1107970729880502284) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 1130538758212337712) (lf 9463472261)) (node (lf 97318390243469) (lf 1144021520621748288) (lf 7674728330355460833316) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 117658213859356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 112162400469046) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 3309941) (lf 8707601867903835865096) (lf 95118293049477)) (node (lf 16308936883) (lf 1117015863829921888) (lf 9002947964452679057476) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 9371846796239801221150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958065) (lf 7896161336625625464904) (lf 1958065) (lf 1958065))) (node (node (lf 10256777031044682629126) (lf 10469531676) (lf 7231916387398939181068) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 819754091852234768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885321) (lf 112161729380396) (lf 8120885321) (lf 8120885321)) (node (lf 135805995245751) (lf 9298276029010826690656) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6778363941) (lf 954858789453594670) (lf 6051207677487115059220) (lf 6778363941)) (node (lf 16980091053) (lf 7822131141761518780444) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621446814) (lf 138550143057966) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260675) (lf 1071941932995690510) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 936857584546742342) (lf 1543626759)) (node (lf 61026184060967) (lf 954875276826345539) (lf 8707655927592038826022) (lf 61026184060967)) (node (lf 5436416069) (lf 9298275991627431346204) (lf 5436416069) (lf 5436416069)) (node (lf 16040943819) (lf 9150593966940080570422) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961376916589078724614) (lf 3539325) (lf 9076590792574226530312) (lf 9961376916589078724614)) (node (lf 93091568025198314593337364) (lf 783712100156669968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 9150548917749667250206) (lf 16309199059) (lf 16309199059)) (node (lf 68727597867093) (lf 117661435084876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1515671) (lf 918823944785068062) (lf 8707754992490189996044) (lf 1515671)) (node (lf 12953526455) (lf 1008906378532012048) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 9298113870836938735660) (lf 1827037) (lf 1827037)) (node (lf 991349) (lf 792708309462679560) (lf 991349) (lf 991349))) (node (node (lf 100617059360903) (lf 918833285130903604) (lf 9002947938064399990804) (lf 100617059360903)) (node (lf 12953575583) (lf 9297933718055750565916) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 8264961099116549947444) (lf 942187) (lf 942187)) (node (lf 3244303) (lf 891797948437413910) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 6493884492663606050824) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 15033720928) (lf 7305739412282139934768) (lf 105015105872015)) (node (lf 15772262603) (lf 7084333437505344225310) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 9371864829330008408128) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175837705) (lf 98960543219728) (lf 9076689871766028861448) (lf 26939175837705)) (node (lf 9002857885867424759956) (lf 900806791724777488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 8264925065921484406828) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 9372062994310682837068) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663780156267462668) (lf 878297596391964716) (lf 6789140487533087719438) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 1008916274136809488) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 7084369475098456277038) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 698139315498287116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825508361) (lf 13087719478) (lf 7674674279463350894614) (lf 3825508361)) (node (lf 12953526449) (lf 7896017197248293535772) (lf 12953526449) (lf 12953526449)) (node (lf 8929278100447367282850) (lf 8265060178308352278580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 1062939682415673380) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 286739) (lf 3440927) (lf 1130538757407031332) (lf 286739)) (node (lf 1400875) (lf 1008913531129298998) (lf 7674737329858134196246) (lf 1400875)) (node (lf 680003) (lf 7527091322972686172188) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 136351522422836) (lf 7852564549) (lf 7852564549))) (node (node (lf 4899086345) (lf 3539285) (lf 8707493781512778776584) (lf 4899086345)) (node (lf 8781505959783715651750) (lf 16644595832) (lf 7305793455477668479024) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 8264925058224903012382) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 138551351017536) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389073414974177288) (lf 112163272884240) (lf 9076861008551869251592) (lf 10035389073414974177288)) (node (lf 31339772796967) (lf 1116979577059786768) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 7379508371979579588652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513076) (lf 138552693194836) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302559) (lf 918828892922937388) (lf 9076536752677232869390) (lf 1302559)) (node (lf 1564827) (lf 1008918473160097808) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 9297978763947629002798) (lf 8389369941) (lf 8389369941)) (node (lf 1139548160517701820) (lf 1130494775330652172) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 828759098861748272) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 963875884313002048) (lf 7674638258362913259556) (lf 59926672416781)) (node (lf 117111747289221) (lf 109961632350236) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 7822284278442500816950) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 3195245) (lf 7674512142180183867400) (lf 15944059559947)) (node (lf 106114751783085) (lf 1144030864524427348) (lf 7674737348549831868472) (lf 106114751783085)) (node (lf 130305886871693) (lf 105563719991326) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 7822338331533634011208) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283283) (lf 774708756574732316) (lf 6125057699778824273932) (lf 117110136283283)) (node (lf 135802102669463) (lf 819750793317302288) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 7822284272944942678060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672243) (lf 9298167936022699835476) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1843393) (lf 1144008874291871788) (lf 7674674275065304383502) (lf 1843393)) (node (lf 4094009373) (lf 1135030259721961488) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 9298059828740921819182) (lf 8523620447) (lf 8523620447)) (node (lf 8523620417) (lf 747675611723776014) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 1062950677531951160) (lf 11074117765)) (node (lf 130303739076749) (lf 954873077803057187) (lf 9076689887159191650340) (lf 130303739076749)) (node (lf 963880284776317062) (lf 7896161312436369653788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16711999689) (lf 9371864823832450269238) (lf 16711999689) (lf 16711999689))) (node (node (lf 918820095354028164) (lf 3277175) (lf 7305658325498614562824) (lf 918820095354028164)) (node (lf 31339638579237) (lf 1135043456478969976) (lf 9076734941847163109446) (lf 31339638579237)) (node (lf 53331750363153) (lf 117658348077086) (lf 53331750363153) (lf 53331750363153)) (node (lf 1712305) (lf 8265105225299742343240) (lf 1712305) (lf 1712305))) (node (node (lf 10671546503) (lf 1116999920441557020) (lf 9076590794773249785868) (lf 10671546503)) (node (lf 4362543159) (lf 954862082686615568) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054145634376) (lf 9298077842039919706156) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9372063017957968363734) (lf 1130480481410842632) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 810742502000967812) (lf 1116988376039227438) (lf 6789140490831622602772) (lf 810742502000967812)) (node (lf 4362592303) (lf 9371657643955939688476) (lf 4362592303) (lf 4362592303)) (node (lf 794705) (lf 9371900848231422787630) (lf 794705) (lf 794705)) (node (lf 3482023) (lf 828747553519894548) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 1071971070926241872) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 1117004865827602499) (lf 8707691956389057855526) (lf 91277957943850287122169894)) (node (lf 13490512069) (lf 7084324430306089467934) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478797) (lf 9372080996614564446262) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86871016292486) (lf 3211649) (lf 9076626821371245559816) (lf 86871016292486)) (node (lf 134702322573477) (lf 10469212176) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 9371954882630858309662) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 7896161338824648720460) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 101165137297544) (lf 954849988058832926) (lf 6051198666989325418510) (lf 101165137297544)) (node (lf 16711622837) (lf 918839882200645648) (lf 16711622837) (lf 16711622837)) (node (lf 1827027) (lf 9371909854331165917228) (lf 1827027) (lf 1827027)) (node (lf 16712130745) (lf 891797947497889800) (lf 16712130745) (lf 16712130745))) (node (node (lf 1035923583015338118) (lf 1008905283517022260) (lf 7231862349700968775702) (lf 1035923583015338118)) (node (lf 12819226783) (lf 7822203199355556839452) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 105565196386356) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1130494776941264932) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 828753601303609382) (lf 1138821)) (node (lf 11745468587) (lf 1135014320695902262) (lf 9076861016248450646038) (lf 11745468587)) (node (lf 1728707) (lf 9150404801462079504412) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 9150539922645040398388) (lf 2007269) (lf 2007269))) (node (node (lf 109960357789828) (lf 3277145) (lf 6051171642093026263048) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 17046986878) (lf 9002893910262034235440) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 8264952079822667284510) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 9150539929242110165056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 116559171977232) (lf 6493893502061884063756) (lf 1204243)) (node (lf 30239992635415) (lf 810742494416699408) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 7896017206044386557996) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 138552827412566) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777399830) (lf 13087637548) (lf 7674593210272011567118) (lf 10551960982613777399830)) (node (lf 2056371) (lf 14227767312) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 105564793733166) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 882790748511567884) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 936845489918836784) (lf 2483101701)) (node (lf 90673421184014633310388236) (lf 1116998268757762112) (lf 9076590807967389319204) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 112160655638556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958119) (lf 9371810780636921724982) (lf 1958119) (lf 1958119))) (node (node (lf 42333143965709) (lf 3211631) (lf 9076473698983914684424) (lf 42333143965709)) (node (lf 105564995961004) (lf 1117010363385823299) (lf 9076861034940148318264) (lf 105564995961004)) (node (lf 130306960629957) (lf 9298023791147809767454) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 9298077857433082495048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295408773) (lf 819744752848519196) (lf 7305649320498383061004) (lf 14295408773)) (node (lf 135802505322663) (lf 11677319184) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553853078) (lf 9298023798844391161900) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204444672215) (lf 9372081013107238862932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 352291) (lf 819750800632234030) (lf 7674728318260832927758) (lf 352291)) (node (lf 12953559213) (lf 1144052852273938448) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 8265060175009817395246) (lf 8523603999) (lf 8523603999)) (node (lf 8120967233) (lf 828747553117241358) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 891820486613844036) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1135017065582231619) (lf 9076734923155465437220) (lf 8707655931444491223180)) (node (lf 1646665) (lf 9371900838335818137628) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 136351656640566) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 918828892453707908) (lf 3187075) (lf 6789194527430081380360) (lf 918828892453707908)) (node (lf 31339638464533) (lf 1144050653250650179) (lf 9076861048134287851600) (lf 31339638464533)) (node (lf 1513262256791027728) (lf 139648580960286) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577896691) (lf 9150593976835685220424) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905047) (lf 1144021518205829148) (lf 8707691942095406694412) (lf 14429905047)) (node (lf 66524816023605) (lf 1144013269854748688) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248956256328) (lf 123156845821996) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9372063017957162926262) (lf 698140414741495816) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8412526040113556504708) (lf 1135014320159031342) (lf 6494001592850987663380) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 7379472334386467536924) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 9371909855430677545006) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 747682760361295894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 1108015261108060268) (lf 13355786375)) (node (lf 97318524510375) (lf 1144026463994478659) (lf 8707745999584586399782) (lf 97318524510375)) (node (lf 13490512009) (lf 7822194193255813709854) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 9150485886046581620800) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 89620801110032) (lf 8781532959386884407304) (lf 783713206178758790)) (node (lf 134702591025301) (lf 1134992876326060048) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 6715398563727063498796) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576213) (lf 8265105227498765598796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302683) (lf 1116979577060089886) (lf 6124994650483552600078) (lf 1302683)) (node (lf 499755) (lf 1116998268757737488) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 9298276000423524368428) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 1062934733338279944) (lf 1040507) (lf 1040507))) (node (node (lf 3825524773) (lf 1135014320561684532) (lf 6494001593950499291158) (lf 3825524773)) (node (lf 1581121) (lf 9297942725255005323292) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 9298023803242437673012) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 882795697320525860) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1130512369261789222) (lf 1138823)) (node (lf 15772016811) (lf 900827140743299136) (lf 7231871364596804927524) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 7527136358968959959068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 9150593965840568942644) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 3473755) (lf 7231763262812585050120) (lf 5033287691)) (node (lf 26941189365777) (lf 963886874261880899) (lf 8781541988576371720240) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 100066161770526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 9371909865326282195008) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 136350381572112) (lf 7674485122781442850828) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 918828887084204048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 9371756731943835041836) (lf 5839052823) (lf 5839052823)) (node (lf 66528440148023) (lf 139653010145376) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8191210140077751713934) (lf 1008900885470511148) (lf 7231916388498450808846) (lf 8191210140077751713934)) (node (lf 1548349) (lf 16912449552) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 9150449847353957941294) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443547838) (lf 1071941932861472780) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 1130534360165761072) (lf 4630618117)) (node (lf 97318390292621) (lf 1135014321366990912) (lf 8707691955289546227748) (lf 97318390292621)) (node (lf 12027664485213765386246) (lf 9150503880653881835548) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577847527) (lf 9150485880549023481910) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 7231862342004387381256) (lf 81000834017446539126980612)) (node (lf 7717953587) (lf 1135024766928781398) (lf 9002902928456405270596) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 7822320294045380313118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960209) (lf 136352864600136) (lf 16040960209) (lf 16040960209))) (node (node (lf 47830836371475) (lf 918820090991370268) (lf 6789149493632830849036) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 1116988373152940048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885333) (lf 7896107278036934131756) (lf 8120885333) (lf 8120885333)) (node (lf 136905775308983) (lf 9298276023513268551766) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1466531) (lf 11678277678) (lf 9002947934765865107470) (lf 1466531)) (node (lf 12685058205) (lf 7084261378811794538524) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 117659421818926) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 936833944174329870) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1062957274601717828) (lf 1543577607)) (node (lf 1433647) (lf 13690830915) (lf 7231916401692590342182) (lf 1433647)) (node (lf 5436416071) (lf 9150593952646429409308) (lf 5436416071) (lf 5436416071)) (node (lf 7449960491) (lf 9150539923744552026166) (lf 7449960491) (lf 7449960491))) (node (node (lf 25840603750411) (lf 3441021) (lf 8707655911099364409352) (lf 25840603750411)) (node (lf 64324987297813) (lf 1144052852273938499) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 9298113863140357341214) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 9372062992111659581512) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 819744752982736926) (lf 7674728317161321299980) (lf 10134659209)) (node (lf 106115288719541) (lf 12214255632) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 7896161321232462676012) (lf 778315) (lf 778315)) (node (lf 8121147509) (lf 1130494775062216712) (lf 8121147509) (lf 8121147509))) (node (node (lf 6912598055) (lf 864790095440904244) (lf 7674728321559367811092) (lf 6912598055)) (node (lf 8523341855) (lf 7895981168451274506268) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 9298276001523035996206) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 828747553654112278) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 5239505895649074839560) (lf 11208417415)) (node (lf 131403519221903) (lf 14362632278) (lf 9076861025044543668262) (lf 131403519221903)) (node (lf 14027399305) (lf 9297933719155262193694) (lf 14027399305) (lf 14027399305)) (node (lf 16980484331) (lf 8265060184905422045248) (lf 16980484331) (lf 16980484331))) (node (node (lf 26939175854089) (lf 95668450738192) (lf 8707754990291166740488) (lf 26939175854089)) (node (lf 134702322458773) (lf 810734797835190288) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 95669054717996) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028021) (lf 9298167931624653324364) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478020865789331144716) (lf 1144001175226966046) (lf 9076473702282449567758) (lf 10478020865789331144716)) (node (lf 94905178124558540946620442) (lf 13422362640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 7379508373079091216430) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 1107970729612066824) (lf 2056427) (lf 2056427))) (node (node (lf 3825524745) (lf 918834390481076278) (lf 7305703369191469744150) (lf 3825524745)) (node (lf 12953575601) (lf 7527082315773431414812) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 112162266251316) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 1130512369127571492) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 1071947981182058534) (lf 1204363)) (node (lf 26941055131685) (lf 12885450816) (lf 9002758795676143108132) (lf 26941055131685)) (node (lf 117111747322053) (lf 9150449837458353291292) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 9372062981116543303732) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3162467) (lf 8781289765007005958152) (lf 11476787339)) (node (lf 4362477613) (lf 1117009266760155220) (lf 9076861030542101807152) (lf 4362477613)) (node (lf 114912724082885) (lf 9297978755151535980574) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740300103782) (lf 9298276011418640646208) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10182981046450943836164) (lf 138551552344080) (lf 7674512144379207122956) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 1116987273641295888) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 9297978762848117375020) (lf 135804116164759) (lf 135804116164759)) (node (lf 113039213253971786519461942) (lf 8265105231896812109908) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1581215) (lf 1116999921515298860) (lf 9002803819577788989454) (lf 1581215)) (node (lf 8389140541) (lf 1135023662652096528) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 109962840309806) (lf 14832738461) (lf 14832738461)) (node (lf 8523849825) (lf 698139315632504846) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 10000343173) (lf 3309881) (lf 882806692436803640) (lf 10000343173)) (node (lf 130304007577765) (lf 918844280247222307) (lf 7674737337554715590692) (lf 130304007577765)) (node (lf 127008023060679) (lf 123155772080156) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 7896125297933001785398) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 3162487) (lf 9002749773083725561864) (lf 112710479093893)) (node (lf 12282388627) (lf 1135030262339436640) (lf 9076861041537218084932) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 112160789856286) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040730801) (lf 8265096218100487585864) (lf 16040730801) (lf 16040730801))) (node (node (lf 10256777044238822162438) (lf 954852741669879836) (lf 7305703363693911605260) (lf 10256777044238822162438)) (node (lf 1515577) (lf 864790088797028368) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 7822338316140471222316) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323415) (lf 9372063005305799114848) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078338053) (lf 954858784151855150) (lf 6493929535256949604372) (lf 29140078338053)) (node (lf 16980091037) (lf 7895918118056491204636) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 139649654702126) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 1130534357884059662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 1130517868967493702) (lf 2617368583)) (node (lf 61026184060943) (lf 963882481382768716) (lf 9002803832771928522790) (lf 61026184060943)) (node (lf 44535120437257) (lf 9372062967922403770396) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 9298167919530025418806) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 7231952413996934955016) (lf 9961448974183116652550)) (node (lf 93091568025196665124454420) (lf 810733698323546128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 9298122870339612098590) (lf 14295916691) (lf 14295916691)) (node (lf 68727597867061) (lf 123158993305676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220745) (lf 10940039198) (lf 9076689873965052117004) (lf 1220745)) (node (lf 136902151184567) (lf 1116992771199516688) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 9371900847131911159852) (lf 1810643) (lf 1810643)) (node (lf 8121131065) (lf 1130500272620437512) (lf 8121131065) (lf 8121131065))) (node (node (lf 127005875364007) (lf 12080930868) (lf 9076861015148939018260) (lf 127005875364007)) (node (lf 17114341567) (lf 9371720694350722990108) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 9150404814656219037748) (lf 942147) (lf 942147)) (node (lf 3326223) (lf 1130512368188047382) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3211601) (lf 6789032397843495747592) (lf 1122313)) (node (lf 131404458746023) (lf 15033172035) (lf 7674674293757002055728) (lf 131404458746023)) (node (lf 13758980235) (lf 7379481342685233922078) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 116561118134336) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 100066497314832) (lf 8707800026287440527368) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 918821190502694928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 9150368781461153497132) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 9372081008709192351820) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312397) (lf 810742501865848876) (lf 7231862345302922264590) (lf 10537312397)) (node (lf 1548443) (lf 1135017065582231568) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 100067235512366) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527037) (lf 666609718919331852) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825606665) (lf 954863187500105782) (lf 9076626829067826954262) (lf 3825606665)) (node (lf 869299194305118384) (lf 8264952078723155656732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 9150503893848021368884) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1130533259848810532) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p40300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af492586530d3d506620187cd0fa6234442688a110e2505ca0c843aa87b0c1402d943723d60c9c927941510ce233c3e58159811200b40ac91cca86f016c2018517286e10eaa1dc09901d108de022817f013608dc06254178d96178435e9416a873016c20181b30c6a4dc40f491eb060a0c9492793e90a3650de433886d119e22cc3e587f30112000c09f5435a47e016c20181f703fe486c91381b30c6a079ca0982572496194c3128439286721bc44d93fd916a1a8a9a8c63326a2119c91e840100624ff29a8c40b08964d44407c4e7101d50c619281e8a85f145ca15542d86c207a2a15c15923d51d3e200803108364ffc277874f249a0bbc8e6542982c24732407c4ed09e248f440791cca84f1fa44025425842e0e52a11d23d08ce11229d1d3a310b950860c181328e4715343d3871f8e46175c38f541f80624ffa3a7c03108364ffc273924d0c1e1d3aa0ec60f0e15506e31a9370a833143c3a654178ca6492aa0ac4030c52145421d541384ea4d9aa08c04d02cd503e23e8662a81b090411b8394a81710040b091cd0a2e13bc21d841b28134c6443454078ad212d2a02c24301921214259923d00621062a01c5f50d6550062fa8704a7ff100430393fd89da106a297c7490d5e17f2296c52d0ace14ba9fdc07b26654fe626d852aa7ef1b3c30d85fca7eb057c8e653f3a7d604fa408c40910214fc602293ef82fe4ee29f6c403087604f49f5d3df10d94fa6314851b08750cee31e806f08950ce619c838306754f9e30787690c9d4f9602e809300154f8e3cb86b2a7c323143ee47658d9e1d943a64445881611129efc8b30fe50c0e03a844885ff0c0c1bd82fea62f01ec98b53dd829616e429553db8256166c28353d98bc21c6c45088d111814f5e2b1855d07ca1e5a9eac73126dd1c3e0d88047038d1c2638785e70e111e661c083790f314f4e2688593097d4f4646c88279172209a9e7c6df0dc23a429e6c20904d54f2e30f81ce89f313e42bc53c9813203129e3c6cf0e0d4f16367861b0e0d4f0e1f08332a783026407253bf813203223a7c6cf0e151d2e3a585ef0e9d07ae31f81ea893b0f6c24e53bd81d2084404c825290970ddc42c884a907b233441e53bb8e921d1c1988528a773026406353b782e605b406353b589ba1b629d9c8d111754ec604c80e6a75f06d41088026a75b006c2fe53ab8c5a4ea62018438a74f06cc31d85fca74b0dfc2bc4b4d84b62cba5a3d3a5169a1b745a353a58dbe1b845cf53a391a21f329d0d39910f94e7e43388cf0f954d8e00c9362a73b083c142480f809a10ba0e0c1ab101e07029cdc401083110d62018434a733233c43353978aca15dc25b53958eea1b442bc53938e061e129c8c14b0b72065a067c5bb07d61e62065c0cb001e033a9c7c4c502114e362cb841f096d4e2e3b985b70e861e5a9c4c795064a0a329c3c6ff0dde17f23c3c77307be16cc3cb8637076616543c3865926fd154e2d99384893b083c153828a893312642a9849ca70b1dcc9c1c3df0f314e062ce8786a6ff1dc43c287870d9e18542fe537d8362010430e82ed03994dee026842a8f77002c3dd87b8a6f3197424153778ee61c9c3cb85670db14dd61f4879aa6e71844214537183660c8c0f4536f87ca1e529b6c78d0d414dae1df81a889f713dc27d8578a6d316fc0d45367836618d40f35365813e09e40725363803e039a9b0c3270e994d7e1608394a6bb102c235863308951efe3df888f0a954d6e96b8c3701622f6a3cdc7730f354d6620481b1009e009a9abc4db0af10bce17382f307293efe233934a917b23443f648ad919e22b23e1c7c311793ef67df8fbd0af14d5630f804f08594d4e44d8862a6a3143c2a5534f8d9e1d329a6c46b269718cc9a240a382e6028a138c27104de0e52992d32508354d26459888ea68f028407344478816111a9a2c40b08914d060d99340a667102c999534385564cea9a0c63503d14cfe2c785831ad54cf66b887a91ae54cee1ed83fea67316dc99bc7730f314cd63b981eb0c7618fc3cd53338c821122998c63f03d104be0d981ea824b04940978026a65f083c145532d8b2e1412995c40b08994ca60cf8cc8a64f102c320844c90bf06cc32081ea8faf217c46287d6a64b0484430932391661fba990c6cf0e094c7e2c984b691d32314474531d8b2a0ee498dc7710f0d4c66468885ca62f19040f448a99152231442f482391aa208a407c8631136203a98ac3af25f94c4e2a5931190ba2344445530f906a23343fd47958ee61e52986c16f02e6039a46bc835119a235a985c20f050d4c262f18748a60f4b7c46d53058c6e1d22981c33d26030e2c14752ff836a06dc1ca52fd841e094297dc47f0af14be61be8286a5ef1dc41de86950f114bd6034808f001e039a979c3c5113d1f1e3e387e702111fe642887e991aa1fe23e4c7c90fd120ce46a8832a5e310342078578a5df0ea42c792dca5db01e422452eb85724ba610783b507294b9e0b4858f02f1227e15983169023186c21740ed919e2042075c0eb002e03b23dbc7b7113e1782417c8b9105d20ae470882a8227044c01352e589b6141a469c8d511a54b8e427880391c2200a405c89d1015237e47088dea5c30ed412652df8f921ffa96ec169015a05ec96dc10925b31fe446a87e2a5af4b5c6a280af163d4b5e05680b317114b5633183910af1) (ReplayFast.packedGroup 6 0x20c0408725247d501636b83948e4b486c316840303ea489c0fb9235035a05840ae91cd23d6044428b940b087648f4434886f10da0124468889b1166228442e87b9116a1fcc005813f01220c141889405249e492431894408ce3044409f42f5810602047fd8ff9036618d40f381e904ae0f8417a9227282609bc92585dd0816510c91e84010ce2493c311872506520e54120818101961b0c24292490832194c3c68863285e1a82392d24f0c4610041828ffb1ff247ac28c940f06360e5412081810196121420c87590f1a218c392871ea81f47ac9278519060a48d419b875b05720b04a0c886310ba226c46888c911161c842a586cd281d506620093ff0836503e92684e7283919c62009413249618d40d981e704de07a47fd8ff9089a512c92482410302194c06584850832218c44d88ab0ce21dec926860f0d9e503c2fe45dda826492c31a81b303ce095c91f85dd27de1894a19924885eb18d40d981e9060a02040ff80f7246a460c9b88325013247ac9279459247e102c17a851910b6233c3f8813f021e0444a0c8026a8b318d40d981e9060a516428d886d11661fcc0a081872761517e0c980e6a8bb03f407892272306508e139936685eb18cc20582f52845516e2f885f3004d516620193e923d6064c9d8545788161834024846728a312cc2165449896212942bc54458a3a15e2a1ec02d285150d6279924ca83301148e642f58062100407e91310832106c24284ef05ea47329f7d41324964e8e31293a885eb011407b93ef2305056642e84190836121427791cd02fe0114063400185ea05649d1800128924922000d3a302b218049268769246a07dc90d8635288a000491f53a382b21d8ca28924d0c0249220acd3a3243607d491381592707510c91e86c30c0649220acd3832746486c0fb9235247e493c02c85d30b9e505428a886f10ce226c46788c90f9650649278059062205648f554198eb21c829c1d3a3243607d491381f7246a01642ff85d50b9e3fec318844d0c9e492435e86010c06493491e86cf08ce48fca1e87650e92143c2db938308760dac43382ef119e47343e5802d01114e8e2ff85cf0ba206cc31a81e703d2193c12b8305286a493ca0c923526e247ac02b9457247a180c01892490d6a4e8c925545788ce514c91f54198c6a5062a1ac635036607a42268325249248d43019435288648f2a2ac7270bf9513e02d9414a8970cac197839485eb0bd4a2594512893513c91a94490ed2493492781b30c6a07a49b8830523d6514c91f840b28461f7602b87dca8a718a4a1b54518ece48d4a27c1ff2855512e17a844d249e512c3199443247a1ad436180312496489c3c6875903fe07d491a921b26e206cc0f491eb060a015c28c80890e3e1f4ca26c84d1195512e17a923f0bba18d4a24d21b03ea50ae36192268f87234445085e08e4b226c46445dd889a493c314805b08061ad4361924b244e1e340ff81f5246a486c9b881b303d2079c8f5830504ae4fa428d886f113622d446486a10bba1c92226c6310d86489c0ff81f5246a486c1928439836607a217ad2490872102c31982f50ea61134927942b243607dc91a8769249a1b343bd9423006213b49ff86e50f86218aa23c8cf117d50ae21c82f5089a493c319840b249206cc0f481e7060a0f84a22923526e20c6c8f585192856508aa22c6330366079c12b924f03fe489ca0982732496460c02a94451f7e48f2a22c6230ca600c49d1c0890fa6213445b936c889b18cc2058767246a07dc90d81b303d21cdc22642f58872510c91e82f5288a486c0fa9227274607d4913924f0c56016401892490d7a492c3ac878d0ca602243e9884d116e1a840e98b5ea747493c35e936f24961d649d1544588720bd49279443247a18cc2059249036607a40f39419060a0f8491a9371063647ac28c942a85eb510c91e803105ea486c02c81f7246a18843a742f58c6606cc0f482f503cd510e319846728731844327542b80ae3fec7fc8401006202243e687cb11a2233c42e87f127fe106420d813f249a124c27384ef021e44c48e6804505de009c099809b03060e52a0cd24f036607a40ff875b244e504c925924f26de4e8e3c68bac85eb3fec7fc832506620cac91a91eb03fe015c913827105ea1844307923d249a1f7601893ff0c434e8c04442f5a46a07fc91391eb00ae18cc03f864f0556119c91e876100622dbc0448167069a1f345a588d105ea21749ff924c8873492491f840328321d4c21c86210c6a18bc318921b2496493c0d681f70ca648d43b4924d0a2a1e3436693d888731d4c02d8001246a1d9c3b49439249e493490d8629282a1454366877b10d221bc468889b11762324372872109e20c44a1591cc8003016c20181f703fe486c91381b303ce504c12b82732496460c312843910ce21ac46788c50f961f74044800101bd50ce3299432a85f226c45a5419a47e4924a1a92352872486ca0c85ef0bc618bc318924b0ca6493c31681ad00b6100ca0a886910ce234446788a10f96178404486cd006200b4926923d239a1404177870aa8334924a1c921b03ea489c316805b2832493ca0a851510de226c45a88c90d7a492c3ac86530f1a1c7c0e986a0a83350e490d862d287a06b402d84032832022401691cd285e10ec434886f11a2226c45088b52883505c34f8748a87f184491e469f8f16)) (q (ReplayFast.packedGroup 6 0x48fc11b806d243618b491a806b23d60c2420180530f8911363e9884d10e210de2018436846f42ec11b807724360d560fb9234846f42ec91a923f001a006400b8ffb1ff247ac22685d502ce11e428b861103ee486c03985ff23061d4c07b80f1244e44c40bf8237018a031c1208243083e129409982c50fba493ca27830d10de219c44d88cf107e2324444872306a91f7631a801b003a1d8ca2582fb03ca1b5c13a86630bf917fe91f91eb0a2e42ec00d800d002e3fec7fc863500e6460c07b80f1244e44c43b0817f046e031412082a903ca512c2968f0c8bab47ac91a8053003648fc85d81f7243617540ff92268bab145c31a84030d861af4924924b0c4a194ca1b843b060a21bc0f2889b04ae4ff2286c3b905f1113685d9235247e11340b385d5247e47ac28b80530036003400b863500e6460c07b80f1244e44c411b817f018e031412082430a1a17fc927852d289e0c344368e33116607743f98da301aa05022ffd2490c6a3fec7fc876328964e0492681e50ef609d424e8e39068e39c2286d2491ff6193c3b0860f270249343bd8ed4889b47ac029801d03ee486c31a844d0c9e1d4c286924d0ec6493c18694528a1b145c201880f0a96222c447888911a222cc46788bb10da1f443f8843b0112173c2eb80030dce0d0c09f444d8c22183c91e87dd2499000600090bb1186000485d816502b648d491f844d23d6143428b806508ea48f49a893f48a1b0c14184850c889b113491a8065011e004c021803f247a47342ff8753102e486c28b863503d20c1445445ff811e00fc8e68043247a004c03284030a2e17fc90d830926a31d8445445ff8c6a07a432783050bfe0562461c40b0c6611bc22448bf83664c5a45ac737067114369a0921a8a1314242af850c91530444277813f0a961fd44268890902f48d4184862d00ca100c3e2c517087621b445987f3027e04449fa47b98e6e14b206dc62d00ce06b4201809304b64f943e287c10f72213444d88d110e2205c3ed843b03b604e406d442f881210ba3f7d3a90e3f037c9f0886a8e3b0ae41d682f88d434f0c1f0869f87160a122eec5fd042e1a9c14545d3807a023a226c15b23d50bd623a943882b300e42778111083604fc42d8083919e1fc2000c0010106056417a844d0ed249343008607249248f4a2b913101fa50aa226c08302b2174c2e785d1288648f43019249089a1ad4361924f2496489c0fa829b0eb21e3490d86a1268222c418288c511861c7217ad23505ea020c31987ee85eb020c0ac81ff2706489a041c2f50ea648fc02d80830ece1da492788bf2499020e91a82f5247e016c04181f703fe486c38f92268bab07dc90d441988120124a2842f58832486c0fb9235247e016c17a924f282a14540b0815d10da47348f588b302220c443f9813e85eb0bd4913805b02b217542e7844d2492180492686cf02ba47ac28b843b10de21b444d88b3116a1fcc0ae91eb0c62058434f91cd0e920444182813e883348fc17a922700b6177217ac05b03fe07d407b80fd246a486c8c19131036618d49b881e923d60c94a2c924e82b305643a9808311521da4926808126a248fc3b3924f0c660bd491393ef243609dc3158519062210629f7c63303664dc4a0981e923d6492c18285190c46106217ac1f505ea486a9a8c767249e1da49268753117f505428a8867119e22242a584f1285122a6041808102b248d40fb81ff2436489c31a871f247e1fbe205864d089110663668721118222fc46888cf10ba222420c471f8c6a06cc0f483052826492c3a993ef10d221bc43388d11136233c42e88c911121fbc92785150e3d1fbe3a98763066249348f593ff0a2e48f432686490a961024407471f8f1a1c7a20cd35127fe50fa17ac1b3285909de0ae91ea82b302040418159226203f4078945d244e460c90d81ad03ee48d41fe82f5288648f420087ef060a09dc927862b1152095c0ed881311a22174361841909264922454c4010d864924249841911524fca13bc1f7246a06b4226874f2492218c249889b1156205c9f9825704ee076c313924aa7e70abc35e821d249619ce329867285eb056489880fd244e517490d81f7246a0ff40d68083010248fc316932505ea493c91f86bd24964dbc3c6815d0a5a1454392c7591e710bd60fb9235089a1c9417a532588060dac162816102ba47348f58517022210ec43488d10f721fb400580a702391c9612b862d080606b4182832703b647ac40c884d10e20c8628b843a85eb18c41fe82af05ea0dac3f783b502c248f41298409071606d410993f706010bd63168403060a0c9c8f58161239a145c08893f308750566041808105ea486c0fb81f5246a489c39283212436493c3159443247a10040d683fd0fde0c140ac9183264a095c0ed881311a2217420d84ef28514c9692786bd26de492c3c682630eb237623f7c40106d60b140b0815d239a47ac08884ef2649056604c921b249e18aca21923d080206b4182943b04ae076c40988d102b10c863929443247a100431982f5243607d491381f7246a020c040844d24921d3c4318861113622cc4518817116a1fbca05940f23050c7618e83212819503e0d686bd2496189c1318653282e076c35083050f161d22a05d443247a06b41fe943b04ae09dc925862703b60c141b582c502c205748e691eb022213bc090472585ea) (q (ReplayFast.packedGroup 6 0x473296ac5bb032d493e31786cf0ec61d343a386a507ca22040db8332a49b16cc2e65245a4920bfc22b912f2396491407a82d31689492e22b9234a493115c919523f88ae47a291ec47f014548d67f98ff70af1002e9ef800aa44f0f84981521b891a4e6a8f5d39b0b9e4ea28e6d219246607cc912518381f603d489448e19ce24e8426748d58c2e10b2468c5670a0d233e31d81e6919b117422b923a918b4c8c005444b8c82112a06dc0f301b514be31b852e917318fc9dd48a380d24d1244ec06527d9226e1f2938891330e9c96e48978c4a1a8a44ac1b32669224e3bb92d490df1024437488188124fda43cc40327d11e1e3b893928aa71e1c2a9417982d205e20c5c16b031506460b581908efb1db43be417b82d205ea0bec16902f905de0b48176882b100420a44178802105a20ec401083921661a092f2831f05ac0c7418d82d606320edc1ad03b510ee201843a8f1f1dbc3c7443d880610f2406c8591019200642c8800909b227443c420d909a08323efc84d0fbd1f4e42687d28f83226c3e04877917221da40ec8b910391f9e45c87e6906b233441a481b919a206a422c8d510891ef646a87bc908f2384423483991c220e2439c8c511011f5646887d488f7233c23d47b5919e1ed22f0c8a30bc1156e44c855a9093225c2ad48479126156a422c8950ab511ee439847a86ef21241bb4843908a0dda40fc84706ed1ef64218376841b207c106400b8f7a002a3dac7b500151f063e0800aa26318e422250bb80c24e8a19dc40b06753fee22d944e8607102c1814ff983624f2a760c775276939c603393aa8f3316cc3cc4e3982de4e42719c40d26f1232e3b89380919310249bd48c788124dca45dc07726e122ce0399364822b05c408a46d98eea1b6210dc1b504351e4e3b987928f2f1dcc3cb41e78366079a0f2c1b303c9120e2068482830b05b40c241cf8362073a0e6c1b1039907260d881c8839706c40e541e38366078a215c409085510c620484308cc71ddc33147858ee21e123c1c7710f051e063b887808897102c22542c3836e0b0a272c40f09c9071e0d881c6832f05bc0cb47898ee21e22216c409085910a62048428901f01dc40745258c7a1492458c077283522be0399422914f0f949c540cf8ee6033a42fc07b10bd22862049354911f167497b487180c2019c8bc486f895610b2433c38b070a0cd2431c4db0a4d09562e886a2849f093c1be825490bb11a49a2484180de4d1241fc01f0189206631c9344902f01bc99944198c2e106240ac3e125d51ffe3ff8377113a2122409c06d00051fd6188813f0e4251343fa480f83660cc499847dd8f7621a23a7c25701bd1b960d983250c7e07920f4c1b303d2079c18d827089fb145c75940038366000a27cc187035111263fc83f28643100c190441b89fa13e2191c401083508de1dc839483d701dc0d9833103d504760d98323262d002603a932a800718fca184001823a0004227863308161d3c2249227046e1f743b3924f0dca0c4431580630ed2493436687530a321c84465884d0fea04fc00486bd0d86492c924860100051126372811d0c66102c000844f03ea11223eec11d0c66102c000844f0fba112622490ba8fe70b142ff47dd823a1f7400047f18a4251123eed4430fb91d3e97691ea8a4b102c03c852508951b9608e863308160004227874f2435199e33386e48f8b165c2834237823a18cc000844f081608dc224c06f089108de3e282368fdb4f6c0d447dd88c248f23e2c11d0c66102c000844f0e9f01ec22440038c46000a08ec7dd217605943e287dd217601b490d806b23d648d4184811d244e1f14036874e823b48fc3e287dd217601b490d862d035a01a48c180530d7a1b0c925924904c6194c0ed811d0d451f7691f845b00011f6646888a68f8b48fc0008453247a113c22d872321751d3e0f9921a8e47010c0474673919e1f621aac8c5116105061138603092619ca08ec819109a22da003c8e110820dda001c6530e42230446588d1109a22843fa85e1000e04fa000c00100a6047403d807900de01d490d91eb2176460c0d683550e461d4c3b38769249e4934188862b0a321b3439088c7119622cc42688150fa21fd40ed813f0282000c06a80888e470d5403a918300de42ec03c91eb00f6486c319805303ea489ca21923d0e4611043a7924f0622146435e924b0eb21e3472d936f1e711d3e20086c32492180c3a7886310ba234444d8813115e228ca0747239ff6193c9f3860d249a49243ae877b09da3b5476085990f010d56037807b046f486c1aa90ba823b000411b8165023917fe08885d589de00e4090411d823a0002226c3b5060109de3678746823b48fc226921b0c5a42ec11b811d0ea61d9c3b4924f249a513c28a86cd10de226c4648721062209da08ec23702ba113490d823700a600348f5807d0bfe42ec91f862d0806145c21d886d11661fcc43488d10fda06b47fd8161239a00b4088813f03ea0c141889227249e0ff4992836b22620b14361811d024205d427384f10baa4f249dc924d04824e0499045ffa17648fc31684030a2e10ec43388cf0f9650f404445d58c22183ca1a923c889b08dc029807700e6460c8f590bb247e145c22680f7244e1af43618161249649248e686252746194c088886f27da226c06a93fc889b47ac85d8517285200b42268088846f) (ReplayFast.packedGroup 6 0x45fa190c0650641025e37485fc80bb04ec036863508720c140f3825709ee11d4227800102be05940ad85c301ea03ec02e8061012e504c8f192192389025e22780610b7a018422787d710d221ac436931906aa4f7c04b85170ce219348e387611e19025e8f691bd112e00e427785d106450176036863508720c140f3847508de113c91d91cb246647a49128401007213bc3b0805d282609bc45492430a26144432a8097090e11ec92745c382b605940af84f7027601b431a84390b862e443268b95113a0d441a98b450e3a2da244ec51723c916f68f391c90b7a145c8f345c382b605940af84f708ea11bc44e92328a2344bc0888ff71fea3fc47f983051152491c288944b072e06042e184850916032c12492408b8700e4277841725e621842e193230ab6047c400817a913b472c91d84ef0ec222745ca8b8f0ec6142291fc3d907fd48c6413881ea3d7132c43f887d26324e648f5471f80c242ec12f871ea433145c2dec5bd086d485e31f81e6a3c303546db51cd85823b028e1c2170bf91c8628c8720913b47a49238b908faf018485d84370a2e47b23c8c5010861132632f809b043504ee264813b22f645e40f992ea899f171c267454b8c06024c01b8227016e1f5c9cd44c9827600040b2815b23861e44264921301f64bda264c4f7089e056c8e1816502761e440af84751ce21324434886b10da21cc9a48517239a22749a7854aa39b47140f991c6a38713dc09d816508de4732264d22303e648c209dc13b0992059491f44c9827613dc227846f08ea132490c921700c2056c8f08517086e21a443688bd27be05940af9215238617fc1a28670899304ec02f84f7089e4d54738886b10da21cc9ef84f708ea113c000816524961b0c2e384c909161d8491b534f80024d3c267535589ee11bc3b0816524652276316840300be06b408880390f76034c44e534f8a762e42994c631269d04ee27b844f08de11d409d9179230245fc438862d02b645b428b843b10da4d24994454b89de152a994c15f0a9613bc8b352f38a9e4c4420b413b89ee11d4237844f0276486490b806102b6478428b843710da4d240af854b09de470a09dc4f7089e000409d935502b6057c738886d26924bcc28b9328a5e746f427792f2a6cb13bc20b535589ee113c738886d27be017c23a924b82ca056c0af924b23ce472428b8670827713dc23784752476113c09d8000a6a3164c2e6413b82b647a40b2815f2466472c184813aa66b0f941ca52eda82a145497653338b2a1e02994c5c70a994bde28b8b90a5db21b49a4854ca5d705948be413b822200e427792f30802017c0d6888b11124c643dd808301da0c8c09d85cf01ae076a96ec8470fed493e42d8416a497479c1849230a49313c42a7523f8ec245f2754c76124412dee2c88504826f04dc3dd4127824e04525a9c3ff06f60cca441c60706451f7e28c922e8f6b0de419e44cd899a037a391c0430d43184421644fd8c621d9c32744cd899a1f7c44144f7a48a13dc391803d02b613f48b691810a2e01940af816522ce4c5c8be9179061218b433893eb087513f692284f70e4600f40ad800102be059498b86a109fa1e440308517086e2dec43680fb27be488490991c5061219c227ec15b09ee49143918165007a4c5c35084fd0002056c27b872302ca00f498b91e523c21af48f682630b8e1ed475a8347034e39a2466c03927fd1a8600091e92466486418486a10d7a490c13187b59c62367c1f087b48d4348cc8f492190612489407d825b16a61a845954791a3ca47840f991e28b7b21b49ef867089ef0004466800125da1c8c20c803d02b600040af8165248a4924308842f085a165c25293170f22131c07d924f09ee0bfc28385670b9a38142de834d01aa4ca474145bd9c0a36e41a682ab1d0513de000924502b61c8c20c803d0c2210bc2168597094a059498b8791098e492427b924b0b7a3aa40d081a70b66329c52383470672325a754ccc9033e16ec7418a47068e0ce472645bd80024914391803d0c2210b42178597094a13dc925815b0832059498b879101f6493c35e84c7247e03542de81a50b66291c7548339147d493e22b92249d5300f420c86c9011e005c15480c4947f36dc09c8d7e8b7b061c78585bd1b7204e435683e91c9a1ed63da828e8f2300040b2815f147e4bac3c88ea8a243159c2e6479189ee492c9278a470b76257c3c84a3f800205940af8a3f1d53141c2b385cd172214e45c94a3f89ee492c51f85b325d6291e318876304ed28fe48481870b7a1e4435e92dc8f234bac31888810ec61b3c3c886630e9a1ed61c583328e471c8c0ad8001119a1ed4885917f22da123492291810a2e3aa40af916709de4bdc75e47b580021c8c466815b248a057c890805d000213f491d912f2396100401b8093091a0444277841710b61ed451f8a4725ef165c282856f096d448697b9120a60701b4a0952478a2e146492348cda48a2332391c15b260645b4391924509fa4602998c80d0ab54c961b08338a6074914391815b2606000298bc06d011d4c0e759930325ee145c8905303a25e4bde07a8b769d9314044084e379d9204e471b52f38b8e153a391c0010e464bb692284572301491603784468e471c8c037815b00024bb407a815f02ca491497586310ec60bd2976c457225d4bae91f8457248e14645c852dd88ae)))) (q (q (ReplayFast.packedGroup 6 0x47a6024886e909321dc424516d8c2245b28f3c061220e00a4017802d24a2477c8f2c61305d607328e5c07b1f7d472603c934aa38f182c9cd51bd8c6646f28c3c60b2435461609882fca2ff11f4331474f832601c49d8465580ea4d2a266c76906d502469688061220e02440148655099a45940248047008a4afc92891df03e207ec3059277253e22bc8dd80550d8e4b3c07c80890f9a4c6406d46558caa461494f465580c2441c0fd9251009e118495f44cd805200340309107099a4a7c0fa81ff03f603f493b92af24a218d4458804f009610e490792bf23be0c1402b811101121f343e59319010604fc2878655259e4d7428b92ca8cab0184883831f22fe4b2a266c029001a003c03091070e9e49dc0f881f724a24abc027804b257e477c32a874f24ee184c8c392cb0c4e01848838059099a02248dd87cd0f964c6407693ff25a61da417680e90392095c15381db060a0daa32ac061220e03fc32a518780c2441c319918701fe03c496791bb237b11ac181518780c2441c02c80890f9a4c648bfd34d259e12341aa474f80c2441c45793672376095c02a809301e202243e5867301bd0246968809122ca1d3c8bf925100c2441c838906f0c2607340e591bd255e07fc0fb929f24ee22a403d9186a37b113c0309107230a4a7c5d181f524ee18d4327835b03c9461e36392cb08b24b3a8c2c061220e118c32a517f80c2441c22781f124ee45fc9fd92caa2ff018422d9106970b01dc454474f80c2441c015917f25962e148dd805501e202243e687cb0faa19cc030910701e2024c02a918524a207c493b807b0e9e4d9a8c2c061220e00ac838906f0c26072c10e80b7090a45b495f848d259e1b1c94f81f524ee01ec454516d88ce10b25c2c061220e00ac5c2916d253e4b3c45780ff24ee07c402c81f724a2022495786130f9a1f440e6931926920bac17691df25a646143a985c724914616a2193ff257d460632081e6a2ff0184883831f259e13348dd916d970a1b1c94f4b8580c2441c838906f03ea07ec93b925100e622a2266c02b01e2121a18fc62500b600ac07f81e9a2ce4ea2048d2d100c2441c838906f063e49440f881fb03fa00bc93b929f255e22bc31a91bb012209040f4807b2596133424380f90ca913360309107089e116422a8b84890f01548b6409180c2441c18f925103e249dc0fd929f03fa4abc0178061220e22bc8dd8055090e1f5c0c08257018a032c3638091090a4b3c07c85c70999121e31a907120de07a496888af237601ec9658061220e015436392cf01f211648b6431f80c2441c8bf92af063e49dc0fa8486a2ff018488381ff090f4a7c11e88cc863f0184883907120de0c7c94f86131152073403982ed23764b4c07b83670eba2e5218fc487047a072c38785e30bca0b840f48271002e079410d831f072945b685d9167a73e0222243c2e9090d3fde30e81cc9feb0ae41f083369fe315742954ba3876a4bf2467c1450229233630981ca81b713bc191406182b6036c8b2803d00c2144c9654487848a071a030c8cd01b6459401e84330a5a233c030931724ed0186030929f03e6121a5c2d2cf257e184443748cfa41e145c8dd8061253e11dc96780fb1721233606d9165007a483c030929f00d2023c22788cf24ee018c23792cb0a2e18b421d8869263207cc957816323be07b4928937d08ea4b4c46692be919f01a406d9165007a02640d988cf2596102c32088bf004e079c1f082bf02ca0cda467c06902764b4406d9165007a023c2278099241e0184838906f00ca145c312843b10d24c6423a88a90c6a4afc92881e70c1600ec9cd8279090a03249dc83bb049912fe28b84570875036e06d91bb097e01a4030929f011e010492881f9090d12fe25f846f259512fe90784bf0866145c29680a508ea11dc95f92cf08f612345c244bf80c24a7c0808477259d036e25f920f02be477c0888033090e022c046844f00c24a7c838906f03f2494423788a92596036c93b48a98c6a184c40bc43903ce073440a81ca8b87187c0e64511870a094225fc16500c24a7c95781f924a20104047806d03e649da030c6c7259e01842e1927700da117428844b98c3e072a030c8a9097212fc8dd85c324ee4c0c9688817259642ec43693df02be477c08880609153170c93b806d060a4d02030c0610a2e04fa005c111001604fa40bc5c324ee11bc40b45c382b6483c2e192cb112f01bc46145c382be477c2e184bf2376017c31683210a2e21b49ef86710612121a3dfc7bf10d921ae088809300661f7620187dd06411f5e1fe82ae8e3b01040e345c38b86195636392ce8ba300e42008111118a17fa2e1c44f08ae4b2c2dec06f2695144e037846f011d12fe03484bf0a2313dc95f44bf890e144492880410a26113c457846f08ee184c93b92cb259e072c316823d22ca123425f815f23bd12fe1aa84bf10b5144e034808f008249440b292af0a2307bc457927689ef010c23a808e897f4e6419084b982b6483a243c165255d11ee25c8561097d0d5601c936482b32e8c5d28533173904ee14088ce80bb04ec036805d02b24c9c8c0415980ba04ec27b844f02b24614312815b22da019428b832110da4f7c036815f02ca459c8be8671060a0c3421c863f230d0566201806d089e18ec21c830502be056c8b3916d00ca145c33893df10da0c842e7815908ea) (q (ReplayFast.packedGroup 6 0x2c5a494c5650aee05cc0b89359097a23d4020837f072209444948f4503ea267e9b38f849253089c4948989892634f2494cf6303ea241e9b3901291eb0dfc1c88251136a23d41bf839104a205c42b683870aca05cc4838989203e5204a3882870366009c49494731f2e4cdc98d89ab134a1e343ce877b1f3a267c3b18f9aa8e705b4a3c4929a03e05b449494771f2951c680f947302e605bc077817102e63ef40d9898f004d407e80f94711f29262648388f506fe0e44128857702e20e1c2b28173097a102401381b3050e26247de9473203e51d47ca501f8446089c7fe4fbd9f7a097c12d901e9f7b15dc2b685650ae63e9412e8fbc931305cc0b780ee920f23d41bf839104a215dc0b883870aca05cc0b790331f1240d47f48989045212f4204802703660a1c804947304c603bc7d548f586fe0e4412885770aca23d48198f89120e262435d84ba93133fa4114817102e652042478493205e40a42048027036617ac804842d08e624e60f88f5a920f3e24819837f072209442bb817102da15940b981b126b2009c25e90290926262449c80ad120d51d67c28f791f02096c1129472936b05c40b9948291eb51d41bf839104a223d40b8817328fa08941138f810362009c113817302e208947c093590aca15dc25e8f8507220e1c98682851ef2521412d866f136952167c2839106fe0e1c2b282851ef2096c98d89cea907072c0d885e9004d51f61bf839104a251f2a40c17102e6261c4c48026a8ff51fc247848b1f1d51fe7c9849320a551f60b88173131e262c013547ba8f607b40fd8f54a8f73f940fa8f50a8eb0dfc1c8825111ea05c40b9901d28ea009c0d8947aa8eb0dfc1c8825111ea4074a3a947b83da3ff2a3ac5e9039523d62bb81710aca05cc0d98027081217a425e88f51f2a51d40e58ffca8eb05b4111947a91eb15942bb8409097a51d42b28577081212f4112898911ea3e3c24586bb1f2523d60b68225125202bc11288f4a8eb17a40b69475044e51ee4c49479925251de05788f4a8eb072c7c0547382e205cc4be897b004d51c61128f808f0f16641dc87868f7f14543df941483930bb40e4546f816605eaa36c6790d0a17f2a35c6170c2a140aa34c5b90e6e05442955467877e1684a20931b0dd25172429c83d10a551963bb94638cba15e2a30c1b503660a12422c5a70ede05a42c18844a8bf136c282543f85ee50faa2ec6830cee17f2a2cc6f10e0217f2a2bc5ef0bc61c2aa29c4790c664caaa28c5832899513e1508087021902fe30d8ec9085e02fc0c242338ade15a4295422f84660dbc117544d874e02b40bd54458b361bd4a20c3bf0f094f7e2d093dea87b0e6c14a943ca87f18740e7428d8e5e16dc3cb4289851a0e14144543d841208c2a1dc689096950de3569432a8371d0ca0d543582561412a19c3e9266d50c62ca931aa85f1e8c3d48ed8a85b18fc0f2542b8dc60b72a14c4e30229508e1d9931aa843157c295541d80e6078aa0dc14f066d506641a82daa82f16dc9c2540f8c32072aa05c21f05b15026003882104594ff637b82faa7ef18640e453f58e621e5a9f9c80b10614fbe0e9826491af235c16d53ed86ea0b6a9f5c2b3068a0b6a9f4c82b04d54f9633b937ea7c319bc2c5877ca7bf0efc98d53cb8d5a4f529ddc6f70f094ed60ee93c2a7571a1c9d4c67b0bf94e2e1de938aa7471bd49c953a18ad212ea9cfc56f09754e4e1de85950f094e460988506a71f20f4403538b8b2a4d929c4c61b08594e0e31d81e4a7031ab41f4828726fb01cc145537b84964de630c81cca6e704a417e537189b614a218ac1d3062937ce36e86df1be54d96345931a903f0acc0e9881f105e099a9aec63d08894d561c5824ca69f136c2815313870a093295fc0b3257d4c0e1ed828aa5e70b3400352eb8566001a95fc41325a24afc24c52d3a57e125a968c3a10b0a02cc967c11b02f94b2e31a81e4a57f21dc3fe48db8c7a2102426c84d11b54abe30e81c8a53f120c2bc48d5809a235293bc04b038d494630981c8a49f07240e385e3001a079a925c0b101aa0a5c0c8938f24931f9c404524589de00e49898322a3db184c02081caa3cb11bc922411380e2044a11bc70b0e0a0ae411b510787d616ec3cb488380ea2062179c4f311050246007809f05e60732030d1e5012204ec0309276827701cc09d40618122018488381f523d9486e03c852a89630124258842c81b700b423080da9ce35024738520f8c3e486a8f2c09123ca47b635e929ea3cb04dc93b806103ea441a8efc04b23c946ee00681cc8da71b4c1615165808a5082838c1e7102a10e22edc00d03950c6e025861d05ee0732174c049085509fe30f804f086109ee04e8e32826f018488391bb026e4a7c048863b0d764b3c2ed92af23be079c356827b03f6494213dd07120de024431d84390636079c13f827b072a4b3c0309107237604dc94f80f70c2622a48f682e9008e4afc23d81c922ca0ebc1de848d171a2e2c8f3c7a116cd477e2ed92af1162483c8f38061220e03dc02a800d00f64b2c22c81fb24a2184c8f281cd0112477c16282ed0f9a1f3c08892d3117a21cc09084cb09ce13cc2428431257d176e03081ff220d04de35e809081bb4ea421b80dd0bb604da923c5f50bca1c2a921c2ed0399486e027842ea43301c4a2f51e98c2211c48f451ed809e22a2764c04d1d91) (ReplayFast.packedGroup 6 0x228c483835502e205cc7ee8f9100b607ec7c0935922ce47ac7c750738ada0e1c35a933720e6291c83a505b863e416a7eec0351146241c7ee87cf10e6132a7eec03506aa4f9402d805900ae40547ee88b127ff07fc82053e5806a00ac45189070111046698c87bb0232105a1aac0290d6a0d527dfc6e90db10d561aa88a30ada15cc7df93e5023a000c2959453088d4f967df88a3006a0dfc1c3934b27ca19341ff93ff282b07fc7c553ff870e15b499b85770aca12dc0ff85650ada1734821903f091a171c77c8ef50f4a39da9f2d34b0aee228c2b28fbf096e00d47a28f6b1ec612347b0837f070e19341ff83f10ec239e29d3c14f02cd0d561aa8f5511463dac7a28029006a15dc1c88171070e15942b9817303e651ec7b0935923be12dc7b18f4d0a0a123427786b5050e3dcc12e8dac86ab228c01a817102e6241c0fa81ff28f63e1480c900f26b200ac8ef93a720263f0c246835510ca05743e98fcf00ae02227cbc6b51f2d4e9e80c845f20254c9e3748784a30f40648098fe5091a088c6995167805600c47c7502383f607fc7f64f9f805e00ac7c04f9d809650fa7cdc46108b641327bec0b3161926962fa8696920f040c07e8f9291eb0a5458a471f812603cc38f48c380b610ea43cc659274d177630b803e8a9714ac9954327a2ce21e201fc4a9085900d67c4857702e215940b9803f006a009c2049029114640bc25b848d205e15b42b285cd0b8e298a0b1c6f50f0900d62a58f5b006a230c8154035805200d422b86c1205d00d62a58f5b1f1206c47f480350366402401f81c900521834193885b03de409c0b19029230e4ffc817903908ee4f9a0b1c1c90aca15cc17a84750ed210bc0b18506864f06cc80480670c5a06c47f4817102de4e64190941508763f4c81d850f02a60c9c0f790268a9706c47f481b303e240220e4c17102e6516a01fc0290d820724814803f1eb61184009801500523e248179397091a152c35a85dd206a40bc1bf856d070e159432685cd266e171c77c8ef50f1a1e7481d93e51ded1776817856d0aca17342e38eaa8a9700fc0e48633205611e42a5403f805207248148041007e3f141bf839104963e240b685650ae613bc28286c1205e4e5c24685dd186202b45c148a38d8200a20e4c02903923e222a5d02f1eb611647c480ff16ed07260e480431eb6113c2388467205e40ac18f86b5206907260218f5b0d8240bc07f8463205e15b42b285c70b9a2df2014c39106fe094447a81c920663e24014902900863d6c0268fc5009e3fa4114816d0ada15cc0fe81f10a96409c8048003116218d481d852b1fa610e428c8bd71aae046c1ac8d0e8a97010c7ad804f1fd201342b285730846141c0fe81f1204e402431a93e6805307247c4903311ea00a42bb816d0aca15cc2088603092612f42a582291fd201040258f5b1f8a141423080db09de21946188ea70fa602b4044805b00b2015c81590091fa64c9c21f814f0871152e2b28577082212f40e48f892066124c47a837f07220944451804b1f8a10442a548a38aca15dc20884bd03923e24819849311ea0dfc1c882510bba01440b08f5b1fd207f481345dd9fd200fc7e285dd059e059481345dd86fe0e3481141c991ea0dfc1c882510aee15940e48f95120e12f482b85dd1ede010480f88a3134a2c5c23b9064962f04042468b16934b26944c44bcf962a2f3c0578d32934b418407984531629228e0e4837f0722094447a890720ae17747b78041203e15942bb84bd1f2a228c9868fbb01e620642368b17091a4192451c1c911ea17747b7804111463ff24c4d30d1f75228e1c8838703da407431a81e708de228c14545dd83920dfc1c8825111ea005400981fb1ffa184c2bb8391070e07d40ff901d208e18d40f389890bfa198c09d85dc933f0b142ea4907809e010c7fe81fb1edd072647a837f072209442bb85650ae6241c0e4899f044e3df40218041007e12f42828f9b1f3a11dc4d24f9d844e124c69f8b1728e203cc9868f9e9f3715cc2b28043007e14142bb84bd0082267c1138f9d092634fca388f9b10323f22a38c16d17a20dfc1c6811b204734240b282f89f3b010c11386bb13493df61bf839104a223d448381c9133e1aec7be4f9b8aee15942088453097a34ca7bec22706fe0e4412885770ada159425d8f6b091e17342e38d42934b51fc8298101162d267e2bb85651e8a010c020803f097a407c35d947f1efa3e3c2a5c5650ae614142778d3e83930724483930d0c5e23d4009801506fe0e44128838703ea07ec0ff8f851f02267c0f386130bea17720e4c1fb039113ce22d846320b907262a5807f28f6089c47a837f072209442bb81710aca15cc0b993590096184c25e81ff134a072428581f520263f0c811849309e634fa4d2c1f5201d152e0ff89070c5e03f411388f506fe0e4412881e7134a1a9c2a549a58d760dfc1c882510aee159425d8001091e2c5a2a5c13b0c5e00540b8837f071a05cc9ac804b0c2649449d389891f5e40fc17e84930dda152c227864e93130e342b980031311267e1c685731f023e2c3098635000617f44c4c1c90db124a6073828a920f0e441c38907261a0a2a483c90712524d9ca3d49079252241c7c081ed133d241e2b2857711ea010c25e837f07220944494901f0086241c4c48fee920f010c0f689a50926241a4d2ccf50536))) (q (ReplayFast.packedGroup 6 0x15cc05b806f00d641843ee8fe2816f02d47b780f5098215dc2b280a5097602dc052839102e20dfc0b6817311f24d6449d8a5504a602cc4c540b78996415a05ac0f5098215dc2b280a509760e441bf816d016a094447040b585d600ac02a80f5012613042bb8565014a12ec08e904701ba41ac06f93190faa095419390570802123422f8a53273602d405b8607023208748368f9d1f950c9e450844f08ce121c830425583fa3ff206ec2eb005603d4049846304ea0154a09899f00ee41847f1840301121f343e593990ce6037209bc8b10c6a15b42b9807b04a9047607a82eb005615b42b9813720d604748308459090d04de02a80d108c618ec13a88bb133e1b947f19061064e04da06fc8690fb6015406f8257133e418422c90ba85d700ac02a80f5012613042bb8565014a12ec80e81ad1eea3f8c0fb81f503e2411c8198ffd23be3f2c7a2811105d61eec3ed80de85d7100482b85650ae6013c30f827f2486073417585069eeb40740fb815d208d3d3622780889e8b098c6a5c6bd20d534d62d781909853407c1148fe8969b01a49864b1795c62db45d287a517512b8e5718b730f5e2eb2571c7a70f462dba4dfc28701d526d62b68387266d2176360885c933f01ec8c0492990a20fca483c82710a9047603d8641023a0952470cae7163202cc5c048c5a5ae2bb2451c8a3118a03c407a8f6a918b3d1407c8f9291473d247bc80ff1f6d21fe0b6887182de06a242ec16d0ada15940b785cd03511c7e1b183fe8a9707fc8074121806a00347ad81211e9201cc1bf839110e200d40908f4900ea01cc03880a70c1a3d547b38f5b001a0e442b6838728f607cc0e58f610d6a3dcc143825d0a9613f422786c10d163dac99b8dbf11c21e7c6de454b9e9e3d547b3856d070e0e342b98f77067a14c428d83111b0104867ad80350e3e3d9c03d8079070e03441c882851eaa096c2a581ad1e9e3d140498053001a0dfc43f860d10ba092c0e682c50aca15cc8ef82ed1e9a141c7ba84f1022200cc4df88c5024121fe7ad80350e3e3d9c03d8391001a0dfc438c25110bb2334a3d471f8866029c01a856d0ae61c7c7aa80771e9e1f7629492f68e3f03447ad80a7006a00341c883870aca15cc0e8825b050a51ec0f98f610c26477c0e68f4d05da3dd428384f1166111ce3978526814f029c239871f01e603dc7a2471f88e6029c01a871f1e8a3de403981f51f091c7e23980a701fa3d2405380fd08e600d403981011ed611cc0538035001a0e441bf947b119a1b04128454b9eaa07cc7b04473814e00d4036806902ca11cc0798faf03e63e92239cf8b03e63e12053c035072215b41c385731f12029c7d580f11eb601ac036806f1fa60a1481585290a2e0594190d0091fa60e1c1c6816f204e0ccc1848c9901aa3602053c053001a05b42b6857300d201d403980711eb640ac8048fd301fe00ac0d6862d205e0c84294845b0a2e07dc6149027014e05843ee81111f890c86227862d064207dc4349027117a07c40b08fe91f8a184c23881cd0222267c814403f8c2e010c239803e806b228c01486b50069132e2468b8086ab01044da42558006152a01ac03507220e1c0b9816f0c6a24a40f340ef86c2053c39b8336806b4c3401a802906aa00d4265838707220a1412a837f0e3e092c077816d10e217cc4bd892b044602cc7f989b310ba4e5a438c03504aa1c7c07788f910fe113c2bb856d0aca15cc9a5887091f305c40b984090086009a43fc03509960e4412a837f0e3e092c07785770ada15942b984b710fe11bc438c871202921fe2bb856d0aca15cc9a5918710e307b491a44cb8e3e00d47c281ed1f01095612a803507220e1c986828509963e147bc87ef81f62d32265c38707224c34142857709960dfc38f824b04aa03bc01a80290aca115c47c84b710fe1fbc1118b168fdf04047f288711f4218b4049825b0fdd23e61c38391050a04040b881730086009c1aa88f690ff3fbc7d990130446096c67b487d96ea2b8c0598b1489974c341c88029006a0e1c265471f81de00d4014839102e20e1c0b981b10082009c98684cb850a26ec1aac6b51f7909567c9803504aa03cc9868fb684ab4c3480c8f9301de00d41c8817106fe0e1c0b982851f6e096c47c88f7004e0104125800104462c32077c03507220e1c45180ef1ed6241c7ee906704aa0a1c80c825d165d095645180ef1ed60d5482e84cb006a241c02d817102e607ec0ff800120864d64458800320a63f848348455064d03be12a80ef099705c40b98f9f26b2459a077c25506aa03bc7c88459006a228c4838029099618947cb44cb80b607a2077c35501de12342658255209a116401486b520b5132e12a8035114603bc1aa8029072205c41bf817326b2092c0b9817126b215dc2b685650ae61c7c91a822309e6132a38fc6b5070e15b499b817302e24d640b684590996088c0599001188a1e34a3d902300064012265c17302e210242b68565131634d4013864d084617346a88d4b0a82353a12ac0ef006a0e440b8837f02e63d14080848d1ec64d641258f5104462c62077c029006a0d540b881731f1e3d1483a8f5126b23d8c35a8f6708a200dc080817302de3dcc312871f09963d2443f887d01de4c64456825704aa4e6a83acf8f06fe0e440dc824b1e8a00d4111810116313f7635a80289f1f228c1aa84f3006a) (q (ReplayFast.packedGroup 6 0x40d44588fd3035618d40d9860d071a15cc81d81370232188c3c6902b0a6240e436c84030a361b34304875527b22aec32885fc823340ec4588fd30ada15cc3b486b5206a02de2958519016d0376a3d900912723fa206dc6c3001502de3c68724816b04cc0b34089826a059a014c04f005100fe01f8f511eaa07bc7b0403f807e07f40fb8fe4807f403c0f88fec8067186412381ca805f056c0af808902ca05c42b6857302e600fc05b847708ea11bc29480b5036601b401380db01ba01b42b985650a0a05947e08fdb09de00bc7e9803503f200cc7e6402f86fe0e3401740db80da15cc2b2850502ca0dfc1c68fc9209a13bc08c802f805e036c17c82cf13c904662bb856d0aca15cc815803503f200cc91a40dd82e605c403681b3004e145c53d40db805e22bc02e40b58ada15cc2948165070e0e3419980db016a07cc18481ef0232145c04580dc823315dc2b685650ae640ac017923481bb05c40b98a011406009a05ac5730aca14140b881731f86405405a9012816f0594044803f06fe15b41c3838d0ae64c5c047833300d201bc29480db016e3f0c80a851701ba00bc17c8fe5059e380a06ecfa50c1a0e441bf8387071a0a1480481f91fca07340e582fd048e1b6c0538b5b16660c3412f9072816f036c2b685730a5205941c6838706660e440f9830903de037414280b71f56145c1908b5a81bb0e441c3816f005e1af47d0828f010a400206dcfcf03e607bc7e9802f1f9902de80a81f3205500fe05b9317007e403a05bcfc71fae05c42b685650ae605cc23a846f0a0a40fc2949041016b13bc28b8a99152a022c013403f9fae018c0d68fc70ada15cc047806900de3ebc29490410a2e18b405a803f0832410c7c5845710d502d67e385650ae6141481f84ef08a63af2044c00d007a1b0c01a408584c628fc6414033848e0d52017c041005308fca07400b816a4194005802908ee3dba014c03320c200bc82b80291ffa182c005844f010a3f8c28b81fd208e07ec8198275118621a498c80db02c23f2a042c0291ffa07c40fe901d1162411a019c11d005302d48328033001a011c014403380660c6c005844f016a4194235906108ee3dbc02d80331f9600bc82b84ef010a15cc2b285050c260dfc0e682ed208e022483786cf26361c12044c75b0f7d02163a987630f7e0182019c0b520ca002c23b8f6f08d6418402d802f20ae00c4227816d02e641b4a0f88650fa6022436384d3018e029a017c0b520ca11c4005c0b705d6002c7dd807500d20c9a005c2eb016e002c7f1806b00f20c9a005c0dd20ae02dc00680b520ca002c0198f6f005e00ac7fe8f950c3e21ba019c00b02320bac06e9057016a419404281c91ede3e54019831e823302dc037845520c204d480e856d070e0e342b981650a52411c199851706122d6a005c0b702323dbc03790610806115480e81ad01ba415c02980b520ca07247ca809302ca057c8238fcb0a2e0c24005445585d602dc03d806d064f418422d8f6e85d7037482b80b700a602d483281191ede01a4036806f00d63eec80e90611fc607240af81ad0c5a3e544358fca8233037482b80b7001a02d483291e90d8e0e441bf903304a207ec4668ffc81bb02dc029800d05d60374819832700e601b47dd8f6f01ee07ec0ff8ffd208e184c08c81cc864f03741939033203a07d47b74327a03a037481982eb016e0e442b683870ae601a4037806b1f760a148308fe30a52096c28b8da2863f057c7e542eb85d611847b742eb816e01bc229906084e724ac056897a84ab2c3c0598b428393012425593b681bf0e441bf816d02e6031c0658047049902de06e80b520ca02dc7b7934d20c200d481991e920ae11549868b7701ee3eea06ec0b50d8e419205bc5d300531b1c01440b5816a3e54139804904aa037404780dd04aa02dc06f8fbb039241841c8838700da407435e906b051e098c22b8d9e81bb095423a8272816f130405a8f95016e0e441bf80dc839309cc05a8f9500920954234806f03924d1212ac25505d63dba12ac31f01be3eec7b7805501f202dc7fe802f20c2116412a904703d209d6312862d0c5241ac80e906f04ea1b9212acf6f016e095218fcf6f016e3ff40fd903284e713042b28577096a02d47ca816d02e609cc179c03d018d09ce82b827320c2114406f8fbb09823dbc07c847916ed0bae05b811d823a3ff2139c4c10aca15dc25a80b71ffa02d47ca93b7007a3dbc08ec1f103fa407409b904681bf02dc7fe930d00d23dbc03981f120390376126857702da15940b980cb018a012425a40b7816a3e54260857702e215940b98047016e037480e80b51f2a0e441c380df1f76047481982850fdd0476023816d02e6047206fc0b51f2a011c0b6817301be40cc08ec23d0189037e0348f6f01ba07d480e40dd816a3e5402384c101ba01b403d80771ede037c11e90330c26073408e81ff208d04767f190610ada15942b991df05da3f2c83685070a52145c2788f00823300c48ef82ed1f9641b431082f281bf011c2bb816d0aca05cc06684b90969037605a8f9502e6011c26085650aee05c405bd359096a4eda05ac0a5016a3eec06e80b701be407205bc0b71ede02d47dd81f52066046403a9061063e352a08cc0b51311037e0b9816f00e600a413980e481bb02dc2318f6e816f02d45a68fba816b02d47b780f50ada) (ReplayFast.packedGroup 6 0x321c6e4903f0272414c1f9530d9782492c62852f989b64f6a97bc3d303214b560b882bb25d1038e13283750631038607180e0a0b74654a0e9254a00b0ae40b683b70252083417c861d200a072c9ba804720b5492e06a83d31f1549260d4924387ca1dcc0b7869502920e5422f8211246b01cc07451eba09a3a0a8efc0ad1eaa471ea1e91c3904e1ff28c3c1d31b7146067aa8c0ca2cf0d4c1a38e5ca1770c541ba8264a11f30342578e40a0eb2fac2578daea0e7070c9dc506f8e9a3f8471c5001873e0af4367839505fa081c08b826b105a1fa4800506da78200349df4b5b876a08e45ad506b876a1a1c0e282529fbb033c35486a508ca03747ee5069876a0f9415c877302da04a4106839505f2071411c81850b361c142f7873b066a0cdc833c07703cd419638282fca0c303a422f50199fe637446b48c57078e082480c8f54902f0aa45998816a0bb0d1c1f9505b8aba061282bd30b0c7e4022829d2e3031541363268fbca093165c7cf5047883e11ea821c2b90d5a0fa43b982a9041e4ba47ed9381261941061e383c9190d40069739000912b1eac77a41eb83d62254039845ea07f0d1c6c1503b814a188281cc3471c9940d60e9834724a93ff61c5837d07223ff2070c0e1004d40ce15e86d8a05f0bec17e902b8096072a814c2bd0dda4dda40bc20f076a4c2c1458ba3049a06cc04c807301be070c40b92e90be2409e15d8026a0470d1c50341478b76051c0cb501d8b76407280fc3b525d24bfc15e85fca03b05540cb5019a7d21fda80ac265061e062a809c59f03093e5e3a08f96a01f033c0d45009850e3f94145500587d21dcc3a0873b1ff940063d58c569ffb4bfc8e183949ff30f241e28c9a9fe70a741518cfc9fdf011c4664fe3878e3f8a7f6cfc71c0908160e882049fcb01cc21c4fc79f8e3a0a7f1c3c51b053f8606e85fd1fbb008c0744fdb87d24cba7ebc2bd07293f4e06a81909f9f04e40c54fcd989212bc7744fcb9ba203546714fc98bce178c3a64fc786ce3ef27e2c39525fe084c2fe42e1876a0b827e0cfc11b713f0e6e88e5d078e4fba7e0c0d519913ef63d58f129f774b8c1f94fb7809210c236ac6d50bf93ece86b925d1f5701b40f14f9f883e12d27cec09f04350b8612682e107291e6e2dd83eb0f351ac635885fc9f2f1cec2fe4f9589ba140a7c9c66f1d8d3e46109917e9f1f1eac70b4f8b8b5a06427c2c84f07e53e0610986629eef1eac79f4f7582723dce2d6818e9edf04c42844f61895e3be27aac58f28993d4620f85089e9f17f439a81df06693d160dc822e8e6b1cac39a85fc9d8f02c41184d4b84d620ac4274b5b82fe0be25a6c19919cd2cce1da82a9038a2aee107824c952b1a9c35585fc812305cc0484a5387a6492a254c59d09511e461ed8790947f11dc98b40bf8c3602fa501c3e5283512fe26d9434841b0edc9b9406580ca12fa0d7c1af041928061d3886a8ce70ee4339462187561882193c06f064d279601d91c6937f1184a0f498987524f8249cc6130399073e30c81ce8643186c19044b9809e12e247cc3b3286123862d09440918711d4391444b80f6112a457c04f1ff112a63b884a9093e4e9498d486fa7da08aa435c58d28dd21a62c6844928dd21961dc81310e060bf242ec5b307ca1e5a3eec59309aa17323edc39b05460fca05fc4290b3e02fa3eac589289912be2c684ae8f9b1bf428347cb8d5a033a3dfc1912492042a3c8c2ab25f20ffa3aac55d0ace1c9637e93908d2b05241f183328ce71bdc3c14651876a4d5417d46218b1e05ea304c68d04a11776397876a8a97166ca1a44f38d2a232a265c12b030912be057817a89471a64364448787d21ab43ca446d8e5a5152232c3eb0b76033c3cb86a928a9117e1f592d488ab0f1414a820907e60ddc1838264839f011c12381ce86ab128c2578578832b06541f480ea864f11b42e94321809a1e4218fc63f08710bae84881ed211d09d614d823fa2f646240f89092816f05c40b980b683d300349a241c980e2054a09bc0fb165d047634680c6823301cc9d840dd803a4eb206dc4710bb902de0d88047004d00be23285dc8057002c06d86b5016e00cc017812101ba00ac81a81ff209100ae01780b70066048406e8035023201ec09b811d005504de9ff902a823b1b04279402b8c4a00bc05b80330242037408e802b006a014c05381e8823b50547c440dd81ba047430680b7006600d400681cd0ada0e1c2b986b50ece13f442e933706ae1d2c220852881bb037408ec02f016e00cc090803500ee057408c40dd816e00cc01a802f07220e1c0b780dd0c6618d431789bf00f9037605b8033006a0034466860d039a00740d8838d0ae6037417686d92751046608c854b201104660fa81f7204d03761c68573016e00cc01a800d119a183400e802f036219ec2fe86d90636059a019c047006502de017856d070e037408c8f5b1ea207e47b088b1026e1ad47b9811d266e3ddc7a7856d0ae602da09bc02f03f23d847a7856d070e15942b987670a563ddc3cb85190d821ad47b585cd1ee6171c3c68f34823300bc06e856d0ae604647f4902311623f3409b87670a56401428c856d0aca1b0432680010b9a118c2e38ec6826f22c47e6856d070e15cc35a811d20024cdc05b9004823307f40fd90270d6a046408ec391070e1b949be800282330e1c2b686b5266e))))) (q (q (q (ReplayFast.packedGroup 6 0x350c38180ad1e894ede08b813102f205dc2c480ad1ab14eb61e29249889212ba7b0c59d0b3241327a2c78905fe19947a241eb87d616ec9c181eb0f35205605792da84e3051c9d48f6105720d649248815272e3d0479f8c5b1ada0ee482180ad0546032c0d4816f0d2a09c41a9913aa7531dcc3b88f40a4933d8415c82a524924ea43b883b920864eb479f8c5b1baa35b477c839d078e0d4c43453ad83520f940b78149019e0e5422f86a51f394ea60a38f611e8206a415c81490d2a033c09d845ea4933d8415c83b524921dc43458783274b1bc43809038a4930ed40a38f61057249247a0481590e2205281cc1a902de052434a83e3072a0cdc31f821301ba079a7b0ce4d2072051c1e28f611e2a0ee482193971e7e316c6b68ef906924e6e1ce82a310d14e5e3e581a89ec30f141da90571e7e316c7b08349073a1fa4428930d854a0fca81cc2a522ce3f8c0a3903920df4b8c78a83b90f0e410c83752e387e61f6c1ce8bd8a0df21443f48c3f209b0e747e684af0faa350a821c689119540e67f18147076a40e462d8f61073a112281cc14703521dcc1da816f07d6033c88392ff0d4a1aa478a868b0f061bc4380906ea00b0e742574f619e82316c34588cb073a3d827e1c1d31ba5051e3d081468b3f0f9c0d4420198ae12bc77a4147828e0d641b3833f073e41343d58ecf1cba3cfc04383c5054a0fcc42a87e70402315c1db81290b3e3f0c3e590389f8706647e54201873e0a9472e83c507e6215440e88510fd2213c4158f550c4212bc6b480a51dea0ed482b868d1ba2074c10081b904a6081c1338fc30d32033c7e5459f810e041408580a50986167c0c241478f424b8c8218147200a4c3246cc8d91311401678b86ad057208341db812905f21874802801503954c360a392e303324c329c0c4c308261262986c39f20733c5c1528ff90d5a50cc2d185b71992393481c8f0b07e604e480752e3828e1e840d487cb1e2d49162af856f0979490e11581b905fd42ee0ad845f0351410e8268147208642ea813c1b7204d410e3d087ab20860a949215043825205b41da82b907c2410c40a820d05f22b0c5628f3f0eea1ddc30e8f4ea4871e841da8129138a0aa482b8ed31df23984261834709b249fa82bc2a9041e415a85dc2a5028e1e843d590bb076a0ae48218ac3158a3cfc80a9019a03206a285dc2a9041e42ec82bc3e90d5a415c24350bb873e316c730834721760f1422450bb8552188425780a51df21a345d1506b868e2812834c55d274140fe43f8814a0530ce44cf87b8a03305bc1f18149066e1cd43bb8213072940561da81c50df60bea809c16b100620ac80a8006912b3f0469a459f8b3e22527e9c5af1fa540066b68f5518b5051e0a38e358f423c5a5adc069011d281e9868bea938b030c80944c9978203545f541479c6a1a640a389c5140e0ae41f286a50ee606a40b683b7025208341ca92ff05f2132410d861d030a008c7cb93d6940f0f9415c81490332117c19b80d10e621eac80c49c59b7238d40a389c51f7a1d4c0758fc11fe641340d483b7025239345ad8a070a1e1dac35a86bd0d761bf405f9169232e46748cd860308ba4912503cfc1140d2d6e7e0872f140f42ec9cb49c59fc6051c7f98e350d3206647268db9073e1db49718d4f187e1fdc3f4820902d220ac003885104ce0c1c1f941478ef20ed40a382b924860f9415c83b50ee606a40b6812920d20e543988b5b27ae06120a3c3b51c6a1aa43528147035205b40948a071386271481f93910bfa0af47f0c6ed05f9281e0758fc1076a1aa43528fbd27223f841c182f905fa06c437693830bfa281c81181d323153f861da877325fe40a454085fc828f38d40a38fe11b71051e1f583b50ee605bc97f8e350b761aa435280d11502065c71c901d028e050c80082bd27024e442fe5001876a0e5417c81c3275d3f8614e83eb0ee605bc0cc8fe30d521a9434c839f200238e47f083f3220e1cbc8b34fe1876a4bfc427885110561fa41358207072a0af47f0906b014a188461f5001853a0fac1da877302de4bfc0cc8fe30d521a9434c839f2736213c1f99107200240a481193a4a00340043a6539b853a0fac1da877302de4bfc2dd8fe30d521a9434c882b04d6081c1ca82bd27024f8c388939b274b19242fe539ba0a6281a9c8c1c50df60bfa9c0c2bd0d521d348834e359c6a4f547de50bba702213a71ac0cf1f8238d472680cf1fc642ec9cd87930b464e446dc47c78f8e20229c8c39f0eda4e94404880b105e33240b59390a74b0644664539ba176033c7f1884f10064e6c64381910b461e4a9cdc84f10061e4c66485b726f942ee06790bb1f7a36e43979397873e1db4664816b26fa2024405882f272311546a7538190064df466450bb819e3f8c42788031f7a1cbc85d8c871f9e372285dcfbd0e5e213c38880cf1fe63f8c85d537da4963c2a9b9cc731eaa2f029aaccfd1eaa2faa8c0d1811a394b8e6a78f55187d38d671a904d019e1e543c983830aba06a41da8129030a0be40618247047a13643644e35854a38d281fc7ab1ba138d60678fc11c69403e971818e9c6b3ef43978711209a033c7f1839f201e04a481f83b51fc642ec3f0884f26aa38d464d8e59010e16b43df8105098602948098e40a6ab0e7c82e50bb9006414c64d924b1cb1414e41c882b03a60d1c85d503f9b06) (ReplayFast.packedGroup 6 0x191426c41d983a60762085cfc702163d141ed8e82840714b4036831e84030eac25741af83e64312085cfc7035e0f7c16282011fda3f1c0d783df07d606a47a28fc7035e0f7c10091eb1cda36541f28e2903a61f6414d83eb195603541c183b5285a04a473b82f9098606e408587e51036080a304c3ab25cd06be7a28e831f8e0f6496594351f8e0f741ec83c3070a08041da81af1b06326c7308fd3100a1fa40d18c0d07561884304908e835f3f1c1ee9435035e51041e1838504020ed40d181d91baa321c83a86578fee200c44a430f89c21ca4376903283b30a6ca0a41afa86a3f1c1ee83c3070a08041da81d303b2375464381a30b5e05ac3b6821d17d641d41d587f725be200c46f8d35031e034c188830f0f1e0ddc32b86a3035e22da83acbeb0756188483a8609814a1822a20cfc707ba03aaa1fc15b0a5950d61fb8fc6a86316dca19542d876a04a44e2541f9cba1c4c72c541b8ae615b4294506f85720cca7e3d41b20de3f1c100541b86c641baa0acfc12311504e0e992e981aa4ba2a07c29b03a643029ffc8dd0ef94fbe86d877b21ad047608e824aa0df3d14741906f076a0ffa9f6d093221e03fc8cd51ab9baa1c547e091aaa7cb1c5c94253bfa12641f407a90d4a7531c1417d53a5a18246240789134812302440725391a312424c0fb9194a5d303ac8c452e3a32a45c41849188a2cf074c1a59254a0e347ac31893e6a0df0ab4372506d822e0be281fc4e50af1408e31092d902090b9617283949f6742843bd909c8fb347ac0438e6c8f671e7474c46e59e8a3a0a33ac6bd019d0dbe15c873106690c6634c933684033d1474d83631e8a3a6c1da820107b2082e15683fe8403408c6728f451d360ed410e8e5f079e40fc1ff83df07b63d046e982011fa6035414d88051012201c82d87e9105e20f41a587b3041609b413288e70f1a0dbc1ba81a30fb20c6462c8135095e09d477b86750dca1a347d9503f9e8a0ab474d5039a70650b43ca50239e8a067c74d501d85160a1431d8fc380da10e27a2c3ef028d2cce398910684cf1a1c599420b84161a6c1334bd9a85a217c0f180770a5921c67e98ce48faf045c81c42019f86397a0a3c2010fae051c3d288e10dee3c4a40bc827101116166398fd319f913ae3b78e551c82326c2c284eb091216bc2ad4201854a205c438814707962f6419f836725c621443f48f450f4a080280cc4af289a350a7a2cfdd0fad3b1e1048ec697b3205c3eb81470f4a2f6478982b91ec12f663eb8147102e3f740658f45186a2f6460680b10f4a315c33983470d8644ea7a2c7d7028e205c7ee83cb1e8a214497191670ce63d8481181b7057a190ca2e4fdd8772410a7b0c3b90dee19cc341902e9e8b1fa443893b71e8921c61ce839b17b1205e15287d7120e205c0a3887107960cfc3d28fdc90e31f5c1dc84f2902f1f5c40b81470fae406480e82b90d16045c1dc8771207e3d84438816f02921a541f1833703660e5431f821320e200740399459032e15743c44f6187720f2c7b0503f828e1f5c80c901d05720ee43b893a5111d40e60528176a03b045c1dc83cb22ce3d863d28f6118ae0e742248176a0331f5c3b89019207e1f5c1dc901905720bf438086f10ee240e2438c3cb06a6315c6e88ef519c60e749df8fd2902f21c410783b90ee21a2c1548b33049a2e8c0d881c303520f9c97482bd05ce223c40b80c700462a5280cc7d70772051c1e591670f4a13cc7eecc571dea0e749244f618f4a13cc62b80af1de93c0e33c917e85c735ac1b382ff037212e411786650c9a2334768804705c6513c77b84c108f52b1637e813105fd219638886990f1d1b9603f816684e31e9479e414784e2051c3eb8f170dee0ee43c2855d286d083619b81490351051e1388367028e1b9415c8f030dee0ee4432820d05fa0bec08b81b11ec22b1462d8dd51e520e742c481790ffa209c33987850cca18642ce8ef9015e50f480c8d6c9ec31cc49eb87849e073d046e983e514061cc414e83c71e660cdc19a814903a2339406a924b101220bc136869927a91b9613886e50fae2b0637b88e08faf051c78a46e59fc609c437286f707722b047308c5b1baa1f5c6b680ad0ce61e1433291c71ec11f5e14e8c5b073a1bdc4478ef90fae12ba560c6e504e21bdc1dc87850aca19cc1b3814727521a0c56081a9220e0fac80e872725fe3f72560c6730cee1a0c37b83b90f0a157417f82fd03620e0c3cb8a8108d9241e34586728dcb3f8c13881471e82397c3728dd3053a0d1c83746e5828e397c7f18dd3053a31641ce86e504ea1f5e3f4885120b91b960a3836727222b0455f81a908cb033c352846484eb045c09881790b123c9a138c275057209c41ac8129076e0be40a38f150b42061401993de84eb051c13a8f150f0e3c5c35694330b6e3c4c78185371e150b8e261944e84eb09c409483b7028e3c542d0818503324fb4470904327be19947f980a51fc609d472683491ba235a4671839b041250f49f1882084eb19947f980a51fc6241c6dc82751cba4f946b44275a0da0b8c9f781650fae0bb406a875923421b9413a53ef80660be2483cc8718e61f6c483943c85c70b8c0758fc10d8646529f6cf1527d31a2c9ef53e5873608243ed884f27c7200c06a93e1a02615640c853bfa84e12ba826d2f126fd3d163f48f61073a12bc41183b9209a)) (q (ReplayFast.packedGroup 6 0x3a6a3d9c7b31eed024604883630dc9298e5308a63004d3f2e1f293f49f830be430e82fc9f4f130c75a40918122051c0488e829eef3ddc74e47b38f421eca7bdc9e51fa509d67f982751b293d1673b8ef70f423be24f2c80b06ed266617d8619205d21c6058866f045d195e10483068123068c0488c3e84eb0a7414b8d2a812309d41dc80910f0e1e0c82186651b72485c1d380ad052e08247e68231a38608c20e8c1d1066909d661f8f4504e9176e104822a8b0b01249e445738b72065a13ac2751d050b8e398833684eb0eb413a83df05ee0a440cf80eb1f8205a4048810b0bb60ac415c8db91c9a40e41e681d31f4e353c1d38209000e15ca13ac3ad0cae09d40cf82e28ae702b41d3810b0fee20849db924285c7024408585730b0a0e9c14b820913320ac415c82e304120e9c0b4876f000e1ef43fb88051eaa21c24ccc0ad074e042c17d82fd037246449db4585821635ac6b4879d1ad909d632b83ad0122042c0cf908f0bb615cc8f581b705620e0c1c582bd05720ffc2c283a7041209d4171cf412002339c9aa87f684eb02b41d3816902161dbc00387f710423d5413a82e28b0b15cc6b58999267e35b42c283ab100a1fa480c864925c5195e085819f0cad176e17d82fd025a2332264c7a51ad1024604886e48633122c4f24307875226249e88f9282a316e40a8819685cf18f43a44091833e0b9c38183ad0216485c6dc8307012109ae1e988031056064413585a306310c1e8218fc101d6032c6648c3f07a605ac1048297074e02b47e68f7b0fee404c00388031c9a0ac4501937c8123485c6dc87010e061bdc1d6810b0ae6082414b87712086032c1838fcb18b62f042648c351fa602c440487e7105e041413281f703e2444489585db01213f2e821857304120a5c1d380ad1f9a1fdc3fe882b0fce209c1158fc104ca07c4082430781960a5c1ec830718ae303461a80b106964b9a183c3d9019615cc104829702d20e9c05692e71f963f343fb882b04ca4d546738c9b0ede0c1c003535590064f8c7e98e609f9b0e9c3ea8fcc9f9703547e5834b19354b9e1fb913aa42f042c6a751938c7e1d228c8d1c30455462e40093fe85ef0f7c1ff42e7833e0bdc1ec82e7075a0ae417c813102aa0cdc8c0c6cf0c1e1d8c382516fa12646540fe917a8ae70f4c1ea8ce685ef15cc173810b211e0bdc1ef90391f8203ac6dc916f1c990bde075857305ce042c8478fc105ee4604965916f83a64b9c8c4918b22f24434848834b02b645bc361830d2322464c11487631ad115ce0cf8572940f05a43ff457382160b9c1d68573140e0ae417c812d018a005c0aa906f242e0cda503c573014a0b9c085908f1f824d5481c80eb1b7239349d2939125ce0a349be8a07204633929d2c8090fce4b9c08253919e26074c1a5918aa6e71aa43ca4f038d4a3c0a9aac2e71f82042c052908f05ee46041e691eb020a4dcc007800d01ca4d529b9c0a50216423c17b9181079a47ac08293c9018a005c9aac1e325cf074c8c581fd22f14b8e36186430d7a45fc2fe51eb8fc2200c8f588711e8147ae3f187e90fc2200c9b98fd320010bde6c18dd507a20bda8cec2090ffd15ce08582e7211e0eb41c183c307be0f6417c812d2792031400b81e31f820bdc08583d907be46041fb815525c50bde6e98dd5190e4d54a138d3485cf067c085861d05ee072c007800d0082011c8f5801505ce12e40d8919d0ae64b9c9c881e70c761d043ca5391866a1cec7cb87050d4a4e142b393298aba14122b9d19d0c3a042c0e5800f001a0bdc020804723d60b9c25c83ad25ce4ca40f385ef0bda1c1410d9391072a15cc2b28504a72315c42b18504a65341bc19a814f148d4b9e9b387630669195e6ea8c8707ae195a8cec61d0216072c007800d01ca010402391eb0372078c8ce93a525ce1af49c287950b6e4ca2973d19d211e4b9c9e0918103a61b1c9c853a5821618740e58041008e003c00680e505ee00448f584b903724e94146815302cd4e960f1919d211e4e9433286c5286a4f048c081d3272150d66e98beb19fa4d5405687fd104e08ba9d2d08f25ce4f040f1919d0d8e4e9488891a7285b03fc84a51819cbe46047308c9b282b1fdc1ea88031fa54f0626480d519ca4dcc63983ab0ffa02b4104882704554e960f1919d0d8e11ec7e0939103ee074c83b909b212e12347205391a21a463c07f9090a5cf360c6ea83d10cad47ae1ec83dd03c603941fb919da11e4e948ce8beb19fa02b489d81f720f9467684793a503a646728d5c0ad221d467664d80d52721195e6e98dd5190e195c9aa508f85360a8467e5075a5b204327f6d3c1001a4ee27e3c1f1227122de034806d050922561c582e70499206e3b89107019e16ec31b904c8217042c37247e581e2433a351c2a505363652275d31307fd042e1b183b502160c7e1ed82a707fd042e0cf83b50216082e1ef820a83b30ed438086910f05042e156810b063e0ed4345904307fe4f7c1c283d9049a094464d81c3018e076400b81e2863f0c7c0b5810b076a1a2c3c3904307fe4f7c3c1838507860f6412682511b0639840e182f704fe03547e9829b277245a4406919d09d6465a18fc3052596042c0ecc1a3060a0ed4345890711964c6c1ff87830ac20e143788701049a09440d881c3018e4ee401181d91ba20d2c18f930523550c7e36486630bfa) (q (ReplayFast.packedGroup 6 0x26962f389a4aa6702bc5d85531885a004c2fe4e379c6e23dc14a88f09c6f0a8c14e897a944f14e429d8e3685773dd451341278576049aa97c5eb0bee1a5a467c2bb119d54b69d280c6aa5716042c1857f187154a6579829f2a19549e1c18ec0aa4b003c00680e49f8b0ed47e2552389c21ce429555218b02160c2be8c4caa3f1fa4500551d8c2e10a27dbc6171f6d542e1c183790601327664e950aaa37037c01a5519806a15e2a8bc06f2a1f01040474bb9816202b45dc53358ee60ae499a4c67aa1e319aa84c38b06fa0c02328c3b5038a183c1268651071605841804e8baa123a542a08e8aaa2b052c29455138c2613f2a81c0af179931f614b8d92961b2c34a814c6798ce31f414b8afaaa07540c67882a116512c361528b0ca75306c40db93a8aa2301c40348166a75317ec2f593a8aa1f543c631829d15e5543e14a82a315e9543663382a115f532761a983471939542e656834b19290c561e68314aa1314ec2998e8eaa0f0bf436790659f824192586c299053e2c32a82c39b073e2c822fcc5f90be21d32a81c29b05262c4aa80d41f29ff509c7ba54fd80320034099426187a605ac13053d18dd64f42a7dc5f90bd21c2a918c599246153e61e583c919cd502e0b4811b2816507a387c4b927ee1c3c23d54878aca521c01554f78b324e1c3c254f582364e3ca0f54f38dc24f8a130c8031072001c0c582610625533e15994bea89705b42d0904ca857512ca158e18a8971b7ca6744bf8b3612fa459c8b3289553c63b0875d23510376a5980dd0bf9206e1f5816d0ee60efc40d5425878a509230ccff7039a18643c153b9807a4ee28b2c00f22c94bc6007800d01cd1b5697886d50af153be1a683511d31037606e802301c953b61e987be85870b0c1ca54eb8d2253a63798782a3ab06ec91042d185a20b3c8ea54e7a55e4fdc3c04317879e0d0c1598316a9cb0d741ff54e38dae0b0aa70c71129bf0acca6ec3cf062d4b3e1d18589259d536e0b4816b178153662cc850285931bf48c242c782d20b1c164817c938b0eec4e254d7826a4f0aa6ac15d27f1534e36d8780a9a30f6c15394aca4ef03543df4fd387aa3f4a457c5b927f1142e95793f70e1e22bc93b850aa99f1b7470654cda55e4fdc3c154cb8766527e1ec949ea9930acc9f154c78766058a16ec39905b953161cc839b1a21530e39484e10a4d530639487332755096612c8312a97f08241d087bca97b0e943be49e585662792a5dc5ef28050b3641187bd059a08b20e8c80510121ef441782b103a20992a5cc51724f94c9e1de9326a96f0d047dd52e38042006c9715425868250929f1c3a327c6507aa5ad427249552ce010801b01c902860508482a9631cbc9fc54afa78a141aa15c6e11e4d4bae1e692eaa61f0e8ca0f930f285552b61b483fea9331a2c9e08782a92f525c6f594991bb9525ea569499292d52b674c83451c5152ae1608334a9530acc16d54a78f423392a52c6650db61df2a51c7110a5913ce1de84f2a9431fe4a0f5355a6aa2afaa4fc35f07fd058e2cc8162a7c7046c9f1549d81d2065aa4dc6890f0152661a083491c2d525e1a78e5ca92b0f141e58e60a833506442154939c2e1e9470d54918042004c06254818b3a5202a46d48d0f1d523e1be8118a91b1a64147548b8292117aa44c6cf0e91521e3329422a90b16643c2548387661e12a40c68f28ff1bcc3c040978b3a232c3c2867d0d1e025aa3ec11b0dc20b72a3dc6330bf951e662d87a518ad48c637a8780a2cb0034074415187c60542164c2cf059248c4115483f808a20fc8b242c787420b1aa3bc6cf28ae1d22435c2b30ffe21aaa3ac2cb04553e3e7c78deaa8e70f143ed540b8fee1fec00388352815087e10f8006858f1fdc3fe8007104e0dd4163822aa8e3083c97e946f849a51860238938a8b70b04433c6eb1d8109be1378866a8ab01040e6426da84e042a134c26d06e609a2814c737029e40a2a27c613049d411e2699046a8834d5c2b7938ca84b509442c542b823650aaa1ac6351fc9509642983f2a83f0e8c2c4811b02f13dd61e78f74a7ff013c2e1538f8ff620d416c4317827216b418b938f031d4fd63078706a7db4fb46ee834d1c514fb61a183471bd54f8e98782dca0c3007c00c9060a7a31be42fe518b8b1e0eac8c58620a783094412693bf808e3fda9dbc0210026031a9d2c047008a0be29c8d391283e39829c8d3911e7e1c5c79a53918e2a1c6479847e5a29a438c07891a68dcb44ec3f291948d631abc358409181221b9269ac5af07ae063a381c3b90e0616643c4410b87ae34d2048c09107b6042c1dc82ab0e3d142e2cb84bd0ade142a838c7f90fb53d3e3fb8f548fb30f141f941478c26183c17f410b8dca042c155809082174e447a7810b028e0d9c0b28d2b05423a6474d87d90eba1d6486d907121b94e461b18f4ea6fb136c9abc41f26594d5651587a115854cfe0da81b3050d4cee9409221045244ea973d38f062504661458119050d4b8e0739460a4870be47e081caa05f01a49d84f4fa05e1b92376c2b90df61bb47a752178eee50928f5c4db0b2e107c281508fa00201dc142502f812240661d6933a9faf1dd47eb500185160a147f9c63b08713f361dc93ba8f67165c9ab42718f6609c240dd2ff10353dde9df93ed01e203e48a0481b8b4205b49ef881b0cb2033a138cf4104e2) (ReplayFast.packedGroup 6 0x39c47b2801d002a1b1c94381f503f649b4454923a8067113c2f885e90c9e00cc20584091ce217a400a86c10d8e11cc33981cd0ed2564cacb89c908a607e486849c983f2434a239cf63006611cc54c8e710be217a4205801d002a102420786c10ce61e040e6855d2b26149c7ea87670872565c0f790c488e71bd454e40339ec62a0420584090be2007401985390a8a2ac456587ad0f3e28c456888a70b6e10e45059385218a1ab40e989c8806727bc01984730a7229ea507c7630f2927be4f78a370f4e2b6429c8aaa93df17c4205801d081214e455b87b906d210e45079597218a0d0c0e989ef1f5a273a0e0c03b03812aae2398ab6953b102420794d895332a645558535153911ce2db84729ec710242058f651ce23d9c229845b1ec63f427b3ce710812102c7b28fd91ece3f427ecce710812102c7b28f9b1fa310342078fd09fab102c20795729fa3172c2e485789ce339c420584091fa243a422b90ea9fa3117422990f49ce311847384fb986b255127dac2a917453eb61d695a488e7102c20784729daf02bc9694ed5835e55c2738c40b0812118c22d92b08fdf16cc3ee47cd89b64ca49b844518a0a4e24283431988a239c418c45318b2a520a1c7ced70f3e3b5209bc5290e9502169fd947a805300a43bb87750ee21dcc0d88613010a00a43b887730c8a190c75c8ebb0f3a3ada042c5fd151a2914549864d0f3a2a1a019c79f152500a622795ab005200cc4508f64806700a4ad5844f0066483c7b240338066012c09889388067184c22781370c9e18bc04280331fde08f41c791e90d910e3e01495ab1ec902162ba8563010a12e425b86c1097904de01495ab026e4ffc7b241378ac615c43e64085872615d41c085630d1a12ec36382508053010449c95ab089e021409b90510052228209bc085071e04dc22b9030826f41540368085071e1fbc03481370a611fbe22b901a8a63115c7dc4137a0aa02141c4839300d201b4142825b026e2cbc15281f31b1e0d8c822438fab5641540428389072601a4036828520be3ed480b87ef205902161c4905500d201ac036801d2b561ddc1c98775071e06c40428fb5202e3f7c30986c70bfa0a14816863104b60cf483183111afd02163639055071201a42b5806b032e01b4ad58393071e15c4142950f0c6218bc19e853102ca3f4481b8fad201a02147ea4fd187120e3c19e856b032e40447e881f31fb140468088fa903e63ec2808d04b20224094810851b061a097c6c0504b810a07cc825550fa0aa00743bb87750362184c2fe5055889e543a828d05108ba114c82f5051a0a2115c82a40298aea158c01495a3097556ae0d886131ed151ee35f947a85cf1dd43b982e6a8f71ddc1c983890ee618e444182850d653da63bb8775081651ea7b2cf691eca116c8284f6988a611847b444158c0213b42458414ab5301b4a8755a78c36561243dc87b10022802ad2c36526854f1e3b193c684c30f241cc82b307e6098442753bf8d1a1b229ddc3b90b2a4eea0e0c60b03810bb617693be871b0e341c38332a6bb0c244ea45218a424d72835d06b1455568e11e84b8ab4318943db559fa50613b493d559d8fd21822a50d4a107e5566e0f790c8ab33434422990d2ab2f437c22990e0a18b431c22990c4ab2b045c2845593a16e114c85c55918ade1584281558f8b624dc291bc5912242140a90eccdf0ba5432e90e90bd21ca07bc865521da46e07f40fb921ca46f48dc0f89266ab1b165c28141c183821072ac5c06d03cd112e2258737117d13ae1d784eaab13164ca0385ccab0f0ecc3c1536d8c464db2ac2c59125c9560e3049427031d461615c8359230956063d38af0aaff1a24918557d8766410aabdc3e90f2955e631984448cfb19f48bf5577874605e28ddc1e503c6178c8dd436f86b60dba7d3c4c51f4d53ae1de94ea9f9f0f3c7e74831872200ac332837f04a111564188454903f0f3440f486f874221ba434c3a710d1049e2118127004d55d6619853318610f461e88d7caae71cdc293526387960f1c1e28d889d930bec76482f89e430e9c0bd47b9829e1ee2765c379066d3b0e7908ecb0a663b0a790c5390a7e3c82562c36715892a6629c853f1531233e09188cea4b743540f8925a835f06bc93181f521bd06be0ff81aeaae3434492b81f724f555be2d385a90b4a3382ab6c61b08614bde06a92f6aad735cc1008bdeaad33ddc07b80f301f642120e2c24f038a193aab3c103020241da66fc017001a031266bccdf0a66335aab2c04908593ede2598fb6aac7203c29342198432198aab0c2971a61557e14e82a31a05557614f82a51645556e1c1837905f555660f681fb219154a60d89528a0e70ed4126907304a1555e2d08788aaab23c414988f689bf13142638c24824f137c093555389be054aaa8c5831131553e9db824aaa9b0124217554b873a05eaa94c1b504995436a8682a52a51233e27188ceaa9355245e6829d17915526151829717c1551e96f8a00aa8b053c8375543914210a4464861b05fd500686a81f724b51a5e30a94010d2d5506307861305f554fe308842eaa7b1c5438c8e94aa77308c73e80af16e554e65918b3b052a2dca66ac5830afe15f46184cd199aa14ec2a08cd099ab33542998cdcaa6f41fc867810121c522561da8894aa6b0e9c14f88689e4754d429d85411e4554d679c85331e59)))) (q (q (ReplayFast.packedGroup 6 0xaee15d89f4aa6354c41a0892f283e27faa98c931283e288aa8ac1b3067e22d40d3950f93f20d0450e4a139432104c50948b5829e22d2a7dc6f525c9036e2ca92310dea142428380db224153de3de8928a96316dca5854ed8f3e279a9fec1b7036228249fe89d495770aa455d54d982da1dc41df92fea993255406a89aca983266c4bf86df134152762d99436a8f716a42d78f16a8db1e944d3546786f20ccaa2ec2a1054a0a6c4c1897b07b64b8aa2cc945015a266aa1dd3d114661ea451653d18f5a1ebc56353b58e5a1c9c7b19230a75f0d04a6f53ab8cee4eac99b855d0ad24c6c1be8662a7570de41c2931b0ac2198a9b7cf9726dd1cfe39f925aa73b0d04a6451178c6600227bbcf772ad2559c84d80fd222d4e2605880af17bd30a6015866518514e1e0639000a6ff02445be537781222e9299fc62f0bf90386145933f01c1031e00b800d018d227e09c83450e2e0f3c44f5365923e2284562532985724ed28e9c2b906b20bf28dfd1bf0a2e474a33ec2170cf9062e09a818aa62b42fc3cb52ed8e7e1ce42fe52d981d6443a166c2cd29794b4e2d492f6a4ef02b41189450a4db214408b959ca4b716dc3c9402f8b2a16c42e692310dea56149a79371009a00ba91fc3b90f0948ee2d985950f2e42fc99b521f8c621b5c2fe4309861a0c24930430ba3f20c2c8f74a7793f229cc53b895f127654044ef520f811a022c01350c58f0a15742b2879725fe11b2001c099008a000a33fc3bd264e53ac98d867f0bf942fe31b931b0cb22fea831c73110b9417e03a8446a0ab196431c85fca0a3041496c817a8f2b058c918837b06f24ddc3ca86a91ec5412e2d88862a08b1d3499a8746a06301247db84310c361e22089c65b013a120a001c003022540b60019530824f000c0934fc580063f12813c003204d408600194f6a03f000c9e850118006530204bc003012d1bb600186ec8d63000c35840e180060382806c003203d3ff60018ffc88cb000c2324f9780063e5a236c00308d921e600188789feb000c9d54a9580062a5239ac0030e69049600181249ef7000ca334f63800651727abc00328d93d4e00194588a5f000c2974df980064eba686c003270d154e001855297f7000c9bf45fd800617f2013c003004d2b4620195a08ae34d142f684828ad74d34006916c85cf16dc3978792826f15ac3b9857105ce04da549cd0d17f602cc6fc4a8d8c6a3f0a543c05b08b64bb2540d4bf10a129660148f53044a3dc2522c1ed03f63d5a51ec029201a3fac0f88f5e946318c43a34a218bc61d1a4f7c1850a0a141c024861b094a10b24e7c771290e0e522e1c04f09722e8c2e1422f837608ba05bc003016e00d24bcc9791cfa1ebc77e49798f461e9c73c440b8d821e0a019c3591fe9000e2058a8100061e9c20589ef1501000e4bc8033139e25e43268002929f16cc3c940038006253a4fec3e5266d10261ef840892f325e40d38a81150e1e8c4f7c003152526ee0b5876f07ae3dea4c7c3df0f2910361c9840c92fb0004aac925a92c7485491081f521690d5e1d68356929f253c51e87a31461253e3d387af15a124361b493428bf30a840dd91288bd31d943cb440d80520932204c3b307fd0b8e3e3819085870a9c4f7421b875a40b2011c21b058500561b082e2800725e42f4800327be1a2c1df90430b42005401180c9030a04a42044003881a000a2f8c3e91ec517a600183ef0b7e06a48839021029605242fc41cb87d60a3200ec8031ee9000e4a7890d206228844b18a8d0bd2005400182ad03960aac15682911376263c06a83d30412294c80887bf14b22024043882f148a099426981f10001000e011801d01ce17c400181e713760a6c06a918912fa074c17b835d13f9000e1ef86ad090e3d8c1448003206f0df417b497d8be200740f385e9002a0ebc1fc81cb12fa45ec8ca81ef231125f6150829b12f940c60cf8a20a04300740118a178b760fac3e5949c806700cc50b4a8d8b52258a4a7d02114422a3448684c7129d2a36abe8a8d0f522a1a816c36507fd408652c84c51219406e1e99276a02f200c97b5011832203544dd4fdf8d124f7a7ecc3bd0d161e0a7eac3bd26c93f461e383f288132384a7d812b08113e6e42887da9edf509ca0f4f678b323d9634594229ec71ab41454abb8d162aea738c3df05192b661df818486af0d5c91f4acb8b3a3f32171c2b907ca0b8a55bc2b3068a1c5ca6e4ab18e2a0d2c0e9926a953b48b490f81f5217d29c638588e0881f16e4a8a44098812103c535c5990a09273e2058a8093571afc06749798066253e3268a44928f035414d94ec923f1bf47b7436f87ca0dba206c7af0f5a2b2a205c1a50816069c510440b953a19345438a9d09ae102c2d987dd14f610343d5839d286e29ac4a389cf06a6247c4a5c2990891247e257891e928f0f0c1e393370d5a273a206c7ab1295102e54e84d70c9a2ac42ca938b081610344bc894f0f4a251a4bcc9790f4a2a1a4bccad1135625e45388353053e0f244344ab195622b443d58ad895631e843d28aca881b1034204943a881716543b8840d081e102a555c2a726292a760198a44953316c42934a7b8b2a4932205c16f081528de2d8852894174a549128229227d27be1ed939c93931654239c5b10b99102e2da8578806700cc227801d002a023a019c03308c2116c204840b1f36) (q (ReplayFast.packedGroup 6 0x128e36d853107be0de425187850b321e8c4f886e1154d128e36d89e70dc2521454d43f98db600d41ed83d907be0f741e194c113c2128ca9783f915aa2b1c4f68971141a272c3b782b302d652fc41d87a3113e55c44258ab287f3128c1ef83d907b60f7446586df07f1232e472816b148a1db44f085fb0be61d2436d83c30366006c01289e9159a271c15994bf100a1c7cab8884b02a62ab409c87191f9e47c412d91f89097165c1c4838709b64d3c2d8835489470f741ef83d907b60f0c42584a3141e232cab84a4594121b7c4ea4a0f8bee17cc26a86b30d9123964b686df12a9232e1ef871e89472b5456384a309aa1e8cab8484b9196283c4f086db0bee17cc2f585fb205a4d3c54485fb0be61d24425866f00c223945668a090e322ab2465c9e10b22232a507c9e10db6283c20f959105a1283e50784d7119755c438f88ca941f17ec2f987490946212c337806111ca2b345048719155a1e7c239957091cb1b7c4f8871513a9212ea4889da89472b5456389ed12e228344e5876f074205ac2d782b30e2a082442588e509461e3a168c4d31f3d00d60d382d1006a1dcc507871f157a28f63ce8ac2941f00d416881a70ee21dcc56a8ac70f462afa465cad50f462b1a38fc7a90f3e2b321fcc79d13e10b461fc80350ee21dcc06d82d113421c364d3879f132d0b4601a870d036606c4168866502ca28f45228a5903ea3f9a168c03507f21c343b382d10ee21dcc0d888cb15aa27b43c6871e919700d41fc80db0e1a1d9c16887730362232c4f881bb1fd60a8449048cb83621e7c3c689e70e3f06ec7ff86b520051c3601a838107fd0fe601a83810e3d0b460d981b1207a401c0f69024806b004c0da801b036e008416883b329b20e5401580350cca232c06642d185a206d400d81b707f2447a168c70d05a22684acb899b0f52069c4cb42d18e1a2a7450782d0a9231b7c5324a0f87620eb4a488a0f2b2f193499dc0130036023a88fc39502da524401a4a0f8bd617ec0d88707141e565c99d8225223e44aa99dc6650362447c99d5597836208a41139221223f1dec3af8ac6941f283c11482272459283e899822522891c361688a9d075a0fe438695970bd617ec38381b303625304130470d87f20ec41d681b3002606c401080db2b2e26844cb80c511e2447cace877b0f3e1c3413089a70d76283aacbc3b100260084acb80c52b41565e0d981b10452089cacb55a1836606c4ace822512c607cc893559d836606c489cd13520fa07c48944a9d836a06dcac9839493c3278456389ed0dc22a8a4f0d13913c21b744f442d180564bfc168959c84c32a74130925f03e2436aacec3ad11f65674009801b036223c404781bb034e11dc00085c7122956761d683f911f606c40d981b521961ad414388f111ee06ec1499597a166258ca64c1f7242551064b1935da19e07c492a51398dbe1b8c54f42d180564bfc168911f833e5172167c1b30362000489c914d224a0b3c88f42d1a6ba1b049ae83b10026008406281b303620b441fc870d230744a489a81ef22751c360d981b112fa03fc86790b303de4302168c3f92a5e004c00d808f0762008406283ad0bd617ec0af819f28821c3432680130042031400d81b101ce4b8cacb94c923060004168927ea307460c07a82d12275565e0098021018a443ca789458a6bb06cc0d8922924ba0fe40f79280859f0b3c9ae55938026006c010816d018a00d2ab8cabd13ce1b7c55f50cd87ba0ecc97f426183f607b4866411d875e004c0da81b100420ab408e952881b7069c06d8a8904c2287415287a11242527414c88f684c3098450e4a558e325372130c76d13be29540d281a111d623bc3d089210b66418ca1b88ff11ee0acc1a08261261e04d409c890f2962244a52aca552ae155ce0d2894caae3069449d4a5593be1e84ab883c914a955c6ab985b320c650dcab883c5078e26baab9c1a112e955c61d285b320c655c43f4885107e60d040d08956aae308043ee81a112b929564ef8a8f074a0d3452a83f2951f1f742d987a1151d55a61318cf6aacf0f241e58974aab31e844a6553185664c3aa8ac5910b99036e0d280daa7434e2c4ac8935924e02c449a4a7789a217324c5c4d70b99036e0d0895f2726068406d82bb131629dc47553938026008406284f3276d29de53b938b11e129de1e489592a6a240a4c5c9df0342036c15d801300424e2c062895912760f2452a8a770fb6262a52ac8510fd2401452a4a7787920e640da81b127260ef412586f505220fcc42887e9283e29ca4acc5950fba135434493a08577069c50e40db93be036c0d3834d12b1036e4ef8a77034e036c831828d2a2a55a415d551594f6418c0d388050fd254c4a46c6c12461036e53b89df271654540d381b3036a5564ab385af07ae55a4498898313ea0e8c05680db0fee200c46f8d3502163f4c18680d1291a26c2ab4c34113f1036e009953102ee045c06d556794720d045085559802600840629515067e16540d9801b036e0ccc19a815b0ec61e0436086c301ce3ddaa8ac1a7069a240253bc9df2a2a069caac8a7b143a006c01080e70b2a0de498d81630786277c1cc938b2ace29dc1f0893b14e62a3c484898b136e16243b780ad04120b1aab3c1b3052238dc35a8288aab30de40b185fb004a5454272859526360e1c3b885f7004217242bc84a10905) (ReplayFast.packedGroup 6 0x559c4ba85ad151e29b425787f71006492c0c794d713a126ce1a38a10935f1e8454449ad85224b8c71b45ab92560bec06d8367036e06c40d095670b561e8455c89750b5a26bc4d68135031e560c40281170fd20be449083b51eaa269a4d7c1b101b60d9c2d587a1157206844ba85ad2ace06dc508813912d6560c1da906c935b06c406d83670f4206cc0db906f27860de44e882f9022e18243fb8803249624822d5c1a12ace036c1ce8ab315aa25c42d589ad026a26bc09c8a0c935f06c45628aa30b120d9c0d981b720de4f0c1bc89cb05f2045c0bc87f7202e246a4d6c18f1006213c1f982a5123525ae56a8a11134e24844b2c3c520e23d524abc9a12a6a29a2110c169109e214400387e904423c82499c1b70362255a495c86b15aa1eac566486b8f4a1e8456342fb92920fbc43589650f5a1e844a1894d01b616cca4e836711d61f74495829d11d62524009801b036e06c43b1864d05f624cc04783b5010e0abca9793ee92cb2524aac894910d6004c00d80210f5a250c2d9949d0fba1e4c07493b711d6193435e86bb011e3dda4aec1612b09255e17c81312751255614a83f2909705bc425493f8f4e2532497c7a7124124b62ce949a924b0f241e2895691df1ab414348e58f3e28ca465c7ad13d9227e3d687a715a921ae4a287ab1291212e3b983eb25fd1c569e88abd0f562afa1fcc1b3036a38dc15182870d5a51b2185c5b10fb9087e2d08ad882af21a4536403582ae00d41ed83dd28ba55520abc035043e055c1bc81b703620d9417d82f902aa0fe40d987630611055e1fc821f006a0f6c1ec83df06f217cc2fd81b703621d240ab89a713a2232c185836302aa0be2185c1b306c60c220abc21f06c617ec01a83df07b217cc3a483f9043e0f6c1bc81b703620be4425815686131c54184830b23e50c26188830924a91c56942830923f1055e0d981b10e2a271c0e9921324c2495418681fd23de055c86047158e2a0d2c942484b806a17ec1ef83d90be61d241fc83db0366212c1498ab11335212e0d981b1138e1c541a5926b03da48e2386cac70e3e2af21fcc21f006a0f644c083d907be2844162837907f21d4c1b293fd141a1e7c0d38a0487f30f641ed89af05260fe41ec85fb07be17cc3a48a11036248bc50481b10f3a21ac3c68a0d11f21ad491543f987b228242fd83df0be61d241ed89af052606cc1fc875924c10fe61ec83db135e0a4c1bc81b7036207c40f783f505f2057c867421f806a0f6c1ec85eb0bf606c41fc821f0ef21c34383884b130227544d78293037648b2425c03507b60f7c44f89f11096269a44fc5eb0bf6087c3bc870d0e0e00d41ef83d90be61d241fc83db0362227c4bd89ad138e06ec38a9252913f17ac2fd87790e0e06cc0e9925f24f20a4c38a899a8e1b087c01a83df01b61c34472803507b60f7c44f884b13e1227e10f80db006a0f6c44f88e501b6087c25194ec91cb036c10f803507b20f7c508879f1409232e14b8920913f1e7c4e1421f806a0f7410f83db12a625444aa820907420f644ab83c305660f7c4ba876f11de069c0d1896b124a05a43ff9450843f00d41ed83d907be087c4f889a71422212e4e884a3836606c414981d30376484a10fc03507b6006c01083dd01ca05ac1ec83c3043e128c0d381a3119621ac4258fd3122e1e8c48a484b85661dbc40294bf1095128e0b5821f006a0f6c00d802107ba03941ec80130346031446584a3130223fc44f892e9197004c01080c512fe23ec496889f852e03548d544a38ede05ac01a83c30566128c4028fd3123623c4a63889f121d128e01a83d90786232ca5f94c70945087e01a83db00421dbc1ec83c3002600940d8897b139626b44d788f707420acc47294c7034626f4099892b018a1f54056811b043d23961ed89c70f46069c4e148cb941a2684a6789ec90d728243d18a0487f300d41ed83d907be0f741e1886b07f2268456a89ed12e228344e582090ede0e840b582b30f7a20147e9891a87f30fe401a83db07b20f7c1e1876d119605ac47289f1134e28444e883a504120acc3de880525a62482472c79f07f1232e1fc803507be0f743cf897487f321ac1fc80db006a0f6c1ec83df07ba0f0c4cb8ac312d628144e189e7157e082415983a502d61dbc00387f71196068c4a148cb9eaa2452435c3f901b61b6c01a83db07b20f7c1ee83c306f2531c3c288e10b3a21ac4cb8ac3140a270c4f3894329b62a6c530876f056608241d087ff25a121ae36d83f911c2004c010803506f21e142ce80cd004a531c09983db07b20f7c1ee83c3094621ac4f88a1112ea2744536894d154e0e84159816b04124b44059811b0fee3dfc003486b804a004c09985a710d625544d689db14a623ea435c76f074221ac4ae896512ae254c49292d105660824503486b87421dbc0b588cb127e26f44ff8a5b041221aa465c16b07421dbc0d888cb135e27dc497820925a202cc08d87f725e6446a465c16b07421dbc0d882b3113e24ac4d9941f023602cc10fc7f72236087c88e489f856605ac1d0876f041252fc00388050fee3f4ca0f88ea894700d41ed83df07ba269c4bf895112f62644493941f0fee200c7e988f087f31b6c01a83df07f214c425189a71097266c3d1899689470fe401a83df07b20f6c1ee83c3094627a4566896d1412271c3b7816b056652fc4028fd3122d))) (q (ReplayFast.packedGroup 6 0x261e14b892492d704ac4e2486b836e06cc435493f877a24fa4afc1b5036e1dcc1ef8394929b0fa41ca494b836606c40f6c96303da07ec8614943879252dc7ba42dd86820acc16e493f8d1654a2477c1b3036a23ba49ac64d011d249e1de8aba91470d0443446bf936e03544af4253836a06c41de868b04a516ae057892482af055c15dc3bd036a06c4345825327be4e4a0c0c29d1249055e009802102ae031406481812085055e0ab82bb14f90b3e0b0850485770b3c34a893511460aec2ce85eb0bf61afc26084c71482410c34483b9077e1e0423d89df12761b6c20f870b14e616ac9ce89f88d7f24d435f82bb11463f7c493839d003600843d389a71096441c1dc871112fe285c09a8149284a260235fc6bf05763f7c49d46bf926a0a8c45182cf28a202b43fe87e70d7e0abc086807f2b391afe15180ad28a21ff43f3810d00fe554406881b3036a0f9c14782850d7e261a49ac2cf1439228e0ab82cf03520efc82182ba859f55f415dc77105760b3c49a83b312960fdc97f856528461b1415594b3114524d64a182cf0576055c157896b03521f2c4a683f9127e24d450c493f855e0f9c14881b3036a15fc26289870d7e0a3c0688899127e24c24c3c1b3036242147e3800092d725b415d494385760a440ab8013003600940108091132e298c4f380b112d6250c4b6c6c327bd250e515894314021ff441383a103760d34115837310d125ae0da81b7076625761fb89ce929b260c3d389a6926b1e9c536450d8b52294a18cc3a3095d0b3e15d815f043e0fe40b2815f0a1a056c3b882cf07660fdca4392fe859f06cc009801b036e06c415793c311ba44dc89586c30d8e144c27b914f059e452c18c914891bb543c4eb834713a90aee01a86950576057c0b28747043e0fe23a3c1b30362460a286c1b70362143215dc0350d2a0aec2d08994857700d434a82bb15b2265215dc157057605840aa80350d2a17ac00981b12b3a0fe4094812b08621d1c0588a1913b60d348ea4747806a06cc4cb8983132225fc4c0834d0a82567c184876313351a5615282a113050aee01a8157036606dc15d81a902c21a5215dc1b302520584095815506720aec3b188e0857717ac2fd8a7082af06940ab82ba87f3237449a415792a606cc0db895d06f20ee40ab833f07f20cd419989530be617ec0a787470b66251699b86bb14f50fe64b58a09068227a20abc953271625741bc815705220a8c1fc899a82af25749c583ef2726254c4b682af293a055c3d283cb128a266c434895914c9055e9c59393129a269c0d0956712b2055a4b6c3792726254c2f985eb03424b8c32794b309ae25647bb8165130d25769c5939312a616543b8931b2086257497f83c312ea0684a2e89ad07ca0f844b687a5129a29b44d383532a6925b6a5989c712da516406a910e935b4e2c4ba81a128ba26b419f834706a60d349fe49ada7264e2c4ba9043130e05944cac93b11ba56724c3d38b272644ec46e93a092eb1654361931a92bb15b4ac986c50b99205640a900492a74eec06d494b82de1dc48664933814a249696980d50f8d244e1b0902891df0fa447748cb836e06c41da82f890d70d8419a46579196279a2d5c1b3036e0d8434a444da8421732072c0e505f617dc2f985eb0bf6244c2d5892506b211342c884db0262141432b874908e61fbc26b902c8caf16c4a6a444d8bd6244c2fd870501ca16ac17d8925067e16c41ce886b0fba195c49987ab159a2994a4e9535138e266c14c844d24da0fca499c39d15aa52744e5894b135d24962f585fb0e0e25744f0886b124a24cc3d589ed15aa4e744538a0c926727a4566939d114e2822492caa30f562a7a2d5c913124a039417d89330b56254a4b5c34f069227522d5c86b0f562b34a4e85ab138d254e499886b15aa52744e5829d123524ce32b85eb0bf61c1c2d8839d12662b1c4f6834f07e621443f4941f1546561408b95770b1a261a499c5eb0bf61c1c2d88013036e21ac3d587dd159a27a45018a0905660d049878a9f0b224d3c23984d70859195e1e483cb0cae0684a4e8974924b244c07285b105f606cc4998379076a55140d0892512a625ac5638a0d13420d2443489878fba29a24b5c0e5122624cc1da85b105f61e843d587dd159a266c532949d0cde271c8ef891692a7244c499837903420ed44d64913834206cc07280db06ce22d40d885b10be6006c0db87dd276e244c4a9872f051a0de432682f9268a255e0aa852c92a70bec49289530f4228341a3895692a728441a3896a922706d40d883b504a61b0c12548dd815a02bc4c340e581ca2a243d58a828efb52d47aa465787920f1c0d089528b570a7448b444d836e06c422640e58b561fbc9db82fb01ca0e1c1bc949d0b66036c544858f0ee60e742fb85f30bd6004c0da801b036e06c4010932b0906244c1b38ac52ab60be421886db022e057c3048479100223743be866504a638dc4ca86569227036c01285fb0362172c562903e81cb16aca4e8025003616cc0d083ef01b61dcc2fb85fb0362008499b87ef276e120c56284e501ca172c35f951881cb17ac009801b0042039406d85f30bf606dc2e685651f8a0abc326808f1eee244c4d9890e932b26cc5394657932a244c4e0865714bd26ce29a8a40935f29a4802891a8b5716ac19f82fb073a06cc0db8a89135e2ae449089b30342) (q (ReplayFast.packedGroup 6 0x6c403180dd01b6260c4cb87a70f5e269c4cd88ef0bee1afc4bd898111ba25fc0e9894b24261da413082d702c2473a06ec03f127e00d40ab85f30bd6254c32789171202135c3d28a7b1241036e01f8021127e00d40ab81b7120224543d387af1242245c47785f70d7e23dc47f84a311f5018e010803f127e055c01f803512020a7c478402180c60082066c2eb03ea07ec8bc4063807e047401a402583e607e48584021804200941d8803f036a06c44808695053626c4477871f01b6069497083b50d1a553a012c021004a0a64031889f13850096010802500c700fc47780dc804b26c414d8900804300940318021007e17ac0d98013019a039406e85b10fba1934216933b1daa036c38681311426288a072c0cd00c6008400d85f30c9a4d143978956819b00fc0d981b100c600842f987150e3e50ec2fd8a070fde057c0d282bb276e098447282fb015e1d1a031c0250042018c06680e501ba17dc4258a1c81cb1c3450e40cd8be617ac009801b0e2a1c7c32785b31412135c3ee843102be514a031c021007e057c4a5402582c2008600d802500c6195c01080dd0bee03341bc828d02a6441c3b3803f03621d8c17f88dd244224ac8e840cd8bee00fc06688dd02ba056c4a540cd836e06c41b382f88043195c06d83670cae036c03181b3003600940db81b105f20bfc4658379076e1d8c19a80e500421f742da85b102a5008601f80130042033412987468caf018c01f85f30bd606c438a871f02ba195c2fd8a0913c2246c9164657836217ec17f4063807e06cc0d88063238a473c0f881ef214605948e84063807e06c448191e30cae018c91687690bf5018e08885f30bd613c43ae80630ece2422031c1b1007e06cc90980630fbe48bc31586cd0fe9195e0d8803f2442243c3b082ff245a0b4c32b49039206243c495c1b105fe246c16b875d0caf195c06d89e8921f00fc0d985fb0ec60ce418489f5141a1c343d68a048bf717cc2f585fb121d246e01f81b324be07bc9414903807e17cc2f581b30bf606c40b2890304c21da4487c7150e3e282438249038be617ac16b84f10eba240c484c7150e3e282454f490392060d9c386865692070d9c4eb46578cae275a08ec1a3023923ae2d8932a91cb245c48d86dd121d227e3d689ca8bef0f942fb486b87721c2a425c34720d61eb4506471f91ca24ac519470d92a60ec235fc3671ec117de398886a8aeb0e644a144bb837646421fdc34d2a690fe605991c714010bee17d8930857728640728a6084a7260c49880b3143100fe1fd83f9057600fc155825301ba1e8407281752ae50fee01f82ab14390fe601f81b503661ab41f4828f003600843e580e684e72ccc0d4403f807e09cc15d87ad14f90aee1298a8884e7094c1d8803f807e0ab450e40dd913e4d5201fc5f70be617ac0d985fb12120abc1fe83f707f600fc0b6819b25fe037435f8fa913b607bc7d8403f802600840628273055e0fec1fb83fd1212094c2fb85f30bd606cc00d85fb03620fe497f816f007e0374475808f0576193438643f9855e004c01080c507ee0fec38f83fd121206cc2ba86c30d8e12ec1fc8f8713a207bc7c6471f8ac6159497f470d8e1a1c7c51e42bb834e0aba139c2af07f624242fb85f30bd6004c2fd80210576257c42580c501ba24bc1398902925f0abc1fd895f0bf617ac2fb85f3109603740098021057603141fe8909036606c4497895101aa3e947d081ef1f5d24be49d80ad12071afc7bc48eb939626844a48971015a03547bc48e5925628b43ce8a3890ff16444c543b1834a039215dc16d0762257a129c25312ea094c0da81b712ba094c3b8887f25fe0aec472425384a6055c00981b100420fec1de83b9077e240415788f1018a23ec475834d037644ac059890312b224540d487cb125d0aee1f382bb055d094e12981a504a60ff40cc88e484a7258c0ab83fd1202245c12982af0f5e1e9448a949d1241094e9c9825292c7055c1fe89010522055c475839d067e0d841b388ff11f64e4c1e2825307e623c442895350fd2240ca0f957f121d23964b681a88e2b50ec38a8a2a913f227c4728a38929706cc0d8896312964d72534c4b900961422532c7a7175d298e45f956294bf16743c44a5b8386409a52cc32d06520e5227bc06909ed294e39582c1066d1f5e2b48567271a1f5c9ab48d18b9a05844684a458b321bd491886830cee1e141bd86431d8217f2520c16d0b6e136ca2484be944f0aa497e4a17877e555a508c60f141f18343c04a098b6616444c5864e940f279c308864f08e211ca501c111061a04fa4ffc64d26c920fe9ea83610e621a94354901f0ed51e569da86f50f29060e0c1883e8ddb0d6c37649bd879a26f24a5c29112950b462cb82d0882b117420a49f980522e12454c029115111ce2c8847293ef06dc90f49f1814a30a245ac361116927b62cc94fa863f0ebc18f49e78b224d3a4d7c60f278d129e1c289ae8227129c089440d8c2651521c0c3810819277e3408f9093b700a47d149d580523faa4e8c0291f05273e1d3940a858f0e9c16349c7879a404a42bc7712099115642b8454938b1dc4a2540e3879a038a4e0c50f144d1bb61f086ec937b0a6482946518c1a19424dbc399284926ce1d48f9285930d9c16449af87263ff24d6c5b725da1e5a4c8c5b707660f7c4c8499585821b624c8d3152709) (ReplayFast.packedGroup 6 0x3f543328a6f093726a4059849b1401187e38f893089730d9c48f8ac50dfa187c3b5864d05764d9435289df0971126e24d87fc8cb3196414683791516058c53a465995522b5c32bd23100261a0c33b86478e661ca401a45d9852a228a256c4ad110e2004a0f45c58cb64c6a1a2c2b3068a53ca27ac6a5275512b604b8401080e046c27a4097812e0652201c5192571049e1098211253d025e49e8127012e100c0d187a7144a14fc50a4403824e025c32681a30f4e24ea04bca9112de049c54580970806108e53c853314e9100e1df85a102da16dc9ef8403087e19dc0d888e1007e13849ca852b0226258a201d3df0b6e19dc34188e10d2a496c31c86b1268a1b4490d4097877e108c4ae881b11c2255c2018617017e191c04b44038b5205ac9ef866511c21b6c20084070806101482785c50b8e211c9588875110a1254256821f022e13d452e891712bd12b62568a56884716dc21194c311c24f7c17386f30cb219fa211c40308023f7c30b904f123a168438a893b033224fc2d483c90bb204d429685a1077e195c21193ab0d29258e0aa821e927f258c4b3493b945e150451244238c1e183450b412792de049ca228a8a824f25bc093842312de1e8c093442383461e9c5174127824e2a140d1853b1275049e49f84bf0846068c093814d028a009c4ba8acf0f5e28ea4bac4db0256068c2cd816d0ee616dc2bc809d043e2b243d78a34927f12fc97c861b025625d42a28ac9127e2b3a4bac4bf25f2186c0958a4f14a224fe10f893f2ac9049e54884bf25f2186c0b687730b6e13ec9fc93710e721a542208481024e2524383497187d60a3453c496f83461eb450f49638a8225ba4afc1a312a525764ae8aaf0a822a5a4aec53b0a662a824abc9690a66259a4a9ca290a6628924a8c59b25c9252e32181b292934f7c470867701b6250e354873e927f1dc4520812b043d24ee3d78a28926f39c450f4935956a39c451a493195161eb40ca492f8b524cc4969492b8d520b9a490c3eb1c7124762be857f14b9246e1518574922f1eb47ef8aa4922b24743cf89228c2f0efc2d09031043e013419084310c2e285a0caca7f034e065450f45df8802101c2028169015e177a476c19f12ed065647681950fde2a420cac7a50329242e2d893f891f71ba40db44b5809220420caca85032a23b42c984d50fde1f742b488fb0d1255fca4084b512b123b64768a56896b553425a4909888a111c2f1800d085923b60d288ec920b10b44f348ed832a290c48588ed127923562c885cd0ace1bd4918923711aa141a47dca910f422a2a479c63d060523b626188ec870f0e1c1bf85fa909316542e6471b8fd240ea0cac1950342258224dc8770935065626b81950e36212453d8914909306544248a7b0982134452b890b121223b62008405200a163476b484995221c6e38d884909a2295a424c71b14ae23b442481950b5e1dbc0b58407080a13cc484898d0b124b743ea48ed832a23b427985950b9a16c42b48567034a29d420f9357271a057c66f945291db1c6c0d38a1b0f4a19345334849832a16542e685690e3616bc3b7816b080e101448290430d120efc1dc904911da23f4488941f0b124b7238dc1950e3616bc3b7816b080e1014424858d108e1fdc9c58a0111e521260d288ec8e3716bc3b7819502d6101c202938b131a24242c692dd2899177e42484968bb305ac20384050ab620340c74195951606940ca85d90b661db40b58407080a177c42387f7127a242c10087ef14ad177e2bd858f0b16173426889368bb32a2c47d87a1152106562d78a910b5a16bc47d844f0b7e177c20085d90806245c3a9854d1112511c38d8a7912160a3439783e9032a26e406a91b108ce46d248bc7ab150924560d38a3a8e871d0c296490f8b2629da484c1a51279240e23f812491f7069c50f427184e223ec3d687af0f4e3d0a47dc27111f63a7c3d18ea292031eac9bb423981222db2064c239019123fe0488ba691f71e7c3d48ea091ef2dbc3d48b7091e32db45d388ef8f562e92472c3cb0ede08241cd94f6857f083c1bd82bf049a289c023802691bb083c465c2a92781227e1e681d3053609922a5c41f0256152c00d84dd0c8a055a440cd030f4e33c242bd42b1c2e3c943718f3c85030a0404c923490971a34555483f8b1a22623fac5190a2a47ea3cad37f1be9012e02589388e8f0e0c9804735a3f614548ff47218d9a1d5c39040138026291238fc0130f291c5600989908e1b004c4d646ed802620fa001c01300051b56009936e8d7f004c90746b18026415234ac01325d919fe009933e8caf004c85f45fd802619fa2fdc013247517de0098f68824f004c09345f380261b522f5c0132041154e00989c48a5f004c80f44a38026404204bc013012d11b600986ec88cb004c35843b18026119217dc0131f2d0bae00988568577004c236425380263fd20dbc013152906d60098734824b004c09241b380263dea0d8c0131ec5055e0098f56823b004c7a940e5802614ba06ec0131101036e0098d0c80c7004c2a9403f80262fea01ac0130bf9009e009802680430dec3bf86d880370b442b79356802700840ab803f127e00d448080db0042055c00987a5122d004e06d802102ae245c031802102ae1ebc4908157122a004c00d8a7b09ae023a06dc01b002624d4031c03f004224fc01a81b3036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ee43d8d4c84cf099c740895b1e1525764868f31033e126c4ae495b92b61ea4786495b8f3e156c7884933a7aa1e443968fe48ecb24340cf849b0ec91f0615383632031025e3e0809690032004749426784ce3a04499819f12b63c2a4aec79d1e69256e3b68b9112ba0d8c1ae895f0f52372c66e8d631c2a396c0b583d312b5257e5c882ad0f521d946e58cdd1cb60f7c81c941292bb2e444ae87a91b96257c0d18c5292bf33744af8d6292bb0ebc15682f70ec924ce3b68b9106d224cc0488dc91c260e940cf8cdb01aa25746b08209034631447aa87f71006271c97b8fd31cb2168c7e58f3492bb0ebc34682ad03460ffc17b8c51070a3cd438dc2510e363f4a499c3691722067c3cf893312ba36dc6638d4d12bf08ec969495d834630f24add2d312af0ea410489e492670ebc34682ad0c9a0bdc1ff8ecd1b9e33841c284c7126609424a9c5a9198d09a60e9826901c61a64388898e927f4784663493ba5ee08eea139450846b08d411d839484cf3a04133819f03463c2c5c8893b0f523bc249dc4c50f52372c62985ab19b922ce6e58d6319ba1434778426797220da40cf81a3127624fc6e48eef18a2358445991c304cd24fe49b8cc723c223b4492891917d124ee5c883af055a0bdc49d8dc91dde314466d8f35127b5054100493b92761e7c779493b898a1e7c6708c551b9e02bc06a8918926f24dc05880af17ad24de6a080ad186517863ba935e812f025c2f047c3812e1f0a3dbc0970f6d1f0604b87c08f77025c3dd4935812e4f62498c7ab1e1924be1e483c719091c6e38d880492470cfc18f4407875e101a48fc5870dc652f2133c297041226ca070c3e702de1a341da820f0552099c7da8fd7070203040db92d501c113462c984d12499246696d86208f8f1f1c08548458f423c42400c845100124563e5880092230a741e382091a961f6a47ec2b3062923b62628edc91673d541008d40910b3f5c82247658f3e1d9243dc1bb1c0521d6156821a908b0fa435682a92616083c3d484871d2a18fc3989008901b0a8c63e48018f3e1eb474b47658f523ce2399c7a30f3e3cda37fc29b054233ea348cc71052e321215fc253057d1a3e2d08f6484b3201440387bd107a096233fc66f07f1187e1ef8f65055a3f642ae84090f2e4cdc31b835d0ec9177e15694ac8b83280408d82b303760d0c9c7455b87be1ab4155848727aa52b439684ad86fa402208cc20f07d21ab415484872616046436b863f04a6289a24dc6ad136a0fa4154930b1fb6121c3b983af1166415a211c1c7255e29a2203c2ad293d10161b482f686ff16dc1bc837f266e519438644018b6e136c2cc87710f024c6c37f837906fe1c34a319336832b1dac36486e90c8606c204bc097080e2a1204bc1950f462a4421183df012e19fc20086a50e19025e2038a850846025c2e0867f07be1c34200c1950a7629e204bc4230c3e55f40ca80970f4629bc20094230b321a4204bc407159e156c40084230c3e55f42038a670b82025c0ca8a01133a3d947ec8599154212b429f86451499100604b81950b06100420286650d16126a2e0c5ed0bea187c211957d03624eaca118599080e025c0ca85830b82171c3478691159e299c3b785de8d2306543d1854115511a3e0ca89110a82246233fc4230bc6179433f861f076617aa33fc1950cfe150453a467f832a171c2f285e30846101c04b85830802101430f83b30bd62a8425695870cca1a44347899d101a299a256c097032a160c36d811d095a27aa30fca8b080e06543d48a84892b166406d87808847287c20381950f5e2a12203c4230c3e12543998ad70eda025c0ca858302d2101c2028369124621144d48f550cfe1fda422c097032a160c0b48407080a067c18f8977125e274a399c495032a108c30f8097080e10143cf88450ab620144008369122a51444d1819f063e25cc96989cc8cff19fc42344958c3e531c21184951002156c55487330329156e04b81950b0605a420384050ede169c2ad44958c3e531c04b84952afa29745008993120e278c18c8910892b108c04b941f092a27cc3398fcd0b3a29bc500868b135119fe2d488ec892b025c0ca8583080a101c2d381690ede211c43a941f0c3e531c200957d0b8e19fc43d85df092a199433988fc90f719644ee461f8846187c04b81950b0605a4203840514761dbc2d3879f108e28d43fb887b12a6025c2cc957f1faa286c500898490f7025c0ca8583080a101c0b488470fee21ec04b81950b061e1c4f689d9022e55da43dca25283e19644ec480d90f61252211c61f032a108c2d285a912e2256c73889688847247c30f8931101a108c3b6861f0a1e39c449a871f110a2892211c61f123e24c4406876d032a287c54594c70845203649b809702d206542c18405080e156c4068a791eea2582498c19f143d247e4fd891d86c21cc49ea83e5090e1aa43528649006a294c83394aa922f1cc47e58567110e4f5c9ea86a90d4a06c4a3f8034910f0b047df47338a7e19345284659861e19cc37b836703621ccc3b5461f8c3e06543d687a70cb222160ca853f0c9a290a30fc61f0846065238ac7711f9a19cc1dc86f70abe15743418677218a0aec1c186d90f261aa40d8467f832a19fc54b85390c9a292233fc1950a6614fc3268a4a8c3f06543d387ad012e160c20084050c3e2b5c2cc92312afe) (ReplayFast.packedGroup 6 0x3c249ce8e5293d324ac27a803493cb0d344ee49e38f5a278a4eec3c913b9276e3d689db13c71e9c78e49db8f5a0b9c352828d0786072c49588a70b6e50dc4ed830f13c3192401a49db999a382472889db1b79277614e8fbb25a5276e14e92d3073252da4d6c9ad194d22a62db943683870aa410783b51f6a093483980c7038622a24ecc9df13af190c01a49d38d92190c12949d185322cea4e6cfd909ea250c08e49cb878a0f1c59349c784263c0a4e2c0c704a1270e34a925a9373136c293807927f1269e32689a693670f141e38d7e8b8b131461742eb8b8a0baa4d8c4db28d1269e26d85b70e5e52c44d3925a935b03546c749a98a56269e293814d1031268e70f8f2d283e317a4d0d4fd02cd26767358c15283e378a479c14b0b724f74479852893072d1c4c18b9c93371b442934997868254c24b8c9710176009a4c9c4790c2210c24c8c21304a125363b9820f129926361a6834716791976871926503ea49fa050c65d01411b7636e8ded1d3e1b8c74746dda79e37bc36e8de8916b1a9433147b98f724fec45a498b975a15045d049858abe3fc24c1cbab0dc62d2a4c0c66300692546a2f93c512a11a4e57d8b070f562c22340c6930d0200d24b8c971004d25fe152829b1b3525ee80a8fc485cb00a417243d187aa0f424bbc4c71d7525d62628ee492e7138429549719bf248f248ac4c7098a3a9236cc4e10db102f60a68914817302e405e496f8d16289a125c20f0552092a4b3c4c51ce5258e2628ee092bb0d2c18a472589b6165c392495b99621e7c6574915828a009a481c903175a1ea45d749038f3e1e8c5d548b3916633ac3d48cec91671e7c3d18ce8912b22543d68a64912b2dcc3cf8b70908f1e7c743401f8dfe0b741d9868b1fb220fc00f8a2726860bb4493483f855a187e1ec94e4803f211c30f88b30dfe0b747b28599101a13cc5c8883f12b6007c4818cd10f46372c48a85aa803f2e4437f84f3108e187c40688b3107e256c3a582dd1fb20ab434583b306c622541ff838504a2031ca9681e3003e054c4b1830912ba38fa4b1c7a3122925761848d810b5632624adcef319c2373c499c29b0b55187e37f861f05b9240e71f8dfb1de20d1477348b38dfe3f6416e82ad0d160ecc48394ad070a4f02423c19f05b920fe62987a318a920360d182dc90031c44243479985f6121a274c6b72335126615d86a9131d12260db86c885bb1bfc16e84890fde126474089331e21126634484d5290255fc4ac95890092193421744898dfe0b749c58b91101a240c3cc8b910dfe0b749c588b301963a047888edd0ede4e2c6a68c3d126640143fe87e70fee4e2c49b84990c9a16542e685a3277616340b488d5100219943c086f3085212242618eb2891304348ab848908c2211c2748ebc90033acc70188011e01126680287fd10ee1f9c9c589370b2a130426b86bb107e0434068893f09324c6c1bc837d0d8e0a2a24cc4c10cca12642308eb29003130c95f479997221bfc16e938b116624dc065949d1002240c49f80eb221e29ec2ca86bb0d8a1e6498d49338f4a3c32497c34f0faa53cc3f483711251240e0d082dc9167069416e4163877a058a16ec2dd1e15205e1de868b11ba3f62399c8171fa50b7637f8b9105ba13cc8218fdf072e0ee439988b31d021ebc3d38f0d0e4e3c42459ccc7100224fc74083c90b5206443d787a7100a200c7868d4d0fd2213ca2883f318aa2ff41a0891718151cce74087af0f4e3c34a4083b11e210b7616e88b303511c9e35693ab286e1574243872d0e4e1ccc0d8947e91673a043d387af1e1a211478848a991520a22447d4eb05750b7637f8b9127be1a0c33b8e810f5e1e9c44782dd1e22121c15d8f0c85bb23b42d08fd5100224fc49788b31a9a331c16e85a905c602c477942dd958206cc47086db27be19dc34182bb122e1aa43c985a303220b8c40280a5016220cc10f8dfb1c7e045c16e488f8dfe206c78842d1a08e0b4400d8cdf12051d962a08d5681c3223c49383bd0d12289c02380e11fed1cce15d957a8bfb208c1cc83c7041251d4a5f40bd817a009a232d4eb0bfa4c9c232872d2af51bfe5c889630dfe1ccc1508d648e671d940d386ff0eca2e444b18933075e1ccc799449b8f96126a499c29b1b992036152895a900320344ba46ff8dfe069c3b2c96317220a9474046ff92c62e443b286ff0542358237fcb9112c61d9437f87a90542358a37fcb9112c620043b286ff05221e7c49982a11acd24ce486837d06d21ab424389330be11d96400896317220ebc3b2829b12ba37223b2c801075e1d943cf87a910020ebc4b18291172224541b482f70536373a48ac29b1b95200648a81a912c62e44400895b05461eb46b0495b854234a2400c95b02da245410783bb100225bc3d08f350ee60fa44b3496f8f5a2006400895b92c62e444b8896312de2e4248ac963172225cc4bb87cb122a256a4bbc9151d2525d667d829d1a5125ce4b78971853a1eb46e4496f8536364a399c90d033e126c3998f3a92d30e8c0bd45ab898a16aa4b3c1190729258e1338f0e908b19241d8426784ce069c4224931818e4ec2422c267126252744228e8092bf1354834493184ce3a044af8931108925863469068926324c40d08b910fde24fc76e80af1232130c3268eb292bf099c0d28c3c84cf099c785495b8f423cd2133c7ad04cd)) (q (ReplayFast.packedGroup 6 0x2e62271c12f09c615143e08907131625c63d18b948f8304bc3a184e3025e2e622a2c4e303b20ebc156861f0a8a3d947ec88bb28ee1f041ff815d130922ee1d782ad295a1f061c294988a8b07641d782ad0c3e138c09781a30a8a1d0e3cf8b968a8b2d3c2a2834316c515165d78b6317422d3ca988af089c707642db93850956138c3078fd889c7076415683af05ee0d8c0d1833f114e39c40978b970f522e745af8aed2a622d2a153c91317b104de5ca8b8f16ae2b9c1a28b44825f07644bb812f026e212c3a1819f276201d42a2413783b204bc15389770582286c27188a9063e0f6c153820f075e127416186ab1176187c45f852d026e50148c94545863e05741d782a70c3e1f041ed820f0a5a04dc9b185448e870c7c1ed82a7041e0ebc24e82c30c7622ec34087c10c3e400445f852d00321516a71941b0729138e0d192f112621f0450b44ab8d4a2982097c743025d0e3e3528034864f50bc1c7412f945204bc4bb81d9075e0c9c271868d09a61b24237847508f6030405d883f122a02f425544e3825e0c9c51481d9075e1a342698f77018202ec322883f03ca02f4515897109c6233c49c84eb049a05845264327945204bc4bb81d90a8a245434683af0c3e0c9c0ad86c90b7a12aa48ac3af02ca0bda2a2ca29025e25dc0ec84f30d1a0ebc30f92cb122a1aeca0b85449267165c2128504922b1b24317864f0c22183c309865109d60584284826112fa131c75c8df31d6d12ae52e852c864f1a3419383af09e605940ad815f07fe13ac2968383070a0944255840d0f9a541a343c15b02be50a44b845458a8a2452097ca2903b204bca0b8977075e067c30f81a30d0e24cc7b2868b1fb2157c2ae86c90c8a11ac4e2493391660afc3d187a91bb631844998efe8d0f292c07585bf09b21b24343868b0c9e22cc31a8a430a8a463c8cd891503e605948d349c5a912149a2a2c7a30f52151476c4915871e021c4e2891494cf02bc4b44a3d947a3762521ca3301aa1e8c6dd4a3d8f3e375a4e2c79f1bae503c73149159bb2503c7324879947a14b230ec61d1b75070624981c0825f04bc3a1c1d9033e03aa289c7a91df904be4bb81d9075e28a430f862f0d6a1d0c52e94bb0d661aec2f2821304a209340238a43034604bc43c8513287d21e652583d08e8707641d78a2907be0ffc0b283630e861aec3528f7714c25184325891512f904be31d8879138a04ba532c381075e0b841ff4a6187be1c3252ed3050c6e500a15fcf1b0f3e3c62078d0d301e244fa028c15502b6014405e41dda6361e0c2cc9456816f077415f80b707290b0601580a70cca037a15fc2c103be0afa3a1c99f17b2053c3a14a5789b629aa528c60d289d10fe21f86310a59293e2ae9406949b0e2c08a8df8949725d43d18962949303dc8db4a458bce4c22521c36328c10c9e1939517049d29068d3927f01ee438a51ec4e10e9128ee035806f26e128e61c58213066e1cf401a49d989c22762517c4c51bed28ae220807c942b4fec46d833893b31cf44ca497783b20ebca6881d9075e28a44bb8a2b07fe0e14483949892ef28a40ec85bf145625dc324864d075e0ffc1c286c10d761364275825113b20c3ca30497783b228a41d78a2b293e2f6432683ff070a0e0c7388a1509461d8c275825128c20bf40af83d1098e28bc4bb4a158c9a28ac3b58a1503b228a41d78a2b033e03aca4f8bd90c8619341ff838507063ddc51d830f119e4e9412984eb0636059c0a68971147128ee9e0868d147324541e84a3581aa36f2519cccf01aa36fa517c79f1d7128b6a3782508cbb3b5427684ef0cba0c6cacf90db03ee497a32ed0a323a207dc8e743d18cba50040ff83d094570da40ec46818eea1a041c04a29855a0762512c6470a5e1daa511c0011446438c0f89264944707f4acd4a1f943e13b4277815f23b9287e95e815f09e2475a50ec0432ad9286e0cf81d8943347242934a17854e083c1d7937b155528560ad85bd0a592816645879f191127a665e879f197527366d4879f1b4d0f460f990c88147009c05c80a283b316fc0ec83d1162e229c47b868b1fb24fa420086db139a27a44facb6f15c22d445b58345167d27a63d78b9d16be2bb49ce8b4a91ef23dc3d787ad1755103e2078b6887a307645b481d907a253ac7ec86e913d2103e3d38b9887a32e5c3d68b6883b30f442078a0513ea3f640ec86f111ba281a509ce7b0f5239e2506ccad0f5232ba502c40f07a21ebc3d388e31fb207643788f1b11bb13d434a80350d52496a207c9f5077a1a2c7ec88dd140a0f442078a079d0a1e8c744440f87a227d47ec8fd50b32491c2af868b27be0ef42df840e940b27d47ec868b077a23741e887af0f4e27d47ec8fd50b32491c2af868b27be0ef42df8f1b081f103c0d4461d81aa332a207d10712421a5430e93bd00ea103a4fac3d113e7238c74287a91d0d276e6cc87a91b2d238e3d787ad1e310f462df89f327d206a44f984f313b627d42d38fd50ac2157c483881729d61a2c9f493dd28d21c4432383d10426198c34c878f11c61fa47398de7063230624fdc64d0f71235e46b94bc93eb276c4d48e8893e7276c4d48847908e3a224f5ce7b0f3e39f24d4c92b05ce1924352872f0b6e00d4270864d1351276e2df89db27d206a44ed94eb1fb21ba44f48fd50abe1b6c483816327d21e9ca348e0b188a) (q (ReplayFast.packedGroup 6 0x18ec3d385331c212c961588d4b1a9a2c9438a8b3b8f4e2cea6a6cd4b05622d140cc8d4d0e2a56026a6c3ef0e2a2b2c33986650f4e2a9c1fc8b8c9a970ac46a58d790e2a19343c387a71b5214fc6e34d4b8562352c3d383ef1a9a0b74705871f1acb14cc7004d4d8396382a6a5c1990f4e1e1c3398d4b1a9a3586627864d0a7e30b26a5c6730cca1e1c3d3829d0ea2352c6a6c6b5019d352e6af87918c9a14fc69d4751841229a237ecc611ae651445d7469d8e56516a164c3670dfa0b248c2876b057a190c3a8469b8f5a3822158c84513c5025e3568790800f16bc3b783d304120e8450087f71006237c0038d3502160ac415b82b5026a0cdc388878f0d3a1a6c12f80969a831f2c1384d298792075a68cc2b303a63dd409c92e6859b0e943b688d3059934361b0816691b3209c46c47b586f61ed2657c011001a054a645c6b9019d3216026842c98fb31cc0dd8c8e859f0584a5782ce97f718bc3274a5da8f230724aec5991fa91c0e2cc87028cdb121c356881f0c7e0a22118c59d0d121e04374904306f2520427a82bb26e600d20dfc78d245d03665a3934481af0deca33409784120e841188bd9021619b40df80d901ae025a3dec7bd107625723cbc60f0da9191e834847b01ba1e5a24ac4f5220e033c31b84948bfb19dc34181b10c8e2ac217dc4f515f60bea2aac759245d05de3f48f2102ee15542fe4a2ba7e64f3234fc3ef0d3d210e2d68f0a8d3f53bc1a98e1686db0db4a6e433d8d3e0cf240fc4f5090e50dc2ae803e862b0acc3b7881f10861e3441e8314928713d455988dd0e1a1a54377952685f713d424a80db0d060bec0d8474192862972380c4f514564f5c3a0870083af0e745fd41d583aa075c04b46b1874651f2096c52d130a1ac498d4123824604b4013488f90064f82232c3e908ca1574a1987970d5e223a559c4db15650bee17d91cc98bf04e490645fb877217ea62ec64304a628b2396c6ad090e1cb48044c55a84e4bda628c2a520b930de2c88506937b26f4614c84f18470f1c14c905c90bb0bec42e46f18de206c2605c22f069a208c7cd4b9d973a111252ac2b314a92ff60d8931a97f7507c1a6844894cb083c1ed82ad075e3d943458fd90aca29949e044ab8956505a5f4c6db10dd2f66059919114012a061e3834105662a041b748e5852a0d0415988e497930a542ba47898b1a552a381c3bd0f121c0c9e04b9da0be2d1a5c2d1bf09de47d428c9290968f18e4593d3fb05112c1e73a85371cf129366ff87af1bc9284e5268a12945713d45158afb8bc62bea380c73b05f606c43804afb8d521b5244dc2ab0d5a226a576cb891dd635143ea8c368def241c37b4add96aa02b468c4ad59a8e51345c5495598761e7c61c463b89ea3f547ec94eb111e157456a436f87360f1c4aa4015a7aa0dbc31d80149487290c60c420b875e082a56ccb95156e2d5a56bcd870f523612567cacf1b792a5e72887a91c9d176e14985da93330ecca1b855d0f31226e2f8889b206d1bde1dc86f70ce60d6c15c899894eb2a5c3cf8a7492ef25dc611479989ea1e64341931a95ab1ba43c986a90069253635693d520ad046608c894c959f1ea46dd4acd95d2280458d4ac9a7be1684a418615093206ca563cfd909ea441c067863702392b167ec8f6509ea04742ae86a927092b0e1c5837d05f92afe1ba82d8957b2c4c5008ae0957737346e094c71b952ae6a9e87131c552ad649c824e802748c400986830cee06d219ac337066a190c833497592ea259a559c59928d6100224ec49d1a621eb46b9449d8f4e1e7c69742c387ae200c46f8d35021604d4068849d05861a6445f94a30f1d2ac62708fbe955f0a841174743955e1d0c6984aaf8f4e1e8c6964aada84e5132555d33d0f3e1e8c6b74aa98f4e2b82553cb130f4e2c8a552cb630f3e2d82551cadb01662bca0f0c1e105112a861e58cea816f00a405b495b92b61e9c3d68cec953f30843cf8c22953b3c6c3d78e88953706ec63a4a9798c21e8c62e4a9595e21e7c5774a919b661e8c6d84a3d947a1ea43d18dda951f30ec3d18c36951733343d48cca9513310c3d48c40950b2f7c2868af0950718845008d7284632804059823094ff0eacac18621022e029417e94a504a129f65ee87a917b529e673387a91cc929de68987a91a2929d662f87a918c129ce0b487ff289929c61ea876f299d29bea9594c719a929b6058953294d71ea478e463b8c76419a1b2c3b30dee19cc483821b06ca0e0c4cc49ef93de02bc0588bc893df3df456e4915a7122bc40598b22870328cc5cc42f1855a2452051cdf9014508fe2b78380819b033411f42e585e20b9224cc5ed093125be1de896e902f241c40b401f825e007a443c72b110d08861d3822088ab0e6c22a43818ac227ba170c38105c129a61d392768aa70efc2a94a61878e0f2c59d4a5d89ea0ee4515811d0abe1e0c34181b10d2a40ca526c7af0f5a3bea4bac7a712ea2e62521ca011a49259e4b38b6894570ee408e87848aff160c2bf8be2945316a46534a1b9b321e7c6cd4a178f5234ba4e2cd970f46366a4c5c2b323391c061dc87010f0525de3d18c1e8e871ebc6b846fb99e202c46c644e3aac2366a240c2af1eed086618786fb006907662408218816f083c05b412f83b21d0c2718f67025e1f065ca87a9172d1d0e0ec84e31ece04bc73885458e86) (ReplayFast.packedGroup 6 0x2fd45a094511a0d297e922932c8ae71a2424a414b89b616e40a5852927f218f40b787710f6611f406d91eb2b1a23cc1aa857306f2297a61cc915171930ce9068517258d2b1e5638be0969f507c5a787d51a2d2ee60dd85da95bb129c3314ad5809241a2339c34b27c911b656081a886cb19cc3618364847708ec92543b782520edc0b682b907c211b48e9476595aa1d9456e4aed87722bb2592c6ad0d91238e36288e318a52c2e1d68aed86c64d0a571c53319892b7656a8d628a832f542a08bda95ab14cc29d8d5a959b16fc16e81598a760562536ca6d177231aa565c2a1021118fe45f863f08712af6319864e950b55043274a8388720a22509cacd1705278e55e8b6692ef150473a49539a4e1504696493b815e2b7247bc4a722fd21e65e38b0b289a31e22d2c5a512a5080e45f82028c7f18fc2964847836e23da3c8c9e3108d1aae2af939e88db485c236448989a619140ab864b0911078635581e081e303c407980f721051d4643c85288e8732843cf8c9e8d23007c1c0874310ea072c37f81a32afa1e1c5c880cb126e1e44ab7869125ee20143f4875128a2355c6b3853f0f4634dc3268d628ea32f5c2868c328d2331c45df869119c21d443d186650ce633723c8cb912afa0d8c1d683df05ee1c0447680eb127e0a4481c8925221a074c64c43818e860e040e588750f2204bc49d89770346284c5418b210f3e2c8a541c12f0b524bdc40287e915061e7c6a94a83922a2a0c5424a138f2224ec4bb83d30b52143454a8a010fee200c0c88b990f3e2cea4bbc12f1ce2285c28687c0927704bc3c887870cb21d0449d87a31aa219642868b94927704bc49d8d710a82357a49dc50d17311e4609787911276068c4bb879f199925de5e38ced161631e414b8d729277196449d87a3199524ee66787919ce21d04545438192ee16a43a18875039604bc56583810f22068ca9587250f3e2e2c61c92f7284e2b52392c72518751e4609785a903461e1c32c8a8f0e4a1e8c5768c5517111c962d48b8d127635221c0c12f07a616a40d1957d07021e7c59d8191100a1fa46a58b9687030e0450981a3025e55f45718725189616a41e98191100a1fa437e94510f222c92625c12f2afa2b8c2d48a9525ee20143f48d6118371e7c6a54be78c9a30b2571c5a914ea2aac49d8902959704bc738874103461f0453cca890b524bdc40287e928a2285a44cc2971131283653c87a30f3e398a15fca0d057d29ae53587a90f3e3cb2535cf2f0f463caa509d57d0a8928363d18a6a93d70a5c9e649778e86072c4bb4979a2fe00d24bbc977197e39c45658ccd0f3e333a4bbccbf2afa2a2a47bc6c9112b190c0ab474385ba2f9c43a81cb0e8623dc2ee865912b604bc44a850d093923de2ee865911ee1eb43d38efe91ef177432c89ea8e872f9c43a8a0d12ee25e43d687af003e1d0c47b8d6e8e871d043a14977941a2f9c43a8979025e1d0c3a0897711ef143447b47438e861434571497994261d044bc4a0d8396306c3d787a7141a1d046754c1b839632b450687a30e8232c25f3c2dd17ce306c3d387ad1fba177478e4c1b9fba17744234be79fba27ca59dc0d5172d2ca604c8026941b28343d787ad19d1286e2c085831789271660f85411835241e150955090eb35e448389c510ea286c3cf8dbe95771e7c5f84a1b9b7a1d4ca6386590c9a286c55d85391b41286e299853f1b4521d64e2890707be21d44e2890707be086c14881a31ce2072c50d8c83002a2f941338b2f1afe3dd440287e91eaa33da50dca1b120d2b1e5f794c717cd286e38a8dbc938b27143d68d8e8bbb0d9c49585dd05ce1a9410c49c5839616fc4e281a893b72cec59449c5920e2b046de49079b761ea46de87871b7614ec2a08dc10e820be63d18dc6819333ec47691e12aa1026e1ac82b9077205b4094821f266a0be49d2809b01911e0e1ac814f0e8a0ce4320852c8df72b1c50d42b1935a2ca20e5c1cb05621bec0cf8d748df7067c3c18d9b138a1bec3cf89071b311bee4e287831b362ca46258d8d19e21bec0cc8be10f3e28046cc87fd0ce61e1c43b86651b2219349c08d8a938b27143c1c8450332365c3c1853b003d1e0e59485bf0f06276a625c19f1b2636a46258d9a9b5321146c9cfdd13b534265f6945119fd312e565879f1b31311e68b87a31a25305660087a31809072e0e582b1033e379a54fc53b188d29a605780ad1a11137e60087a91805072e0cf82b109be072c4228e8b0f0e137c42289f28397072c0cf874113e5285e6a887a91aa525de50b8d2c89bf0ac426f819f140d137e0cf82b109be25dc483884692ef2da44238d250ce6082414b8a6889bf067c26f46c58a6614ec62544df89be06644bb44df86ce06645708a9f15961e1c339864d182e306c4838c152a86137c5e680cb2a92104c058913d0d8a455a6c2c5330a7239aa6b9c66f0ea1353614b875094d319945344c478a66383a563c7a70f5a376a471c53b0a82311a442c21124791e0e1dc90430f050ac615888850f5e381a442c2b1110a1ebc5ca488591c60ac4442812f0f4e1e1c5638f22910b238c1dc82b107de16fc0cc87a720862a743c1d107019e0fac06583b902de13d43a086a9110a04747ce87832176322c35b8f768afb160c2be8c4a91c70ac44714d4b9aa651446214b259abe3d5462742b1964a0ac400f890702c6)))) (q (q (ReplayFast.packedGroup 6 0xc5c2a98a8b114e1bfc5448a1704762b3a2a9c3af107d0c5e2a984990afa121c45487110dfe0c5c54b457d8142154c2d48499051a15f42dd86ff282e1a6456792f707a60354404882f13d6285a2ddca890b762b5c7ba8ab7100a1fa468445bb8476285a2bec0a107be40e4075855309320a3400f82ad04160bc454481610afa2b5c55b8dba8afb0e8c2c185a925ee035440287e9283e12bc0bd80a51eee14ec1628d61019a390c72b93ff0d82297a2a9c499151513a614d918889332474050849907be13a435682ab095a1012274c0a106d213a4050820b1ce21bfc146855319ee36f46bf8be50b022ab47ba45539ce2169497b880507a605ac105855304762f143b694bf056630222a9cd611a3513a61468a1b0142082c2748bb318c631ec644944d015a1ff43fd8827106a32643bd8aae89d333341d28bbb18da325c149c16905250a360d180a18aa62da44998553051a1f2c40d857d019e441c31b80a105ba229c39c81b1080213a46c88d9717c20d146be44e99266154c14680a105ba033c88386370e7206c4200881b1242007c3e591652792034427a857d07d61ae44b38953138a0a5caa840a1903615f406791070b7e143c27482fb0b3215cc7e48fd501960282274c50f0afa3a2a146c28d114e16ec2a9893305f63a2a146c55316d20a342a985d905ba22a46c7428d84ae154c4d68a290b7624cc2ec82dd003e13a47ef90430d120de42009339051a1a6497b83d3100a20243f4882f13d62f32274c5d9003e0b7412b8553135a03ac2dd893312ce250c27489530a1a25da274c2c5051a319c27446b7994e34942868e728bb30b142a985bb1d0a283c65345bb8aa624cc2bec5fd0e3e34322a9c7af0aa62e542be87cb0aa62cbc2be89330c7608c43e589170aa6272c40d8b5715ce2c642ec8b808afb154c3d78b950aa624cc2fe87270c76245c16e8b2f16ae2c045e48b188aa724cc2a989b30f5e0bec4538c8305b9154e2a987cb13661ebc6dd89b31266154c40d87af0b760b7406791070c6e1ce40d884010afa248400f87cb22ca4f2406884f50d320fac1e3829d0d6e1ae6496864701ba134c92288f28d6f258c46281090fc21f8c41587e913d625a45ed45bb8aa6033c34c91070c6e1c44499881b0f9626cc3d785bf0a1e3f243a686cf125a3f6406580a1136e36ea050c6370b7605bc27a87730b3212542f98c8b0d6e0284625455393661ebc35c82dd115236ec35c82dd114e26cc3d789dc89d316dc27a88e127be515c2a984e924b527761cc8ccb1c9e0d044ee480185f6320a35cc93310020bec4d987af190513a635c84e8990714cc782480193661ebc6418ccb1c9e36ec40093ae99071ebc4d9829d199615d472749b3926617f416e8231122e1c7c31d87271906441c067881b0e221a644db89b31afe33dc6d58be506824e6a4dbc9b70a6639224dbc29d06821f644db8851026a1fa422f80d1122234f48028bd2990724cc2fe82dd122e18ec3938d1f190635fc48d8cf69a3f24cc2fe82dd0462245c38f863b053a347c64b8d1b0a1a38f268fc57515c524ce49989f2995b0aa49854ca99006213c558c399069a4c32499c9a9123a32a437f819912662ac42438711194e0c5c7124ab1833224cc37f8e251b1e358465349338dfe2ac4243871112652ac63d68ab1199932a64229368980b0d0c47e4ab1858a1eb45588b3916c226346024ab1956232561528574976f0e641a68fd095631eb41cc89e51b0d24ce3d68e51275e33323ecc3990fb1211e7ba8d7e8f8b24cc3e286eb108d1cbe63c879f18ed0b9e68f879f1a410a3664a8bb719520d14656412d851a0e0c55883790e5e0b9c09689850de61e121fdc29f07f606ec1b98bd892574e3cabb45c18742170246ed41f12d2355c0598ee68bfb24ac146838306f22ac42fe94e911b92f365e6941f1a4d30461d282928043159c01042938526359a5e2cbc51ac2304218ac3430629359e0dd82090eda0f34159834328121deca0c4d6386f63b2a6b0c34318092a6e54d87a3037631e26a5c76d297d324e64987a9192134661048bd8978f2f1c3cf8bc49827304c3cf8c10980b0f4c68c4bb183762ec2601cc050f3e300a46ac8d51d421c5c71742599eea04e40b583990aea0d041598258941f389455b8de68f2f0f9427a93370f2e1b542ae8a0e98072f740dd8c02980b30145ef45e9867e53820eec3df07663d943458fd90aba07742f44d299a523b6a686ce810e1b14cc73f45018a023432357d4310d5e1c3269bc2b91f81345e1de868b03ba207a381c68b0e0534561d194f49a0f0f241fd4bd9874e2f6255cc3ef29dd23562878ab889c7557c27142eb8ad20baa468d57f11a908d62c888d0805300a411a4cfb87664d0a1c0c50f0701210e2d4884295f717b457d4ab18e522ac224cc5e3093133c643a8d7a8d230b1434848858176221212cc3cd04b125462cd8950925f0e744974ceb877a5262175c56105d528e61c28a3899d32f7418c8d14977f107cabb8969022e02943838f510c2a297a383cf5126ae13743834bbd977e14cc5de497792ee39e2670c35103760a844374cdd9d1e104c7374cbf8c2a1c1a658c161043d32863b78b7299330e840dd8c98957f2afc1154c9f825627b264cc3432951314e1bc948e980b06ec602466d8be20df43364c4ba1763dda462d35b1189290e5218e7297eb) (q (ReplayFast.packedGroup 6 0x8241668bc714da12eca2642cd847614344aa4163812e22cc96988050fd2058c5559451034629d20b1c097075e0ab400f861f1ac2283209bcd030f3e340205ec1a3033e04dcabe8007012e0da40b186ff003e02f45028581059a36fa05ec913000e025c05e8bc7182605ac1e992d305662014173879f14e22f72173cc611a962f7a05ec913000e025c0b48583074602f4173876f0f3e0ddc3fb880325a61d0c39d8c7686ef5134a0f8d5c85cf0e8c2c18169012e0c5c3fb880325a631e43a18ced04120b9a18bd44d283e357a05ec3a30b06244c0038097017a1dbc3cf83d506ee1d0c63b82b3062d0dde3cf8583000e4b4c40287e9289a354a05ec3a30b0605a44898097017a31e443c874319da08243fb82e78eda4baa05ec4db0b2e0e8c2c181691226001c04b85a907a64b4c402880b0fd251344b495770dfa0b9c05281170eda0acc9be850506ee34ec2138207098e03ac91e80bd02ce01fc4a3458195762fba0b1c163026e55f404b83278c9a14e44e642cd8f3e3404a2887f7100628d40854163826e001c0b182cd0a7255f404b8be70f3e193461542cdaafa548404b83270a1e025c166879f19ae08ec9258f6f1ab90b36166823b0a663362166c5331abd058e09b957d012e058c5e382cd080e358460942cd800e55f404b8163178e492c40287e907a605ac60d8c6117be160414b82090a720b34616866505a1058e09b957d000e025c2c18163064f0ebc15683310c9a1a341c28251014a25a43fb880325a614e44f44163aafa001c0b1879f064e55f46a943278476353433282d10a7232ea0b1c007012e058c04b8d5482c708ec6a6866505a214e465e4137aafa001c04b8a75147a04dc0cf88b2826f160c04b92d3100a1fa4a26941f155629ac00f8583012e0b1496988050fd22efc29c8326800f001c0cc8097026e1b14003819f13b616fc58b873902d20e8c0b1872d283e1fdc2e0876f0a660b7400f8913154e1b5439dc20925d5170604b86c5000e04dc0cf873913b616fc58b8b8d16e629842e082dd003e244c553953911461b522e0c09702c614cc3964163812e1ce41d181690b7e2c5c0b1923100262a9c33286d5041217043b787a725d61fdc4f145c1971a0fe45b941378d8a025c2df8fdf2afa410c344892d09e61ce458b89db072e48c436d8aa70e5a14cc10482dd026e244c36a4137a83e1fdc0b4939d19424baa003c6c5012e16fc0038b1712964da4003c1a316022cbc39d881b0d8a531c0038b91003e244c09b8ae70ede0f4c0b583a30b82507c3fb8b5725d6082458c45c196b22c6c4c58a12826f025c5c68af117422c8c2e08b62800f1b1440d8007298e14cc09b4007812e1cec40d86c5298e20aca658291107e001c2998ae8800f101c1ec8369000e14cc58d400782d6082400381ab17b120fe2998b82905714cc5d0481b812e20064b88b988e77025c362957d081d1ce65548af08e5b2dac3d38ba08dab2d8c3d38b508d8b025c2a245e9973e1e7c5d045df96762ce2265c59b0995146e8dc91750a3646ca2d2d2db12d1012e2ae856727fe012c2824317841229ca146d1b90a2a46ca09bcb311ac22d62064c75d19c102861d182c503724ffcaca892a812f025c0cf80a0812f028404b8779076655f406481371ce2531c393863b159233542028291051a0c5c5368bbb12d21ff457187e711da24fc084431796062bcc57c8aff0b822b6a146c5a507de0a3418b893711da24fc49282e3079e360218bc3170b8a14cc56345c58a6655d42868bd4862f0c5c2e294510fee200c42345c599f254046774317a5ee509c2dd428d862e2e4209bc0a1034604dc5dd81371996032404b8137192e0a341a28cc712863312146c1370a76332a09bc0a10346025c06481370b8a0a342ef8c3d11522f922efc5c5051a0b1405081dd0bbe3c344548dba8bbf0284abe85df0ff620d41d185e91152250c6bf83451b6917a6162875d1c9621ec9f545c5851a02842e2853b17da303c24385e919f5171616280a103ba55f42c1853b25ae25a43fb88030a833dd4727428d8142068c16280a1051a077609781dc851b16a497b8809105e20143f483d301aa0284abe828d0bbe171435c941712861a644f585408d7324dc4c38bd68bbf160c4b4831928a2507c49b89431a7d0a3614685c50bbe23144c38bda8bbf2adc604428d8b524bdc40287e90b0608ec4b483191a8a2adc49d41378192025c58080a1034604dc56c8b9083bb07741054137858a250c09b40c9851a025c45385a505f6245c66880a10766187c148957d05f60d740d1820b1332229c48b85df17ca032448b853b1001177e2ef893711da24922efd2f7100a1fa436285bb874612bc11d857da83e34fa146c0a1114e2e4404b83b313320bec48b957d06ba068c30f820b05220a3459b853716610a36573828d05262c7c24cc53716350a4e10481bb17b10a365c485371705025e04b87c1123a025c3e080a107be0a34155840506fa1cb2146c0a107be0a3419880971ce20a4c18b86fe85272c2457c8af515e62b6c1d2829286630ebc2ef4317965e35845ab409781420b141468499062e229c57d86ff0aa615f424382ab11364bc4004835d2792025c19892510b76285c2ecc0ad0bf1055ea1b85690aba121c39d86ad15f6055c78184bd0c221b522ddca7d03760a848f18517244915f6050828d0932) (ReplayFast.packedGroup 6 0x2b2a04bc09705262e440ac871f0179056604b829302b22e420eec55303b90a4e00387411689056604b82930a1e16fc0ac4313800e2d12149c0070f0e2d120c6c0070f96072a04bc7c11ce21bfc04b80bd8a662e3a04bc3690416001c37684b9108a2cf457b8f75100a1fa4326853917e9001e00380bd0526205c04b818d06260c5c6924327aa06348a18bc7a71aa90c4e05e8293129606341bb87a718320a4c326831706ee025c0c6831312ea02b43d3832719aa001c2df8d8505ba06a41f38e3901a20a842d24377812e311404b818d06263a241fd8ee4864f025c0c68317052602f491886570026199416e83270f4e306405694510ffa209c55743279d12311415194510fd214e442882f90c9a38ea18bc097031a103a189c007017a0a4c49694810dd20b360db867d13ad0a4e0c680970321063600380bd14ca55f40d180cb07660b14a66890d0556063414980971aaa1e8c6a84293812e17e42ec80b1151d063604b80bd000e0ecc4868800817b025c05e8790826f31343cf8c4e817b04dc00382ab07b60a4c16281a3121a0da4166837b072e0df40cf80bd0dfe03bc19384070c9a4bc49e482c5038e025c0c68bc70bb231bc29f8c68831b16a40689521012e0b149b192f10266071c5ad8167026a063440288070fd220f418b8c0318260acc1a183cf244242d40fa8312862f025c1bb879f062d101e800901d211e2682193d521012e2a542f48aa502360acc1a1930f125606ec59042e78a1e14e42998ec30f3e3b12166c007063e0cfc1d782a9003e025c0cf890d0c3e22cc4818a75141a160c55b8a551eea3d0c40287e9040225a428982bf814a212a149c0970f2202f404b80070dfe0afc15583db121a0da4326837d0f7219243218a250d4e402205ec29301790a9e32481b685271e7c09b864d0a723ae205ec097017a04de04b82be817b193429c8eba800f001c00f8097017a1e9c1498fd50b3214cc78440bd800e007c05e82931faa16643864007817a001c04b8137054e220437d82e70f4e557c1668bf1288a3f7c9ef8dc71b661994058853305ba244c9318c0a859b0a9c17387a7012e001caaf80bd1102160ca2687e910a20be46c486fb026e004c48982cd1b8d0be61a087d885cf02f46c782a7826e0a9c04b80bd05ce252c24e42e7854e04dc4a582a7017a025c17382f9000e0e844f242f9800e0a9c05e82931fbe066435b42e78332256a166c53305b90a9e15387a7017a349405e82cd054e1e9c60c42cd8412001c1d082a707aa1e9c3b785831a9a29cc33282b3026e02f414992311cfe389429982cc854f025c1538d54859b244c16e42a7812e311410483a1000e025c05e84e30b06513405684ba8527025c05e8790826f025c05e8137012e2a720c8ca9d026f1e9c50340bd858a04dc14980bd1ece007c45d80970a660be46e240bd83460b3409b819f298e0a4c05e80cb0766001c04b82c5299a06444f78cf70bf213140dd82a6832315fc67a8db317c636b464080ad0b4e0f5c4b481bb0bf2046c3fb911b1006057c0c8907901f20a9a166c09705260b3405e8a9113de001c26280cb026e0ecc16294cd03760a9c2fc42cd9a061e8c67f42a78d8e0002149c137076602f400382c505260ab47b3868f19d60e141ff801f025e0da40cf82a7059a0c6447142cd8fee200c9698cd0854f025c2998eeb0f463bb2149c1a3017a032c1668a6f026e0ecc16294cd000e067c1b48407054e29b41498bb1176a0d0c895429385360e8c4b487fd0fce209c19384c5021a0a4c043864d18d10a9e20382cd06d204dca6380bd000e025c96980d5100a1fa415382e70afa14345e5829b03a60d0c82d42e78632109a153c00725a620142d48407059a0da409b94c707660b14a6680bd012e0a4417382a7098e15f4262901b00fe1b1c511457d82d61c945e88a71180d131e96988050fd216ac213d4510af9101e1668137033e02f453794c7000e244c1738a6d177a0e8c4b487fd104e101c2998bb918e1101e5dc8c6e864f2ee463542e794de0b9caba84c50b8a1ae2173d2d3100a1fa42dd88dc859b068c05e80cb026e0ecc16294cd000e025c19382cd033e0b9c5368a9b053644a2173c29b05cd0b3600380bd026e0ecc16294cd064e0a44173819f05990b9e04b92d305ce201c547883d0a1a2f2c5ed875918090b3614883fd05990c9e04b835d0c3e067c14882cd05ce2a3c2868bdb0f462f7a173d2d3100a1fa404b85830b5625a439287a311890b36065809714da2a6c89583511786330c68c8c7482c7058c547850d0a762f6a0b1c23b0b5635143d18724826f068c04b8163017a28f4003819f140a160409b801f080e0b9c7ba8343100a29543f483191b6504de04b81630b0228f405e8369000e0b140658137037602b416686ff12260b9c1a1925122550b9e6c3879f1b110b3604b8163064e28f20b1c19f012e02f40038163059a0ab400f840706d2068c17387430536074c1a1925503c650747d580c70dc90b9e96988050fd20b9c3cf8bc50632358472242e7a5a620143f48d612a56025c6098a671c8d0b360d18007017a0b9c14b82cd0dfe032c04b816306d2244c15384270e8629b40e98343226d109e04b816b25a6143440287250f3e29c472242e7812e1cbc04b82c525a620143f482e70f3e33a46a342e7a5a620143f4956b0e490b36a9580970742))) (q (ReplayFast.packedGroup 6 0x16843cc809b834a026a094c7a10f56387a08ece210f4a387204dc007025209640d18199000e04a41348091000e04a404d811d04d20d945ae8007160a2db41cf836d9eea200c614436595820c4a08ec1a30332026c094811d06af001c04881588627001c47f411d800e37ac08e87a1123a386a08ec007191e2d246f5924b100a208c14e8e191fbe4fa49ef8dfd023a344204dc0070252026c12cccf101222cd204dc1990252026c0d1825904760b9e1b18b168477001ca49409b825208ec04d81a3000e0b9c0d1800704b20c4c1ab8363800e02421abcba7062f1e1c5cd4313800e385c5a48ddd191e525c38b836d0301026e0d18007013604a4173c2930593240411cc00704710a4e0038f8e813704a4134800701363f7c47f4269800e381212cc00716da02446f5423b8252086e10d8007012214dc5d2421b800e14dc70b409b800e026c47f4129833204a20eed395036104a60d2812902c7001c6644129834a001c6dc812903ba058c1d2834d030107760d2800703ba04a40b1820b8f422ea20eec12903ba058c0d28007166a1db412c891d16b907760d280070252058c0ee87ab19c507760b1812903ba001c1d287ab1ba22ae40c041dd800e23ba09bc007026d072e0039390831b001c7414163834a001c0c681630252374c8208fdf27be4fa46d7866519fa02c40c8c2a3181506360038163034a2cd20b1c1a502c5060614e83c71f76492a0b1c12902b2001c66483c71952492a0acc007172504de0dd8d1c825f001c78b4129800e06940d18e82816f083c1f085e1036e0aa410783e10bc232b40ef80b704a6093205ec1492649025e1dd80b925f9005658480151911020651a85de803f36f400ac0d51999001e00380bd0f4e007c04080970c9a005432c82dd0f0e14cc09740bd812e007c0408787002a19643268d8505b9025e00381288103001c05e401f8102001e00f818d012e001c38a87410f0e334208ec66507363b1a003c007003e06346464097812e1eb400f818d1999025e0c6801f002a329a00fc187002a16fc04b811d08da007a097c5391d89007e00f8129802a064208ec01f017b00540038e0b0f4e379a04bc01f010300543c8401f803e005404085dd05ba12e438a85331a1a1eb47834081803e005400380810e3e17f46b282dc8103001c34d8015000e379a00fc015003e13d4040812f1faa3f6416e855d0b32025c08e86a90c621e4a04bc007153d0206040801f012e22a43c3801505ba14cc29d8f04812f005404088a905ba001c29d8e068103007c00a800710ea020496988051046025c7ee87870e821a4405e812927be087c33280a5026e131458387af287a351209bc987030234b4071c5371a4d02f62e2823b0ec9025e003887501024b4c40287e9003e005404b850d28a202f47ef8bf30f5e300205ec015000e293204bc015000e34143d78d128103007c04080150e821e1c5664081802a001c59f87af1695007e4f98015812e007c1b28097002a007c3c380071616072c1c08cd0803f067c00a80071919005604b801f06ca025cabe801f0f0e2c2c0d18363000e21d41c086910766005404080bd0d160ab41ff838504a20294525829b124902f60b182970ec9020600a8800803f025c00f88bb03460c4c00380970766007c48688752afa342c96988050fd21434a288bf6803f025c0038081043a056400f40818346005405e8313012e0eccabe800701963054a2880ad0fee200c9698875055633ec0b0816502ba53341509129223a41f489181ab0b8e02040f891412aa244d420580d30c1e18d432785d108e244f205ec007188d025e0038097161600540e580bd075a0e0445982c901c61a4205ec097017a001c1d6836326861a441c080150592038e32682e6817b04dc05e8007012e0eb41b1934310ea4b4c403883d101220bc40288d30fd203541e983810d2216a400a8aab055a0d5c1ff874b141a068c1c18385027229d42c18a7f0536074c33980e30e323d0a09bc0bd000e025c1d68363268621d41c08691002a08ec0d18a75059214cc09b40bd802a151204bc015000e382c003879f1c1100560d1818d002a55f404b8007017a1d043c387010e2a2b141b18aed08121a4443a82910526334411d85c4817b00540c68007017a082c632863b03b9082e05e80150766025c003820b0c761c9c7388917080a21d4687829104d1082e05e8015000e056400f8d0a82b314ec54f8f671a2502f60c68007191a0054abe8097000e28bc05e815910ea22a47014159852e0354286955117ed02f600a957d012e001c51780bd10ea0aac33680d1120e2fe205ec23b0a1a2fda00ac097031a0f7c00380bd1ce20cc437f81591f5a086c25c8875002a0a44105829398da09a696980d51012201c417883d1a3604e4134420b800e21d437f8097031a2b8c10492d301aa08ec404882f113e30220acc0bd07be0cc40038d0b000e06346468007017a156c43a8e710dfe025c11d8bf8817b025c0c68007017a0d8c585820b10ea29e454540bd812e06341ef800709be324c05e81590416154c178849b055a05840ae887501d640e406a829b019a45c42d58613003e04e454f853b13821c1c7214159800e29da05ec007031a324c05694510fee1ff440187e725a621d445486ff1eea02f46ef87a91bc102f615586ad031a001c30f889b06fa314c0688157145e) (q (ReplayFast.packedGroup 6 0x16fe0038e1a8b77001c68e45ab800e35aa2d4c00718e5169e0038d4e8b4b001c6a145a1800e34aa2c5c0071ab1160e0038d688b03001c60e457f800e316a2bec0071281156e0038c348aa7001c5ff4545800e312229fc00718ad14ee0038aea8a73001c61f4533800e2e92291c0071b5d144e0038bea8a23001c6dc450d800e365227ac0071ba1137e0038ce48997001c76844c9800e3a72263c00719cd13160038ef8897f001c7a044bd800e3cfa25dc0071ba912e60038d6c896b001c769449d800e3ad2243c0071d5511b60038b7c8887001c6d2440f800e34e21f3cc21015e39ea1dfc89d24650e0606385d284f706dc253828a847f1dd43bb8034843f497486b81f72501086ea7f82008417145c16e40bd836a02f20ccc3790a2106160038f4118b6398470d89971e5105fe344892d149e12d4834416d834a05fc0c6412b834a04a4048880d0256327c0038e83134e0e02095c007034a2e4c003816d02560694014817f1a5637ac7468e6d1d3639dc37180b10cde2624426938082ff02444068129034a04ac4d4838082db1934094412b929604a60d28113825209c40898091101a229c1b54129800e044c19f8199005202444068cb127be0294332840f162e06341bb94f9054a0fcc4288823077e1e9470d822f1ad9044e00381130122203410d811302da09c4003802901222034454812b25f2215c094416d822609c4003802901222034454817f25f2215c105412b8b6e1dcc0b687090b3604ac26d84bf09f6186c1bf823e82ff16dc3b9816d0e12166c09584db097e2544210854b09f60dfc92d827b0309044e06188e127be1854048880d0226056c0af821f02fe0f9c20c84be88171e9409743bf800e35a45578e1682ff024440688e127be1854089815b02be087c207840a822723849ef86150122203408983bf02aa087c20c84bf02fd0efe9ef88e10c2a059c095817fa8ae193a089d3df0cee3f7c1df8091101a1b0432285eb0c2e11e40bf81670226087a0bfc007012220349ef86450b420efc33b803f0d6a496c4b686c1005205fc58b8427050a557415184c8884f433c93f80ff2275044e2918112881f16dc4a4811287cf515c38586cf07cd102e322846f08ea14b425f94890e7a1c2a204c0f92329101e0038d2b037637aa1f3c8410a5909d600382748777001c63e43ad86062c9a1bbc00729890a160038d2b05422db2125c007028a39b210dd497114e09c2105c0c3025105160038ecf0f4a3b4a094cb0d055e4a0a061c0070d3e3a641a88dea817f290407d81032129028e0038e6d16fa0a746d24097800e39b46fa834f1d9d00a60d18091101a086c1dd8199005202fc04b84a3144e05fc9d887672a21025e05f802905520664048880d01460eec97893632762092c04b40bf8052066407540a3829a01d429640298436024440680290e520eec051820f0552317205cc2a50319028e00381a527d20f9c048880d043600a439b820b03320eb2014c3e706ee4fa4048880d0186082c01482a90146056c0a280b9012e1b047bb40a381b214b2014c007034a4fa41f38091101a086c1bb80c30f72082c0cc83bb07da04a40ae815b02aa051405c81850ac2028c00793ed0d461b943b583bb099605140b686d3017e00a40284129812220340618377269614b2061c3e706ee4fa40d28091101a086c1dd800d029a14b41198985088601ec037820b01861364094820f05520a147bb838302fe059c62e93e70db1030e061896b0d1a54fc25e4129800e06949f483e704360ddc048880d0f72082c26c812902fe05849f687e51f4e3d12094c007033206940b3833f02510f9e048880d1352086a105c007034a082a1d6d3ed02531a8c0c69041075a51ec09481dd10060e7c7c243b7870206321d6d4a719cd0e060038e3503b9082e5b6820b174d0dde326821a862f3e0401a421b834a086a164c00711e1086e00393e9031a3ef40ee4129800e4bdc6dc40918346001c08c81a5012206640038119034a2c1404d8129076e2d7409c85ad16da3fe41648b1d043654140c78803109e0a7c82e42c9800e04640d28091000e0b240d28b6d0416026c4a681288593086c08c81a50625086e08c8ac10253001c0948119034a0b241894129800e04640d28363058a086c18b411d82520472183c72b132904660d282690346001c04d8119031a0ddc3d08381060e0eb45a680070f9633221d6c007075a121c9f6871129be39321d6c0071cc2246c6b64307800e0e040c681190f420ddc183809b033225346738c951cc10e06003818d02321e841bb830701362d745d4894d0f9650dc2438b1d160a159c388813910b220ec4198c990db61b8c9ed8b9a86ef001c183818d0232026c3d093cb1e2d0d960038e4c860f001c0c68fbd023109661d2858b0cde0c1c1ba88d684974de41254119823207760038f148233252c08c818d0f4a06460038f12822716840b688e127be515c08981dc82330664003836502323c5c00382590702001ca4b809b06ee3fe40c88c7305463f7c66093df016219946054191800e0efc40f848711c24f7c2f785e30e221c2c33294df09963474052819084b3001c12c8f148233001c04d83bb041e04647a088e10d16232a1c0ce5f19ca2adc79e4377800e38a474c8ab7195504661dd809b02da04621b2c007160a2e9c5d28ba904b22adc5ae4259877e) (ReplayFast.packedGroup 6 0x1c5468c85ba826f0eec06a813703a644dc88681fd0696549483d87a90c9a2d6a0a5c1a302d904de09b8718800f07740ac957d0e5e05640ee80072afa06a2003d57d06c605b43e083770296001c2799481046224b414282750f5a1ba41f988510fd20ea43b782cd0f820884157885703a64b2c3b49254800f55f41b1816d0b3a001c3e58fd502d1001e1b1957d02960ddc0b684f30f5a1f04142827507e621443f483a90476001c3d281d70d6d052eabe83630f8205b4344957f092a052c1b581cb0e96018427982d10a1648e4459824b0452454c90e808721cd0ddeabe818c84eb0ddc2c083a30b8d05a6abe80c304ea0d8c0b48573019e441c821892d10f6515c34c86cf072e1b6c3d383f30e9a214449087e901a2227c48885bb0bc22f4c9ce858a82d30d8c13a80c307aa08ec0038169074606341f988510f3212ec0bb84b88f331e94383858311ca13d2110c7270a2633c43cc82210d7122ce2d084b90f4a160a438c66b02c521be16e80910351102e205819086270c4c2e0478f91be1e3a41bc19f09bd209632481b713a50a1615282848e03228c29d85a48cd70354288423b8476171a1d4c57f169e1a6a0dec3a9037a19ac11646f586c60b6a0bbc169073202b40bb46918b061e7425c45e783221e7409744c7966635021bac3630632171a1b9c2a9265d0cf61b1887a85b705b40d442d98bce288212cc3510ee908be32b86910f3a229c263422b8b7e1e742e2417d87c20cf2058c36302da06a41b1816d0e86170431d81491a821f2c1b084bf07960a941a68ab103ae214435487e9104626c480282dd0eca02c42d5850b015a06ec557912b077e199466f82d1088d02c6154864d23e62e74a5c4013802605b405885c70aa654d41e483cb078e19642df87cb19e102c612c816d02fa0fec0dd82a3016221c41158742816305b4009817d07f606ec1d08825104602c441a88510a8a13c411782d884b305b4009817d07f606ec15183a104b21d0c1158825104620d442882da8163208c4288825106a004c0be81bb074202c416dc2db045f0dc43ed40b19046214441492df02da004c0be83fb03760e84242821d019602c43ae853f084644ac1b0879b10a508ae0b6801302fa0fec0dd82a3074202c4117822b0cca0dcc1ba8ab110a220cc16c886f09e215142cc94d282fb05b42c0817d2a8e20a20bec21d02da0a1420380b1002616042c6817d02361b141d0822f045621c433283750c7616641d094d305b6551c41b417d87421c040be40138162121410e80c306c605b43e080cb11660e8446b8407050a16042c692510dea05f488d87fd104e21c431d80130d8a19344648615082644b237ac0c301620b4c08d91330d8a1bd431d88d910e1235e1a688b386c609a2397c36302d914ee459872f016614ea459c0b1015a156a299c21d0a6630e243ec21d116621f40568c2491a7356c0dd8e0e917722ec48248cb9cf61e7473e432791460c9c0568c169177279c02695849167228c43e450d8f3a30821eac8b30a1a0f5426448b387960f1c25d48a98c86192411f484b90961852451c0af01622f4a44fccf10a26507c35c45898b123a9a44ec3450d71226e3cf85890db122061ce84bb0b7e1a6c14e83c7294121ee2e385810e1a1b141a285e890a7214c392479f873a40140bc87418bbe046c36c46a38d461d0414c879e90f3185c29190350e2918e631c874290eb010ca084859919210ac021816690af1c9438c81d70da5214e8028714909b23f44298bb69097132c423c7a1096920fe2b485cc8feb1fd4956483da88601e4a29439186b24e9a093c391024d1e6e1e28c50805f00bc0aa89ec84430d041598d150b12273c11082f88a4b165491f445fa37a117c292807910321e6a41dc0490d4120aeacc846108b64a1a40fc1a115e5206e2c181bb0b891ea638383430b891e8e15585108e031ff43fd8827106a2afa34fc3d301aa28ac9254533922a02b461d42e78e9640ca164c9f11f1108e68be83fd22f5030e11c82e701860d8c38082c88227044c0d442398f5208e43d4869f0f520d8c299469f86920d8c3d142e790360b9c34f481b8e820d8c061465b8a1a074c38642bd857a0d9c7f046398b021e842bf440188ea010c2174387a4b611121bfc4db0b2a1dc42d8838708022acc2bc865b06fe1a542f5894f0c72218a003c00714b91a7e003869e9017001c8c34807800e215a3cac0070f2920060038a868f83001c9f647b1800e53e23d7c00729b51eb600394948f53001ca4b46a3800e1a8a3d3c0071fc51e8e0038b5c8f3f001c59a4799800e33f23c8c007190d1dde0038dd28eeb001c79e4765800e3bda3a1c00718b11d060038b6c8e77001c76f4739800e3bd2397c007170d1cb600387b08a8f001c2a34549800e15222a6c0070a99153e003854e8e57001c78f4727800e360a392c00718191c660038ddc8e2b001c720470d800e38a2383c0071cb91bf60038e608df7001c75f46d9800e3ba236ac00719a51b4e0038e548d8b001c74646b9800e370a35bc0071e491aa60038f268d37001c7944691800e336a347c0071e6119f60038f328ce7001c65c466f800e2f02336c007193519660038c8e8caf001c671463b800e3a6a30bc0071ced18560038e6c8bd3001c74c45e1800e34422efc0071bf917660038e0c8b8f001c6f545c5800e385a2e0c0071c31))))) (q (q (q (ReplayFast.packedGroup 6 0x532a05ec0bd041a1a2437b812a817b06a437b820d0d161a241b086770d060f8c0a480bd14a606c40ef93f7055e0a12106c1b3041a53ac10b8fd50ac23e044eb417b984e26740bd87890b110b367398df71a5230ba15fd1150a2e4422106c217057e4f7c0d986490d8e190c01a82cd055e08342538595107e198a166c6490c86085c01a82bf0366508cac382ab07ee0d7c2b08763066a0e2c33142178dd2221c2af8780841b0abc1f082170cc615843c0931b0ed21d8c1bd820c857f4f7c37b81b329961b2432682bf24a20b3414286430c9206cc49690430dd20df44bc42cd8366190c324859526664c6c37487690ec60dec1bc837d006a0cdc19a828b03b24862142c0cb02b20a1416f42bfa71613cc26c41b38ef20b3400389170dee190c35e81b329960afc178881719d6197c35942bf8ef20b34003892d20861da415f876306f60de419a42f182b20a1492880cb05bf1c0409b912906c2101c1a6913a859b1aec2ca85cd0b6a27249c593bb0c9a190c35a86bd11a244c40d9933311f24c6c0bf8769057e1d8c1bd8379118e0cd49c182dd01d62c3416f815f02b60b3216fc0cb10563ddc6138afd16ea2c545a08d0716c90b365868309170a3922161c87d179d0afe37988fa84b30694613421b873a0fbc2438ead1d5e367414e80d50f4a3ac42d9938b1a6608241088e31114e27f416e86990d3d08461e48349111e3e12096cc27005e3ae465a87ef16ee3a948318e3104021fdc3f48d9f1006214414e924b05f21bfc2ee8df0805f309c9dd806320c638c40d0802f293a362c6bb8c7f165604b4151818ba71633ca096c0631b160be42ba885105ba1fa41bf941f1b4100be0d093bb00c6418c71885fd0e3e0b740178de31946540473f402fa7164eec6f8802f053a23d2017c1a100c6418c71883410fb221443f4941f025a2bf45bc8575005e0b72096d0631c620d043ec88510fd2507c4278803079a06840318177031615d406a812d05b9062e65b93a318d104b60c5812c839b412c4dc8818837310b4ad3842a81bb204430d80dd09f611f4216411b8ee609c2050c3b30c3d011e12c85c0805305641d782ad0c3e001c3bc819f00520d8c2c781b905be011c1ef82f709360bc4202833f10e203ac6788791042213d481c82b3156e033437f80a10c1e12aa023c1b905be0d8c01483af055a187c003819f04ea0afc1b4890d066212ec3c88383070a046c1668649043613ac0cc80470399086e3bc868d0946148c10d86fe857f0d8c01483af055a187c003819f0cae171427a84bd063e16bc19f8a550d1e0b0c3fb83190c420afc39c42df875e0ab430f8727121a126c126c2750e0d06e601483af055a187c003819f037209d4126866d0e0e1bf47e9893d0662201438a87e90d1a18840528198849b0ebc156861f04ae4b2c0e9829b075e0ab430f81b9033e09d412b836325d2196432b834306d249520dcc257075e0ab430f819f07be21c4075903906ca202c274402982b20d8c014853882371e2c1d782ad0c3e001c0cf815904ea0d8c126811b0b8a19644868331037233c2126c78b033e0ebc156861f04ea056400386b70daa243419886b903730e141bb871a82370ebc156861f000e0eac0cf941f049a046c37187f70ff61994401883507460da448684eb03720b7c159866d1fa61c9a1d1d41f0fee200c383865705663f4c9f1892309e90dde1d782ad0c3e001c0cf86650d1a05641b18377049a1b5449e86d886ef196449e85de859b219c62e42758ea6179c003424da83e4c1c48f424b86fa0dec1ed85af07ae200c46f818f021604d4068833710ca4c0a118c34314a9088613481bb0b4d081e7038f050dc63c620f1c8470c2905a63bc8270800f07740ac800706c6008c1de868b005205a41568f6714ca561c0cf8ceb2596081c1c2833107fe05840b281e3044208c41d182110e32177c32c81d3015e035489a8fed231108c63928513282619ba110c1e30f5e088439285530a2614fc0e983cd0566402c3ac87bc8443078c10882210e321c54369866d015e046c06a911d1fda45a2110c1d3239e1d040e9900b0f5e02bc25791350fee0bb47f692eb019a035432c41e383c60a6c108c72709ea227467841e38536144a0b4c15903ba001c1b180230052072c0b482910d46083c67541cb8396171c1ce855283970e641d1858082d305640ee800706c6008c01481690e2a185c2ad85df078a075c4ae86d882d3056400381dd06c6008c01481690e32171c2a990050ff21e6a0b4c15903ba001c0118363005205a415481e3039614e20f1c70d10a61c9c3f48851176d072e25787e910a21e6c0c6416982b2077400383630f82008c014868b03c6093c4b781cb27fe46ec0b4928124f6124c43c41e38f821a2c1de80c70442249c12681e304220bcc7ec84cd288108861de80470c31072e89d816986d61da47ec402386c6008c0b4816d0f820a1413a813701961c040e592510bf1072e2d085bb0b4a4eb45e941698b4e0d8c01181a30e02032c1d994cd0bf209a2011c29106c6052c01182af272e0d8c09b82750f821c040b480130c2e156c26287ad1816075c33286d924621e9439c41698b4216945e987ad249104de2ef80130bc1008e1b1814b0ee20ecc15587a3299a521c0cf83fd07ee04dc0f181e5002e00642f785ed004504de38080cb052204dc89381d30e4a) (q (ReplayFast.packedGroup 6 0x150e3d086c48a7b0f1c4944535855206641b9417182e605c435f45338ece2612298c043037114962af898511b628da289cf1d293a36f2275cc410f56310a274d1c10a2e4762271d15b0a2e4492267c28916191336266845708a64af2266d2b707c64b12228c59108a1132e1da8250898f448c28b913e8987145c28a92108977364414d8b6a8937126c24a872a896b49642299256895b1eac383433b8a2e1f7c19d922489574a9422992aa889f113c2a344a9889e1532251c44f099d0c8e2278322882f113c20b4461889e153a21dc44f087510d62278434886f113c21b409788c2025a043c087012d127626180968937150c04b446388c6025a24ac53d012d121e29a809688b7116c04b445988b2025a22bc457012d114e22980968633245418c4393855220921bad00506e9049e1c9812687cf0f9c5b8447d89c654e2236c299176d0bae2bb82ea858f1664163411b8ee2046a22fc46b08bd046616281188137095c04d44018c221002232c52506ad11762fd8356889b4eec1ab42d18a960b42151c2a3125d112611f8fc4888708fc2f9442b847e4032213ce890f3a3a12209c4130f4a1eac77f44139dfa1e8477d440f881e3c6c3d58f1c881f1e943d08f188813184464240dd8b2216c448584db2b0a18f42829345001a0372031c2dd00c61bfa202c097118e20aa00ac08100290f8e22e809687af161c2c78544877b4fe426d8a18875f4c6c435878087530124a9f43a385ba508c37f43998e5225ca1c2c5170a2a47e21bfd2cd241614b428c82dd0a621bfa1bbd1f70a324a6a1a0c029035109f613e832d10bd0cd6320807b11d502fe05f8a410812433a198c0fb2119086e213821b2a6d0c7e6a282a31cf10c662998d4886133b940a4c7a10f4a3b8c00e8ee080a301440a441958fca0654a16911085f3428c85380fb21150bc600090e303f649fa16fc2a1054a348a166c61d17290b1e3778f948587127c3d9428583ba09660c887ab031908965058259225e08948ae42598446089c920425584aa2ebc5d587a516e1095612a8bad0f422dba12ac79d0f562dca10dc10301fa4532106c1a1033e001c3bc8d40839b170c127419581f203d483f418b94a609ea0bfc413012d05162d884db08e612a452b412b8d1a1354ac440978256025c734412d8b624c140e6412b834e1272051c7330bb5025e0ca80970fde025c12c812d1d6e028c09587ab16fd04ae0bf80a316560f1c04b8b7502ea04b475b83ef0b2a4e2c58a812b052a21a4332834f26360ee45a040a3828a38c4051812d1d6e1eac75c40a381463aec04b85b307ca25120a2c39d025a3adc1e28349028a0a741f988510fd240140c587ab1d5d062e051839d078a04b475b8349028a0a741f988510fd24014758809702fe1de453d821b0d76033c6594145825a3adc1a4817f012e367480287e90f5621446d39473031504b60ca8145012e05fc0d0812c83c719ec35286c8832b028c75d417f81463aeca4e80968147028c3d08eb8828b069404b40a3803a1e9475b409788da0d8c1f7816d0f2a11b461380970546028c0a284cb003a001c75b82fb125e1bea0a2c0a3184e11b404b82a30f2a3d543d587e91d6e214417c8e31028a0f1c9e58442828b11b404b82a30f2a309c7aa87e910a20be471887ab1d6e163c3b680a3015a1f6c16393cb0412110a051c3ef0146212a04bc17f0996025c051c01d0289025e0bf84cb081e309c0ca83ef03c6028c1de8795073211b41b1801d1faa410c04b857b0b3211243cf41e388da0d8c0d9c4651a2d06561e383c908861f2c339417f87de1de40bf83c507960f1c1e48e31096a110c263867282ff309c3d58eb7081e05fc71883ef123a078a0bfc7950f563adc1cc846d07de0d040bf82dd108e253422180a303020fcc339884f220e20e438888fc82ff1e544cb86fb0f563adc1f789a703c505ee214842f15aa1f7205ec55f224100862d8844c803b1de405e80070b2a193400e86430ece4f9c99987850d8206c401085cc82932b7c4518bf680a329a412a402f83624cca00ec17b0c9a1de405e800703424e2c9dd81b3034e0694324864324a2032c00e817f291a1b04363814908524ccc965802f0dd21d8c01a81d9032a0b7c0288232832b2c340758217032a4a2c94692572446465c1149568832b06544518413171d065658682cc82ff05ec00e8779017a001c0d2938b0196190c32481a70c9a16540d093bb036627242e688d105ba15a4214802f03621b0c37481950f0a1c441bc837d20122c340bf82170a6a08320bfd14108ba44f2017c595005d05ee3268779017a001cabf84d502fe1f7200ec2850c8619243bc80bd000e06940d3864d271616540d980cb05860b7c2e68569003a1b0c017d33326361ba41be8980803b1de405e80070c9a069c14281a52716032c16182df11a20b740178e310b2a06849dd81b3032a291c3c2839702f61fdc00e8cb485bf19343218779017a001c22282dd27161b04363814926662c343b1913f0a2a451a142c779017a001c32681a527764e2c92881a70b6227243ee80cb0d8e052416192cb161a460a106c20d15262d649d78b6a842f29b45518afe841b228c61880ad1a7d05263bc80bd000e16540d986c10c861b1c98d8379095902f605e8595041a1b0432181b12242221a095cc2716ca2c545ba83f9165502f605e820d0d86) (ReplayFast.packedGroup 6 0x2104018c031012e1d7494740318eba436a002c0672166000c3a9800508b6025c912944324450016001855500063aa403390b300b6000c15680672166119c9118005245a26fc27688612692113a002c46b08ce000c3a98005005a460453d81bd148d00b6307863114121644523945f037a0bbc4d740058c621b3c307803500ce42cc23392230062000c1568753056a139c227888b26320c8c301922906ae19dc4d74003800a488403390b30006478c02b802d245e1f7c400830d244a0154254846708d6222444892230002020c3e9803103ee280c09f8f4d2426471408780ff01f201ec894917b008a2ca202ac067216600b49178801244a001491093fb299100b6002922100ce42cc0fb9213005a116c04b92252446112ca21402d80ce42cc002922103ee484c318800313aa3fa4016805508ce11ac45f899f244600041978031062648b430786cf094e09ec11b84e7074a1214246912927e2059a02ac06700b642ca016c06721661d8c9168313056e488a002c0672166001404b92230c2213f400191e30fbe48bc03390b3000a025c91180ef244a18cc23180010d76510c36093e7245648a49168387003a188c32986010ef61b343c68ad31269001600191e302c247140888067216600b4077922508ce11ac9118001062613bc9168461074a222c44684850916123445e88e9245244a42ff811f058a05d406586b523161a2c91589af037e1cb2001c0672166016c03390b304ce488c04b846b000201e40188003225203fc002837f1e99001603390b300aa45ec02c921300f24d9c407922f027648ac1339223012e11ac0008003225203fc246819300f2056419a9375000a4d1c98f40058f1a2e32001c0672166099c911809708d6000401883a1062a11844459319117a26fc191922d0c0648a411c863300f2019c8598031012e27547f48f4d000a015402c917b242609f40018fe526ce47140a7832904f217540ac8b91072a0b1408c81a70efe09241e043a180ce42cc1339223012e1f449a4831508c108e607c823886ff1f449a484a90a1e514a133c0672166099c03390b3056f119c02dc05b2449099e22d91c9244903be033805b2165019e033847500ce11bc077922504ce18a4316922f2426204c754426780ce0dfc9129223056e00040ad91e300ca21b49a48266862b13bc18a426784ce0e82195c5b11475099e277844e81df0adc03383cd244a03bc195826710d90cae15b843500cd08e63a7917a81df0dfc91183cd244a18a4316922f242601b4546936702be056c11c83e10656471402e80ef09de1f3478243cd88de019a1d2c4612622105a15bc2b700cd0dfe23b806684cf4d24254426584ce001a033c16504ca16f491284570002114c9118043080228fc90992210ec218b403384e70a9222249cc843c867716c43d9426584ca143c19d42ad892a0ab415bc46f056e4892156c2ad245e1f7c3ad837f23c50ab624a90b300b6489423382ad24450e860af91c4856f145c13242ad812e11ac00080310c62143c004932b22f6014c07c8f4d0f9e21cc251405b88b60ab402d8517056e478a02dc2ad00b60ade407921303ee0dfa02dc2b7244611c402d8433034e0d0c16e437f82ba48821a1c0bd146d0c560aa91c480b7016c18a92210ec20d0a18ac2ad056e488c02d876706fe139c18a844e86ff184415a922d0eba0d0e254831591124e6421b42ad855a48ba189c4ed137e4c4423042b7886601fc208847909ae0adc42d864d086601fc20893991ff648bc318847900b61aec360922b2452189430186530876143c28b91e3101e484c0d681f715a248843659360856f26fc91682b70ea61d8c400922e856f10cc03f8411137e48b4307847900621b0491486030646139c156922f056b1b3c1ab870a855b1d64400426582b6478a11cc6250c5a48ac09d9212845b41942f78a8483ab34f40e9c3ef0f4a1eac0e984c50eca001c45382fb05ba14dc36c41d3a7161eac77141d18e6a145c3fa41c789860dfa0dec4d7139102a605480ab834e0562054c1a701471e8c05182090aa5028e1d082c502960aac15683bb06260e8416281d3033e071c3d185870b120d741ec83a50eda0a442a985510afa19bc1e980d5014615fc45380eb108608e497b835103a21cc429f40a381aa0f4c1d280a31376042c05580a9056e0ad44028809104620bc0de822d04ca19a40ea41d38b0e0c4c1d083a5058a1e8c1dd82ad05560a440cf85890ae6071c1fe83f70b3a0f341a181d3242a304418a90390971167639285510b75071e387871d27ee071c95784d322ca021c4388fb28b130b140a587ae8b0f0e840dd8553855a169a2a8c0ad0bb6470c7aa43a186ae09a2189c3bb2afa0c4c15683bb2afa16ac1d081bb0f460b142a985db10524b7c41088030ae61d0c790855125ee20da2b9c2c50295154e056814b0e850eee0cf81a7055a15cc0d183bb1146032c15580eb10e2442c43880eb01960d5c927871d07fa443483b81f722210eee0d382ad0ae6068c14887a306c60eec1e980d50b0e07c42d38209037609942a9951f1059161e3d182ad06c60eec06a81a30ae6228c14881050fc21f8c40187e91fa60fdc2c3826b0412169a2c3c57f140212e22b9c1a70e75153e06a810520a21f842a8901688ff11fc062454d8d4e10aa2a5d2c108a64aea2a3c7ab0b05151609c900f1845))) (q (ReplayFast.packedGroup 6 0x6ac83b409f81fa03dc04b809f237a444a04fc0fd012e116c8aa404182fa043c09e817d00d6021403c86c1027a4e2c26a81650522093c020808f003217242e5815f049e10341da82510716084c5618127045a1b44272864304310216087809f0522021204fc4d5114101e604f806b00f203bc06ec0dd01ee04b2077ca8d01dd04b606e845b01fa4452077c13f00f204f42c8817d01de04b416e850502aa28da09fc4d5027904b60be84db05ba04f426a80ef80f2027c0be8053052203bc0d5810b8d760a22077c06b02fa021c06e82a5027a06940ad82bf1ce602bc60c40dd842a03cc06cd09908a6425a03cc07909b655e203cc13d02fa01ac04f8079161a164414885050a060c6c042c6c1049d01e645f85910522029c06c8b9d168e0a2400b80790b62136c4f389b9010a519406e831b0fe21b3c2978483094204b412780ee813f04f42c8829100d6029c029810b117e220c03a80eb088e039c9a385b109b6027c2bc8389050d042e068806b027a05f40d2805309aa03ac97a949d027e0a9404381e1042a02bc1f3953b194a388c2c783ab021620143f481790f3a045c73c8b7b26ca136c6f2823105b908568408453210507860d28c18827f4e2c087c2a505423492035c13d034a014c035893100d6014c978813d09aa01ac09e81a527920a449df8291027a01ac0be81a52792014c9d8813f03c2164c2e6856d09e603ac03982830d6a18bc353958907261924a9f86eb085608d49ff82a504c2043c86541e18d1a04ac364861117f504fe01e8b5a80d704f40be81a500a60a4409f8165007a487404780c709aa01ac0d5820f0d1a40741bc82a506160b7424a8e850726057c15e947080d701bc035806d037e45d48d984530a2e46bc16e832b080106fe22b918d03e646920c2c08302fe0a946c6413f830a03ec07b813d02fa06940298291035604fc0638cdf03c21a040df830b088906fe26a8f6b21ea114c87583a90c22129419d864f05ba1f7428b8567215a05543e2413f835603ec07b829101b20a940df8f6b1eda43d422990eb00920ea4308842d094a0cec16e84950a2a145c7429103215a1d8c0aa813e837f135416080cb041e40041bc84d50d761b040e1947083570a944d64185827a06940c28103032613540638197a3d2025c22d934b2359064e04b845b235e46cc024916d061655e20c2c13d034a3d2c7a481852136115c1f19099212e01248b684a52a7e0cecabc418589aa031c8f4909708a64d2c84c417d834e04f209fd5852aa630da09ec0b900520a842d340918122203209dc709052202fc1f886dd0276440407d90a08277040c524411f8f3a366208cc6f108c9044642e86a513f9043e3bd8e86812b025415282a1021e0444370938b1a0904469c58d2c821f0a84152938b1a4d03bea4e8b0c812b0a9436e4093842a083c0624083854a12ea040c2e50265014e0d0805280b733ac1384053854a014a02ac7a10309014e0cf818c808b1f04a98870c80774564229915e80630a94713402b808a55e4287804500aa46f40158633006200140d5934523920034029805b2a7e02048688f5d1eb2435c84990a90076182c07790a309de04442a4888b11124c6445e87bb010610742ff811f01260254338813d09220b2c16a8969079e1ffa077c0810c664d14006953f21a2182c01d93fb2182472485490d7003246f40d5810f21ba03bc86d876905de04cc9ef8708821f430484987670d764364144826309ea371426a817f1b6103be27683110c561b3439088c126324ecc3e18667083902063199345001a54fc9fd80ee80b701149fd91c900aa00ac01884db00b602044c2890b021e47a428187690321043e4858985049e44e408785830ed20584972410f800a08a40f8925c810300c4022802b00aa016c9fd80050ece1484077861123d215ac2fb824f0fba0204164858281df025c0f8925680b718cc9fd91c9237a3d6c7af805b0ece148404080ef021e054422f819729121d241fa89e7058e09c2087d1bd1ebe3d6c3199345002e4fec08787f10b221362087d0931c660a2416640ef89b64f9cac64081858615aa02dd093115e242c0c8876924624fbc00384df0d76489c040405580560114018807b0c2217dc02d84631eb603bc02a80490962472c217842d09b612942bc87f10b7211cc8e486c91106424c0c8876924624fbc00384df02fa0202077d5790089016e02d804480ab01ec02a84730b624d44463405580aa220c364405b80f6472c4be402b808a18cc332860d005617dc360957900f6106402d407b80f6118c1f190d080f7435404b928880b70164181805480b311cc05e85b106aa5472022c0570d82011422d805708a643448f48031000a06ac86b824f0c0a01643b3876921ba436c28a86290d9a1aec86c86530f1a24d202cc45b08a643448f4907d04523542022c0570062434c04b928723d244fc02287670d82093c112858309aa0694462404580621b0494d8097250e47a400281ab049e4a541128605008a1da494c86cd0ef61aec94b86230ca61e343e188e70e59011694d86bb0b064a5c4a7878d1ae100c6022803080af015c86a845b2525015e22b846321a501567bb81588063059401893e70c62015422d87592535015601893e70c621d6486e40318062184427e805508b6436c3ab90dc80ab4a643ab929a808b1d4c319944327ce) (q (ReplayFast.packedGroup 6 0xe63a5807100ea18c43a8402d827a00dc26b8027027a014c01b802d02ca00e458681ab0c9a4e2c053805f0b6621fc8c094f080bf00e401b813d161a1934053938b054a0a6c08f897e807300dc016808d011605c402c8027027a06941488093293a1934800874b148a0e0c2d88041051218dc35380390b26017c23f844280730a440138037005a022c09e949d0c9a1d2c02080390511017e046808b0d0d0106407863e8073016409e81a5005a0bcc04e8027293a059401b864d0e9616c45228083011605c402986371fe61a9ca4484430b22010401c81f324e5009e02f802700a601c4032d3b100b1017e01b813d09ae009c0ad802c804f04f40298037010a135c01380eb035600b40b286450c960bd4237852d05ba146c02f804114120a94069405f827a04ac5864031a36a145c8bb4027827a527401b84d7010a01640d282910c8a02f401082dd01ca00c4016816501160234041815f1f864cac04981c703a240041c18379022a009c02f82a501a607cc07d927480bf22149ab904324861c22018c13d006e135c01082dd052219140428059034a014c04c893125e24ec49b18009018a243c325809300d200c402f80650169034e04282dd01ca00dc09e84d700b206940298931018e032c6539177005a4cac9c580d30a2e05948d240e5854a2352018c03708f2107c7db813d00a60a441b592e105da071c07780e5020614dc3ab803118be3312072c0530a6e1d5c0188cc5027242ba02fc56d00be4efa032c64d083e11e403a809900ca03a2020c0fb098204f40d2804101ca01649dc80ed054a39fa076c15f22d613bc27891a3143a46a2072c13d034a014c148802d1262086a020c13d034a014c07d8085193a0a9414d804101a65274053834b1af9010615082a509824e2c58682df00822f4a069c0d31cf2307c7508e9f04da0802069c34b1c5e1e7471640858c9a00da03cc49d0e7501de8de810a80d74b9420489e680cb0834073405f8506153201cc2a5021e329c148802d041e40741f483c3234e03cc0ad91fd031206347448e25271604e474382dd006e06940458c190c7e188414492650fee1a64188878e805b00dc3268079006e0194322813d0c9a014c07d829101ca1d8405f815d024e00b487a851703560b74a4e85b10ea100b6032813d006e193414880e501f61d8405f836b058a058417c815d024e014c45f8467027e43ac0d6825b00be01ac3f588bd264613bc01c85d101da222c430844f0646034c2e781db0e2e181c6629103005a4402035c0370c9a0a44072815d02c20dac09387f305f10196148806b027a069403b80bf01ca0a440ae8127006e04f484d8f770c8a021406682ed21421d740324085917e10e484c8cdf018e145c9c5830b0dfd01de148813d034a03947bb81f3212222fc31a843900ee42640638085024d01ae1488f770c9a01aa09fd09101f64322093c331215901de03b934081cb04f4148807f1eee03dc08181930c9a03940be812681cb00dc32680f701c904b6065820f270d0396a4e80e5020600dc3ae8645236e1d64a4491b8824f040c58680a727161d743ac91b72372183c318932114125222077c0a70522527405e8489146e0b9a072c17d00f1021628b830b05b90196081829102fa029c14486b5213a1804848803703e602fc0b0836b21160b1427884611116222498c93b32732105437390970bae1b2c36694430c22019407291b481071b6c02c8037027a05f4029829102ca022c9d8808301f602140af84750a12025456182ff1fde091417e8383203a029e152829b1b2d02160298059006e022c9d881650db653c2041c05300b200dc04593b102ca1b6c09e817d0522057c23a8509012a2b0c17f8fef048a0bf41c1901d143e020a03cc2a51d09016615082a500b204f40be803709ae0a443f7895900f202146988d2f0f3a193469640858d1a07349e94079827a014c1488b0d01d61a347bb888527a6093c355808b02b6057c35f93ff14b6045202cc17d00b20a9414d8d8e80b30a94029817d194e04f40be81a5183204f40be803709ae39cc020c2a1293a02bc7128e891a4a0f3c2d7938b1d0e18843fb8803031e3dd43ce813505ba3a142d88399072500de01b80fb00822a340b2805325ea225c0df4037808200dc035813d02fa014c05e815b112e28dc16e84e301e64bd48d9851722e9010601b806b02fa04f402982911eee01e40208059010a43d422990eb0c22193c31891030a2a0b742d8886325e254fa042c6551eed016607e809708b6455ca21915a808301ac01b8291027a01e47bb80a71152016407e809708b6455c020915a80b3192409e806b006e0a4403c8f7700a6016435a888321ea114c875817b2a2a257c978842c80b322a409e806b006e0a4403c8f77014e05f402986c9010a43d422990eb00b20b7428b9363039242b2042c2910c860c0c7bb407985223ddc053810302023d1c22b83e321064204020d05f1106016436440378082014c09e817d00d6021403c84d50d761b0404f80ef01e6049c06e80eb04ae527403580dd286a05f401b90e9035e057409690ab0a5a082a096c4fd0ece291201bc453006e43dc87c90c7092605043018653035a189c45288ab115a1edc9a9936d0d96107487e84ed0c6243ec3b18748824f0a4445f91bd0512427c84b909104ba0612077c09f0522085445f91bd0512) (ReplayFast.packedGroup 6 0x7406183f310a21fa4802889b01c20734077d41f01dd07362ec87d50bc102c63d080b0833b0d5c16d40ef8f4a1ada01cc1e103b6008c0ac81d30ef2067407780a906ae024409e864d0a72201c38481cd253a50dc35686450aba15a43648665231600e405280ff096e0bd486d41e1833a03bc43741db83a61de40ce86ff02b203bc24d8487198a1adc048813d123a14e436983571eea176440285750fd21b147aa80290b15074e003891d000e06740e986a90dfe14dc3ba41d38f2e1af435a93df0142016a0cec19d114e001a0cec3570ef206744d485b7286e02a4384880701de07360ac80eb027a21c48cf419d914e26a40a58539052621ec0ce87ab132e1c1a0e4c19f02b2066c023419d8f561ada077c35702b2067c0b680ef0a72016c4d48007067a1eac38386b7132e1712077c19f06ae05b402d87c1033e0d5c0b6805b000e14e407786c50e1a54c42e340ef833e0d5c16e8159027a05b402d800701de0ec43e583d7039614e43d383f310a21fa43cf8f550c42192c052819d090e162a077c7790a720564061833d0f56350435b80ef0b8906760ba83410d1a07240ce847a83930d5c34693ff0cea093a0cec3410d76033a0cdc19d06ae066a0e0c38506ed066e0cd816c809b127c026841b2a7d06fe4e88b72836706941ab814a835b152c1f18457256506ae77d81d31cf5064e951809721c505060a092bc83130de498941858ef62dc200fca330f3a007a0bdc01f0f5626b20bcc17921e2114c87d417988b6025c95b4177a4f6114c93e4171a32e114c8cc415182a243ac22d92b082a3025c22990f48283025c880413f812e427209dc3091ce50456642841b0bc6045400b93448273150478641378cca4c72096d2b508b643ba094c5b1117e298c51b4127823e43dc22990ec823f025c22d92b2822b17942128482816b0e741cd8bd280f3047c4638127022a01ec45380b50aba157c094814f021606a4294852b0b2a26bc0968255027601e4192809504c104b631988830d92183432741278e6e053c4c2411f8abe16442cd810b0351045636188a7016a15942b1855d0abe231c094814f0a5214ac39e810b035216549fa934b29fa059c03c8255010e047c08a83e32202000485384f10eba234a08fc21d063a04541f191010002429c84290ff09e20b5c0e04115a14a42dc87882d70eba381a085c8f302a102d62af814f0aba14ac29480b527f63ee205ac3590e6e1e0c15c8379150901e62ae855f2a26184c55e852680b70564023d397016a09cc061818d0a7202740328079022a087402d8046816b056405c827301860d5c29c818d272e042c05a41158a7206340ac835704e6030c05c80b58a22169c05a8268821709cc279828481df0e7429b941f09ea1fa429e40ed81520282074c0870f7d039605682e281a7116c11240b586de05dc42840a798aa5132042c45b08a64342041c19f0c9a0da40428083121a0df4043907d0c8619240ad92f5116e09ec5299000813b008c26c408b8e02032c1dd813d033e021643892d881070f741ed887101d604f488740658e7600e41ab81cb00ca14e40c68159095e1fa4428879b06c9019601c8065123a01d600e83b680cb00e4032405b86ae072c0ac813d00b612bc057927f229a06a43f480cb018e0904121823d10a20aa49de808507e501961ab815900ca102c0c6406584d209640328013031a14e42d381dd200a06cc3f4851110a211b2032c0070c2e156c3b28739008e0a8c17d86d8808f185c0ea8738807302a401c800702b204f4014835d06c6032c380913b014219340234039815205643bc813d00520d8c06587010c9a00e48a292af000a206c3ac89af228d00e6054813d00521c0432680390ef6450a01cc363027a1de49fb89a5000a206c65f875d2289008e326806509ae00a4054815909a600e405080228073019426b802902b200e426980a906ae068c38080cb00ea45144038423000a1d7440d407589ae0d5c03280a900724abc110800480cb135c03284d709a61cec26b84d3007201d40c684c10a72016e1ab815900260cfc0e580af095e1ff43f487e710a204241f980d101060f241e1805b0d5a1f2c1b985a880b70f2c25c87ad041e0aa41b0805a80eb135c0ac84d300ea022c30b80af0b01022e26b84d300ea14ec04581d50e7206a400e87650f422114262408b89ae056403a80af0a7101d626b835702b2134c03a808b011b168400986168117135c1ab84d302b201d409b834d09a601d406580390d8e44ea03ac4d70072134c26080750a72020e0c6835702b2020c3f3810901a221c4042808b10a21fa41ba873a81172ac413440858f4e522c1ea40838ffa21541ba85df08da148a03ac4d709a600e41ab81590982083c154807502121f8c3f4853912320dd400380b10c2e1c0c44d40758552083c26b84d3043a0d5c06885f1010601d430b81d5098a1ce43d0801d0ec9020e154820f01a217c4675863880eb034415484d706ae072c01c815909a6130425787fd0fce043403f80750f821b942cf812c80eb135c0ac83570552083c06885f119d602c40c680698f4204ba032c72f02b1017e129831680b31a442d5403989ae04f40ac4037805a03ec018cc330a321454903402d8062146428a9172804f00b409e81a500a600dc013805909a224c2013c0370c9a00b4013813d0e9616c401c805300c9)))) (q (q (ReplayFast.packedGroup 6 0x564054813d07fe2d4c6b193fb11721574283815f00ad044e089835d07b20d5c0ac80ed015204f44038b5321b64a749fd84592531044e1ae8a1506ae056407680a9027a201c94c8457253903be231845707c643a2072c46307c643c204ac095130502863dc80e5002602841ac835d0225028607287b901de056401c80a306ae028438440ef81ca004c3dc814f01de4fec29693710e7a1d142ae814517fa0ecc9b540ef81ca053c06b83390e7a1d1407793710aba2ff43dc81458e7a0d5c9fa40ef829e0ce43a2873d071a035c3dc8a1502ce04c427f93f50ee20bac3f840e58f72053c2d880ef034a4fe49b8873d0e8a4fec9a2800d028a059c09880d701ca4fd20a2c4db0b62053c9fc859106b20b3c0b0814508a106963dc81a506b2515c9f341a581de1ee40a78167034a07340e586c10685072e9fd934b0c660ce4a7e873d039646020e6c5b1039a4fec9a5833929fa4c748c041cd8c1e14b4294873d2302157c1d740ef8b621ee40a785250b9a059450a852d2b1e1cf40778a110d820eba077c14f0b62059450a852d0e7a563c0d381a50a4a17340af81a1114e1ee438482b920ca13541da80ef081e329a0e5c3b901c903561ac815f23a60bfc1bc95a91f71018e03180ab16cd018e0318b4301aa1e843d281ca81ab018c5a18159171a073483183e51712117406a41cd971a076c0e6406380c6076c572406381562d9c0e9806317061e9429b8345171a2e444538b5480c7074c0558b670f562e2c3d28b8d00c60bec5aa41d39712074c00e8b8a83a72e240e98b8d0156479a0e9c15920c606940e6cb5515ca018e0e98aff002a05640318a7b1715018e0558b67073a074c0ac949d165a2bfc1e987ab171226a40e6806283ab02ac5898b1f03aa02ac0e48b91163e05642ca8b130b6206842e68af30f4a005459141db834a05620e4c1c901562c4a0e4cb1f039207563d58b2083a706840ac41c983922c3c58f87870931072658f8159069e072458887170566537440f41c9963e1eac3d2853716422c8c17d8b1a82771e8407440ef827603bc00a8b9902f72da43d087a5172e055e00e8b94827703bc00a810902763064622814b8f42310c00e87a5188104ee00a80ef027634946aa87a50f42354400e8d528277130400a80ef00fe04ec2c68f210ffa1f9c087810c826f05247394109914634f40568c2e820f4e2c00e88c481df069c04e40e997162bbc0598b20813b0054097818702b204f4260809d0052169c07087c710e255f40ee80a90f3a0644041890d0d76314a070c159015a016e0d98538802b0054a4e835700b6001c3bc802303b602742cb81590d5a0fa40c384c1029614e40d482ab00524e144c7856701c20df417b94ad059d0386a4e813d000e17c406880e080b70054a4e809d0d5a061c1ab814b00b60aac30f837d18a6055a04dc17b0c39005604d81a5002903563d58b8a802b03bc08382dd0b5a026c011801509aa130408483c901d203546d540e98982026c26a80ef002a041c16e81090b6603a45f290050fee200c7ba81371afd03a61e485ad0046130406ac0d5053a03a2084c1871b1e26b47398c192496163440288990fd23494100938b1d0d041e00a80ef030e026c26a8023098226a445381091b1e26b47398c19015e163444c8d2527163a1c10087f70ffa200c3f3887725ee041c2ab8097092d04260e4810917ca35fc6dd900506921fa43d588511b7a51cc9c58cf68213035414e88151812310408488a3271613aa084c29d01aa0f240b582e3021215643e487ab08aa310c9c58bd2839338f46178dab1dc20e7406a829d042208240ea40e58b2a2ff200ac0ef16d22cbc04d85b301ca1a643c989fd266e0de426a8b8103c24e2c388818703922bbc00a81d316c10726597809b0b66039434c89fd16ae0e7c07781c913520db416e41e181de2da45978ae703c22c6433f8b9683c3026c2ca931b0cca0fe458c41d3873a26f20e5cb8b089a2e22072c09b0b66039409bc6bb13f9039604d84d515ce03bc0b58b810396032c07286bb1f322cbc5b48b57163219fc54083f9172e04dc5a241cb965e026c9c583d3172e2da45ab83ab03960b740e6c5ad0a89072e4d481c98f562e52077c1a7013503960598b188137056409e815906c6052c0ac84c10a7213e4014866b0136038697785a681370564335802303b6130400382fb114e16ac3bb867d10860a5c1e9809b01ca14e2058c4ad0e1901d63c880130e4d011601192cb26ce18d4309800d0c9e24e41ad804480a70ed441882510716190c0584045857220c43608635115206648338a5312f5004e0e4819f00ea030c0ac804504e21e1c2cc823b1faa04bc0cd805300261e940c640138a7217a42c1881b0796004c05687db0e722144496882310662fa203ac19f00e902c680a844880ab028c0504045833e00e6058800706ae00e40e9835702da02c4003853900aa011436240558162001c3bc835702da00e402a40b1831a00e41ab8159027a05b40e580b101c208ec06183d50a720fcc44088510fd203ba070c357007200740e680e10b82074e2df87a10b8d073634d85430d51038601c80b106ae05b429c83d502b204f40eb818c81630d5c0ac816d0a7204f401c818d016216fc34d941f03ae0d343fd8371106a1ac498784bd003a12fa058c18d033a0d5c0ac816d039614e409e83cb0162) (q (ReplayFast.packedGroup 6 0x3a400f802700f503a60b480ad0d6a18340d980a301fe0094074867b13860194361864508f2094c0e588bf004e001432e840f1cfd03a605c80cf00ca1b0c0b480cb0d2e086c07e875f118a074c03d831f07e2127466e9156804b02e406780650d6a1b0c3068169015a06cc12a81591386078c012873f26422c34074864e8397053c39e802081ff028c05681b3017205940b0815d02d2072c21f81cf0c1a1b0c0a081750042069c990944301fe094c0e98255004a2c34074c0cb01d2076c8a240e9918a03a43d58b6883a7032c07e8f77021e03ac0ed812f114601e207fc021017205d44ec89a5038e1b5c1b583b50602091c12a80fd004e01e40ed81d3251203fc86841d3891a074c86a41dba27a41f40e9c75d0625073e32681ca839b02e4067951c8397057430684fd0041071e05c952281fb071c0e5916101fa44020e5c103020242220e3d145253a03fc86d41bda23246dc07f90a080d306f422b8068837b4a8c22992a6812b025422b83e3250d025694984532511001e04a8006820f041c00341b9a63a001a094c129000d06a6ac78006834f0d0c00341118222001a095c12b000d06960de80068347071c00341a1946e001a035c06b000d067e5bd8006833b0cec003419b8a26001a0c8c335000d06361858006830f4c7c0034177986e001a0bac90f000d02f605e800682df06e4003416d9176001a010c021000d05aea8a800682d3272400341639092001a0acc94f000d0516926800682874ccc003414190fe001a09ec235000d04bea4e800682471fbc003411da096001a08dc959000d042e53d800681c3562400340cf8fba001a061d38b000d02e62d880068167164400340b18b66001a056c1a7000d028e0d08006813b1354003408d8b9a001a045c5cb000d02162e480068107165400340758b26001a034c3e325410196239800680b718cc1d640599532001a02ac10f00c6075414f804781662b8201cc047010a4a1a012c3e90d5d0016012800500725102012c1ed03fe0092023c085012e434a01cc1ef03fa4302014c6490c8622540db88f713c1004e0bb81ef0969001e0ac80070026016a003c00700aa0772009c0290b4e02b4009804702c602741b1826900b2064401c80a30dbe1e748c5812f0cca2c9202cc047007200a400980a3003a01640b183650b4e07749e5949f06be068c097853904963d3a02cc013008e00e41ed802901460c14032805b02ea02b4a56813d06fa020c66f93b12001011e0cf80128073004c01c819f02c500e609e8039008e1444003802900d251ec97b88050fd201642d34069800e26a413280650efa016a032c0290b4d011e3358039005214442d38013008e0f7c003820904d61fdc02ccf5500b5011e1e980070ef21db40b5802906c60934a3d80590456255c97b40398366011c05280130146061c02a80eb0cd60d8c29c813d06ba187c1cb803900fe51848b740478026028c04e8047030e03ac33580291eee225c0d9808b027a11ec8cd919908ea115a023c1b3030e03ac009809d014601540238f770cd600a4045813d06ba187c0ad86790d0a46548878d6301c21d840da858280ab0154009404786c6073c052818701d619ac00980a3027a068c1ae861f232a001429c839703fa00e6811854f0eed00a6014801386c600e405c806901860b6c00980070ef205a46a087ab0162441c28885c50e22213201cc0750072011c03482750bd1011e03a80b902da00e4023868d00d2030c1b5811b0b8e1c342f480070dbe271c82b85110cb606a40b79107019e07ac1f5811d29c618dc8b39269281a26ac32340478a72001c30b80af00ca021c24e810a807301a42f4816d0072011c264879d12ba18ea03ac16d0a7201a406180750352004c003854712ca02c203ac16d017201a401c8407011a142c00282af0352004c1064069831a048c003807500d1048e00986f480eb00e4376807506c600e400380270f820e7c1f988510fd2048c0cd83b10a721be48028609022e1424212873a824700744d486ff004e001c1cf807506c61f041f9884f10060d947ba816280eb048c1e483c7078a01d43e593cb0cd9048e3d880130f5904760a19060821741d431040ed998a52d431040e5a52244f4946878d06310356586807a8143344c6ad92cf17a501e620988cb1cf100be0728140803f007c05084db00f200bc26c892d02161ee428781230fd900be05085b10fba279c30888ba803f053c28787b9014201e4076801f02ca2854296874502be03540d385b1114e27643ee8531005e047420786dc823b053c0b28a1501421ee425587611d0a0d3408e40ed8366004c0d480ed0247027411784de803f007c03c81a701421ee4091934d09aa1b1c36088c7080a4ccc04a81788247007c03c85cb034e16c445380a10f72053c1c884650f06048c12a93450fba05cc51b852d0ade1aec36386c103b210142218651021d007e03c81a70b6206840d988a701421ee40a7814502c253f42328783265203ac3ee82552a86031c00f861d0d8e1b040ce88c52226025c83b419d94a228e4265401f803e53c20a2c00d034e06cc453807901421ee40a7839102ce24e426a86c70d82031c12793330d8e0954087802a82271d741034079829e044c0a285b100420d0c2e688db0b2601e20a2c11300260672089c8a7014227643dc814f07b20d740d3811309b6) (ReplayFast.packedGroup 6 0x110407993410c9619340518169004a02b407e812f01aa03ac2b0811307a23b54093848b00c6009c04d80bf231207dc8494127843e009c064926703ea4392089c12f0d7a0abc7c089c281fb008c326816901eb02b40f140f3804602b43268169114e078a064c0c906a60d1c5af40c996de0d2c5a840ab8c96008c056864d00ca019c05180250366119c218827f01fa00340248875029e4d040b4870925e2288c8658113015606f407c80f5211102ae03189f5131a123c8a8406180c201b6056806d0066028c653406d806601b43c580a303b501b6019801d014601b2019c1b3015a00cc0a58c18806702b409b80ab036603cc06180cb015a12740d282dd093a030c084801d00663a145218d250fee1ff43fd8803104e20d47ba8e25024e0d640648de6824f030c692801d1d0a191408c8de724a206ec1a8912a823304640dc4033834a1634061801d0b5e1e2c80287a50fee354440180a71a6a04e46dd813507f6381c2328a47006503ce05680ab01e604dc326849c81e71e2c0f140ab815605ea066c7a516d101b63d08ccc808702b4200816502be1c8c2de818d05ba033c2b480bd0086056c212875502ee1bac047806d019a074419c8643112a05bc0e0802701a726345b440cd82be02f43b18176812f1374367817680c33b9424e8b9880a309bc154828f07822962027c2991671013617e82ff076a47b200bc0831421002e026845b009a005c005846325810136005801721ee115c87f400b802e049c00b8097001601348f4809d11421b1c069824f039e34f2026d1e90099002e8f48097002e002c026c45b22b9002e0058611009e18c411f8085009a025c00b87630ece1d4c22d91db25524b2416981b323d2027436388a1118e093c028404f812e116c00b80f3009e018406680b3023a0e8c28c9209001627e4938815d03ee4aa2079c09708b6005c03080cd016604741d18519241249040f881fd24e222c495440cd8c2202742144097813a025c00b81270c2243dc46384fd0166018408e851507450146462936500a1025e00b90e5014602b409391e9210e027445086a10d8e42f497890d7049e42741f880f304462c4a026c04d0811005e3198303019a005c09f8159033a1b1c04b908701e6435a0ced34b033a06cc063419d819a02740ac416f8d7a01bc02f82ae802f033400b808b02b30f8c0b74017833a03340f486bb00c605fc00b80cd2af2136c28e806102b22e8404b878d2209005e06681ed00c605fc319934b002e55e405c91c90822002c2958579090607ac3b18503171d07b604b8f7083d7179432741e981aa55e20cec18d2af105be04b90fe819b05bc06681eb001655e49a5800d2a7e067424f806482df033404e816f03d103360f581e900164fec08a80cc82df118c95d40cd88c64aec36380cd2515045648480b9022a05bc007800d268a15c42f1842909f605b20f5d0590c2217da0f4d0ed0c2218cc0f581e9085907ae03a86111ee2002cabc934b01720034217819d093e023208ac1151191078e20784271d0d078637f808307450776059807505d1053615d8158825b0534229812c82931e940a48d51140231020edcccb0f4a333a0eac1d50a2a145c90241d5880648020e9d0e90a2a43ca0e7c1d50366228a0d0c1ad0916123c0d09154839b39cc1a38353069a38f47708df70672035c3b191d28397061c07741a780ea12dc2b4808c8343115c28b9202830f033c0958569030e067e0d9921c82a302f40af819e81df03bc0a8414d825a025c87c40a9815a0b7202cc63101521b1c05e805905ba05340d08031258e116c0ad91028343053405486310d8e02f402c82dd0c861b0c24a83e308ae118c95c90fd118613dc0ad80cf20d200b40d980a3243a0aa4166414d815218c436380bd00b218bc0ac86430c6a053416e816502b60ce40e888d502e70d4c1a38e4e829b02a431886c7017a016416e862f02b2190c24a8515029a43e43c68f1a829b118c961878d010e2eb2037c035036e2b72033c15b00ce01bc0d4840080df010c0378469011d03fe2b0808c80cf225c0ad80670342157c05c84770119019e0ad81a109c215bc2af852d02be01040b281b3014602b405c801f040618c404680cf0d8e1aec1c092f5051203fc324805f23da2c34009806681ff06842af80b90a5a023431887510c9e00543078a51198a3274a86959e81ab02e404640cda1da07d4937402f81fa18cc327802f02ca057c0a3402f803e00bc52280cd02ba0082066c14702aa0082017c60f0c2200bc00f80fd117e184c31980b9025e028c06a80e92ab61d7c99b82cd06061af406640d5817202342b2812f0c26183c308802502c25424a8593370d7a0b8406a40fd82e603f40a3815d034d03f60b98065004a02e40b480fd011a02f40d385610a4e05748c08695158622d207ec17301fe019407e814d032718c4327414d8172064a07ec169119e02e43228751047e05740ad814d08f203f40c9c0bd0a4d03f605c851f23020bfc13f80fd26b105ce0aa81a681ff053c0d340fd80ea05cc97d4025804a056c44b81a68083136c0cf4025804a010403281cc8083009407f80b90d86119c0678065017a0684293827f029a053c0208004804b03fc05680b90d86019405e80cf004a27ec326807b0252009c03180e907e22dac0bf81ae81d3064c1f1846321bd009601286c3015a))) (q (ReplayFast.packedGroup 6 0x5bc2b480be8043009401481650086007c8f280690c92190c0af8021012a07e402e840d23da0ed415e803504a62642014c025003a02b4010801f2af200a409180cf20d21b0c3468057021e2da414f955d00571e845904029804a007c056957901de028c05e8091118e1a8420488a1016605ac9b2817725e205142b686eb0ed21d8c0308875195e288c013c6490c8622a400e9067065a0a9c25380510515009600f9579004a059407780270162048c04680b3118d009e012816501de007c05682dd004e231c030804a804f009400f80ad05ba008408d80cf04aa41a4361816500ae009c07780a31eee0404978804b2a7d00960568024804f009c8ad845b2109009e23184572105009600f9579005203bc0af8069004e18d40124027805203bc0ad8027003e0b7401583e303a900ae01380210052069c077815f02b601a400f82dd0c62193c30681a1039900a6a2180291142230ca1c863500b20012014c0210236048c0f14027804e510c013801f05ba50e4318863500b200c40ad83d0804f007c16e957901de01a40ad815f006218c4012c64f0c1e005c0a38509099a081c1a986dc8043008401e8025004e54fc0e58021007a007c04880c7011d009e010802711860542013c021004e007c091802b0052057c020402b804a12cc0e540298042056c0128027005602b400f80b3074600a40e0402b80b250e40704029803e02cc1d180250042028c817803d262e009c0b2833903a20b7401b80c8804300ac00f802501de077420c83a30052048c024953f0146184425280270096013c02d8041051a008402f85ef0c9d017e0db806f0c6a0164144405b8c2205540c98030809f048c0518611003e024404c8585276201c4018874b00e60e3406b80b701d5012e0b0815d0062010604b8a30805f18d4267402b803e009407781dd08320e8c0148123009254fc2528027012202b40f180c3125a1614062802b0c5e0164364402b83c61bbc06180ef0c22036c03781d90d7a015c23e802b16d207243d28295166d00ae08180fb08ae4262013c025003e0244056802b019e009c2b48cdf033e03bc20c80490c8654fc46680410d3a1bac0178439027a115c23190e1218e07bc85c40418c92190c0b7806f161a015a017c69d0dd610e409e8a228057031c2e98029907603ba013c0a3017a0094067812b0d1a02ec06080432a7e1d54025802b0d7a0624013828101d61f140b08004804f009402180cf2a7e1d540258643024601d405e8027005e04940f385070ed20012013c01f004a015c06787550096007437f80bd015a024401480930f8a1a748478161004e034c1df82f103f6115c870402f8086015c3aa804b0c86028c00e80ad005e4b2c833850100822da40df87a1009d010604382a51d0e26b47d9402f80fa0574002402b8c92190c0678569014602f49df89df00be0aa4297830701d607940bb815500fa0492012c01f2af1008624a82cc803f02e406780250156231c00f8065004a02ac450802101721dcc4a186bb136a4cdc015925b022a0e0c1bc93c503520574764401f805602ac010801f005e02ac05c83bc805f18c4a44402b89b60094055840902ed0096033802f0d82009401080b90056022c0208a110f020ebc36886cf0a4d01060158025004202e4020860f2302266c38240418156008401786c10056002c0bc877b0eba3c62015c0ab005e06cc04e934d018e18cc36386c1004202b4051802b0372071404e934d018e1aec363805b237a0104633801503c5010604e806b002a1a4c10b804080d701e412a88a30083026c887402b805e02b405581b3269a47240128021003e00aa017c025004202ac00f81b300ce03bc9a591c9015a00bc015d4fd06d6059a012c041026202cc26d8503004202ac00f80b9077a26bc367863112861d22010c0ab031a00849b2801d031a02e432483bd135e05b2010c18d0156231c033802b0ece009436080ab0d8e02b435d86490c8606340108063017206cc00e89a902ba01ac1cc823300de017c0658b0d01c900ae01280ab0d8e02b40c6802100c600744d4801f005601ac86f845b254222fc76a406b82fe2dac5cf87a1174100ae055801f0042009436380ad00d61dac03d8077005501ee45f91c902ce0c6c002406b804a022c32486430156007c01086c7015a034c1878035119e028c35d86c1036626a43b1806b0ade15dc330812900f64d348e4805b001a059c1f68081000901ee01286c10156002c0568021003a00ac0bc83f1030901ae01a80b900de017c4498b0d0a3a00e2012c0ab0042007c05c80ad004a023403385610c86192403580e901a60c3c0b7807b00ef0fc45b4406b82ba14ca010c01d031a02ac00f802100ce02b40aa8027239200ac059936509b604744d78506805702e4a618649031a02ac01580bf0809008603380ab003e02b4013806b00560082035c0b9003a063405580b326ca4fe44d7806a8043008405680a302ce02e41cc81b3031a26a4055801f10b2192405f807b080a4d2c45f80c729fa01dc06a83ed00a503568158004817f190c36380ff02dd0086010802b8d820092010c0ab003e0da4013836701720e643b386430c920084119816f006a1aec7c09251005502ae32680ab02ba008c06a8561015a10fc01281a503c6071c05f864b022502fe01186c90c960e3a055c0b9019e008c03380ab08f2) (q (ReplayFast.packedGroup 6 0x2e000812f001e001405787890fee200c9258dba8013028c00487ab1995002605180ad194d00060058009000202b400680111ce6003c0098713000602b400281b30046007c057806d1d0e030c06591630eba291c8b04015900a1fa40568e87015a06cc0618a42802702b474440118ef2078a006c0ad0366000460c400b80161fec41a87fd104e00240008005015a078c061811b125a3f7469280a50db633846f3400b8012000405681b30016306400080050006008c0568f55074e1f540068e910fae033a006c001000602b401181630fae39fa005c0ad1d1202b40d9800b17a6030c286400b80160294310800d001e000c05680c30d120b44071400d815a3a1a005c003004602b408d879d02ea258469740098002001e0568e848003028c00180ad001e00140d98023003e03d406180b500120a94010800d000e0cfc0b0815d07e6215440e80010196337c9d88689125a410c7ee801b28ae09dc1b5932b005a1ed401880f904090006001800f000a03d406182a5036602d4051800900420034003833f07e621543f3815d0022008c0b1811b0016043400084e303223f1a006c1b3014a046c0834007800e000c07a801302b6003405180090042003c00280c3054a020c0d9801f002a032c344892d20863f7432583af06f60de400c86cf03a20cdc09c8016802b000c07a801302b6003400780090146008c08d84e30017332c0198f1a800f000c07a801302b6057c03f800d0146002401080ad001e001406182a50046058c2b481b3016a02f4041801f0f0e4d5c28281770196231421086ef000e002c0db801507c2077c199874701a204143f087e7100621547c5801707e500563a5817303a1004e0068003015a001407a80c3054a002401181630ad2028c0d9801f08f2192c3228013083e032c462801d02aa010400a800b01d6120200ec003001e06cc06180cb004611e426381670d860c840a1401381ea000c01186450232028c0048021000a030c15281630b4606cc009811b208602940c18089003900861e48aa0803b00640c78bc31922075c6624019816a201440187e9109e02841f9834d1c1e1f54600401381ea000c006802308f2191408c864b0012030c05180050366032c21892f110ea065409a80170792004a00bc34d1921004e00780f5018600240d98f73100a1fa40a489a2801b510c001802301ea058c2b480c3015a00140d9801f112e1914a29864b222e20f408c8019001a337c7bb81670d860abc09982c700dd004606180830006539c32281188013000c07a80c300221e9401181630ad2028c0d9801f00264bc49e4811b0632005c00483530c96002c2fa801d0eba1d648a88a4722a500760b2899301b604f200bc6450005004e00180f5018600443d2802302c615a4041801f0c96191400585f500261d2c523803f07c2050c1be86b50d860a2a009c0030046058c2b4864b0c8a002c00980158bea036c760837b0bd5004e00785371e1100463d280a3000a02b400f847d146603ac157875d0eb2467c52391a0801f007c0544005800a2e5c00780030f5619345ca400f815a2da2005c1b100dd001e1578b0d098d001600180ad0046042c0ab80cd1731000e010801f0d82078424a80070042027400186a1001e231c051800d01ce1b1c360951b114247a4127801111861024308801f2af202445ca89ff001602b400981530d3a0d84002880f004d004e0b387670381002e36386bb015a00bc0058a831619002e34e8b0d07c209ea003c021013a000c350800f0146003407386c711421b048f4824f1186007cabc8091000e05f40874007800e03c48cc400788b6042483e4003892a00a400f80212af21b1c35d8091013a02b40518007002e03ac0018381025a00e406c825f002a0a941584003814600840148007002e03ac321801f2af21b1c360809d0006093c0228013001600e410a80dd00c6124c0e98767035d004e0cc824f02be05942068053076a0af2001c0ad161a00e40b2958b23da004c00140178c92190c00e80a3015a0084042801f2af21b1c35d86c101220274a1b8035002e0a2429a802502b605947e183e10315009601c821501ba0c6409d8024802f4bd4978800b00720854113801706320094087802a802f093c5d18938800f028c0568029003e0084abc86c70d761b04048809d1d0a00dc01a800725ea4bc401c8215024201540e18ab4800f008404e801f01221b0435d86c72af200a405180ad1d0a00dc01a812f051214d431a88c50c9e0854309860f002e0b640ad815f02ca068c28482ff000e070201bc0eb059a36ec0b8829d172900a600f80212af21b1c35d8091013a01fc09680390052031c05680a32762065c07b825f002b027406580c30d8e1aec360803515ea2ce415880150f4206fa01ac0df0196083c0e18c53145900a601086c7003e55e403f80390d761b0404280ad014600a40978015266e0664633402980fe0084363801f2af200e404f86c1023e00a4523817902861dec5cb40298042027403f86c7003e55e401c809f00c61aec09686c1023e00a42498b990f1a116c95c402980761e345cc4025864e018c0238b1280430094051802925ea0594021801f23ca01a40c3864902be056c00e80ad05ba008436186bd035a00d42fa814d00c200c42748763036a27dc266804d0ef60b4c74383471bc100d636186490c86) (ReplayFast.packedGroup 3 0x1864d0146000c01180010216001c666800700060004011810b0366310c0048007000202c40018023011a15ec08581230f16003c00280ad033616b497b80a7100a1fa480281ab1a79002600785ad000e000c0008023021604bc09180ad000a366400a92f6800f00040048007015a06cc60c800f000602c40a0812f01460014056800b015e14dc0768d908017000c05881410246003c05685371ce900263d581b318820e7c00780090b5a000c00080b1028204bc091800500163bac6d8877d25ee06046a2880510060cfc3f4884f0c12507c08b8dff076a1e6c7218d370221)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40300 : (runProg 6 (evenMask 217) (s40300,get4 s40300 0) p40300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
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
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h44 h64 h72 h76 h80 h103 h108 h116 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z6386,(R u1 Z4 1)⟩,⟨(R u20 Z1010 20),Z4490,Z7353,(R u20 Z1010 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5124,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z5625 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u20 Z147 20),Z3691,Z6721,(R u20 Z147 20)⟩,⟨Z1193,(R (R Z4632 u39 39) u103 103),Z7638,Z1193⟩,⟨(R u109 Z1917 109),Z5226,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R (R Z5726 u39 39) u103 103),Z2770,Z2770⟩⟩,⟨⟨Z369,(R Z4006 u72 72),Z6860,Z369⟩,⟨Z1358,(R (R (R Z4776 u39 39) u72 72) u103 103),Z1358,Z1358⟩,⟨Z2182,Z5429,Z2182,Z2182⟩,⟨Z2990,(R (R Z5817 u39 39) u103 103),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z711 80),Z4322,Z7086,(R u80 Z711 80)⟩,⟨(R u93 Z1488 93),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5526,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3205 u128 128),Z6046,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z6436,(R u65 Z29 65)⟩,⟨Z1101,(R (R Z4524 u39 39) u103 103),Z7501,Z1101⟩,⟨Z1752,Z5146,Z1752,Z1752⟩,⟨Z2575,Z5652,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z6745,(R u65 Z233 65)⟩,⟨(R u20 Z1213 20),Z4663,Z7688,(R u20 Z1213 20)⟩,⟨Z1953,Z5257,Z1953,Z1953⟩,⟨(R Z2809 u56 56),Z5751,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4046 u72 72),Z6918,(R Z483 u12 12)⟩,⟨Z1393,(R Z4811 u72 72),Z1393,Z1393⟩,⟨Z2232,Z5453,Z2232,Z2232⟩,⟨Z3023,Z5841,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4362,Z7116,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1505 29),(R Z4888 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z5544,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3268 64),Z6114,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z6498,(R u65 Z64 65)⟩,⟨Z1135,(R (R Z4558 u39 39) u103 103),Z7534,Z1135⟩,⟨Z1800,(R (R Z5169 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z5675,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3852,Z6806,Z292⟩,⟨(R u93 Z1293 93),Z4704,Z7771,(R u93 Z1293 93)⟩,⟨Z2030,Z5280,Z2030,Z2030⟩,⟨(R u120 (R u116 Z2878 116) 120),Z5771,(R u120 (R u116 Z2878 116) 120),(R u120 (R u116 Z2878 116) 120)⟩⟩,⟨⟨(R Z537 u12 12),Z4169,Z6974,(R Z537 u12 12)⟩,⟨Z1414,(R Z4828 u72 72),Z1414,Z1414⟩,⟨(R u44 Z2254 44),Z5475,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3043,Z5868,Z3043,Z3043⟩⟩,⟨⟨Z908,Z4398,Z7180,Z908⟩,⟨Z1552,Z5068,Z1552,Z1552⟩,⟨(R u64 (R u44 Z2441 44) 64),Z5566,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3325,Z6170,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,Z6582,(R u1 Z101 1)⟩,⟨Z1160,Z4602,Z7576,Z1160⟩,⟨(R u44 Z1833 44),Z5192,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2726 113),Z5701,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,Z3881,Z6830,Z340⟩,⟨Z1335,(R Z4757 u72 72),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z5302,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2962,(R (R Z5793 u39 39) u103 103),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4223 u39 39) u103 103),Z7013,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u76 Z1449 76),(R Z4847 u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2315 109),Z5494,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z5986,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨Z981,Z4442,Z7307,Z981⟩,⟨(R u93 Z1590 93),Z5104,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z5596,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,Z6262,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3464,Z6402,(R u1 Z16 1)⟩,⟨(R u29 Z1044 29),Z4502,Z7365,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5130 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z5630 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3725,Z6728,(R Z163 u12 12)⟩,⟨Z1197,(R (R Z4642 u39 39) u103 103),Z7644,Z1197⟩,⟨Z1930,Z5233,Z1930,Z1930⟩,⟨(R u120 Z2774 120),(R (R Z5731 u39 39) u103 103),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4018 u39 39) u72 72) u103 103),Z6885,(R Z377 u16 16)⟩,⟨Z1368,(R Z4782 u72 72),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z5434,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2995,(R (R Z5822 u39 39) u103 103),Z2995,Z2995⟩⟩,⟨⟨Z742,Z4336,Z7095,Z742⟩,⟨(R u93 Z1492 93),(R Z4873 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z5531,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,Z6054,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3533,Z6454,Z35⟩,⟨Z1114,Z4531,Z7507,Z1114⟩,⟨Z1759,Z5151,Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z5658,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z250,Z3813,Z6767,Z250⟩,⟨(R u120 Z1231 120),Z4671,Z7700,(R u120 Z1231 120)⟩,⟨Z1962,Z5261,Z1962,Z1962⟩,⟨(R u120 Z2818 120),Z5755,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4132,Z6947,(R u76 Z497 76)⟩,⟨Z1400,(R Z4815 u72 72),Z1400,Z1400⟩,⟨(R Z2237 u108 108),Z5458,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3028,Z5846,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4367,Z7125,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1509 29),(R Z4897 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z5550,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3276 64),Z6120,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z6518,(R u65 Z68 65)⟩,⟨Z1141,Z4563,Z7541,Z1141⟩,⟨(R Z1814 u103 103),Z5173,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u116 Z2665 116) 120),(R (R Z5680 u39 39) u103 103),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3856,Z6810,(R Z296 u72 72)⟩,⟨Z1310,Z4723,Z7788,Z1310⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5287 u39 39) u103 103),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R u120 Z2890 120) u128 128),Z5776,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u76 Z544 76),Z4182,Z6982,(R u76 Z544 76)⟩,⟨Z1420,(R Z4833 u72 72),Z1420,Z1420⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5480,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3047,Z5958,Z3047,Z3047⟩⟩,⟨⟨(R Z931 u84 84),Z4412,Z7205,(R Z931 u84 84)⟩,⟨(R u29 Z1556 29),Z5088,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2470 80),Z5572,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3337,Z6198,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z6622,(R u65 Z115 65)⟩,⟨Z1171,Z4614,Z7585,Z1171⟩,⟨Z1848,Z5212,Z1848,Z1848⟩,⟨Z2743,(R (R Z5709 u39 39) u103 103),Z2743,Z2743⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3889,Z6839,(R (R Z349 u72 72) u103 103)⟩,⟨Z1344,(R Z4761 u72 72),Z1344,Z1344⟩,⟨(R u44 Z2138 44),Z5310,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2973,Z5797,Z2973,Z2973⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4231,Z7041,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u76 Z1458 76),(R (R (R Z4851 u39 39) u72 72) u103 103),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2319 109),Z5500,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u116 Z3093 116),Z5996,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z986 u84 84),Z4458,Z7311,(R Z986 u84 84)⟩,⟨(R u93 Z1594 93),Z5109,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5601,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,Z6354,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z6408,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4510,Z7395,(R u93 Z1076 93)⟩,⟨Z1712,Z5136,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2551 113) 116),Z5637,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z194,Z3732,Z6735,Z194⟩,⟨Z1201,(R (R Z4647 u39 39) u103 103),Z7650,Z1201⟩,⟨Z1941,Z5244,Z1941,Z1941⟩,⟨Z2778,Z5736,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),(R Z4023 u72 72),Z6890,(R u1 Z408 1)⟩,⟨Z1380,(R Z4801 u72 72),Z1380,Z1380⟩,⟨(R u44 Z2193 44),Z5438,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2999,(R (R Z5827 u39 39) u103 103),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4342,Z7102,(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z5535,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3256,Z6066,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z6464,(R u1 Z39 1)⟩,⟨Z1119,Z4544,Z7512,Z1119⟩,⟨Z1763,Z5158,Z1763,Z1763⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z5664 u39 39) u103 103),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z263,Z3821,Z6793,Z263⟩,⟨Z1254,Z4684,Z7733,Z1254⟩,⟨Z1968,Z5267,Z1968,Z1968⟩,⟨Z2831,Z5760,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z501 76),Z4146,Z6951,(R u76 Z501 76)⟩,⟨Z1406,(R Z4819 u72 72),Z1406,Z1406⟩,⟨Z2241,Z5463,Z2241,Z2241⟩,⟨Z3032,Z5854,Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4378,Z7135,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),Z5058,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z5556,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6128,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z6536,Z87⟩,⟨Z1145,Z4587,Z7559,Z1145⟩,⟨Z1819,Z5178,Z1819,Z1819⟩,⟨Z2681,(R (R Z5685 u39 39) u103 103),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3868,Z6819,Z300⟩,⟨Z1322,Z4728,Z7844,Z1322⟩,⟨Z2067,Z5292,Z2067,Z2067⟩,⟨(R u113 Z2927 113),Z5781,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4194,Z6989,Z557⟩,⟨(R u20 Z1428 20),(R Z4838 u72 72),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2297 45),(R (R Z5485 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,Z5974,Z3051,Z3051⟩⟩,⟨⟨Z936,Z4418,Z7227,Z936⟩,⟨(R u29 Z1566 29),Z5093,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2491 49),Z5578,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3355,Z6244,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,Z6684,(R u65 Z125 65)⟩,⟨Z1179,Z4620,Z7600,Z1179⟩,⟨(R u116 Z1856 116),Z5216,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2755 u56 56),Z5715,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z354,(R Z3990 u72 72),Z6845,Z354⟩,⟨Z1350,(R Z4767 u72 72),Z1350,Z1350⟩,⟨(R u44 Z2152 44),Z5420,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2979,Z5804,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4246,Z7056,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),(R Z4857 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z5507,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6012,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z992 20),Z4466,Z7330,(R u20 Z992 20)⟩,⟨(R u64 Z1624 64),Z5114,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2513 113),(R (R Z5609 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,Z6365,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z6418,(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),Z4518,Z7492,(R u93 Z1088 93)⟩,⟨Z1735,(R (R Z5140 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z5645,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,Z6739,(R u65 Z221 65)⟩,⟨(R u20 Z1206 20),Z4652,Z7657,(R u20 Z1206 20)⟩,⟨Z1947,Z5252,Z1947,Z1947⟩,⟨Z2787,Z5744,Z2787,Z2787⟩⟩,⟨⟨Z466,(R Z4039 u72 72),Z6898,Z466⟩,⟨Z1386,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1386,Z1386⟩,⟨(R u44 Z2199 44),Z5445,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3018,(R (R Z5835 u39 39) u103 103),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4352,Z7109,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z5540,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3261 u128 128),Z6087,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z6482,(R u1 Z44 1)⟩,⟨Z1127,Z4550,Z7520,Z1127⟩,⟨(R Z1788 u39 39),Z5163,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),Z5670,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z3830,Z6797,Z281⟩,⟨(R u93 Z1281 93),Z4690,Z7739,(R u93 Z1281 93)⟩,⟨Z1973,Z5272,Z1973,Z1973⟩,⟨(R u120 Z2870 120),(R (R Z5766 u39 39) u103 103),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z531,Z4156,Z6963,Z531⟩,⟨Z1410,(R Z4824 u72 72),Z1410,Z1410⟩,⟨(R u44 Z2247 44),Z5468,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3037,Z5861,Z3037,Z3037⟩⟩,⟨⟨Z883,(R (R Z4391 u39 39) u103 103),Z7150,Z883⟩,⟨(R u93 Z1533 93),Z5064,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,Z6140,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z6552,(R u1 Z91 1)⟩,⟨Z1149,(R (R Z4592 u39 39) u103 103),Z7569,Z1149⟩,⟨Z1825,Z5185,Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z5693,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z317,Z3877,Z6825,Z317⟩,⟨Z1328,Z4732,Z1328,Z1328⟩,⟨(R (R Z2078 u72 72) u103 103),Z5297,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2942,Z5788,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z594 76),Z4210,Z6999,(R u76 Z594 76)⟩,⟨(R u76 Z1442 76),(R Z4842 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2304 45),Z5489,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z5981,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u20 Z945 20),Z4427,Z7257,(R u20 Z945 20)⟩,⟨(R u93 Z1580 93),Z5097,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z5585,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3382,Z6252,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z6717,(R u65 Z129 65)⟩,⟨Z1186,(R (R Z4627 u39 39) u103 103),Z7630,Z1186⟩,⟨(R Z1866 u108 108),Z5221,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2763 120),Z5722,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z360,(R Z3996 u72 72),Z6852,Z360⟩,⟨Z1354,(R Z4772 u72 72),Z1354,Z1354⟩,⟨Z2171,Z5424,Z2171,Z2171⟩,⟨Z2986,Z5810,Z2986,Z2986⟩⟩,⟨⟨(R Z694 u16 16),Z4252,Z7082,(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),(R Z4861 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R (R Z5513 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z6030,Z3158,Z3158⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4482 u39 39) u103 103),Z7341,(R u20 Z1000 20)⟩,⟨(R u80 Z1644 80),(R (R Z5119 u39 39) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2518 113),Z5618,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,Z6370,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z6388,(R u1 Z5 1)⟩,⟨(R (R u20 Z1012 20) u52 52),Z4492,Z7354,(R (R u20 Z1012 20) u52 52)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5125,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z5626 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u20 Z153 20),Z3696,Z6722,(R u20 Z153 20)⟩,⟨Z1194,(R (R Z4638 u39 39) u103 103),Z7640,Z1194⟩,⟨(R Z1920 u103 103),(R (R Z5227 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2771 120),(R (R Z5727 u39 39) u103 103),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z372,(R Z4014 u72 72),Z6861,Z372⟩,⟨Z1359,(R Z4777 u72 72),Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z5430,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2991,(R (R Z5818 u39 39) u103 103),Z2991,Z2991⟩⟩,⟨⟨Z714,Z4326,Z7087,Z714⟩,⟨(R u93 Z1489 93),(R Z4869 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z5527,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3206 u128 128),Z6048,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,Z6438,(R u65 Z30 65)⟩,⟨Z1107,Z4526,Z7502,Z1107⟩,⟨Z1753,Z5147,Z1753,Z1753⟩,⟨(R u49 Z2586 49),Z5654,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,Z3773,Z6752,Z244⟩,⟨Z1215,Z4666,Z7689,Z1215⟩,⟨Z1956,Z5258,Z1956,Z1956⟩,⟨(R (R Z2810 u39 39) u56 56),Z5752,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4047 u72 72),Z6920,(R u76 Z488 76)⟩,⟨Z1394,(R Z4812 u72 72),Z1394,Z1394⟩,⟨Z2233,Z5455,Z2233,Z2233⟩,⟨Z3024,Z5842,Z3024,Z3024⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4363,Z7118,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1506 29),(R Z4891 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z5545,Z2382,Z2382⟩,⟨(R u64 Z3270 64),Z6116,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z6502,(R u65 Z65 65)⟩,⟨Z1137,(R (R Z4559 u39 39) u103 103),Z7535,Z1137⟩,⟨Z1811,(R (R Z5170 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u120 (R u116 Z2659 116) 120),Z5677,(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩⟩,⟨⟨Z293,Z3853,Z6807,Z293⟩,⟨Z1304,Z4706,Z7772,Z1304⟩,⟨Z2043,Z5282,Z2043,Z2043⟩,⟨(R u120 (R u116 Z2879 116) 120),Z5772,(R u120 (R u116 Z2879 116) 120),(R u120 (R u116 Z2879 116) 120)⟩⟩,⟨⟨(R u76 Z539 76),Z4170,Z6977,(R u76 Z539 76)⟩,⟨(R u20 Z1415 20),(R Z4829 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2256 44),Z5476,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3044,Z5872,Z3044,Z3044⟩⟩,⟨⟨Z926,Z4402,Z7202,Z926⟩,⟨Z1553,Z5070,Z1553,Z1553⟩,⟨(R u44 Z2446 44),Z5567,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3326,Z6182,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,Z6596,(R u1 Z102 1)⟩,⟨Z1167,Z4604,Z7578,Z1167⟩,⟨(R u44 Z1836 44),Z5208,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2731,Z5705,Z2731,Z2731⟩⟩,⟨⟨Z343,Z3882,Z6831,Z343⟩,⟨Z1337,(R Z4758 u72 72),Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z5304,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R (R Z5794 u39 39) u103 103),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4224 u39 39) u103 103),Z7014,(R u76 Z605 76)⟩,⟨(R u76 Z1451 76),(R Z4848 u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2316 109),Z5496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u116 Z3080 116),Z5990,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z983 u84 84),Z4443,Z7308,(R Z983 u84 84)⟩,⟨(R u93 Z1591 93),Z5106,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z5598,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,Z6274,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z6403,(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z4504,Z7367,(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5132,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z5631 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3726,Z6731,(R u76 Z176 76)⟩,⟨Z1198,(R (R Z4643 u39 39) u103 103),Z7647,Z1198⟩,⟨Z1936,Z5234,Z1936,Z1936⟩,⟨(R u120 Z2775 120),Z5732,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4019 u39 39) u72 72) u103 103),Z6887,(R Z378 u16 16)⟩,⟨Z1369,(R Z4783 u72 72),Z1369,Z1369⟩,⟨Z2187,(R (R Z5435 u39 39) u103 103),Z2187,Z2187⟩,⟨Z2996,(R (R Z5823 u39 39) u103 103),Z2996,Z2996⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4338 u39 39) u103 103),Z7096,(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),(R Z4874 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z5532,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z6058,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,Z6458,(R u1 Z36 1)⟩,⟨Z1116,Z4534,Z7508,Z1116⟩,⟨Z1760,Z5155,Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z5660,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z259,Z3816,Z6769,Z259⟩,⟨(R u120 Z1236 120),Z4676,Z7702,(R u120 Z1236 120)⟩,⟨Z1963,Z5263,Z1963,Z1963⟩,⟨(R u120 Z2820 120),Z5756,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4134,Z6948,(R u76 Z498 76)⟩,⟨Z1401,(R Z4816 u72 72),Z1401,Z1401⟩,⟨(R Z2238 u108 108),Z5459,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3029,Z5850,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4368,Z7126,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R Z4901 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),(R (R Z5551 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3277 64),Z6122,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z6520,(R u65 Z69 65)⟩,⟨Z1142,Z4567,Z7542,Z1142⟩,⟨Z1815,Z5175,Z1815,Z1815⟩,⟨(R u120 (R u116 Z2666 116) 120),(R (R Z5681 u39 39) u103 103),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3857,Z6813,(R Z297 u72 72)⟩,⟨Z1315,Z4724,Z7789,Z1315⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5289 u39 39) u103 103),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2893,Z5777,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z545 76),Z4184,Z6983,(R u76 Z545 76)⟩,⟨(R u20 Z1422 20),(R Z4835 u72 72),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5481 u39 39) u103 103),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3048,Z5960,Z3048,Z3048⟩⟩,⟨⟨(R Z932 u84 84),Z4414,Z7206,(R Z932 u84 84)⟩,⟨(R u29 Z1557 29),Z5090,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2476 80),Z5574,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3351,Z6214,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,Z6674,(R u65 Z116 65)⟩,⟨Z1172,Z4616,Z7586,Z1172⟩,⟨(R u116 Z1850 116),Z5213,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2752,Z5710,Z2752,Z2752⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z3978 u72 72),Z6840,(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,(R Z4763 u72 72),Z1347,Z1347⟩,⟨Z2145,Z5311,Z2145,Z2145⟩,⟨Z2975,Z5799,Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4234,Z7042,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1461 u84 84),(R Z4852 u72 72),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2320 109),Z5501,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z5998,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z988,Z4459,Z7312,Z988⟩,⟨(R u93 Z1595 93),Z5110,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),Z5603,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3412,Z6356,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z6410,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4514,Z7489,(R u93 Z1077 93)⟩,⟨Z1723,Z5137,Z1723,Z1723⟩,⟨(R u116 (R u113 Z2552 113) 116),Z5638,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z6736,(R u1 Z195 1)⟩,⟨(R u20 Z1202 20),(R (R Z4648 u39 39) u103 103),Z7652,(R u20 Z1202 20)⟩,⟨Z1943,Z5245,Z1943,Z1943⟩,⟨Z2779,Z5738,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R Z4026 u72 72),Z6891,(R u65 Z434 65)⟩,⟨Z1381,(R Z4802 u72 72),Z1381,Z1381⟩,⟨(R u44 Z2196 44),Z5440,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3005,(R (R Z5829 u39 39) u103 103),Z3005,Z3005⟩⟩,⟨⟨(R u80 Z755 80),Z4343,Z7105,(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z5536,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3258 u128 128),Z6070,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,Z6474,(R u1 Z40 1)⟩,⟨Z1121,Z4546,Z7513,Z1121⟩,⟨Z1765,Z5159,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2604 113) 116),Z5666,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z267,Z3823,Z6794,Z267⟩,⟨(R u29 Z1255 29),Z4686,Z7736,(R u29 Z1255 29)⟩,⟨Z1969,Z5268,Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R (R Z5762 u39 39) u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z510,Z4150,Z6956,Z510⟩,⟨Z1407,(R Z4820 u72 72),Z1407,Z1407⟩,⟨(R u44 Z2243 44),Z5464,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3033,Z5855,Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4386,Z7137,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),Z5059,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z5558,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z6130,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z6538,Z88⟩,⟨Z1146,(R (R Z4589 u39 39) u103 103),Z7564,Z1146⟩,⟨(R u44 Z1820 44),Z5180,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2682 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z302,Z3874,Z6820,Z302⟩,⟨Z1323,Z4729,Z7846,Z1323⟩,⟨(R u120 Z2068 120),Z5293,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2928 113),Z5782,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,Z4198,Z6990,Z564⟩,⟨(R u20 Z1431 20),(R Z4839 u72 72),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2299 45),(R (R Z5486 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,Z5976,Z3052,Z3052⟩⟩,⟨⟨(R u20 Z941 20),Z4419,Z7229,(R u20 Z941 20)⟩,⟨(R u29 Z1567 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),Z5579,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z6246,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z6690,(R u65 Z126 65)⟩,⟨Z1180,(R (R Z4622 u39 39) u103 103),Z7609,Z1180⟩,⟨Z1857,Z5217,Z1857,Z1857⟩,⟨(R Z2757 u56 56),(R (R Z5717 u39 39) u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z356,(R Z3991 u72 72),Z6846,Z356⟩,⟨Z1351,(R Z4769 u72 72),Z1351,Z1351⟩,⟨Z2156,Z5421,Z2156,Z2156⟩,⟨Z2983,Z5806,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4247,Z7059,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),(R Z4858 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z5508,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6014,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z994 20),Z4467,Z7332,(R u20 Z994 20)⟩,⟨(R Z1627 u16 16),Z5116,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2514 113),Z5610,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,Z6366,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,Z6420,(R u65 Z26 65)⟩,⟨Z1091,Z4519,Z7493,Z1091⟩,⟨Z1736,Z5141,Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z5646,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,Z6740,(R u65 Z226 65)⟩,⟨(R u20 Z1207 20),Z4654,Z7658,(R u20 Z1207 20)⟩,⟨Z1949,Z5253,Z1949,Z1949⟩,⟨Z2802,Z5745,Z2802,Z2802⟩⟩,⟨⟨Z478,(R Z4042 u72 72),Z6903,Z478⟩,⟨Z1388,(R Z4806 u72 72),Z1388,Z1388⟩,⟨Z2209,(R (R Z5446 u39 39) u103 103),Z2209,Z2209⟩,⟨Z3020,(R (R Z5836 u39 39) u103 103),Z3020,Z3020⟩⟩,⟨⟨(R u80 Z806 80),Z4358,Z7110,(R u80 Z806 80)⟩,⟨(R u29 Z1502 29),(R Z4884 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z5541,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,Z6090,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z6486,(R u1 Z45 1)⟩,⟨Z1132,Z4551,Z7522,Z1132⟩,⟨Z1789,Z5164,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z5671,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z3843,Z6798,Z283⟩,⟨(R u93 Z1286 93),Z4692,Z7743,(R u93 Z1286 93)⟩,⟨Z1974,Z5275,Z1974,Z1974⟩,⟨(R u120 (R u116 Z2872 116) 120),(R (R Z5767 u39 39) u103 103),(R u120 (R u116 Z2872 116) 120),(R u120 (R u116 Z2872 116) 120)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4158 u39 39) u103 103),Z6971,(R Z533 u12 12)⟩,⟨Z1411,(R Z4825 u72 72),Z1411,Z1411⟩,⟨(R u44 Z2248 44),Z5472,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3038,Z5862,Z3038,Z3038⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4392 u39 39) u103 103),Z7165,(R u20 Z894 20)⟩,⟨(R u93 Z1534 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),(R (R Z5563 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,Z6150,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z6554,(R u1 Z92 1)⟩,⟨Z1154,Z4594,Z7570,Z1154⟩,⟨(R u44 Z1827 44),Z5186,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2713 113),Z5695,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z321,Z3878,Z6826,Z321⟩,⟨Z1329,(R Z4751 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z5298,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R (R Z5789 u39 39) u103 103),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4211,Z7001,(R u80 (R u76 Z596 76) 80)⟩,⟨Z1443,(R Z4843 u72 72),Z1443,Z1443⟩,⟨(R u45 Z2312 45),Z5491,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3062 44),Z5982,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z962,Z4434,Z7260,Z962⟩,⟨(R u93 Z1581 93),Z5099,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2498 49),Z5586,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3384,Z6254,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,Z6718,(R u65 Z130 65)⟩,⟨Z1187,(R (R Z4628 u39 39) u103 103),Z7633,Z1187⟩,⟨(R Z1894 u39 39),Z5223,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2764 120),Z5723,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z363,(R Z3998 u72 72),Z6853,Z363⟩,⟨Z1355,(R Z4773 u72 72),Z1355,Z1355⟩,⟨Z2179,Z5425,Z2179,Z2179⟩,⟨Z2987,Z5814,Z2987,Z2987⟩⟩,⟨⟨(R Z695 u16 16),Z4314,Z7083,(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),(R Z4862 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z5516,Z2329,Z2329⟩,⟨(R u64 Z3169 64),Z6031,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4483 u39 39) u103 103),Z7344,(R u20 Z1001 20)⟩,⟨(R u80 Z1646 80),Z5120,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2519 113),Z5619,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,Z6372,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z6394,(R u1 Z9 1)⟩,⟨(R (R u20 Z1014 20) u52 52),Z4494,Z7360,(R (R u20 Z1014 20) u52 52)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5126,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5627 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z154,Z3707,Z6723,Z154⟩,⟨Z1195,(R (R Z4639 u39 39) u103 103),Z7641,Z1195⟩,⟨Z1924,Z5229,Z1924,Z1924⟩,⟨(R u120 Z2772 120),(R (R Z5729 u39 39) u103 103),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4015 u72 72),Z6874,(R Z374 u16 16)⟩,⟨Z1360,(R Z4779 u72 72),Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z5432,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2993,(R (R Z5820 u39 39) u103 103),Z2993,Z2993⟩⟩,⟨⟨Z722,Z4327,Z7091,Z722⟩,⟨(R u93 Z1490 93),(R Z4870 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z5529,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3207 u128 128),Z6050,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,Z6444,(R u65 Z31 65)⟩,⟨Z1108,Z4527,Z7503,Z1108⟩,⟨Z1755,Z5148,Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R (R Z5655 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3810,Z6754,Z247⟩,⟨(R u20 Z1218 20),Z4667,Z7694,(R u20 Z1218 20)⟩,⟨Z1957,Z5259,Z1957,Z1957⟩,⟨(R u120 Z2815 120),(R (R Z5753 u39 39) u103 103),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4122,Z6924,(R u76 Z489 76)⟩,⟨Z1395,(R Z4813 u72 72),Z1395,Z1395⟩,⟨Z2235,(R (R Z5456 u39 39) u103 103),Z2235,Z2235⟩,⟨Z3025,Z5844,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4364,Z7119,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1507 29),(R Z4895 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z5546,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3271 64),Z6118,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z6504,(R u65 Z66 65)⟩,⟨Z1138,(R (R Z4560 u39 39) u103 103),Z7536,Z1138⟩,⟨(R Z1812 u103 103),(R (R Z5171 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 (R u116 Z2660 116) 120),Z5678,(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3854,Z6808,(R Z294 u72 72)⟩,⟨Z1307,Z4708,Z7773,Z1307⟩,⟨Z2045,(R (R Z5285 u39 39) u103 103),Z2045,Z2045⟩,⟨(R u120 Z2882 120),Z5773,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4178,Z6979,(R u76 Z542 76)⟩,⟨Z1417,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1417,Z1417⟩,⟨(R u44 Z2259 44),Z5478,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3045,Z5954,Z3045,Z3045⟩⟩,⟨⟨Z927,Z4404,Z7203,Z927⟩,⟨(R u29 Z1554 29),Z5071,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5569,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3327,Z6186,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,Z6610,(R u1 Z103 1)⟩,⟨Z1169,Z4610,Z7580,Z1169⟩,⟨Z1845,Z5209,Z1845,Z1845⟩,⟨Z2734,Z5706,Z2734,Z2734⟩⟩,⟨⟨(R Z347 u72 72),Z3886,Z6834,(R Z347 u72 72)⟩,⟨Z1341,(R Z4759 u72 72),Z1341,Z1341⟩,⟨Z2133,Z5305,Z2133,Z2133⟩,⟨Z2967,(R (R Z5795 u39 39) u103 103),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4226,Z7029,(R u80 (R u76 Z608 76) 80)⟩,⟨Z1452,(R Z4849 u72 72),Z1452,Z1452⟩,⟨(R u109 Z2317 109),Z5497,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3082,Z5992,Z3082,Z3082⟩⟩,⟨⟨(R Z984 u84 84),Z4444,Z7309,(R Z984 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z5599,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,Z6350,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z6404,(R u65 Z19 65)⟩,⟨Z1065,Z4506,Z7375,Z1065⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5133,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z5633,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u76 Z182 76),Z3727,Z6732,(R u76 Z182 76)⟩,⟨Z1199,(R (R Z4644 u39 39) u103 103),Z7648,Z1199⟩,⟨Z1937,(R (R Z5239 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u120 Z2776 120),Z5733,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4020 u39 39) u72 72) u103 103),Z6888,(R Z379 u16 16)⟩,⟨Z1370,(R Z4799 u72 72),Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z5436,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,(R (R Z5825 u39 39) u103 103),Z2997,Z2997⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4339 u39 39) u103 103),Z7098,(R Z746 u16 16)⟩,⟨(R u93 Z1494 93),(R Z4875 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z5533,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3216 64),Z6060,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,Z6460,(R u1 Z37 1)⟩,⟨Z1117,Z4542,Z7509,Z1117⟩,⟨Z1761,Z5156,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z5661,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z3818,Z6771,Z261⟩,⟨(R u120 Z1242 120),Z4682,Z7703,(R u120 Z1242 120)⟩,⟨Z1966,Z5265,Z1966,Z1966⟩,⟨(R u120 Z2822 120),Z5758,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4138,Z6949,(R u76 Z499 76)⟩,⟨Z1403,(R Z4817 u72 72),Z1403,Z1403⟩,⟨(R Z2239 u108 108),Z5461,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3030,Z5851,Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4370,Z7128,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R Z4902 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z5552,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3280 64),Z6124,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z6534,(R u65 Z70 65)⟩,⟨Z1143,Z4579,Z7543,Z1143⟩,⟨(R Z1817 u103 103),Z5176,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u116 Z2671 116) 120),(R (R Z5682 u39 39) u103 103),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩⟩,⟨⟨Z298,Z3861,Z6815,Z298⟩,⟨Z1316,Z4726,Z7794,Z1316⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5290 u39 39) u103 103),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u49 Z2895 49),Z5778,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z547 76),Z4186,Z6984,(R u76 Z547 76)⟩,⟨(R u20 Z1424 20),(R Z4836 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5482 u39 39) u103 103),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3049,Z5962,Z3049,Z3049⟩⟩,⟨⟨(R Z933 u84 84),Z4415,Z7207,(R Z933 u84 84)⟩,⟨(R u29 Z1564 29),Z5091,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5575,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3352,Z6238,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,Z6678,(R u65 Z117 65)⟩,⟨Z1173,Z4618,Z7588,Z1173⟩,⟨Z1851,(R (R Z5214 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2753,Z5712,Z2753,Z2753⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z3979 u72 72),Z6843,(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,(R Z4765 u72 72),Z1348,Z1348⟩,⟨(R u44 Z2150 44),Z5312,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2976,Z5801,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4242,Z7054,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),(R Z4854 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z5502,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6000,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u20 Z990 20),Z4462,Z7316,(R u20 Z990 20)⟩,⟨Z1604,Z5112,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z5605,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,Z6358,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,Z6414,(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4515,Z7490,(R u93 Z1082 93)⟩,⟨Z1733,Z5138,Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z5640,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,Z6737,(R u1 Z206 1)⟩,⟨Z1203,Z4650,Z7655,Z1203⟩,⟨Z1945,Z5247,Z1945,Z1945⟩,⟨Z2780,Z5740,Z2780,Z2780⟩⟩,⟨⟨Z455,(R Z4030 u72 72),Z6892,Z455⟩,⟨Z1382,(R Z4803 u72 72),Z1382,Z1382⟩,⟨(R u44 Z2197 44),Z5441,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3006,(R (R Z5830 u39 39) u103 103),Z3006,Z3006⟩⟩,⟨⟨(R u80 Z758 80),Z4346,Z7107,(R u80 Z758 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z5537,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3259 u128 128),Z6082,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z6478,(R u1 Z41 1)⟩,⟨Z1122,Z4547,Z7514,Z1122⟩,⟨(R Z1786 u39 39),Z5160,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z5667,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z269,Z3824,Z6795,Z269⟩,⟨(R u29 Z1260 29),Z4687,Z7737,(R u29 Z1260 29)⟩,⟨Z1971,(R (R Z5269 u39 39) u103 103),Z1971,Z1971⟩,⟨(R u120 (R u116 Z2867 116) 120),(R (R Z5763 u39 39) u103 103),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨Z512,Z4154,Z6959,Z512⟩,⟨Z1408,(R Z4821 u72 72),Z1408,Z1408⟩,⟨(R u44 Z2244 44),(R (R Z5465 u39 39) u103 103),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3034,Z5856,Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4388,Z7143,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5061,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3317,Z6136,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z6540,(R u1 Z89 1)⟩,⟨Z1147,(R (R Z4590 u39 39) u103 103),Z7567,Z1147⟩,⟨Z1822,Z5182,Z1822,Z1822⟩,⟨(R u49 Z2693 49),Z5688,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z308,Z3875,Z6821,Z308⟩,⟨Z1324,Z4730,Z1324,Z1324⟩,⟨(R u120 Z2070 120),Z5295,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2933 113),Z5786,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4202,Z6992,(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1436 u12 12),(R Z4840 u72 72),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2300 45),(R (R Z5487 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3053 64),Z5978,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u20 Z942 20),Z4422,Z7235,(R u20 Z942 20)⟩,⟨(R u29 Z1568 29),Z5095,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),Z5580,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3373,Z6248,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,Z6694,(R u65 Z127 65)⟩,⟨Z1181,(R (R Z4623 u39 39) u103 103),Z7610,Z1181⟩,⟨(R u116 Z1860 116),Z5219,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2758 u56 56),Z5718,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z357,(R Z3992 u72 72),Z6848,Z357⟩,⟨Z1352,(R Z4770 u72 72),Z1352,Z1352⟩,⟨Z2161,Z5422,Z2161,Z2161⟩,⟨Z2984,Z5808,Z2984,Z2984⟩⟩,⟨⟨Z671,Z4250,Z7060,Z671⟩,⟨(R u29 Z1477 29),(R Z4859 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z5510,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6018,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z995 20),Z4470,Z7333,(R u20 Z995 20)⟩,⟨(R u80 Z1638 80),Z5117,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z5612,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3430,Z6367,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,Z6430,(R u65 Z27 65)⟩,⟨Z1095,(R (R Z4522 u39 39) u103 103),Z7496,Z1095⟩,⟨Z1737,Z5143,Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z5650,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,Z6743,(R u65 Z227 65)⟩,⟨Z1209,Z4656,Z7664,Z1209⟩,⟨Z1950,Z5255,Z1950,Z1950⟩,⟨Z2805,Z5746,Z2805,Z2805⟩⟩,⟨⟨(R Z480 u12 12),(R Z4043 u72 72),Z6905,(R Z480 u12 12)⟩,⟨Z1390,(R Z4808 u72 72),Z1390,Z1390⟩,⟨Z2229,Z5449,Z2229,Z2229⟩,⟨Z3021,(R (R Z5837 u39 39) u103 103),Z3021,Z3021⟩⟩,⟨⟨(R u80 Z807 80),Z4359,Z7113,(R u80 Z807 80)⟩,⟨(R u29 Z1503 29),(R Z4886 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),Z5542,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3265 64),Z6094,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z6488,(R u65 Z62 65)⟩,⟨Z1133,Z4552,Z7523,Z1133⟩,⟨(R Z1791 u39 39),(R (R Z5166 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z3848,Z6801,Z290⟩,⟨(R u93 Z1287 93),Z4698,Z7745,(R u93 Z1287 93)⟩,⟨Z1975,Z5276,Z1975,Z1975⟩,⟨(R u120 (R u116 Z2873 116) 120),Z5768,(R u120 (R u116 Z2873 116) 120),(R u120 (R u116 Z2873 116) 120)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4159 u39 39) u103 103),Z6972,(R Z534 u12 12)⟩,⟨Z1412,(R Z4826 u72 72),Z1412,Z1412⟩,⟨(R u44 Z2250 44),(R (R Z5473 u39 39) u103 103),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3041,Z5866,Z3041,Z3041⟩⟩,⟨⟨(R u20 Z896 20),Z4394,Z7174,(R u20 Z896 20)⟩,⟨(R u93 Z1535 93),Z5066,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2433 u103 103),(R (R Z5564 u39 39) u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3323,Z6154,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,Z6570,(R u1 Z99 1)⟩,⟨Z1155,Z4595,Z7573,Z1155⟩,⟨(R u44 Z1829 44),Z5190,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2719 113),Z5699,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3879,Z6827,(R Z322 u39 39)⟩,⟨Z1330,(R Z4754 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z5300,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2958,(R (R Z5790 u39 39) u103 103),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4218,Z7004,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1445 76),(R Z4844 u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2313 109),Z5492,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z5983,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z979,Z4435,Z7269,Z979⟩,⟨(R u93 Z1582 93),Z5100,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2499 49),Z5593,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3385,Z6258,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z139,Z3689,Z6719,Z139⟩,⟨Z1191,(R (R Z4630 u39 39) u103 103),Z7634,Z1191⟩,⟨(R u109 Z1905 109),Z5224,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z5724,Z2768,Z2768⟩⟩,⟨⟨Z365,(R Z3999 u72 72),Z6854,Z365⟩,⟨Z1356,(R Z4774 u72 72),Z1356,Z1356⟩,⟨Z2180,Z5426,Z2180,Z2180⟩,⟨Z2988,Z5815,Z2988,Z2988⟩⟩,⟨⟨Z696,Z4316,Z7084,Z696⟩,⟨(R u93 Z1486 93),(R Z4863 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z5521,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z6034,Z3183,Z3183⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4484 u39 39) u103 103),Z7345,(R u20 Z1003 20)⟩,⟨(R u80 Z1649 80),Z5121,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2521 113),Z5620,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3455,Z6382,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3463,Z6396,(R u1 Z15 1)⟩,⟨Z1042,Z4496,Z7362,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5129,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z5629 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u20 Z160 20),Z3715,Z6726,(R u20 Z160 20)⟩,⟨Z1196,(R (R Z4640 u39 39) u103 103),Z7643,Z1196⟩,⟨Z1925,Z5230,Z1925,Z1925⟩,⟨(R u120 Z2773 120),(R (R Z5730 u39 39) u103 103),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4016 u72 72),Z6876,(R Z375 u16 16)⟩,⟨Z1362,(R Z4781 u72 72),Z1362,Z1362⟩,⟨(R Z2185 u108 108),Z5433,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,(R (R Z5821 u39 39) u103 103),Z2994,Z2994⟩⟩,⟨⟨Z724,Z4334,Z7093,Z724⟩,⟨(R u93 Z1491 93),(R Z4871 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z5530,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3208 u128 128),Z6052,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z6450,(R u65 Z34 65)⟩,⟨Z1111,Z4530,Z7504,Z1111⟩,⟨Z1756,(R (R Z5149 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z5656,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,Z3811,Z6756,Z249⟩,⟨Z1229,Z4670,Z7697,Z1229⟩,⟨Z1960,(R (R Z5260 u39 39) u103 103),Z1960,Z1960⟩,⟨(R u120 Z2817 120),Z5754,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z495,Z4130,Z6946,Z495⟩,⟨Z1396,(R Z4814 u72 72),Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z5457,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3026,Z5845,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4366,Z7120,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1508 29),(R Z4896 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z5549,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3274 64),Z6119,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z6514,(R u65 Z67 65)⟩,⟨Z1140,Z4561,Z7537,Z1140⟩,⟨(R Z1813 u103 103),Z5172,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2662 116),Z5679,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R Z295 u72 72),Z3855,Z6809,(R Z295 u72 72)⟩,⟨Z1309,Z4722,Z7774,Z1309⟩,⟨Z2048,(R (R Z5286 u39 39) u103 103),Z2048,Z2048⟩,⟨(R u120 (R u116 Z2885 116) 120),Z5774,(R u120 (R u116 Z2885 116) 120),(R u120 (R u116 Z2885 116) 120)⟩⟩,⟨⟨(R u76 Z543 76),Z4180,Z6980,(R u76 Z543 76)⟩,⟨(R u20 Z1418 20),(R Z4831 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5479,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3046,Z5956,Z3046,Z3046⟩⟩,⟨⟨(R Z930 u84 84),Z4410,Z7204,(R Z930 u84 84)⟩,⟨(R u29 Z1555 29),Z5072,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5571,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3335,Z6190,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z6614,(R u1 Z104 1)⟩,⟨Z1170,Z4611,Z7583,Z1170⟩,⟨(R u116 Z1847 116),Z5211,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2742,Z5707,Z2742,Z2742⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3888,Z6837,(R (R Z348 u72 72) u103 103)⟩,⟨Z1342,(R (R (R Z4760 u39 39) u72 72) u103 103),Z1342,Z1342⟩,⟨Z2136,Z5306,Z2136,Z2136⟩,⟨Z2970,Z5796,Z2970,Z2970⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4227,Z7039,(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1455 76),(R Z4850 u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2318 109),Z5498,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u116 Z3087 116),Z5994,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z985 u84 84),Z4450,Z7310,(R Z985 u84 84)⟩,⟨(R u93 Z1593 93),Z5108,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R (R Z5600 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,Z6352,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z6406,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z4508,Z7390,(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5135,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z5635,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3729,Z6734,(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,(R (R Z4646 u39 39) u103 103),Z7649,Z1200⟩,⟨Z1940,Z5242,Z1940,Z1940⟩,⟨Z2777,Z5735,Z2777,Z2777⟩⟩,⟨⟨Z406,(R Z4022 u72 72),Z6889,Z406⟩,⟨Z1374,(R Z4800 u72 72),Z1374,Z1374⟩,⟨Z2189,Z5437,Z2189,Z2189⟩,⟨Z2998,(R (R Z5826 u39 39) u103 103),Z2998,Z2998⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4340 u39 39) u103 103),Z7099,(R Z747 u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R (R Z5534 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z6062,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z6462,(R u1 Z38 1)⟩,⟨Z1118,Z4543,Z7510,Z1118⟩,⟨Z1762,(R (R Z5157 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u116 (R u113 Z2602 113) 116),Z5662,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z262,Z3820,Z6777,Z262⟩,⟨(R (R Z1248 u72 72) u84 84),Z4683,Z7725,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1967,Z5266,Z1967,Z1967⟩,⟨Z2828,Z5759,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z500 76),Z4142,Z6950,(R u76 Z500 76)⟩,⟨Z1404,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1404,Z1404⟩,⟨(R Z2240 u108 108),Z5462,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3031,Z5852,Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4374,Z7129,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R Z4903 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z5554,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3283 64),Z6126,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z6535,(R u65 Z71 65)⟩,⟨Z1144,Z4583,Z7544,Z1144⟩,⟨Z1818,Z5177,Z1818,Z1818⟩,⟨(R u116 (R Z2678 u84 84) 116),(R (R Z5684 u39 39) u103 103),(R u116 (R Z2678 u84 84) 116),(R u116 (R Z2678 u84 84) 116)⟩⟩,⟨⟨(R Z299 u72 72),Z3866,Z6818,(R Z299 u72 72)⟩,⟨Z1321,Z4727,Z7810,Z1321⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5291 u39 39) u103 103),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2921 113),Z5780,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4188,Z6987,(R u76 Z548 76)⟩,⟨Z1426,(R Z4837 u72 72),Z1426,Z1426⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5483 u39 39) u103 103),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3050,Z5966,Z3050,Z3050⟩⟩,⟨⟨Z934,Z4416,Z7215,Z934⟩,⟨(R u29 Z1565 29),Z5092,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z5576,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z6242,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z6682,(R u65 Z118 65)⟩,⟨Z1175,Z4619,Z7592,Z1175⟩,⟨(R u116 Z1854 116),Z5215,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2754,Z5714,Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),(R Z3982 u72 72),Z6844,(R Z352 u103 103)⟩,⟨Z1349,(R Z4766 u72 72),Z1349,Z1349⟩,⟨(R u44 Z2151 44),Z5419,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2978,Z5802,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4243,Z7055,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),(R Z4856 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z5506,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6010,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u20 Z991 20),Z4464,Z7320,(R u20 Z991 20)⟩,⟨Z1606,Z5113,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z5606,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,Z6362,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z6416,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4516,Z7491,(R u93 Z1083 93)⟩,⟨Z1734,Z5139,Z1734,Z1734⟩,⟨(R u113 Z2554 113),Z5644,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3738,Z6738,(R u1 Z207 1)⟩,⟨Z1204,Z4651,Z7656,Z1204⟩,⟨Z1946,(R (R Z5250 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2785,Z5742,Z2785,Z2785⟩⟩,⟨⟨Z459,(R Z4038 u72 72),Z6893,Z459⟩,⟨Z1383,(R Z4804 u72 72),Z1383,Z1383⟩,⟨(R u44 Z2198 44),Z5442,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3009,(R (R Z5831 u39 39) u103 103),Z3009,Z3009⟩⟩,⟨⟨Z776,Z4350,Z7108,Z776⟩,⟨Z1500,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z5539,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3260 u128 128),Z6086,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,Z6480,(R u1 Z42 1)⟩,⟨Z1124,Z4548,Z7517,Z1124⟩,⟨(R Z1787 u39 39),Z5162,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2612 113),Z5669,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z3825,Z6796,Z270⟩,⟨(R u29 Z1261 29),Z4688,Z7738,(R u29 Z1261 29)⟩,⟨Z1972,Z5270,Z1972,Z1972⟩,⟨(R u120 Z2869 120),(R (R Z5765 u39 39) u103 103),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z525,Z4155,Z6960,Z525⟩,⟨Z1409,(R Z4823 u72 72),Z1409,Z1409⟩,⟨(R u44 Z2245 44),Z5467,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3035,Z5860,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4390 u39 39) u103 103),Z7149,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),Z5062,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,Z6138,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,Z6550,(R u1 Z90 1)⟩,⟨Z1148,(R (R Z4591 u39 39) u103 103),Z7568,Z1148⟩,⟨(R u44 Z1823 44),Z5184,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2694 49),Z5690,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z314,Z3876,Z6824,Z314⟩,⟨Z1327,Z4731,Z1327,Z1327⟩,⟨(R u120 Z2073 120),Z5296,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2934 113),Z5787,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4206,Z6993,(R u76 Z593 76)⟩,⟨Z1440,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z5488,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3055 44),Z5980,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u20 Z943 20),Z4426,Z7249,(R u20 Z943 20)⟩,⟨(R u29 Z1569 29),Z5096,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2496 49),Z5584,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,Z6250,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z6713,(R u65 Z128 65)⟩,⟨Z1184,(R (R Z4626 u39 39) u103 103),Z7625,Z1184⟩,⟨(R u116 Z1863 116),Z5220,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2762 120),Z5720,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z359,(R Z3994 u72 72),Z6851,Z359⟩,⟨Z1353,(R Z4771 u72 72),Z1353,Z1353⟩,⟨Z2170,(R (R Z5423 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2985,Z5809,Z2985,Z2985⟩⟩,⟨⟨(R Z692 u16 16),Z4251,Z7066,(R Z692 u16 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z5511,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6022,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z997 20),Z4478,Z7334,(R u20 Z997 20)⟩,⟨(R u80 Z1640 80),Z5118,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2517 113),(R (R Z5617 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,Z6368,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,Z6434,(R u65 Z28 65)⟩,⟨Z1096,(R (R Z4523 u39 39) u103 103),Z7498,Z1096⟩,⟨Z1749,Z5145,Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z5651,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z6744,(R u65 Z232 65)⟩,⟨(R u20 Z1212 20),Z4662,Z7680,(R u20 Z1212 20)⟩,⟨Z1951,Z5256,Z1951,Z1951⟩,⟨(R (R Z2808 u39 39) u56 56),Z5750,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4044 u72 72),Z6909,(R Z481 u12 12)⟩,⟨Z1391,(R Z4810 u72 72),Z1391,Z1391⟩,⟨Z2231,Z5452,Z2231,Z2231⟩,⟨Z3022,Z5838,Z3022,Z3022⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4360,Z7115,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1504 29),(R Z4887 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R (R Z5543 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3267 64),Z6102,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3586,Z6494,(R u65 Z63 65)⟩,⟨Z1134,Z4553,Z7531,Z1134⟩,⟨Z1799,(R (R Z5167 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z5674,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z3850,Z6803,Z291⟩,⟨(R u93 Z1292 93),Z4702,Z7761,(R u93 Z1292 93)⟩,⟨Z1976,(R (R Z5277 u39 39) u103 103),Z1976,Z1976⟩,⟨(R u120 Z2876 120),Z5769,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4162,Z6973,(R Z536 u12 12)⟩,⟨Z1413,(R Z4827 u72 72),Z1413,Z1413⟩,⟨(R u44 Z2253 44),Z5474,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3042,Z5867,Z3042,Z3042⟩⟩,⟨⟨Z900,Z4395,Z7176,Z900⟩,⟨(R u93 Z1536 93),Z5067,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,(R (R Z5565 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3324,Z6156,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z6572,(R u1 Z100 1)⟩,⟨Z1158,Z4598,Z7575,Z1158⟩,⟨Z1831,Z5191,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z5700,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3880,Z6829,(R Z323 u39 39)⟩,⟨Z1332,(R Z4755 u72 72),Z1332,Z1332⟩,⟨(R u109 Z2116 109),Z5301,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2959,(R (R Z5791 u39 39) u103 103),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4222 u39 39) u103 103),Z7007,(R u80 (R u76 Z602 76) 80)⟩,⟨Z1446,(R Z4846 u72 72),Z1446,Z1446⟩,⟨(R u109 Z2314 109),Z5493,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3065 64),Z5984,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z980,(R (R Z4438 u39 39) u103 103),Z7285,Z980⟩,⟨(R u93 Z1583 93),Z5101,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),Z5595,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3390,Z6260,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z6720,Z141⟩,⟨Z1192,(R (R Z4631 u39 39) u103 103),Z7635,Z1192⟩,⟨(R u109 Z1906 109),Z5225,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R (R Z5725 u39 39) u103 103),Z2769,Z2769⟩⟩,⟨⟨Z366,(R Z4002 u72 72),Z6858,Z366⟩,⟨Z1357,(R Z4775 u72 72),Z1357,Z1357⟩,⟨Z2181,Z5428,Z2181,Z2181⟩,⟨Z2989,Z5816,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z708 80),Z4318,Z7085,(R u80 Z708 80)⟩,⟨(R u93 Z1487 93),(R Z4866 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R (R Z5524 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3202,Z6035,Z3202,Z3202⟩⟩,⟨⟨(R u20 Z1006 20),Z4486,Z7351,(R u20 Z1006 20)⟩,⟨(R Z1654 u128 128),Z5122,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2522,Z5622,Z2522,Z2522⟩,⟨Z3456,Z6384,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40300 ok40300)
