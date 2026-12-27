import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s23797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648916652158) (lf 57349) (lf 57349)) (node (lf 999886538786652302) (lf 774706004842872862) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 1071964473856475204) (lf 17114325151) (lf 17114325151)) (lf 7315693637)) (node (node (lf 79791760605869319544422404) (lf 918844288233209928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 963864885774172204) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 7305649324896429572116) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7584194641)) (node (node (lf 11745353871) (lf 954858788178526254) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622121) (lf 8265105225299742343240) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 7305658340891777351716) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 100615582834835) (lf 7379562404179991855128) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 882790749048438804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920077649821850) (lf 1108015263993659462) (lf 999920077649821850) (lf 999920077649821850)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 878288799225069596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756967207516225560) (lf 8265105202209998159902) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630403) (lf 135255903395950) (lf 1630403) (lf 1630403)) (lf 16040927463)) (node (node (lf 1138699) (lf 83572547715096) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8265096203806836424750) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 7305649325995941199894) (lf 59928551661581) (lf 59928551661581)) (lf 1103514964915290292)) (node (node (lf 936845489248256136) (lf 1008916277358231624) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105564995944592) (lf 1144037459111051360) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002017000365523092) (lf 127555698196516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925)) (node (node (lf 7896026205551489900678) (lf 1008889886931681304) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 135250333319190) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 14832738461) (lf 3342663))) (node (node (node (lf 10000375941) (lf 783715955963707422) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 1008911876090232872) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 7305649320498383061004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939)) (node (node (lf 95117487743115) (lf 918820095554846748) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 8265105214304626065460) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 936838887815544864) (lf 16040681671) (lf 16040681671)) (lf 16376365244)) (node (node (lf 83418980732527781374738436) (lf 5829873772398985314328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025331) (lf 134150821576712) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167561) (lf 135255500816420) (lf 5839167561) (lf 5839167561)) (lf 3211559)) (node (node (lf 101715094446217) (lf 774704905331245084) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 792723704772952100) (lf 4094074925) (lf 4094074925)) (lf 17114587295) (lf 3244397))) (node (node (node (lf 4765048839) (lf 783720904101576748) (lf 4765048839) (lf 4765048839)) (node (lf 819750800901554310) (lf 7379481350381815316524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416071) (lf 7231862345302922264590) (lf 5436416071) (lf 5436416071)) (lf 1957999)) (node (node (lf 9961448981879698046982) (lf 95667175669800) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 9371954895824997842998) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271052884082760) (lf 15570763808) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 794689)) (node (node (lf 7822230220957885309074) (lf 8264852997332330070040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1396149973036711958) (lf 85221680873486) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 12691792315561036808216) (lf 135255500914736) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3457327)) (node (node (lf 85837127663780156267462668) (lf 9371846795140289593372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 127554490163238) (lf 4362592287) (lf 4362592287)) (lf 1892581) (lf 83572547936280)))) (node (node (node (node (lf 77978150488493595035746308) (lf 734173610880778264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 810734801861902366) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691389105) (lf 127556637646918) (lf 106115691389105) (lf 106115691389105)) (lf 16443580645)) (node (node (lf 110510650499207) (lf 963886881576763476) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772016811) (lf 8264952088618760306734) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 1044926382947483668) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1666398940054569010)) (node (node (lf 114908697059469) (lf 900818891184865332) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446957) (lf 8265096220299510841420) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704818709) (lf 8781397866791225835556) (lf 5704818709) (lf 5704818709)) (lf 3162383)) (node (node (lf 100615582834823) (lf 7822320290746845429784) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 1071941933398343700) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 1108016366055440492) (lf 6510321693) (lf 6510321693)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 1144001175227334686) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 127555697967112) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527)) (node (node (lf 9597722763) (lf 900803498022076440) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 9371954891426951331886) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 8781388851895389683734) (lf 130306155323589) (lf 130306155323589)) (lf 140204310323383)) (node (node (lf 10134659219) (lf 963882480107700300) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 698140414741495816) (lf 12148170899) (lf 12148170899)) (node (lf 6376054855) (lf 7305793448880598712356) (lf 6376054855) (lf 6376054855)) (lf 3408159)) (node (node (lf 13745439023113) (lf 7084261378811794538524) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 91267719807008) (lf 1548443) (lf 1548443)) (lf 8523604055) (lf 3211601))) (node (node (node (lf 13221666949) (lf 900827138461597726) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049378) (lf 1008916274136809512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736542807803314182) (lf 8781388846397831544844) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943819)) (node (node (lf 112709673787525) (lf 86871082598430) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 1144013269855240244) (lf 61026184060967) (lf 61026184060967)) (node (lf 999913480043151502) (lf 134151424737312) (lf 999913480043151502) (lf 999913480043151502)) (lf 14093884496544365527102)) (node (node (lf 99516071190675) (lf 7084252369413516525592) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 698140415009931276) (lf 101716973625493) (lf 101716973625493)) (node (lf 794711) (lf 8707655927592038826022) (lf 794711) (lf 794711)) (lf 3375401)) (node (node (lf 101165338624136) (lf 7379508363183486566428) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953559213) (lf 891802896575283236) (lf 12953559213) (lf 12953559213)) (lf 794657) (lf 3539315))) (node (node (node (lf 13355786375) (lf 1008913530592428078) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8707601871202370748430) (lf 44535120437257) (lf 44535120437257)) (lf 17114718443)) (node (node (lf 1215997190170861574) (lf 116557896908840) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 96218744414351) (lf 9371846814931498893376) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206733) (lf 135253084110880) (lf 15101206733) (lf 15101206733)) (lf 3227907)) (node (node (lf 1237015) (lf 900803493189976088) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 101165472792590) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007699) (lf 936857586492899398) (lf 1007699) (lf 1007699)) (lf 3424565)) (node (node (lf 990895282651873428) (lf 8265096193911231774748) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 882802294390292528) (lf 4228243487) (lf 4228243487)) (lf 1876131) (lf 107212988088350)))) (node (node (node (node (lf 1335429) (lf 864780748853870616) (lf 1335429) (lf 1335429)) (node (lf 53328528793625) (lf 8265006123018195828766) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624304824) (lf 134154378502224) (lf 106115624304824) (lf 106115624304824)) (lf 15906676933)) (node (node (lf 110511187370117) (lf 123152819290147) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 8265006131814288850990) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925323) (lf 1099008061383475220) (lf 1925323) (lf 1925323)) (lf 16577880275)) (node (node (lf 97316510998665) (lf 100065222721590) (lf 97316510998665) (lf 97316510998665)) (node (lf 11216124835161333678120) (lf 9371954907919625748556) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134705007206597) (lf 7674638258362913259556) (lf 134705007206597) (lf 134705007206597)) (lf 3326223)) (node (node (lf 118208171532435) (lf 8265060162915189489688) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 747682760361295894) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101305045) (lf 3260741))) (node (node (node (lf 4630618117) (lf 900809546141335580) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 900815587817930792) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 6051171644292049518604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927)) (node (node (lf 1155085) (lf 83572548304920) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 8265006135112823734324) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1044942875756363798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144050111280234678)) (node (node (lf 14161207443) (lf 1008922874427998292) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 792718755695558664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 8781532974780047196196) (lf 135804116066455) (lf 135804116066455)) (lf 3244321)) (node (node (lf 1677910025) (lf 9371657643955939688476) (lf 1677910025) (lf 1677910025)) (node (lf 1466539) (lf 107762541953056) (lf 1466539) (lf 1466539)) (lf 1843423) (lf 3490135))) (node (node (node (lf 1543577607) (lf 94568939094056) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 1008918473160097832) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 1108015260101345292) (lf 13490512007) (lf 13490512007)) (lf 62129722466349)) (node (node (lf 112710479093893) (lf 819742003264143390) (lf 112710479093893) (lf 112710479093893)) (node (lf 91276186993368266130636814) (lf 9371846809433940754486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770662473870) (lf 936839987327189024) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 140203706269886)) (node (node (lf 117108525703317) (lf 8264843990133075312664) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 101165472776204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510256201) (lf 1071957877524906022) (lf 6510256201) (lf 6510256201)) (lf 3375405)) (node (node (lf 1302683) (lf 8264961085922410414108) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 1071946881670430756) (lf 12685058205) (lf 12685058205)) (lf 15101313244) (lf 3219847))) (node (node (node (lf 11208417415) (lf 1008913531129298998) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 7896107278036934131756) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 1044943974731137038) (lf 110514274869385) (lf 110514274869385)) (lf 17114718383)) (node (node (lf 96216999387271) (lf 783720902826508332) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 954868681635692608) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206673) (lf 135253889515552) (lf 15101206673) (lf 15101206673)) (lf 3514795)) (node (node (lf 30238650327059) (lf 7822194189957278826520) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 127553751859214) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 130857454469230) (lf 1810635) (lf 1810635)) (lf 3424567)) (node (node (lf 18144022421519) (lf 1144000075715706908) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 107764488822852) (lf 12953575599) (lf 12953575599)) (lf 1892515) (lf 107214061830190)))) (node (node (node (node (lf 1335431) (lf 954852741401444376) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 900806794409476126) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 16510681243) (lf 1597507) (lf 1597507)) (lf 15369543845)) (node (node (lf 900799099506311300) (lf 1144037461594194016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 9371846805035894243374) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 6125057705276382412822) (lf 51132727140421) (lf 51132727140421)) (lf 16443662517)) (node (node (lf 792713258540826760) (lf 105562780860480) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766673) (lf 9371954912317672259668) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364932) (lf 1107982276362633252) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162391)) (node (node (lf 6715326495144419672198) (lf 954846691403137048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 891797948437413910) (lf 499755) (lf 499755)) (lf 14832804045) (lf 3211591))) (node (node (node (lf 9463472261) (lf 1008913529384468508) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 1008905279020367912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 135249325719564) (lf 117111747289221) (lf 117111747289221)) (lf 128108541542600)) (node (node (lf 9887652997285959254020) (lf 774704907478728732) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707655931444491223180) (lf 900818889037381684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 792723697592205344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007731)) (node (node (lf 29139004497941) (lf 1144031962760986710) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387141674136125476) (lf 936833943771676680) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1108003719927611542) (lf 1044949473765752868) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227941)) (node (node (lf 2214797321) (lf 1008892084880736284) (lf 2214797321) (lf 2214797321)) (node (lf 1548349) (lf 130852286480416) (lf 1548349) (lf 1548349)) (lf 17114587351) (lf 3490139))) (node (node (node (lf 2617368583) (lf 107215269134376) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 117655261069352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 135249459937294) (lf 1646665) (lf 1646665)) (lf 15906676941)) (node (node (lf 7527046286980976582794) (lf 963857191340261406) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122137102) (lf 9371900852629469298742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 127555160375328) (lf 62128917192781) (lf 62128917192781)) (lf 1040449)) (node (node (lf 99516339626117) (lf 7084261376612771282968) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 127553751842828) (lf 1499191) (lf 1499191)) (node (lf 696345) (lf 135255500832806) (lf 696345) (lf 696345)) (lf 3506477)) (node (node (lf 18143888187405) (lf 864776897878818844) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548445) (lf 101166211096614) (lf 1548445) (lf 1548445)) (lf 843877) (lf 3408255))) (node (node (node (lf 1122313) (lf 1008913531800387648) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 918828889500385324) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 135249862590484) (lf 128107132035269) (lf 128107132035269)) (lf 62129856946225)) (node (node (lf 11745239183) (lf 963864887921655852) (lf 11745239183) (lf 11745239183)) (node (lf 1450033) (lf 9371954901322555981888) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 16510779424) (lf 14430150867) (lf 14430150867)) (lf 3293449)) (node (node (lf 84023517438318590189256710) (lf 783709905562746904) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 738675560972320788) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 1044943978355015748) (lf 1826971) (lf 1826971)) (lf 3359035)) (node (node (lf 86441664369572614550798350) (lf 954849988058611742) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 130854233006190) (lf 12819292319) (lf 12819292319)) (lf 1990851) (lf 123156242235488))))) (node (node (node (node (node (lf 155653) (lf 139651064135806) (lf 155653) (lf 155653)) (node (lf 999903581552459926) (lf 8264925058224903012382) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 134153573195844) (lf 1581121) (lf 1581121)) (lf 7315693605)) (node (node (lf 9740205152083657170950) (lf 109964249923656) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11611234443) (lf 1008900882047959084) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 7674584206371291693076) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129722499121)) (node (node (lf 6420178585566483398790) (lf 963865987433283630) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688745) (lf 1008916275210747976) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 7674593222366639472676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3260685)) (node (node (lf 118207768879251) (lf 7822284261949826400280) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 891797948303196180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1108015264664748112) (lf 1810525) (lf 1810525)) (lf 3350935))) (node (node (node (lf 1089541) (lf 89620666974236) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516209176) (lf 963857189192777758) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1663171) (lf 127552475889672) (lf 1663171) (lf 1663171)) (lf 16577798375)) (node (node (lf 1006739467) (lf 774702708455473176) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 954858786031042606) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827885064449117683724) (lf 7674584207470803320854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140204310421719)) (node (node (lf 936845489248239752) (lf 109960827371592) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 698134917183275016) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 1062950678135930916) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3473693)) (node (node (lf 7896026205551422750854) (lf 9371954879332323426328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 90170355646496) (lf 1564861) (lf 1564861)) (lf 1810589) (lf 3457357))) (node (node (node (lf 11074117765) (lf 864780749256523806) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 918844280247222312) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 7674584201973245181964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040960235)) (node (node (lf 112709673787531) (lf 1008892088102420508) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189349391) (lf 963869283820683316) (lf 26941189349391) (lf 26941189349391)) (node (lf 13624729743) (lf 127554354970656) (lf 13624729743) (lf 13624729743)) (lf 15839494332)) (node (node (lf 83418980840614172431630340) (lf 702645107438092312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 135250333204488) (lf 134702322573477) (lf 134702322573477)) (node (lf 712789) (lf 1108015261711958052) (lf 712789) (lf 712789)) (lf 3227943)) (node (node (lf 828746454143238280) (lf 7379481341585722294300) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 792723702625468452) (lf 4094074909) (lf 4094074909)) (lf 1843297) (lf 3162479))) (node (node (node (lf 9597689991) (lf 900815593925050414) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652258) (lf 8264925065921484406828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 7305649321597894688782) (lf 44535120453641) (lf 44535120453641)) (lf 69826572574767)) (node (node (lf 1215988393071165446) (lf 98965710602280) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 131403519221927) (lf 1144014369366868022) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756684) (lf 129754720993312) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 711652311524687896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1396146124410372118) (lf 738675560569667598) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 761931) (lf 1108015262517264432) (lf 761931) (lf 761931)) (lf 3506479)) (node (node (lf 103914386137229) (lf 8265060165114212745244) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 1071947981182058534) (lf 4228309039) (lf 4228309039)) (lf 1925349) (lf 107212853870620)))) (node (node (node (node (lf 1106053) (lf 878288798956634136) (lf 1106053) (lf 1106053)) (node (lf 35736342749213) (lf 8264961087021922041886) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171377) (lf 1071965573368102982) (lf 106115557171377) (lf 106115557171377)) (lf 15638241477)) (node (node (lf 110511187370119) (lf 1008922877850550356) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 810743597954924590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 1044942875622146068) (lf 1679563) (lf 1679563)) (lf 16577896691)) (node (node (lf 97316511015049) (lf 1008905282241953844) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446953) (lf 9371900864724097204300) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544200348022960848916) (lf 828759099465662500) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3211535)) (node (node (lf 118207768879239) (lf 8265042148516679974936) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 85222217744406) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 135256306712684) (lf 6241820749) (lf 6241820749)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 878297595318222876) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 783720896249823272) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 1044942874816839688) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040911047)) (node (node (lf 11476770955) (lf 954846693550620696) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 1144009971320356910) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1098968479098503190) (lf 114912724033677) (lf 114912724033677)) (lf 140204310192311)) (node (node (lf 12013707411) (lf 1008918476381487180) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 85221278220296) (lf 16308936883) (lf 16308936883)) (node (lf 5839052823) (lf 7674728330355460833316) (lf 5839052823) (lf 5839052823)) (lf 3440927)) (node (node (lf 1677910037) (lf 7379409283991684235292) (lf 1677910037) (lf 1677910037)) (node (lf 1564851) (lf 96767425511456) (lf 1564851) (lf 1564851)) (lf 6376054815) (lf 3244369))) (node (node (node (lf 13221798021) (lf 918841536971112478) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 109958679560232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 1044926382410612748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943787)) (node (node (lf 95118293082253) (lf 774706006990356510) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 8265006136212335362102) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071971074081079438) (lf 135250936365088) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 140204243271902)) (node (node (lf 117108257235091) (lf 7379400274593406222360) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 85221546655756) (lf 134702591025317) (lf 134702591025317)) (node (lf 712777) (lf 8781442903887011250214) (lf 712777) (lf 712777)) (lf 3408169)) (node (node (lf 237595) (lf 8264952078723155656732) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 936838892849070116) (lf 12953559197) (lf 12953559197)) (lf 6510223393) (lf 3252619))) (node (node (node (lf 10134610055) (lf 95668451278894) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663461) (lf 819749697698054188) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899512329) (lf 8781388847497343172622) (lf 4899512329) (lf 4899512329)) (lf 140203773485231)) (node (node (lf 87420906365067) (lf 117657408553000) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 8265060184905422045248) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432081) (lf 127556636950560) (lf 14027432081) (lf 14027432081)) (lf 3260675)) (node (node (lf 30238650343447) (lf 1008889885857480728) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 882790748645785614) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608356753915930) (lf 127556637884486) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506485)) (node (node (lf 990895282651873420) (lf 963856089681149980) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 936845489918836784) (lf 8523341871) (lf 8523341871)) (lf 1925351) (lf 13087408168)))) (node (node (node (node (lf 1597573) (lf 900809545872900120) (lf 1597573) (lf 1597573)) (node (lf 53330676293663) (lf 864777997390446622) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624304816) (lf 135253890130000) (lf 106115624304816) (lf 106115624304816)) (lf 15906676901)) (node (node (lf 110511187435657) (lf 123156241973344) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 864786793483468846) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 1108015260638216212) (lf 1663115) (lf 1663115)) (lf 16577880243)) (node (node (lf 114908697043081) (lf 900825488254632000) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783085) (lf 1144026463994773580) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 1044931881579446308) (lf 121510330671253) (lf 121510330671253)) (lf 3178773)) (node (node (lf 100615985488007) (lf 918817894384107544) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857240) (lf 792718756635082774) (lf 101717040857240) (lf 101717040857240)) (lf 15101305037) (lf 3293509))) (node (node (node (lf 2483200005) (lf 900827138327379996) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 918829986595848232) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 738667307118886924) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959)) (node (node (lf 24740957888523) (lf 1143997877900525592) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 864790092018352180) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 1044943975268007958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1112522164304265398)) (node (node (lf 7748434236364146507923) (lf 116557897138260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 101165472743432) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 7674737337554715590692) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277089)) (node (node (lf 18143619751945) (lf 774704900767809564) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466523) (lf 108862053597216) (lf 1466523) (lf 1466523)) (lf 17114603743) (lf 3178841))) (node (node (node (lf 2617319431) (lf 107213926793256) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 1008922871206674472) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 6051198666989325418510) (lf 15503909063) (lf 15503909063)) (lf 110016382146554406048989228)) (node (node (lf 6346382602072256233604) (lf 864777999537930270) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 8265060179407863906358) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 127554489204768) (lf 1712209) (lf 1712209)) (lf 1148553160883421374)) (node (node (lf 99516071190661) (lf 702645112269930520) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 882790748511567884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794709) (lf 135252279607334) (lf 794709) (lf 794709)) (lf 3391789)) (node (node (lf 1269907) (lf 819740901605031964) (lf 1269907) (lf 1269907)) (node (lf 1548469) (lf 134151425712164) (lf 1548469) (lf 1548469)) (lf 123709958095056) (lf 3416479))) (node (node (node (lf 13355901063) (lf 918841539252813888) (lf 13355901063) (lf 13355901063)) (node (lf 1333091880732508196) (lf 8265042159511796252716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 128107132035271) (lf 1108015260235563022) (lf 128107132035271) (lf 128107132035271)) (lf 1144045712696983726)) (node (node (lf 9731956871) (lf 864785696119324716) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651750) (lf 8265105220901695832128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 16510681120) (lf 114912724066449) (lf 114912724066449)) (lf 3178761)) (node (node (lf 30238650327047) (lf 7895981166252251250712) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669479) (lf 1071941932995690510) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 16510681272) (lf 1810587) (lf 1810587)) (lf 3473719)) (node (node (lf 34636696838159) (lf 783713199668396062) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575583) (lf 108864000450630) (lf 12953575583) (lf 12953575583)) (lf 1990891) (lf 107215269789760)))) (node (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 9371846796239801221150) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 135255768793115) (lf 565315) (lf 565315)) (lf 7449927751)) (node (node (lf 900803497552822404) (lf 139648916504688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421184014633310388236) (lf 7822338317239982850094) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162629) (lf 6493992586751244533782) (lf 59928820162629) (lf 59928820162629)) (lf 16443547861)) (node (node (lf 936828446616682632) (lf 918844284810657864) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446912544912) (lf 1144030862041284692) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990909030104334484) (lf 882806693040783396) (lf 990909030104334484) (lf 990909030104334484)) (lf 3277079)) (node (node (lf 7895918115861830975622) (lf 9371900836136794882072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 936833944711200790) (lf 516147) (lf 516147)) (lf 1810645) (lf 3227975))) (node (node (node (lf 10000343173) (lf 107212853608476) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 98963563118632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 6125057699778824273932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108541542600)) (node (node (lf 9887797112474035109892) (lf 783712106733486108) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707709976289488486540) (lf 8265060178308352278580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730823) (lf 101166075904032) (lf 16040730823) (lf 16040730823)) (lf 16443613373)) (node (node (lf 46731190542357) (lf 123154966904928) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387141674136125460) (lf 127553751810056) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1108007568553853078) (lf 8781587017975575740452) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309861)) (node (node (lf 84122774184073) (lf 85769423487004) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 16510050336) (lf 4362575925) (lf 4362575925)) (lf 14967038111) (lf 3318163))) (node (node (node (lf 4764852231) (lf 123156241842216) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 123152819290152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 6125057700878335901710) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909)) (node (node (lf 7527046286980775231620) (lf 1008893187614048286) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 8265105215404137693238) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 135251741769760) (lf 62128917192777) (lf 62128917192777)) (lf 8523751521)) (node (node (lf 117110136348821) (lf 7379409281792660979736) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 1071941932861472780) (lf 30239992635415) (lf 30239992635415)) (node (lf 794697) (lf 1108015261846175782) (lf 794697) (lf 794697)) (lf 3359023)) (node (node (lf 85835946946058649289785356) (lf 7527172387765978988572) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 882796796832153638) (lf 1564735) (lf 1564735)) (lf 827459) (lf 3441023))) (node (node (node (lf 9740061028098481635332) (lf 105564055928896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154485291) (lf 8265096202707324796972) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 6125057704176870785044) (lf 114912455598217) (lf 114912455598217)) (lf 7584211025)) (node (node (lf 10671480971) (lf 1008900884195442732) (lf 10671480971) (lf 10671480971)) (node (lf 26941189365801) (lf 1144019866925006912) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309199059) (lf 6494001601647080685604) (lf 16309199059) (lf 16309199059)) (lf 3326217)) (node (node (lf 84023517546404981246148614) (lf 8264952076524132401176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 747682760227078164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 1044949475913236548) (lf 1728715) (lf 1728715)) (lf 3391803)) (node (node (lf 86441664369572064459407374) (lf 1008893184392364062) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 891820488761327684) (lf 17114325175) (lf 17114325175)) (lf 1990819) (lf 123158389719136))))) (node (node (node (node (node (lf 90119) (lf 734172511369134104) (lf 90119) (lf 90119)) (node (lf 999903581552459918) (lf 783713204097630238) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362477601) (lf 135253084823620) (lf 4362477601) (lf 4362477601)) (lf 6778560549)) (node (node (lf 9740205152083657170948) (lf 1144024269602144328) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15772000427) (lf 9371954890327439704108) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 1044925283435839508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7583965233)) (node (node (lf 79724190736521) (lf 1008901983707070510) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446959) (lf 9371954905720602493000) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 1044926384021225508) (lf 1744981) (lf 1744981)) (lf 3293453)) (node (node (lf 100615985504407) (lf 8265006119719660945432) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 936833944576983060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 134156258181228) (lf 6510321749) (lf 6510321749)) (lf 3375425))) (node (node (node (lf 872488965) (lf 107212853018652) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 1008893185466564638) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 135249057284104) (lf 1728707) (lf 1728707)) (lf 15638257863)) (node (node (lf 2885804043) (lf 783709907710230552) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 963865985285799982) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 1044925283570057238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204310421687)) (node (node (lf 1204243) (lf 1144024266179592264) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 698136016694919176) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1071957877390688292) (lf 1761367) (lf 1761367)) (lf 3490077)) (node (node (lf 1253401) (lf 1143997876692451352) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 90168208162848) (lf 1548467) (lf 1548467)) (lf 1826911) (lf 3490125))) (node (node (node (lf 13221601413) (lf 878307491057238046) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 954873077803057192) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1044925282898968588) (lf 1630279) (lf 1630279)) (lf 15906726091)) (node (node (lf 86321394720901) (lf 85771571560476) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060971) (lf 1008905280094470196) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040648847) (lf 1062939679260966944) (lf 16040648847) (lf 16040648847)) (lf 134156258083004)) (node (node (lf 83418980840616371656237060) (lf 6420169582758764707864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 698136016963354636) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167513) (lf 7674638259462424887334) (lf 5839167513) (lf 5839167513)) (lf 3309863)) (node (node (lf 84122707067016) (lf 8264925057125391384604) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094009373) (lf 101166076878884) (lf 4094009373) (lf 4094009373)) (lf 794705) (lf 3285391))) (node (node (node (lf 10134560903) (lf 918829992434565166) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583015338118) (lf 7527082324569524437036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 7674584203072756809742) (lf 4899528713) (lf 4899528713)) (lf 69826438291503)) (node (node (lf 1215997189164187654) (lf 109960827043880) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 105015240155279) (lf 8265042170506912530496) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271053890756680) (lf 16510287904) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 774702701744554008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396149973036613654) (lf 747682759824424974) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1007709) (lf 891820490707484740) (lf 1007709) (lf 1007709)) (lf 3244337)) (node (node (lf 846763051944411276) (lf 918820093407363100) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 135251071557670) (lf 4228309023) (lf 4228309023)) (lf 1990885) (lf 86871082557470)))) (node (node (node (node (lf 1138821) (lf 89620398538776) (lf 1138821) (lf 1138821)) (node (lf 53328528793629) (lf 819742001116659742) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305118384) (lf 127557308735568) (lf 869299194305118384) (lf 869299194305118384)) (lf 15638241445)) (node (node (lf 84122371432581) (lf 116561319690324) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 8264961095818015064110) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1044943975133790228) (lf 15772262603) (lf 15772262603)) (lf 16443662547)) (node (node (lf 114908697059465) (lf 98965711093812) (lf 114908697059465) (lf 114908697059465)) (node (lf 11215908654132681343016) (lf 963882477960216652) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134704470319301) (lf 7231916400593078714404) (lf 134704470319301) (lf 134704470319301)) (lf 3244303)) (node (node (lf 118209782161559) (lf 900803495874592792) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 738672804676984854) (lf 106115288703129) (lf 106115288703129)) (lf 6241820701) (lf 3195205))) (node (node (node (lf 1409392645) (lf 864780749122306076) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 900814488306286632) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 1044943974328483848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911015)) (node (node (lf 11476787339) (lf 963853892805378072) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 8264961099116549947444) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1107975678353244182) (lf 130306155323533) (lf 130306155323533)) (lf 135805189939383)) (node (node (lf 14161191059) (lf 112159850627148) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 738675560167014408) (lf 12282388627) (lf 12282388627)) (node (lf 12617996332616565440534) (lf 1044942876695887908) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3490079)) (node (node (lf 18143619768329) (lf 8264852999531353325596) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564843) (lf 12349300768) (lf 1564843) (lf 1564843)) (lf 8523603999) (lf 3342673))) (node (node (node (lf 1105927) (lf 1008895937332641822) (lf 1105927) (lf 1105927)) (node (lf 1026919682161262724) (lf 1144024264971190312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 1044942875085275148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1071986469458493610)) (node (node (lf 112710479126669) (lf 783713206245113886) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049810447) (lf 864791191529979958) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978771065159822) (lf 792724797103849504) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 140204243271870)) (node (node (lf 99516339626131) (lf 7822122132363240767512) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 738675560435449868) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839069209) (lf 936849888703545382) (lf 5839069209) (lf 5839069209)) (lf 3424553)) (node (node (lf 253979) (lf 810733702350274588) (lf 253979) (lf 253979)) (node (lf 1581245) (lf 127554355945508) (lf 1581245) (lf 1581245)) (lf 123709958095056) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1008905283517022260) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 8265006130714777223212) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416009) (lf 1107975677816373262) (lf 5436416009) (lf 5436416009)) (lf 17114718439)) (node (node (lf 9731956875) (lf 123154966773800) (lf 9731956875) (lf 9731956875)) (node (lf 105015105872015) (lf 918839884616663104) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206729) (lf 135253218344992) (lf 15101206729) (lf 15101206729)) (lf 3326211)) (node (node (lf 47830836387863) (lf 7379472332187444281368) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 891797947900542990) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 127557308973136) (lf 1827037) (lf 1827037)) (lf 3359031)) (node (node (lf 8117414155484147122316) (lf 1008892085954936860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 127555161251888) (lf 8523341855) (lf 8523341855)) (lf 1990887) (lf 94567664214060)))) (node (node (node (node (lf 1138823) (lf 900827138058944536) (lf 1138823) (lf 1138823)) (node (lf 35736342732825) (lf 7896107270340352737310) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272048) (lf 130857454231662) (lf 106115624272048) (lf 106115624272048)) (lf 16443547845)) (node (node (lf 684626317392527492) (lf 123152819290179) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403915789) (lf 8265042160611307880494) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 101165136347158) (lf 1679437) (lf 1679437)) (lf 1108019665060905138)) (node (node (lf 114910844559501) (lf 963875883037933632) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526737) (lf 8265105231896812109908) (lf 97318524526737) (lf 97318524526737)) (node (lf 134705007206549) (lf 8707655926492527198244) (lf 134705007206549) (lf 134705007206549)) (lf 3195157)) (node (node (lf 118208171532423) (lf 7896161310237346398232) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897432) (lf 101165472858134) (lf 105565532897432) (lf 105565532897432)) (lf 1843421) (lf 3342661))) (node (node (node (lf 4630683653) (lf 918841536836894748) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902597) (lf 963865983540641832) (lf 29139809902597) (lf 29139809902597)) (node (lf 117111747322053) (lf 792710503452639244) (lf 117111747322053) (lf 117111747322053)) (lf 128108541542600)) (node (node (lf 42333143932939) (lf 711654512695427100) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 7527172400960118521908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 1108015260772433942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144050110474928310)) (node (node (lf 1220629) (lf 1008923973939626070) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 882790748243132424) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 1044943976207532068) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178789)) (node (node (lf 2214797333) (lf 783712100156768284) (lf 2214797333) (lf 2214797333)) (node (lf 1400987) (lf 114359611818016) (lf 1400987) (lf 1400987)) (lf 15101321375) (lf 3277145))) (node (node (node (lf 4764803079) (lf 95668450738216) (lf 4764803079) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 116555749425192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036103) (lf 6051207674188580175886) (lf 14430036103) (lf 14430036103)) (lf 15906726093)) (node (node (lf 7526974222789667537028) (lf 900806796556959774) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957880799342247591950) (lf 8265096208204882935862) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750395977) (lf 135251070599200) (lf 53331750395977) (lf 53331750395977)) (lf 1040497)) (node (node (lf 117108257235077) (lf 711652306692849688) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 891797947766325260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510256153) (lf 1044942876830105638) (lf 6510256153) (lf 6510256153)) (lf 3440941)) (node (node (lf 1269899) (lf 7379562406379015110684) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 135250937339940) (lf 12684992669) (lf 12684992669)) (lf 15101313232) (lf 3359103))) (node (node (node (lf 13356032135) (lf 954870336271843392) (lf 13356032135) (lf 13356032135)) (node (lf 1333091880732508168) (lf 900814490990870572) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912455614601) (lf 738671705165398036) (lf 114912455614601) (lf 114912455614601)) (lf 7584211053)) (node (node (lf 96217938927759) (lf 900814493138354220) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 963875880890449984) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1008921229187940496) (lf 135255768793120) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211529)) (node (node (lf 47832447049751) (lf 8264916047727113371672) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 698140415546802196) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 134156257788012) (lf 1827027) (lf 1827027)) (lf 3506487)) (node (node (lf 86440483642843358226989070) (lf 864777994169024542) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114341567) (lf 114361558589520) (lf 17114341567) (lf 17114341567)) (lf 1925315) (lf 109964250185800)))) (node (node (node (node (lf 1204363) (lf 1008895936929988632) (lf 1204363) (lf 1204363)) (node (lf 10625612834976808796184) (lf 8265060166213724373022) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 581699) (lf 135255769178220) (lf 581699) (lf 581699)) (lf 7449927719)) (node (node (lf 900803498022609030) (lf 702645114417414168) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90673421238059478307651596) (lf 8265060175009817395246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 828752501456273430) (lf 44535388872717) (lf 44535388872717)) (lf 16443547829)) (node (node (lf 7674638247921714299016) (lf 954873081829687368) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105564995961004) (lf 1008923971792142422) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653364884) (lf 891813892295540772) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3375389)) (node (node (lf 7896026205551489900690) (lf 8265105198911463276568) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 127553751924758) (lf 516139) (lf 516139)) (lf 14832803997) (lf 3260743))) (node (node (node (lf 11074084997) (lf 89620801191966) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 1008906378532012072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 828752500785184780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638249672)) (node (node (lf 9887797121270128132100) (lf 864776900026302492) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 918833287546896436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027382927) (lf 882795691481792544) (lf 14027382927) (lf 14027382927)) (lf 16376496348)) (node (node (lf 46732801155093) (lf 1144037460319125600) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387141674136010772) (lf 1062934733338279944) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 9076798001593970114710) (lf 1098992669294198820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326245)) (node (node (lf 101715094462613) (lf 7527046286976412385308) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 747687708499165220) (lf 4362575917) (lf 4362575917)) (lf 2089183) (lf 3514795))) (node (node (node (lf 2617434119) (lf 123158389325864) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 1144037459110920232) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 6493992582353198022670) (lf 4899528773) (lf 4899528773)) (lf 15906480301)) (node (node (lf 7527046286980976582788) (lf 86871083188254) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524510351) (lf 963870383332311094) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078755400) (lf 107764488110112) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 925793)) (node (node (lf 6641530511650192507012) (lf 7526983234382605828120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437260579116744491030) (lf 135250333237260) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794649) (lf 1044942877501194288) (lf 794649) (lf 794649)) (lf 3408175)) (node (node (lf 85837127663781805736280084) (lf 8265042150715703230492) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362592311) (lf 891803996086911014) (lf 4362592311) (lf 4362592311)) (lf 843811) (lf 107212852977692))) (node (node (node (lf 9740205143286557491204) (lf 107215269527616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154468875) (lf 954857686519414828) (lf 3154468875) (lf 3154468875)) (node (lf 128106595131529) (lf 828752501322055700) (lf 128106595131529) (lf 128106595131529)) (lf 7584210993)) (node (node (lf 10671480967) (lf 94567664582700) (lf 10671480967) (lf 10671480967)) (node (lf 35737416622125) (lf 8265060189303468556360) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 828753601907441700) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 84023517546408279848181766) (lf 810731503327019032) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 792718756500865044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 1108015263859441732) (lf 1728667) (lf 1728667)) (lf 3440955)) (node (node (lf 105014031999119) (lf 86868935114782) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 936856485035114564) (lf 12819226783) (lf 12819226783)) (lf 8929278100447367282850) (lf 10939924592))))) (node (node (node (node (node (lf 155659) (lf 878287699444989976) (lf 155659) (lf 155659)) (node (lf 8191210140077751713934) (lf 8264952079822667284510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779502624) (lf 936857584546742342) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15906709733)) (node (node (lf 84122371432583) (lf 954875284275494988) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 1144008871808729132) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 8707601874500905631764) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1990771)) (node (node (lf 97316511015053) (lf 95667176210478) (lf 97316511015053) (lf 97316511015053)) (node (lf 62125695672361) (lf 1144024264971518024) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734814781461) (lf 8707610890496253411364) (lf 46734814781461) (lf 46734814781461)) (lf 3326221)) (node (node (lf 118208171548823) (lf 864774698855563288) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 127553751908372) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 135255769809004) (lf 6510321741) (lf 6510321741)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 878296495806578716) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 9371954882630858309662) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 7674584199774221926408) (lf 1613893) (lf 1613893)) (lf 15638257831)) (node (node (lf 5033287691) (lf 864774701003046936) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125901) (lf 1008901981559586862) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 8707601875600417259542) (lf 112713566560397) (lf 112713566560397)) (lf 140204310323415)) (node (node (lf 1543675923) (lf 954875280852942924) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 698139315229851656) (lf 12282405043) (lf 12282405043)) (node (lf 5839151175) (lf 135252279590948) (lf 5839151175) (lf 5839151175)) (lf 3359007)) (node (node (lf 18143619768341) (lf 711654505716105244) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548459) (lf 91269867290656) (lf 1548459) (lf 1548459)) (lf 6510338079) (lf 3178833))) (node (node (node (lf 11074183301) (lf 900809546275553310) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 963880277192015912) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027664485213765386246) (lf 8707601870102859120652) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 15906726059)) (node (node (lf 95117487743109) (lf 1144000076923781148) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 9371954894725486215220) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159878) (lf 1071946878649925664) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2089087)) (node (node (lf 86321931657363) (lf 6715317487938654404632) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 698139315498287116) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272585) (lf 1044931881713664038) (lf 6510272585) (lf 6510272585)) (lf 3326247)) (node (node (lf 101165338640532) (lf 783712104586002460) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 882795697320525860) (lf 12953559221) (lf 12953559221)) (lf 6510223393) (lf 3482023))) (node (node (node (lf 11208302727) (lf 1008901984982138926) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 8264952087519248678956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416069) (lf 1044925283033186318) (lf 5436416069) (lf 5436416069)) (lf 13503521126143666995246)) (node (node (lf 1215997190170861578) (lf 112159850332200) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 131403519221903) (lf 900825486107148352) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 127556502716448) (lf 14027432137) (lf 14027432137)) (lf 3219847)) (node (node (lf 7822230220957885309060) (lf 783709901133512728) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 792718756098211854) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007711) (lf 936856486981271620) (lf 1007711) (lf 1007711)) (lf 3375413)) (node (node (lf 990878240020267148) (lf 9371864809538799108124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341879) (lf 101166882185264) (lf 8523341879) (lf 8523341879)) (lf 1876163) (lf 86871082819614)))) (node (node (node (node (lf 1204357) (lf 107212584583192) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 7379562407478526738462) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118384) (lf 1071971070926241872) (lf 869299194305118384) (lf 869299194305118384)) (lf 16443613413)) (node (node (lf 110510650499205) (lf 1008923977362178134) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 819750797209681966) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1062977065341255700) (lf 13758980235) (lf 13758980235)) (lf 16443662515)) (node (node (lf 114910844559503) (lf 1008906381753581622) (lf 114910844559503) (lf 114910844559503)) (node (lf 11216124826914795126824) (lf 1008918474234003532) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 117112149942421) (lf 7305703376888051138596) (lf 117112149942421) (lf 117112149942421)) (lf 3260687)) (node (node (lf 100615985488019) (lf 9371846792941266337816) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 738672810515529750) (lf 105565532897460) (lf 105565532897460)) (lf 6241755165) (lf 3227973))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 1008900880973791272) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 1108015259832909832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781959)) (node (node (lf 7453250302387237781643) (lf 1008889889079164952) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 819754095744565300) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1044926383081701398) (lf 130305886822541) (lf 130305886822541)) (lf 1144050111280365750)) (node (node (lf 12013723795) (lf 963886878154211412) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 747682759421771784) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 8707745998485074772004) (lf 135804116164759) (lf 135804116164759)) (lf 3178785)) (node (node (lf 2214797335) (lf 711654510547943452) (lf 2214797335) (lf 2214797335)) (node (lf 1564827) (lf 12349038624) (lf 1564827) (lf 1564827)) (lf 15101321431) (lf 3490133))) (node (node (node (lf 1006706695) (lf 1008913529518686238) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 954875276826345512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 1044943974596919308) (lf 14430052551) (lf 14430052551)) (lf 1941613)) (node (node (lf 112711552868493) (lf 810734804009386014) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 8265042165009354391606) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065127054) (lf 101166210138144) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 140204243140798)) (node (node (lf 99516339658901) (lf 7895909108658213191704) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 747682759690207244) (lf 134702322458773) (lf 134702322458773)) (node (lf 712729) (lf 127555698212902) (lf 712729) (lf 712729)) (lf 3457321)) (node (node (lf 1286299) (lf 7379517370382741323804) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 127554355683364) (lf 12685058221) (lf 12685058221)) (lf 123709958095056) (lf 3187075))) (node (node (node (lf 13355835527) (lf 1008913530995081268) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 7527172396562072010796) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 1044942875219492878) (lf 128106595147973) (lf 128106595147973)) (lf 140203773452463)) (node (node (lf 87420906365063) (lf 9664593960) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 8265096213702441074752) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 127557308121120) (lf 14027399313) (lf 14027399313)) (lf 3350935)) (node (node (lf 47832447000599) (lf 7527046284777389129752) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 936833944174329870) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 129757942841452) (lf 1810643) (lf 1810643)) (lf 3408183)) (node (node (lf 1302559) (lf 9371954881531346681884) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 135251742646320) (lf 12953575607) (lf 12953575607)) (lf 1892547) (lf 95668451541038)))) (node (node (node (node (lf 1204359) (lf 918841536568459288) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 8265042151815214858270) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115490054320) (lf 16376463515) (lf 106115490054320) (lf 106115490054320)) (lf 16443547813)) (node (node (lf 7379382255801213173892) (lf 123158389456992) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90671650296583557193433100) (lf 900815590502498350) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921925) (lf 135249996808214) (lf 44535388921925) (lf 44535388921925)) (lf 16443662549)) (node (node (lf 114910844559497) (lf 1008911879311720512) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783057) (lf 1008922872280514644) (lf 106114751783057) (lf 106114751783057)) (node (lf 134704470204565) (lf 8781442902787499622436) (lf 134704470204565) (lf 134704470204565)) (lf 3277077)) (node (node (lf 118209782210711) (lf 8265096191712208519192) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532881048) (lf 882790749182656534) (lf 105565532881048) (lf 105565532881048)) (lf 15101304989) (lf 3162439))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 55528894308389) (lf 1008901980485435432) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377247941) (lf 101164465258508) (lf 125908377247941) (lf 125908377247941)) (lf 15638249700)) (node (node (lf 42334217805837) (lf 85771570970652) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 8265042163909842763828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 747687700647411744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1040507)) (node (node (lf 46731190509587) (lf 117657408766038) (lf 46731190509587) (lf 46731190509587)) (node (lf 11363464594523139899412) (lf 891797947497889800) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1108007568553951382) (lf 1107994370990719012) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195173)) (node (node (lf 1677893641) (lf 864776894657396764) (lf 1677893641) (lf 1677893641)) (node (lf 855787295240175770) (lf 15570526240) (lf 855787295240175770) (lf 855787295240175770)) (lf 1827031) (lf 3359067))) (node (node (node (lf 1543626759) (lf 107214061027368) (lf 1543626759) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 1008923970718318632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 738668406630514702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726061)) (node (node (lf 7527046280383705464964) (lf 954849992085504030) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 954863184077553718) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 101166881308704) (lf 62127843418185) (lf 62127843418185)) (lf 1040481)) (node (node (lf 117110136316053) (lf 6346391613663047041048) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 936833944040112140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 696393) (lf 134155989205030) (lf 696393) (lf 696393)) (lf 3457325)) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 792724804284579878) (lf 1548461) (lf 1548461)) (lf 15101296848) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1008911880586788928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1333091880732491784) (lf 7822338316140471222316) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 128106595147913) (lf 101165002129428) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946257)) (node (node (lf 10671497359) (lf 918828891647868972) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959233624260750) (lf 1008911877164236864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 135255903027232) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 8264925054926368129048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 85222083526676) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 135255769415788) (lf 1827019) (lf 1827019)) (lf 3522871)) (node (node (lf 86441664369572614550798358) (lf 900806791724859422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 15570763931) (lf 12819292335) (lf 12819292335)) (lf 1925283) (lf 112163273441356)))) (node (node (node (node (lf 1597587) (lf 1008913529116033048) (lf 1597587) (lf 1597587)) (node (lf 10625756950164884652056) (lf 7896161313535881281566) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1614019) (lf 135255768916076) (lf 1614019) (lf 1614019)) (lf 6912794663)) (node (node (lf 900803498022609028) (lf 711652313672171544) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90673421238059478307602444) (lf 918829989012013102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162573) (lf 7231862349700968775702) (lf 59928820162573) (lf 59928820162573)) (lf 16443416757)) (node (node (lf 936845489248256140) (lf 963880281084444744) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318457409680) (lf 1144031961552912470) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098995421161226388) (lf 936849888569327652) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 963853890657894424) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 1071941933532561430) (lf 417835) (lf 417835)) (lf 1810637) (lf 3293511))) (node (node (node (lf 13221568645) (lf 107212987236382) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 100063074762792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 7231862344203410636812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638233288)) (node (node (lf 86321394720907) (lf 900805697045331996) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709976289488437388) (lf 8265096207105371308084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730767) (lf 891802890870751264) (lf 16040730767) (lf 16040730767)) (lf 16376496316)) (node (node (lf 46732801187861) (lf 139647641436272) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 1071941932593037320) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272597) (lf 1107999868548939812) (lf 6510272597) (lf 6510272597)) (lf 3162407)) (node (node (lf 101715094462601) (lf 8264916049926136627228) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575901) (lf 747687706351681572) (lf 4362575901) (lf 4362575901)) (lf 1826975) (lf 3342691))) (node (node (node (lf 4764917767) (lf 10939662376) (lf 4764917767) (lf 4764917767)) (node (lf 127005875364007) (lf 139646433361960) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 828752500919402510) (lf 40136939708425) (lf 40136939708425)) (lf 1067481769849749676)) (node (node (lf 1171471) (lf 94567664025640) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 1008906379606097974) (lf 105015240155303) (lf 105015240155303)) (node (lf 1513262256791060552) (lf 114361557975072) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 925761)) (node (node (lf 7822122132367603810436) (lf 7895918115857467949080) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1396149973036711974) (lf 698140415144149006) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 598041) (lf 1044943977012838448) (lf 598041) (lf 598041)) (lf 3440943)) (node (node (lf 85837127663781805736280076) (lf 900805694897848348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362592303) (lf 936839992360697894) (lf 4362592303) (lf 4362592303)) (lf 106994141370981130044981282) (lf 83572547674136))) (node (node (node (lf 9740205152082650513412) (lf 918844280247222307) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7181033515) (lf 8265105209906579554348) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035209) (lf 7231862348601457147924) (lf 128107132035209) (lf 128107132035209)) (lf 62129856716849)) (node (node (lf 11745222791) (lf 864786795630952494) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688749) (lf 8265096218100487585864) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309215443) (lf 7231871364596804927524) (lf 16309215443) (lf 16309215443)) (lf 3195149)) (node (node (lf 87421443301523) (lf 8264961083723387158552) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 101165472841748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1044949476047454278) (lf 1663131) (lf 1663131)) (lf 3473723)) (node (node (lf 855771350710796430) (lf 8264916051025648255006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 127556503429188) (lf 17114325167) (lf 17114325167)) (lf 1876069) (lf 13087408240))))))
set_option maxRecDepth 524288 in
private def p23797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x202774c48b09993b9e1a681609dcb1a4c1db4ee38c6e18f4305848285c30b846f64ee18bde17c40104e9f9d3e1e7a76fc4210c0e01142378edd895e10fa16ec61b0891000e69c82dd00053b66312863685bb3b6469f42a385ba0a8c056828a9db7165473c4ed98bfe1ad276bc05508913b3e2ec8e2a9d9b17fc31b4003800634e235dc65f0d76383274bc6070d6b188c31b4003800634fc7588d2b00563b3468180531a3e1ad43c687d10dea3a5c03e4eb18c4a11bc7394ead9c5e01f2001cd331a3e000c3118d3e80073a5c69f8eb11a06187c00180551d5a01f401586370c1634aa756c41d0df61e0c3d08ecf1d5a112a001ce9706b2000c74c8ca28007015420e852b08961e5c3ce87cf0f8a1bcc38d80029dab1e647204ed380aa3b46755807c9d9f179431b400380fa000c0bd40858c0e18da041c6430cbd0006041800101093b36312822b1a3e3b2e1b982669d93106c01584309d8f181c31a4ddf837a377a762c61f1c553b0e3038ec18c4e18da35ac41b005610c428486b51a7a0d346414ebf8e3e1ca275ec4c5024138be717878c8d6b00ac21885051a7a182435a4ebb83e2330275cc2270c3e096275bc6271be53ad611582669d67340c758c22b0c4e099c1b98d3e9d5f0b1c12b4ead8a4a1aca755c6fb0f061e847204ea985c637b2753c4010b82080a752c35907293a8e6df87989d431ac4359862909493a7e3dd87449d3b06940e08c830a56049c7474e9b8be619ca74cc3751a7d3a5e0dc8cc09d2b0abc0f18e669c4b0b2412b453b884211c471245398a7215d429d4e9389f214da748c68b0c2a17f2747c41d089605e473d879c8df31eec37c4e8d80ca026a1c1c62f00d2115a1c0c38107560e0a745c039020a3952744c05703e205e2743c6090c753a163a18e838f961c32740c00f0016066273fc00b033539f671a80809cf71f1438d4e7989e2382a73bc5910b5e173a6dec0751b7937361ff8dcc9ceb11e4739c60b0c69068601c8095002a035a0cec1a1002e0672738c2290086091a737c48b099139b6094815c9cd716442e747578f8e1d5a734c27b05ad143e28785809ccf02a40694e6581f60082134c3f907fa09a2731c5fb00413986094819a9cbf178472ec5e30ce5396e1f984108477089401782950475396605481029caf16dc2c04e558152035a35ac68b0d411ac635885ed0d6904c60e881310b01175e2b68571098d17562eb856d0ba9394e1b08e518fb61dc63e6877082030ff408041eb839e07aa727c0a901a939360ea81cf01a9392e27d86949c9308b414180209c8f227c44e820d115d38ae02a8e2a9c8b0fc42064e4380aa00a47154e418c3e112620e84489c7f15e42644e3d883a01842254e3b864e0eda71cc357072d38de115862d0bf938d639f86f29c6711f431a4e318c5a019c132473780fe1cdc717c7d10de91d963e587649c5b387c3d34e2b883a112403f8e298f2e389e3e786f29c4b00fc2204e239232231410588dc8d2317f434885809c43188431b442f883610ba70fc7cf0f2d387666c8cd304d6330a70dc5730afe12ca70cc225047526ae4ea89ab041e252a70bc06300d2132270ac6210c69384e38087389c2306d428489969c1f122c2594e0d85460eda705c5b10b9d1a3634685809c131a7c3604e078252057a06ec5c108021b4206cc0d9001a03720c2c3f9030938162cc84350965380e2dc86ab0d9d38060e683e502d607da6ffc69b0d2e17f2101c1d10405158e1fa85b30d9e18a41e685950d86190c0b344a58b6637f2251c4a30ac612926fec3f50da137ee2cf86c2882f12442de86690da20eb432641678d821b0c345860f0bf905860b0800f02cd1056114803d0c2e0d2c126409f882e0e8c20a409d813e002c04e4df980ca0272373c0090dce1b926d7c3131b5d37de1ff86d29beb182c21d4df384560dc41334df188e618f26f7c50d0a2216026f6c22b0c4e09926f5c6090c6d37a634583750d65379e19783b69bcb166425b4de3884211cc312845686fb0c9c1be4de18092058a6efc129033d377620f8229009600826edc5990b0137663e887148f871f3c3e14b7396e616026ebc619009610fa3c9c7bb0f2537563e887368e7b1a2c35946ef8dde1cf2057c1d5015d0b6e16f82db076d1ed63e287b49ba7164c24584e90965374631882669b9f08ac13446f1825206620aac5970de1052e0a58155004105462ce8150820316fc0e88101040936ee0e78dba9b9b16f433886d09b9708ac31982689b930f2c2094dc78f1e1c063e587009b8b0f342094dc3839e36e23c8c7911b831f1438b47c18f961f026dfc7d10f1936f631982668ea71f4c3a947b18f7a1ec233ac675053136ce0e78db29b7716846dcc3cb03d536de3c987bb0e7536d63b487cd0e4136ce2d183d903d536c614082f28c7f188c31a463d8c7a178431f4daf879210326d6c38d1b1d034606881ea9b5708b411783b69b530a0415d4da78f0e1c7e3e9871e826304c41014da5884610942c04da3867e367a6d0c3271b3f0a041e783b69b3b0f440a78d8c9b37094c6664d99864a0d820c2c1d1030a080a6cbc7350e7f1f3c39f47618f8e1d823adc7d70eb5365609480209b2707441024d918f0a1c9e3eb87268e5b1ef439647d58fae1f526c7c3c708191c961e782b68de30f540f541e98de21c920a8c1cf02a207a26c6c1cf03d1) (q (ReplayFast.packedGroup 6 0x8e61128238847b089411e41df8396077a0f0c1cb03c1076e0e581da8857106c215442d883610b2219c41b086507ee0e681fa83ef07340fb425b844e096a12ac22704a9112e20e844a84af089c12b46c98d6e1b22226c41d08991dde3c487768f471ef43d747838f7a1e92376c7830dd91c463c187108e0f1e0c38346fb8f061bea3cfc7bb0f3d1c163dd87048eff1f1c3d1474f8f8e1d3a3b4c7cd0ed11d363e6874c8dd71f4c375456b8fae15aa3b6c7d70ed91cce3e287328efb1f2c3d547318f961cc237fc7d10dfd1b8e3e786e28d131f2434445df8f7e177a2b5c7b70ad50e863be83a08ef71dfc1d046eb8ef60e82004c6eb00111ba637480088dc71b8c00446ed8dda0022757c1cf1de50b7602d82dc9c83018475c438388420e0a718c22b1c6108ee301823a9beb01847204daf87e236ba6f9c41f1be9140e0388df282ab073c0aa413383a604ca145c22d05150996115826484c708ac13141e5839e07920f3c1cf03cd07b60e781ec849f08a4127424d84520932124c2290491092e114824a84c308ac130443d883e10f2221c41f0885115e2108456866308bc1984425884a140a123c229048d08060e88200840f074410341ff83a207fa21fc41f087d10ee20f843a86f301c41bc45318c5e14c274ec0711d6d0a8e11682a285c301b41704e0387f6380a6e5c0751b95375e20f8dd69d33016c0308c5a9c4f12ac21f4df98222025215fc1bf1bf1058e2ce816285730ae41d382be9c4b15c426641c7826a071a3dcc10b01291e062b583a10f021ee26e8c56d1b7b15c42644db98c223b726d0c3f71b411e063de87809b4f07c40714d3f80ce320a3a3c7830e8d1c363cd87cb0e1a038a69ec1d9017534ee24584b686f308ac1bc8dd084d308ac13481fe9a7315ec29e4d338b6e14da1b3c2c101c90b6e11583730c62098a133c22b04ce09941b382da990708ac64141438666050a695cda7080d344620e8d108a1f144c2874431883610c212cc22704b10a8e32382a2998308ac6604d1f804e06dc0404d118a56112a681c2271c4933061b88dbc99470f1c2094c838c623b2a384ce270e11319671780808ef307043bc4c439c6a01ea613c6250c6914c621080730a62115a2bbc1f101d1133e24585808997132c2bb84ce979707bc0cd494381ca1ece3e787088f1b116431e47798076026a38dc4590c691c5e2d985d2800f001c0bb40038006116431e8d3882fb1f5c3bc83a0800734e400186251285000e001804d1a66107468f878d00ca019c0318ca31a06319430f87b30a56112c3ce87c50e3633040f881af1d1e05f409383590e2e320a4c4c1af1df5251e1fa8412928b049c0d58509006a050a3d9cebb1d391e363c68d388f2f17ac31b47178e2e0e4a3c6cd3f0c463b8a38ac22704de3aba372c20500f9148e3038082888f176422442058df61e0c3d080b5883a111a001c003184e34e410280b48a3f08ac6de420588ee18f20a2c51f0ade148a05ac003184e34e468f80b5034a0514651863d040a025401d86e5190508160d28bcb011e33040da8c830252081469e834d1cda0e5c0b1859d1b7108165e581051d320e5410281988dcb06d46604145835e33020a0cef90f3502d669c8003184e347c699898908fa34ac0a280b5037e0254007803b190614244558141115a0db627c859b0a3505062928e99033d02d60018c271a661074651805f0a563acc113861f08961e643e8878d0dca1c541b68095004600ec01c8c831886049c2848009028202d4216436d8a56107402f844b0f2e1f3c3d987990fa21c540e08e9d1906330409380350a1205041068560828b34e40018c271a66347c4c4847d1a56024c1b68f011d6e340c30f81451a223bdc69d8621128718dc3048d3c828b3adc68182f9023e3a641c9839506660f1c0a28717869a34f20a2ccc10c3e01846218031083a2f2c64181e50a1207640a28943128e1c5c12987c5128a1e7407a844b0a4a0672780cd390006309c6998d1f131211f4695836d1886023c049841d1796328c02f852b1d66187c22587990f3a1f443e287150e3634f46608eff19060d341c9839706b205ec092816302ba14546dc4eff8062049c28481d902813ace7598d3886db34cc68f8989012611f46958bcb022204146888cc118ca0db4681861f058e3bec6518e9907260e541998eff190604a43788205833e16ec1f982049dff016c20e80350a1234f477f844b0f321e5c3cd87d10f9e1f2c38a87b30e1a050c0a28561000e08340704eff8a4a34fc77ec6230e793bee02d841d0a5607c42258e8f0f36001c77cc7cb0e1a03821b6cc65198234cc5e5822b0c4e37cc1338ca306e60db429581f10a7207fc4af49899796262404c803f007600e46958c831886330428481d9123a3bcc45f49899df2328c0df809b007e00ec01c89889df33be4681861f00c23bec6218efd013600fc01d89899a56320c6218bcb198207644a5850903ce16744c44efd883a07040468c83198214ac093802d03b2112c3cc87d10e2a050428285091a7a34ac3048441883e110277dc039020a026c6608c6503e23a7277cc6271d0e34f277bc0610222042c6218c6501460b3c2248ef581ca3a0c3cd4ef38b3a079a778c6090d693bbe2bd85770a653b563c687d100c23b52776c6271dd711f473947198f9e1c6276ec41f008a3b72755c0551d56) (ReplayFast.packedGroup 6 0x181c64345298a5632b43118cab0c6d149e2a48553125e125e6e88eb90a3509de24b838308b2000c6208df50f3236fc071847d04ee044429385c70aa632f461980311d95149e6fa87a10e8e1e6c741861f00b2137c24a8c3d0a4e127424d8c470c0e388431b8c490bd60b3c32f825b06323a92293c059187e028c24f80e51a5e0b3c3038e211a6109de24b8c4101c61eb41c1847d08ee116403c82771e25125e1c18093034a11646208df50f3a39ec071847d08ee01e463e81bf038231fc13bc2f90006171400184df1c16126424b82770e92327c29585290a4e2e345c7856a993f1ef449a4c7f993e32f463f852b1b4f049c7444c7d8706024c62080e308ee31f40018cbb193a171c3884c7d8706116423e8d1b037637d43cc8dbf18fa349c28480350c463b342184cc999963bf46644c458c123882620c38301c611f423b8459000634a47878d1d1e4e311404481111882028c24e8da71e5634de6ef83751a6d311665f8f0f1b8e3112793c38308ee34740018cbf1e1e024c0df8ca10f9707c4388cf030f7a236a071c0e31c5a1f2c7918d0500060e0c213848100d21ebc22c80590e213c8e1c180931e0a3cdc0018cc30b8e32142848f0311b63c9c46b4e0b91d623b42a18e0b0b2223a23e5c38301c638b4213848100d211640018f331a0a016411387af0f95038e0718f311e4632dc64c8ef30a5606bc796cf0312bd3c8e1c1805b08b237d43cd8e831e5a04447828f229e5b3cd46618ca51e0a06bc7964f318706024c79c8c991de63cc279cc383034a116478d8f378382348278dc4451e3632947828c850a56049c3dd4f358b8a000a071cf331a0a016c20e838308b2089c6fa879b0f423a0c0714f33837e3482716cd2d070611c469a44df9bea38b426f4f318a563c0c46c4f2f8a1210b20d0c2b1034134f601a80a3093a34f2789ccbd0f5a327c0d7852b11591eb603287ac9b8f371c3d74c45988212740518cbf1e1e369c622803b012a371e0328ca1035e07c47964c459882127401880591889369e620803119023c4c28480bb1b8e10b2622ccbf1882028c38384df1e261e9c0dd87b31b4e3282092c3fb076d038e03287af188a028c07181ef033639840928c85005a1bb2796c8af1e2a227a795ccbf194207c40d78f030f7a25821b4c369033d1c466228f051986028c24e85c701c61c4426f4bcb869a14623e5cbcb18891eb63e580948e0f137c05d87070f592f2e24e80310146106c7958bcb0a0a142437e8c85017600ec0eb8e069e57106c051849d17963caa794cca51e0a3ca46614f2b8f1610b2794c1af12ab171c4aa4bcb8f661b8c071812517953c9e2d88e6a9e4b387c6fa47898c861e22791c0e3014631124fbc969148e05b44fb4f21858e095a78fc03f0c1610fa4aac9551e2a25aa78ecf03113d3c6e30f8d349e330b1c74244e38d0603a427187118e221eb278bc1ff07f20ff41304eff841a084c45f891307963632718c3f303fd32ae3048caa9c4b0ca40994b018c423a1a50ac067013124763038e148f8f1764217438387061f1c6338003142a2c023e3c0031c4a3c2c1c18a15123a1ef478187c70c1232ac6de8cc89c4b0e0c7128e309df314ac69b4e318006285448e87bd1dfd0b8e1718e309c4b000c1c18a15123a01a477c80031c4a3bfe7818ca5198636f60f885c7142d28566de80690f7e3bfa1c1ca150706319c580c91d18aa3c2c631852b0006315c2e387bd1601285650a860b0f8f3c2c3e34f158b6a0802789cc41197e07646404a15942a1ef450a8383123a000c6528cc31a6a171c2958b009e23184469d4f0f8b8e32fa50ac91d070601a477c84570bc200fc21f848b099a16fc2d88f05142e152450a4f0b80d21efa1c1cf0b00d20e0c775c4cb0c423baa785c3830f7e3c2a786c5c1040d3c2e30587c79c2a132a1c1c00307061f1a784cbc90b013c1e73d800887070e0c6a04f05994a07c46614f038b7e0802779cc9903e232da64ecc9d03e232ea771c49d085d111e02d8c3b19fe3c0405180e30e163a0c6df879b088e10ba48ecf031e0a019477987bf1dc600ec01f891c9e0b019477987bf1dc600fc6de80029de73bcc781c0651dc61f2e00787ca9de73bcc0018ee3007e3bfc01d891d811a247c6e88eb90f7a146c490853f12393bce771800f00ca1f2c0328ef900063b8c01f8eff011a38947798cc29e0330ec24e8cfe987b346c24e8c3c9dff119c6964ee38c7a3b8a77bcef71be93bee16784e504ae1d1c3d64ef98c56115a77bce2d09c93bce2e389209dc701946908edd837e026a74fce9f1c813b2e24e842c9d77016c74a4e279c4e37d275cc5750af6132275bc5c714913ace05f80209d2b37d430f82c71c4d3a460948e61033e0fe4747c5b51b25079e2cb81e69d0b039474282569c4f1e843a382569c4b382c2d88e249bf3132c1718dc18c5a09926dec46708c234a263dcc7b03b230ea3ebc35903391f4e2df84011b251f466e080088f9f26144b0820b12a11f364a98219130d1f2e0cd819f07f21f262df8d928f8f118469a47c58c66115a3dfc62508ad1ef670585b11b791aee30786ba8f77017c747426983a209a23dcc1b51dfd1ede20f8e268f5f00e46fc47ab80c61ee238ac0530e291e960838e948f13107c74845638ac612920eec1cb03b907d60e681f483f307340fc40d18b42034211fc225047d))) (q (ReplayFast.packedGroup 6 0x11c421e87c51d5e39dc4ee403589be324c1348c730e1a00d408b81111b0633d462881b503b2171c01682231b0217fc4af8cb5017607c43818733043d17fe1348c730e1a00d408b8d8319ea044462884df192606d40ec85c7005a088c6c0895f0bfe1cc60df8d768bff252c0f3898a8177137c649803502223144016826918e6028c67a81d9022e360c69e80bb1afa125478f8d868447028c02c8df50f321e6c37f8e830e6202e40728223051a0b04201831c806b1c3426f8c931b0e1e44032892f1afa00d42848b8f08fe11dc6c18d811bea1e646df8431085a17fc302849d1a86314401e82ab04952e3e3c88b8d857e35da3c8cd870e1a137c6498cb5171a36040348477125e02646be8023007a00e46a18c510c0a1e425c6c4df192606ac093870d04d231cc30f852b0f7607c467a494580ca06fc04a47d1806a106c09387d11289113637687a108991c3622c863d1b0d137e01d870d196a01940dd809504d231cc01d870d196a06ec5c68d8100b6019408b81111b0633d462885c708c2028c74684df1ab60b8c6c482dd0f363a0c3ebc0e5058237b46c344df88c2137c24e87d6971b019404d895f88ee361a386ccf50e1a360c08b8d8708fe1eb404e470d807609a46398d870e1a1c446c087bd80d211dc04c470d8b8e09a463984d303e205a40888c5101461c346c0806908ee1efc2db85371e0615bc2bd8e79096e285c78f84671af91c3602b84610a561c3405a47118b8e134c0f88169088a1c42134c063021609a46be892f1b0d09a6085806312be11646bb8b8d1ab62e3c04a81bf196a1ef43cc8d8708ee360430f82688f7b35dc031810b171e02540df8cb50382324c67a895f08b236fc6ec87bd0f7231425c7cb8d1ab6257c22c8023007a00ec6a18c930c0a361c23b8d810a123b542184b8d85c2361a4afc10b00c60264011803d007600e46a18c9318a218143da87919aee0afc65a8cf50a121ee43c884308f6b119c22e87b51b0524be01f847d01311f5e6be87cb88fa361a3e4c7ad19251ef601a8509085a10c424a86051d160aac6a147b5897a36023d6c1c11aed12e637a86f31baa1cfc11e8e1904ae09641e0833504f60f8c375876f06c112d625a857109711ea630f80610592389a3d3c0351e5d1c3e31980f904c915de177862d1b9d15ae1778dc084d3017c68840e384d2038c2b58d3f18d915ae1348c5e8a4f0e2c20644e5854e02ae32380aa89c7016c16e82cb1de90e0e193835084ef18c413240e9865e392a073c2890bf90016074800501cd09a607184e31a7e332c07184e31a7e09a402d800300ce0e0c22c82771d3a111c7548d1909ca1e6c05a852b19591396033862704ca0b0474e8e830efa03a42e3856b09c909de071827709c732ec001826901c6019c1c18d210c4e11f413282c10a4e349c1bc84470ac2016c2e38d0b1a36348c64e849b09c514a62bc857f0991149e222849780ce37e2223c445099510ae32580ab81560a2a134c0e3085634d42238d1d0c4e32fc0338e9d1a7e09a2223c0e3070610ac69a80931a3a3a743d6442b81c60e0c23b8d2104ef34fc6a04269994209a40f881af1df2257a12dc0570aed08862ae8549133d038e001838308b2088462d80e318ba09dc631825b18ae171c77b425b8d0619fc6338c690ac231aa110c49700b6000c071838308b2088467d8cb71a0a11f467f85c704b613943d487a71b7e387c22482dd016a176468485430ac210ac24d8d0684b7000c341867f1a0e158468442218006038c24b844707061164110847d0a52016c6fa87a10e8e187c163825b06b21e6c741852701d21df42b584e50b8e33222b5c6830cfe15ac387856103e23312387c561194d15ae66381f1195114a66fa87a10e8e1e6c7418cb91a1a171c26f849b1a2a14a464d852b035e07c479645298c3e016c29382cf0ac2345a293c52701d1125e1c184971a0211dc6824497888e0e0c001822108ee3c3c795838301c6111c11084771a3a343c1638cbf08fa019424b81b51a6e320224bc0031e1e125c7488e61020225da24bcd29197e000c7878c810f7a125c708422180b2000c0718447070611642948f291c3a171c6898ca51e0a0b1c0d780e90e1e1ecc39987a704420c2c27245299a42111c294819d072a0fcc3e4452986ea3502293c1ef0fae096a223c3830126000c2238cb70a4e11dc68085c70a51149e68284478706024c0d28459088e06fc0e0856b08ee11f43d68df50f3a1ed473d852718fd1eb60018ca11e1e1f2c65f456b888e07040df8383034a116478d8447037e3c8c71644478006038c1c184591a4211dc23e8d1d1bea346c3cd877d088e171c65d44478006137c272849b088e19fc6918d250ac3181c71044479a323a5c68a40e381c6315c62d83830006171c2238c631d32317c2b0856b18aa14ac0d785d5133915ae62b85c708b201943d78c3118ce11f4630849d09bd158630f8459034a06fc0e08c5518a614ac225879d0f6a15842848c6108fa319a223c38304ef11dc63340e380060e0c071847704ee340423e8cff08b232dc2e3856b0f5a02240888f011876028c0188707088e31ec0f78e611de51eb62b580030706038c13b8cb70b8e11dc68087ad193e14ac64c456b80060e0c0718277196e171c23b8d01012614a664f852b193206fc67e45278006149c26f849b0a52158426585091c42) (q (ReplayFast.packedGroup 6 0xf3c6d440bb830604ca01ac0651db90026306824a800b35dc05d80050f9600240da810d1b060014082803504620ae46b18c51051e08746c08461043e32d40f38a2c843b00fc2388d870c163c7c10e8440836b0c346c1800508f606d465a8065007e1cc404d430d806a358c0da8cb503ce001418685c719e90c363e580651b0e00fc0048c1d0c163c7c2208599091639e411187bf1b021184524422389f2395a0dacc73000a00fc0048169036a360c67a87cb1b0e182c78f84410b32088c2308d811e1613e4699422382d23c0c73c8dbc843f05a46c085390a561184538421d8b3234ea0dac16918e600141188009006a358c089847b18a20ae467a828f035e07c40708c930f5a255c4b682011e2a16ec4ba854712e503860f880a3051e00bc02b8225024e076405c86fd0e061c143d986e30e661cec07085db043a0c0470c4005806a358c111826b1b0e356c313800508fe3a1c6c54005800a32d46be8cf5035e088c01a8d6304d6356c0338d870c4e3ad41ac8265058235dc01b8605046200246c18467043e31cc0828c51057212d40da828f093a024c537421f8b8e119c0d781f1000e1cbc3c5821f0dd210c40eb8c930a0a362c0e08ee6800f015c3d98719000e0382111cd7d07fa324c28480090446024c0028cb519ea0c3422e87b51b0e3604639862503e23a1c781814513f10c3667a8d7d07fa324c28480090446024c01b80351ac605e41478c510226360c1868eb687fb1eb4111430d9afa324c2848a450b22146c2ba85ce8447001465a830d1b06071c111430d800a32d41188009006a358c0898c51057233d414781af12c9088e0028cb5001200d40da810518e633d40f88954836b134c6be82311ac6314415c84b5051e12744b740059afa002401a8d6303ce06d40028c51020a044c6398d77037e35f46c1846700ca088c6ad8cc11d3a120404d4223806a358c75d8d871b0211dc04d4005806a358c0f381b5006e1814004828f1c321cd439c873b0f661c043b28793000a1ba4218842f1926141424e81bb1c0e360c0eb810d0172028c6394005806a358c22e84670f6a36046c18c73014633d425d80b91b120b2c186820b000906d61188009006a358c01d8039011a324c62882b9051e259402fc1b519e9002601a8d630012017c6c083fd09be350c1118023007e00ec01c8d7d1926314422e8509051e05e2111c22300111ba628484308a7f3c9439a44df9b0e00f400483fd00ca026423f8cf51b06171c2ea88ec87fb00d46b181e71a8600f4111c9451aed079e1358d8702ef356c74e8d7680bf00244af8b8c80bb019404c40098012314401c805d1b0201a4111405d996a0174639800918a200e402f8177142a356a0bbc52b00ae00e430f8d8702ee1e7473d8d77013a06940e08cf51b4e324a0bbc52b0896025c22e81419b0635f430587b680bf361c65a8c7308fe360c3888cf480bb00246288039196a00d46b180630132025422c81a500be356c02e895f1b0214ac30f844b0f421d1c6bb81c11926049c3dd81ef1cb20b0412b826b017702ec6a1405f80c60024628803901320504031856b1b1200246288039013211640548cb5006a307402f852b0c36112c3cc8dbf1b0e11f42a686271afa350c1328605006e10bc174849501ae393c1ea82b6812f14ac230844a80130024639809702ed05e63028e191b6e10c20bbc063016200d46b18099007e00f46be8d4305720a3c3da88f4812f025c0a0c95f1b01025e65a84450a5614e46c380b108fa11fc6be8d83096a12744944009996a028c04b845903ce07bc004814100761eb404a414180ae00d46b1806900ce36046ad852b0c3e0b1c0a0844a801307bc01a8d63014632d46498127035600b41fe80570fbe1f8400486e91cf63a0c0bb817901c20d6429582c1058e36046e58d5a87fb324c01a8d6301be02c40458cf51e2e07fc0ec8d5b07460ff416381e51175079e65a84df0f5a324c093802d034a028c02b80b10f5a324c67a81f103b21f943f388b50012079c7578e7b11b6235c29f8e888a9b189c3068eb504ca09346d0824a89bf025c65a895f1b0214e429588ad038f06bc67a4097806a358c06f80b1196a071c26f854d0a7201a404b803d0076350c15c8c93051e06ac451454d996a15342af854b1159153648f88a902da235226fc4df0a9a247c2a788a88a9b00d46b181ff07460eb41fe83f305761c1c2a688f9122a0bf44814707914a229c17e88a289bf32d429c85bb00d214dc04b84f9007e00ec6be8c9304d314240d588aa838f1f2401a8d63014632d402b80b1024e00b40e38cf503b202ec6a182b9044a0a3c3f680b90e021ba205dc4151b1500d601a8d5b00ce02ec134811709be35f422e8d87092f37c46c042699b0602ec22c80351ab6119c6c38d7d0c4e39ca05dc0351ab60b8c6c4806704d231cc05d8d8100b60b743cd8e83092e314405187d68bff189c23f863889bf00fc23d8098892f00d46ad80670072044404c849708fe361a24bc0bb04d200d424b8d5a817700d46ad80670176314401c81110447257c04c40bb806a356c28f835900ce137c649826918e6028c01680bb022e11d43e28099013a149401f803d034a06346be8d43196a106c1128057024e3c1c0bd40bb9b0633d42e384df192633d40ec826918e6360c01a8d5b005a028c05880670e0e125424e8d7d007e) (ReplayFast.packedGroup 6 0xa3420182671aee078c176822483c7078c02080a900de10846d580210256051c0a683b705d20e141c8426781f2399a10fc0071ac636240028c2f18e60b2c6bb82a90e7e1ecc1338d5b1d3a087c65a434789c20cd63be86f6855335dc19a8005185e001c6b1804f038e1bcc37e807f00f60aa462880a3068e017c64943478552314422c8005185e0d1c2358d7c868f0cd43058049063610fc6a18495051e02f2154c459000a30bc02f8c9300820d1c6be846d0c160aa21a3c00508d630ba19ac005185e008c01480271a86324c18dc60d06920932154c7b71b05099e30e871484b712540dcc605085d029e30e8025014d001e31e82671a86001c1548d82800f11640028c2f000e3144012825b038e362403f86f51b7e0abc0dc8d7c855f181477142a988b20aba133c78d04ce189415442af88e60aa66c08d890c360014617800718a200940e38e2a84cf183431b41b988de360430d80251c550506246864c814b0c9c1bf4007800a30bc0038023005215d46a14007800e06e412d81c71b12001461782671ab6187415486f3010211640528d810c4a12f431c8c730c1a0b3c6a1814104ad0aa66c4861d000e096c0e3873f1c3e095c1678c73097a3604052844884cf001c0dc825b038e36240028c2f05c231cc3c680810de6387c16e849684b700146178053009e356c1708c7284b314240bc42259ab6187412b41b9800a30bc0dc8cf483e73c943794141800a30bc0148c42814b0014617814108be01146be40079aee360c0e38d89000a30bc3c68007081633d433d85cb014a356c02981f318e6041c47685950d8507ce30e8efa814b307431382e103e6132a003cd830f1a36240028c2f183a001c15582af1a8600a40528d5b0c4e0b8474e81f318e632d42ed8d80814b00146178d830f1a001c1558d4300520a340e38d8900a6187403f8005185e014c01486f50de6375439f823904b20ccc1ac838e800f001c112825b0e0e02946ad425b800a30bc01180290496350a052cd890c3a00146178053038e05ec639810706360b0405242258f1a001c0e38d89000a30bc60e85e10c1a350c01483fd1b0207cc6ad817b18e6041c19041f380ea099a003c1c7000a30bc00382a91a8600a41fe8d8103e6356c1708e9d00ea31cc65a8ded068e013c67a82c101021c2412d41f3838e36240028c2f00a618740bd8c73020e1e9418d8c930582017c73e825682f7187402980a7859e029603f8e3504ad001e1dc83a3074a071c6c48005185e306c60f800b0046011402180411afa350c649860507fa3604312805f000e356c029861d01021bd425c8dd502d208f41c28333071d001e3028225083600146178c1b183e0b846f68eb51d3a31cc1608359196a013c09380810dea1bcc6df8dd50dce1c64003842f086208f405380a502f616ac0f984990a0e0cd43c043fd838e36240028c2f05bf186c71541c79b12001461782df0046361c3c683fd18a2011402180411afa350c649826d04e218146ad8d631aee0b8474e8c73196a013c0e3807d0e1b1bd46df86e88e0b045419043fd9b0e008c0058005185e0ff46b1826f04e2356c6bb8d430c4e3a7402580471d6a32d46be8c9306b201440d4812700fa1bcc37b87190efa05ec29287031b06378c2958d808e0719fc24e84e087fb361c011800b000a30bc3818d5b04da350c023860d19263b646c083fd036633d2381c005185e0b846f68c730582013c051834700fa250c3794347800a1c0c61742df9b120b7c628870d068d0dbe313863a868f001461783471b0e0dbc6a1826d1ab61c0e6bb8e9d0e0632d21b7c005185e3074306824d04960f3c3828cb50e22356c1378d771ac60a841b7471180e215321b7c705196a069460e833f076e10241b783948e0b001461781a91aee0d246494347800a30bc01287111b021c14639804f00fa1bd437986ff0f661ccc6c342a985520d1c1234733800a30bc051804f0e66350c1368d5b00ea0d9c6f647338c4a001461780250c1a092c14680bd092a1cbc6be849d1b061cc623986388e5f11bc21f4705800a30bc6c387051ac60b846ad826d1a8635dc306824d0696362a38dc63304c91c4600283fd185d1c160028c2f183a09bc1388d5b1a8601b42a644df804a12d21fec61b00aa00941fe844885bf36240028c2f183a137c6a1826d04e200a46c38d5b1ac635dc1708e9d0c4e31cc65a82df055e099c03a8d810282176e0e384b482830014617845908c6117c0a044b5809e12d216fc005185e137c6a1826d1ab609c46b18d8705c231cc0278d771d3a32d40148d890bb6182c6be8cf5035a07c438282c105be07fc38881151b0611a412d870900f91c460028c2f1aee09c46b1889f119608cc467838d0641176e0028c2f05c231cc0278e9d196a189c6c48cf5035a07c438282c10bb63ad41ac80070de61c6c03e47059d3a32d40028c2f035a0b843138ded04c601d43828d808e0f3a7465a82e10c4e362460e826700ea36042ed8263038e1c166398cb519ea07c40028c2f009e1c1408a8d8308c612d2382c31b07163c72381c1ad19e9176e6c482e118e601d46c0861b1d3a32d431382c10c7211644c48cf489bf001461784df1ab609bc6b18d870aeb0aac00444df9b0e183476044b585ba0ff6714807c861b1274521421f84b633d210ec02f051e38620f3c617049906d62b685368267)))) (q (q (ReplayFast.packedGroup 6 0x27840e6838d071618f456889c9123e2adc1e083e5064a083457e8a49060e08cc3da8dfb131a196413d8249179e2b3a568c8470dba2bf24f0c9e115a20e341c589c9123e2adc19283c1041a02dc524830704660a7c3aa876906712b4655b8a95841a2a5255bc6dd13b92a5636a8b05148b0fd420849c99392083455b49e193c2168c6c6814f0dba2ada4f0cdb30162278409a85a31b1927861e087b513c2290c3aa8769148929362dc8dfc948b291419ec3c104660cf2522c6dd1491278636e8a9493870fc418b840c931b2a5410689c2919f053c0f248318c26092a40ac3f11489130e30784c30cbd1dee3bd81550fbe233c40a8211106124962f68e9a90631b544184833908e2bf2418c8310b2e2a643f389249063248442383cb0b461b0436188d5149920564b986dd1315204e1b880710de11dee46786d50fbe1dec4098209106620c42b189e09027204c40a8563131d233e3ef88cf160608444c64acf82fa1d4414c4a998b2e39e2538c64f0d8529365828a198b7a37f250bc3c1064a08cc19b89cf053d283e3098248929709ec1ae477b8ef6252c106898a8ef7082410889dc86bb094c1f281cd07421dec3b8876106b91d8e396876291f30f1c37448498b221eb2423c0cd1b751f7e47c8a19142e283c42388490ac61f7a50cc6dd1431291618b8dac948709ec17f829c945b0f643614a1b891612c250ac3d902a127e619d89cf8ed21d5246ac60f0105055646a815511f31b7c50c4493892623e2293c3ef0a4d23560aa88d50fbd26ae14080f905e126261ac82531a9e255c6b848d582aa283c1fa83c911aa244e18c84128fbf286c36a8a188e670e3404f415582aa1ccc46587de89e3244c2ca89890b6613c42e9498995ce1b545744955818e25524c0c281062a03e433883ff05e92556060802091f303b4057473384161ccc47c48d78c221102399c8d70e66255246bc2130416235a4b9c5970fc11f9e2d985d08fbf0f5c3ef87e7122525b61f285ab02ea07ec1b089658ee21caa4abc62d04c5255636f89228e670f5439948f98dbe277a399c5970e651f7e3ef89d50426277246bc8f91b6505561e489550632251c0aa435d86ba07c4168415592aa235c4ab815492bf0c6404f495b8c2609324abc31907921ba43d9809f15a22a64583863d149a0c0c1298d4705b635824aac8d7119622fc49287e587ea0f243f28412917f248410688be8fcb36cc2d187e491af1b5446b47b387920c4c3d9494589f214d246bc8d70dae2c0a4a1c769067924a60658db2923f2b3c10689ce9207094c1af48f993ba032c49048d78daa233e2ca8e791245232e2ca87e09153055c1aa48a580da00823f0c5b10ba105560aa87e1063222a23f2c2b10d851f860aa83c9131a251c36a898e8e0f1d843b94155834a083c10482110fca055438387e091470fbc20947079146229436a870713bd22964ee87e78b461cca3f0c7e10fce165c57248a38632228c4a38b0491470c644a389e10e0f032c3834155834a1f941088209117e24840aa88a30562165c36148a3834a1f9410789131246251c3f6c6d512491f9e3f287e10e66244c46a820f11511f961e483d50fc326ac3f082150416256a3f0c9810412283a3efc20d04162b923ebc32504a61dec3b082d28f970f343da47c98d1a1a823ddc13903b91ede0ad8d8c8f6b0c5c3d9c3f108251eb62d785d08b170f042c580b70f3b04fc0f047939aa21e4631382628f03185c1244733819607aa38cc3ef070e363a388cdb50679091e02382468e13183412447078b2e370a381c59703d51ba61f7838b0821112e02984650c3e0204714844a843b181410e461988ee3c2a2edc06b1b2915de30f82568aeb1cdc10e456b8bb2095a2a6c34f076d144e03685768a230b5c3b0877a8a0f01b42b544c38be61a8225cc17d0ea20a72253c02708d61ba20e3c619038d00160028d87188a362a24cc0470635125e2dd8d9288e7002c126441b8d1e0cc21fec6190096110a1dcc28f11bd0d3e325828a862317cc2f186a085db009410fc04f00fd078e023834f03cd071e0258440800b00146c34177892a10ba02fc605085e386424a828d1ca9001e305847903c500160028c2f00be36042328d8900be36040038d63038e05dc3d48d5a82ef05dc6be8d8900be360430d8005185e087c0e38c1d00da0aa47218d428553012c2a641e3808a1eda0bbcd8900be360430d8005185e071c0158e2a80bf0014617805f00a2014c0bb8cb480bf087c25e8d83000a30bc2368d89038e001c6b18005185e078c649802700be01ec379873f044a356c37b877d0dea36fc10f84bd1b0619fc0378c1d055235f43818c5105da350c021854c85db0014617802705d3181437442a98dee1df425e8d8300de307423787bf0986138424a8df3044614446c541e3843e12f46c1806f000a30bc60e82a903c6008c014802b004a350c6be8c510c1a11bc2208dd70f7e144c2538222855300142368c2e83c7001c6b18d89043e12f46c1867f00de10840e38005185e01fc37a86f30dee36fc39f87650efa08946ad822b05523144054804103c600840948cb485530aa402380491a860abc6be42a989c2125424e8d7d04cf182c39741e382d236240e380071ac608946ad821f00de18940f18264844b187468141e38082001c6b18d89043e12f46c1867f038e3074160830f0622) (q (ReplayFast.packedGroup 6 0x1bcc6df873f044a303c6008b89093a1e9a1a3c36f03aa074c21082290042011c5ef8be317b62dec33f849d068e2e3e0db800086df00941b78bdf17b62ef410e88139b6e0aba1b7c02500a601fc37a86f31baa1cfc1128bd1043a30020d9c1ad0c4a306c2378ec6835b020c53b83b503a60ea40ea8b59167630345f0826f035a30540d98bff1bba0ad45e6828f18be237a0d9c1ad182a014c1378025093a11a403f86f50de636fc39f842f0bb21c5463e41ad80a609bc01281d303aa19fc16482250e861d143b286f9061e01fc1478469179a37745ff408394ee0dbc59d81ad076a020c1d784bd05ea06cc5b88c15059619f608c88e0836709bc38d8be0835b0dbc59d8a7716b2020c60a83b503a60ebc0ea8c0900aa2e3c16082f3045606b420f8ddd00422f340248271051e2e1c2328d1f0dee1d9433e830e835b3054604861b167600945ff845f176e01540e884490f422fdc37d807d034a06cc0d68b8710262e7262ecc1d17392e3e1b78b3b010630545ac8a7703a22e3c5ff845f09c62dc462e8c72971f186c53b8b59004a074c0ea8ddd179a09c42328e2a86df306c303836f11e718dc3118b4286df0dbc041857f0af223cc31284d091e70dbc0418c1b0c0e1cc447948ff969e2f8c5ee84e316c90dbe3c683b51836181c04183af03a20dbc0aa8c5d1d820bca3cbc02500562d4a1b7c4bd03aa074c1d483b506de0ad46ee8c1b0c0e020c53b8bb1176600ac02a87970f421bec03f826f1d822e9a3cbcbb9097a2ecc30d8ed686df020c60d879709ce181c1da83af11fe0dbc17948ff8106306c3cb84e70c0e2e3c61388f38afe15e426848f191e223fc47982ff123123fe17e830511f923c64788907061223fa3cbcc1b0c0e1e5c32f4c5d83aa0744277810285db384c05e4083983631a404182ec988f11942358bfa94cb00a40128b4c8107181c041862114c9307e138821c85db306c6348c5d14ee2d6459d8bff004a307c6338bcd043a181439d86f9188e15d4176805518fd311e22f8c4698cf184c633861318f6020a63fcc0918fb13145b84c7b83a2139c6394c1f8c8609bc1388be1179a2fdc115862d0c262e3460f80130bf931a660d83b507520ad4634861318ce07540e98ddd03a212ec2438c7382aa2eda636c3b5075e19cc25f82f098d3188460d83a9076a31a415a4c6b881e1fca634c6130c6d319e0ea81d31bba116425d8c671c2a2cea633c45918ce117c70a8c0898cf116470a8bfe98bb184462e4c638afe15e42634c6189de0552271c0a309c5317e262811c98bb12a404146318c6218b43148be48c6330843188be298b7190c71b481b89de048a40cc1d30ae615f40ea8be917962df428d85090356206c40c80209797074c0e785730afa057c5e5815c98af18446284a7794ee2fb262ac1f11281314e0e981d50bf2398a628c4a9087d3126259865e97df11dc31c4b0183a607547704a77983623de47b808494cb139c31c4a4f810a188426349bd8afe15e43108625098d25be28d8509149d23de3118bee8f2b127447b40e1834e0382377c051035201ea219c0a3017908fe11f808f11ed08fe532803d039e26f40118a7712de04e409d84330f2a1bbc11f8bcc94ef023447b4a65807e00f401d8b01039e26f41d48573076615f41ab852114ca04fc53b4c4789763022620c20d176d30fe2628c08987b11942368c06987710bc618ce2f00fd307e1d9857d1906307a617c1d9176d307e55c8694983b0dc47404afd83aa074457e4c1b875215cc3614bcf979e0b2c1638be2979f15fc2bc85730afa2d941648b72971f07540e884eb02052e360e981d5049608a42f38020960f2c0c23e8b05960a09ac1388b2e960b2ef41378b2c96072f341358be095fb04340814ae78b360f4c7044ab98696092255bc0b703bd2a5e308860f0a3119263248580939f08b411582f091a716243dd48bd9b6601043bd419583220654010481d8d321a742fe419787f216ec0cb8202873317b42f086a0830f16ec0c38200853f16ec0c3820285370a7c1cc829a901316dc69c84d08fbf22f410688d289e32024109881c82ab05543ef84f1139e084c54b477b8b461dea54bc6df160529d62d183d90d8129c62758e0e945b168c5164a4b8c2e093a4efc5a31b3927562db845509a1273e57286dd15cd233e1e888ce89e305543ef89cf041613c24e7c15512e6273a48fc6ab123d273e4ef86df13a9251e1ff86d09067165c6ce47ed819a36ca38bc5950e2d1dee1ec8d8c852f0fd44f0415582aa1f7c3bd87ed052e20ca484c32512d90a5e76d829691eb1db43b348338fda248a14bca75106623d41e582f91496248c18b8a9704f6168c6d98d8d016204d40a78ab9078208cc19e89cf052d23d6581820d13bd22fe318826290670f344a38b030dae2c1a3f6c77b0fbe055441987ed117e0f2c47a85a314e22422490c323076d242645f89210b463bfc0a78909026a36cc05888e5156e2ba63aa8ad18ed20cf255bc3c111ca0c1c119829e8fdb1fb454ac5950fcd1fb641987ec94e70f3437444e989d2173a524c3cd0d8520ce3bd87df02aa20ca4f0c3c7071a1042419cedb10652776036826093930bfc13d8651016e0a724c6c25305a5247e0c6837e90670f3441986dd14e520ce419864f0ca22b4448f820d1bf6276a48fcdfb15f920ce4f0891f152a1b7441989dc923f) (ReplayFast.packedGroup 6 0x141c5818bf7082a305a283c1d3039e07544da8857004200ec5db81d9170d10fe11f8083183615fc1da8579075e181c23f86390c42189c31282f315fa134211fcc1b087e08fc2b08c0c861b36dc217423f98360c342bf8573010608ac41184b3087e15842838a770f2a0ed40e983a903aa2ffc24e85290842008401e803b056a2f345c3828f0c0a08fa3cac43f102e306a270c0210842132221fc43f181a020c186822b0afe074c2bc81d509c200f441e44e194ee020c186843f09c215fc2b9822b104612cc1da83a9075e0ad4631871b05ea2d645ff80f90f2920f60108421098d138614684e10fef00f45c644e1907a2d6221fc57f01060c3460d85790c0e189c5f784c6861b020c53b8c1b076a0ea41d781d503a21fdc15a843f09c20c341798c63020610844288b030c0e26f45f7485183a60754515885110aa0082428c57f039e15cc0e8803f011a12cc4f989b51466259c05b820916950c3621f830d10a230fa406c1cf03a22032270c43f061a29dc2708851087e306c53b8083061a13844de860717de318a270cc3f17c20b2460a443f87520ed43fb82b514ee306c21f8bcf09c2214e5b882c717c120fe5de82c716c513862bf85790a46386c75884c8887f29dc21f83af076a0bc418683a90fee0ad40e784e110c220a414780b71792219470d8eb11799138653b843f075e0ed417883a90fee0ad40418c1b0afe15cc41184b309c22c0c515883d851e2f32270c57f0af21382411c1d303aa107c01f802089c3148c266443f876a0c341d487f7056a020c60d857f03a615e42b981d516aa108426684e1004200fc21f44e1875e0ed41788a77169e2d14163811f0fdd10fe259883e861b11141d483b50fee0ad4270808314ee306c2bf8573087e318c428882309660c3422d8bfe861b2c0c0e781d1102620f40aa830d176120f604788b711ce02dc46f48139606204a411cb03007e204e5e6828f102520364068823041220f2428cc1b07520ed43fb82b50106212e30389bd0a4638cc70d443f888a15fc2bc8b4f169a09ac21f8e1b16b211f448e84c6887f212c5a98611007e10fc23e8b589097116c3d48b5b107f148c5ac48358afe111471f47f789c207540e98ddd0afe15cc2598229010600f4010883f18361fdc0ea81d3045200f401084210afe15e426388178ac22d623fbc1d503a608a401e80211bba1fdc5f8841518051fde0e785730afa074424e845b0fee20d442588810126205c1048bb7175a126428d8b770a12221a41fc42101060ea40e783af03a22d545fd849d106a212c5d981d90412082c5c1881710e607042064825845200f4010480f876a0ebc0ea81d10206131417944e197be020c53b84e104d6000c5fa8415182113860418c1b03a6073c1d781d503a22ed427082290c2600f4010824d104a20fc104820b101e36b442c44e196ae020c53b83b507520ad4001828f09c2204e0e981d510a2214c01044e1839e00ec5c281d9136510b62228c62866b09bc76241238d0a1382059cec117b9020e0418a77024602cc60d81b38afe15e4527413797a22fe424c8b88816715fc0e981cf0ae607540e88b5916763034604802508c6107402a833503660a3c5e682291bba12cc2428bff13b621fc44080b30042011c5c381370dea01fc03e826f034a06a45f08c5d17ed04de6df86e7026e10b20d9cb5916763034604833500aa118c012857f03a6073c2b981d503662f341148ddd096612145ff89db14de2204010804704822e1c55a8139027e01f4717842c83670154231802503650cd602a8463004a074c0ea849d17fe37745e681b384e23b3c2ba4123810629dc0e981d50842048c115802103662d6459d8c0d124e305433f83351bba01245e68b8704e20a3c23681b700021bdc3b2830f17ee0b046e5837318310cd653b8083036630344938c150cfe2cec5ac81d503a61084091822b0042008c5ff8469093a204c5e68047170e25bc19a8b9c92df33045fb433580a206a419a481388d2204c60f49279836190c0d98421024608ac31983a90ae6059c60c41b3983615840ea81d30842048c11580210046020c53b85790afa3ac40d98cc1190614dc3df8b431826301422c8b5d18422e8424e867f00a206c419ac4e1066a01f21a3c46b08da2ff20d9ca77010615fc2b98eb1096615e42e68b5117ea2fe45f8849d0cfe171458741ad8c7e14da091cc0f0366020c0918b39164610842bf81d30ae615f40ea81ad0452377401084b3166a011c24e896f164d06b660d81ad068e190c04186070afe0ed41d48573056a3ac4624434782462cbc0418b39164606b453b83b503a60ea41d781d505e62cfc164867f068e377423782b5165a0a3c530434796722c8c2bf857309662cd424e8a9e8367048c597808316722c8c0d68c1b14ee15fc1da81d3075e15cc2be81d5160a2ccc6ee849909662cd4593851b093a14242b082f3167e0b2454d4123835a020c53b857f03a615cc2be81d5036609bc5828b4f17be2f646ee849909662f6c28d8b7b093a14240918926836729dc0d68c1b068e2d3c0298c4303661e5c03f86f30e7e08942b08b5a98bf01fc71a822498870d1c0418b5708d206cc5a94347868e303e0d6836f8c4a11641b747a780a6310c112436f9d8e306a1a3ca77010606b460d81b30ac2009421081d303aa0dbc1148021008e0d1c029807f0dea))) (q (q (ReplayFast.packedGroup 6 0x38c0e981d1010600e404d80951602044c134847508fa2f2c28c819b03320dd40ae45198afa15cc28d85790b9e2e2c5cd8b9716ea171c70844758a321482134c2b30fed023e04780e30afe15e411fc06300d201945ce81ab8ac21342047c23f01c615e42be808f035609a45ce83750a66038c11f808f0f5e074423a809d0136055408b803f181a119c5ff447596b215fc0e785790ae6074423a84710966173c6068bff093a171c4f18a1d04122642134c1d303a206645ce41ab83a607440cd8b9c811f074c0e886070d6a06ac0cd87af169215fc2bc85730c7a18dc23f847d160212cc5cd8b970b9e023c24e85c9125508fe07181d303a22e2c032819b03320dd45db81ab8c7a05762bc857d08ee14ca071c0e302ba190c0d5800b0072020c2bc8573047e045c04e85d104d108fe0058039010615fc2bc868304d2027408584cc8357038c005803901060574321803b007e08fc2bf857309662d2c5d88bb50d0612745dc8579075e1b4433d8b0f0dae2c4a0aec0e302ba15fc01f8573007200ec0058083035608fc2598818847f045c04e8475047d06ae2bc85730ba2002c01c8083007600fc2bf857303a209a404e8155022e042c25981af0f5618cc0d58b848f57181c32f41ab834e073c0e88b5703562dba319c1d116e207c44b084d512b913c63038c2684d3023c278415d81c600ec01f85790ae605742e8826909e306bc278426996ee2ec42b9857d0a3609a2278c1d1039e391a11fc5790afa05a429a85730a362ecc5d8888716ed0576071800b0072020c01d803f022e023c085831902ba18f41ca823f0c5e236211fc169075e0ecc1c286330a510576071803b007a0ea41d98e390022004c40e839681c7057407187ab047e026c3d7809516021f4445c847b0c6e07540e9857310ae00842bc84f090af15fc42b447b83a6075423d44f18b9e13c45db48b98afe15e418c88191c3611c42644819875215cc32f860f0d811f460e981d50bea17dc010423f80d2038c3d5815d0a51038e0ae88e711be1f440ae81690af215f404d8095047e0414479852108ee14d45e588b901c609ac40c48f38afe074c2bc81d50456138246fc7d102ba239c04d88230456237a473c57f0af2385a46fc47d160e2fb23e8c15d0afe15e4309883104960acc70b808282bb237c08981170106022403387d10c2609341a4815c8fa318f4290cb0317d9057646f8113022e020c0348067011204341dc85730afa184c20a824d0a4205720d5c1d918a90576041804d02d215e42be85351172089c199815d16da2fec5c18b5501461f420aec1d102ba2e043ca8b7682bb14ac0e781ab110e05744a748df8772027423f8475179623662be85730a3615e40b48535170e2ffc4438c0890630ab441848b98afa15cc28d857902d214d45ee8bdb16f6221e29585090356265243fce2f1a3d21ce3c582c10e7e095a255c04509563932224c45f089121960e781d501a613ac06d486183a6075411580750041216630280370e6f1cdc70c42e78afe15e40ea81d102060b9c2634857884238fa428c26d00fd20960e981d51049210e167861d1d0920f62d681f89077118c61f4837839e0744413ca411372082c4fd4813839e074441381cf03a2204a416c5c511d920ae46d8209118520461dc80690a0d20160e981d503a205540478093004213c60e781d109e220b4402821b106d13c627888110412210a278c21509e11c6e03a871a904f209c45a82131185209e10c820b11b51fce5f0826f17d91a0e2bc85730ba50c6e2bf857909990b26041800b16620c6c592806d16760ea41da882705762cf45918293059212fc5918b3d052615fc2b98b39096e1a0c24f8a7885932cbc59883b5075e2cfc17982c90fe5209e59d88178c0e23ca3f9c009160a28aa18dc08306362cdc0398b29166201d459782c7075e037c1da82f101be074408c8b2b03e2233218dc0df16462cc4041800b076a073c1d781191656205c0388b2f05e20b1c3f988bb160a076459d8b3306362c9a40bc4450af215f40e88b290a6a07c429588d88fe7020c598861f1646028c0268f188fd306c4295844a8fc7073c0e887e30fd2082c3f9430d806e1814186821c90271f7c48b450797fe1174604447b8bce17a4010443f80b23c621dcc611007e11ec628415d96a62fc45d881d906922e02041c0830772208c0ae43b9887e2d6453b83b5075208a4008822b056a204a0aec43f17fe2d6411f808314ee306c1da81d30752073c0ea8507097e2dc41dc8bb702ba20ac15a8bcd102e0a3c5c3882700760082415c3b503a6073c1d781d50c2600f41268b01004220ec181830b105620bc17887191d69205e5818bcd0c5a03845fb85198a062e720aec1d307520ebc0ea81d9170e00ec0108421181205743ff809506160704635415d80762ffc0e981cf0ae615f440b815f02ba1a7c28c481783a2024c3ca43b9887e08fc1dc8bb703a212ec2778c090f2b11740aa4507887e2d640418a770a0e205c3ca43b9887e2d640418a77076a074c1d481d50fd6008401e82b507722f323cac3b5075e0bd43ca4817887e08fc04181d3039e07540e8810d102e008404c84ed0fc61fa462087fa902f020c11f810d087e2d6453b83b5075200f401d82b5179a2e1c14781cf185e22e23cac23f010615fc2bc8afd0e361342283cc15076a0ebc5f082f30592) (ReplayFast.packedGroup 6 0x2fb401d8053035a2ffc015807f0de61cfc1128c1509761bd46df8079039e21640dc828d092a3af406c423d811e2fb40d68bff007607441a4842110c201040218b87179a181411e8bf700a22e7460e81a500021bd46df84a6847b023c5f681ad17fe0d24210886100862f34302802b0076306c03f88590dea0a346df8dd5085e10c411e84950a0a305c19984c2869306b403c8c1b039e07540e88c0906922f34159804301b612b42428c72869301540d68bff02ee01045c3860500aa00ac01d82e78e1a01fa0bbc1ad17fe1814015803b039e075403f88590dea0a346df817701b506b601d8c1b03a6073c0ea841f008a12bc6dc80db1c9a0a341598bcd00520b9c5f0822b10c20084604804d00da01fc5b886f31c3e0b7460a8c190c6206b2173c02900f2014c03f86f50de6375439f8e19044a176460a871516e20424262848885c70a3406d41b38566036a0d3c0231c55023e01d8083011e06cc03682e3034e020c0268bed16b22f8460a802518bd0b8e0d984bf010606cc036808f05c62fb46048b5917c2009419a42e3907630320d9c08f03663022167c3a90ae609a60b3823f8af20ebc36741b38106013401d8bed16b22dc4012846500fe1bcc39f81b3173a01c45f0861f0e2906ce60d8bed16e22d64041846509c63054321808f0032006c03c83a90ae605a403b8c190c5a059a0d6c789182d069e2328c0883472d8c16e8bd081cb18741128257059e2d9a047c08f17d9038e2548dd6811f020c03780750076214c047409197be0b1c5b7408f875e020c03783b500ea0bc403c867c8077306c048803b011e1fcc072815d010601d401d808f01ca057404187f300da038a072cbed04e22f32071c08f0afe15e407184d0811f00ec04740e38c8600ec1d9857d0fe618b45fb850301c609c46048b71173a2f3420e80550c2605740418b590036002c01280a31c6e0934125834906960a345c386950352049c16d82c101ca1c2c74186ff0dce1e6c37b84330bba112403e849517fe11646eb40e380762fb2042c8ff17ad00ee2b980e30076057416480850c4e068c3038083001609341a583a90d81068e5ec826f17cd0576021823e81c700ec7618b0517ae2f041368b308123306c04880e31d863a5c0ae8be504da2f520aec607055a20c40ae8043010a17ac32f8e1b09ce18f20aec04b1061038e01d88168123306c5fb80910c260ab455c8c16812300ec59d8bf7007602440718b9d02ba01d4604852b08ca2f3401481b100a21b920aecbf7007602446418c1881c7074c2bc857d03a201c41bc8371198214cc0d1409586ce1c6a048cb3b17c209b45e6408f967600ee0d6808f00762fdc171857f0af2181c31382e10c7211fc266403b835a038c04783a9075e2fdc0d98b6900c6066c01d8411064100ee031819b03a2075408182b11b5e2d44031819b012a00ec5bf81d9125e073c4098dd304d22e540d3889d012218f204ac09902ba0252134c063033624bc5f8826903b22dfc01d81bb012909a6031819b039e0744460849d17ea12f423f879517e506ce04781ad17ee2f6407183b503a6073c1d781d501be06cc03282e706ea0ac45a8826905ee2fe416787f111761fbc0ec802100762dfa134c6071c2a11fc1344375876a0ebc18f856105ed0b9e08b80df0afe15e426682698c0e15fc2bc82691c2906ce04781ad17ee181c07185790ae60b9c08b84751c2a0dd422c8089063206ca23ac0df06350dd6088811710950b9e071808f172a07c41d983af06f6037c0478bf70c0e2f642bf83b50af20ebc0e888d104a6233417b8e1508fe09a623b84c8835b06b403480630afe15e4268826901c60ebc04783a9081a06b4173891d011e2fda173c08909da204a134c8e7035908fe30982b3049506b607183af011e0ea420685790ae6020c01c81ad0136025422c81130367174c0e78805035706cc0d541ad810600e423d8b0104d2038c1d7808f075210340e981d5047e008411581ad0a4108fe04180e3075e023c1d4840d0afe15e421087e30336044c26441b38366082c1098838836720bc1068878835b057431c41ab839e074442288210432213a0aec5790ae611fc04985cf1025038e5d6808f8af215f40e8808f037e038c0ae822b1906208c29b8ec303561f142838c72835708ac0e981d50126024458080211d6a0e2c3f18bb6833312b4726415d811e06fc2bc857d02ba06643038477035a18620ccc0e302ba1084412808f03820ed41d785730afa2edc29081990a362ffc0d981ab097a12ec17b8c1517c22e1c5b882cf0a1224020d5c8250a4206cc0e985790ae607540e885cf0356055404880210ff2171c60641b383a2024c08b81550357119c606419981c6023c0df85790ae607441dc803f104611c42e7809902aa042c0e8855b173a2dc40f8884c82bb038c0e981d502ba066c0cc81ab0772377417385208357038c047815d033606645db81ab012211ec3e881d503a2040c1da83af090212fc27384ed05e6197c18988128357074404c8155007e141a0ccc1990c79066e082810b0105066623f81b282bb15fc2bc815d099211fc31e415d811e06fc0e08bb70a520ee42be85730a3615e429a8b7103a230245c38bff173a14240f8852b143d038e04781d10116018c03480e3176e0554031806901c6204429440e38af215fc0d5408f8afe15e4071823f011e)) (q (ReplayFast.packedGroup 6 0x12fc60540b3810a306c047800100320b7c5fd805101aa00ec041804d00fe1bcc39f86070ac2302c07280b280a300ec60d81cf03aa12b40cc810901b62db4159804f03462f2200cc57f0af203fc26380ff010a306c0478019024605745e4862704560004303803b0c8601445fd841f035a17f2028c1a300a22e6474e8bf28247006460d815d01fe02145ee805305c600640008c1b011e181c01d8bc9005201fc379873f044a302c321862103462fec20f81ad024617f20d1c02900fe1bd46df81cf03aa216411e81b882472ecc60380011836023c303803b0af212bc2218e6b036503fe00c82e30002023c01d8c1b03a615e42b981d50842218476f81a3004206ac12d80ff17fa09545d840ff884221840ea81d3004208a407f802b00fe1bcc39f8225098a048a07fc0ff17b5096e2bc857300a62f7c5d382558b9e06ce2e3885a8357108400088610356014c0278b6483570ebc210800110c20ed417882e303aa074c0d1802118a600640478c1b1dbe06ac5b58bdb17fa0b1c342886a835708a40478c1b1dbe1084000886105c600ec015807f0dea1bcc6df873f01fe06ac24a81b9085e20fc2b541ab807600042108861011e306c76f822901fe00ac03f86f30e7e18941718607039e075406d828d0c6a2164227883f04aa0d643598bd481ff073c0ea8bbd01fe08f442c41a3811e306c09bc6250c0e114431a4123839e07545e88c010052216403f828d0dea036c6df825a81ff2ef45ed8029186206e200cc12300760b8c0428083009a006400d8c1b011e2d54012807f0de61cfc294806d17ba089460586430c4204dc07f41238106023c0378c1b0ac20c6a042c08f010a0094013812314ca2d1c24c8b508247306c0478001010a009c014802b0c0e048c5e38b79095e110c28b8bd28247057460d40d5805200ac0e781d505be1e5c5e384ad0365021602a8001011e00ec60d81cf03aa021406a812305be12b40cc810901b60a34159807f0de6387c0d1885916d60b74600412381aa10b2081c1d503a20bbc036810281ab00040428c1b011e188406a837100aa00ec03f86f70efa1bd46ea8dbf088a06b417186070afe073c2bc81d5066a38ac2ec82cf09921c5c0d580db092a12bc217812317f906ae60d864300760ea40e783af051a0acc70c8bbd17aa2e8c71b851306e6103c0d542cf8076306c0e882ce86e3015401d807f0dea375460d8643088a15fc2bc81d10ce603e471584c90bb20b3e43284ef051a0acc0aa8e19174503560e781d501aa197406941ad8c42190c2fc85fb18a604dc48e80ff09de066209bc643059d021660d808f0ac2015401d807f0de61cfc37a8083083a0b8c047857f0af215cc2be81ad010a01c471585d90bba186c5ad8b73173e15d405186e7024e04da0d6c08300da06b2042c445010a2f3c2bb41ad866a06b207fc57f0af203fc33942e98076306c0e781d501aa034c24a828d05662f0430282e7885e36dc70c40ff81fe1322171cc1b11ee023a16fc47918ad08f624a82e28003002c041804500022fa4235808f18363b0c000800b010601145f48043178218140208b7d004600ec5eb805305cd004631283b5075e08f426282f08003002c04783b5075e004431382df00020bd41324001839e002c04180450082000416f8c1b05d20dc42bf857903a2131c25680d9051a010c011803b07520ebc1ba815509da104c409437596ee2e8c12c8bb086e315fc2bc8109098d0dbe10c821312810d9e106894885d3002c0418045188d0b7e60d8561011d004600880010016020c02180450046306c047803b076a073c1d78bdb177a2f7402a845f05be188411e82f101f201fc42c86f5051a36fc12d80d885bf002c041804517b62f7422f8023035b0b7c5f140118002002c0418045011e00ec60d825100a6311c0d682e900222f3c1b386f30e7e089412b861f18150d9e011807e868f15e41d786d085d3190c3108c6d0ce208f20d6c00b010601140008c471836023c3038079007606b42418e1484d3187c71341ad8046014c03f86f30e7e387c1128df5181500461da83af05e6020c0ea81d118c6042408140018016020c0478c1b0002069c02986250086010402280230022004c60d860700760d1c0d6826916f201fc42c86f50de60a346df873f0372089424a8523171109a6022834700a6008c01d807f0dea1bcc6df873f044a129c021803b18361764302825717a20b0411ec01100260ea42b9864304d219ca0d6c03b18362e040db87a71802300c32185fd0d163012000c08f0c4a306c3038731011e002c041804302ee06b40228023007608f41a481b700021bd46df8bf105d22f121a4c57d0ae6002c04180450082146c01d8c1b076a073c1d785610a3e1c6c17a870f11d222dc09d813f11420e24471423d811e002c04181ad1836010401d83b50af20ebc2b98b850ac21c6c17a85cd0e1e20b20d6c1770016020c0218041008a008c01d8bdb16f62ef4302870d171d069e31286070e6105de1b7808f82ee023c60d84591b7211ac5ff4177807608f45f081ad181205dc30f81a682ef08f45f08053011e2fb460d817702ba2f320d6c23d17c2014c0478bed035a2ffc015803b1836073c0ea8349001601bc0bb8b7100fe2f3437a86f3056636fc39f80db1e4212543e343498842023c0e981d506922f34114804300410d26047823d17c2) (ReplayFast.packedGroup 6 0x9920c2c5c1030910d60a6815900410d962cc8364885f26740ba8960874f0ec41d3835282db25fc56d816d14150cae1958694885b0d4c1aa80470495106e44988970bf90ed61e78d9f1b560cac2fe435b85a20d6c0fa42ef8d520bba1d7c57b098d0bde246848f05150a1e14382f681cf36ac07383b68013010c004439b86560eda1bcc5e50bc21aca164c2c906ad0dd63e0873886e70edc6d582850bf90d261e7834886e300740cf436985020f3c0008da305690d9621a84b086c710d40a24349856e0cfc1db43458b821004369431b8cde17f2177c6a50bf90ba62738e0485cf19ac0a042e387f20eda0d1c3d103450b760ba85ab03ed0b3e33082d285930ec415e42b387a23632157c5b7099909a61388574826f04ac09b40a780b2029a072c48b01c905de1f98912804705dc011425b87f6247a12cc21711a5095601386ee849f0f0c3dd423d805e0aba114c12f06d106e602c8f2083671ae434441af878a048a04bc5b1012d06b601b81b883570f3452241a38b3a1eda0cdc0410f4906661f98e8e82f319e430d82cb0c82199a068c1cf01a105461e58150810b184c0424067868a019a0bbc42110c1057623e8f1e826f170406e80d3030a18a4359412b87e60a7a091c58f156d040e2c78d2b156d03fe2da85d081cb3c4425940db8b5605b40fb40d98b7e035607b8d9281a7170420086ce81670bcc17a80a91149025e2c984e88123012428788d6811f16840f5408b8cba37ea044c4011e19021602182b3049d020e1b2839b06c5019e095841a809b18642db84770c1614ec78f859909f2133a011c60b08de1cbc03a84410f7e00662cc848b0445004610482111185000660d83b503a60ebc0ea800100320b245988023164a013459c808300ce2cdc2108edf166a119c0428b2f05e20b1c008808910c604dc0104089800200640338b370106306c011808516622c9459782c7009a00442108451075e0ed417881d303aa008409087ee802315fc2bc801109990216000801901060b240338b37084221840208b2706922cca033c04d004620d2026c00100322cec01183b5075e013417a8001003231145a0404d809a019c6f680838002006459d40678002006459d80010032306c0118b25165e01640338b3716620b2401d8007166a117474a4067834e2cea026c00100320b2460d804d08b236e459a845d166e04dc59d404d803200041648c1b0016066459581d118c1008e00080190592306c011800b009a04240cc404d80020064011806f166e01ac594806d165e187c2bc857d0a6a0134598803b167211843d48097167e1e845a187470c5239041ac873d1681008e0008019059200ec0e880671cb20b040118b3901062cbc4078b3708c20352041c02300ce040c041402380ce000400c82c90076306c0e784ad033212f425580d9004601040218b37166a0a345938b2d08ba0962041c01900022cfc59882c9007615fc0e785791672131c33f842110c2008c022804100862cd45938b2d08ce1424302817908620a343c780d90efa12542e284dc80cf000400c82c90af215cc0848b391656173c2e3801900022cac01d83a9075e104c41b401981160064031819a8033306c0448459010601a403384270032141a033c3af076a306c04580890106019c178808700ca01a401d808507722fa45b58bdb172e024416381af12cd02162bc857d0a6a0ebc1da82f108b200ec60d80b31b720214603808f173614ac51a4085809a116401d8c1b08c22db45aa8bdd1812028c48e88431815020e22c815d076a074c2bc83af0ae6075404180851b72173c059842110c2008417880d308ce2fa45b58bb117b6171c163886681a70ebc1da82f1039e07440478bb510ce21041068828816702cc603846717f502ce22e846117f902465d8845d17650226045815d0076306c2bf81d30af207540448083010a024427081d102aa2eac5b083af0456273c43182c7174d02460ae857f03a615e40ea809309c20ebc11589cf10aa20345d38b61058e2eaa044c3b50af20ebc2be81d100d202240338065010e0bc429a8a3113ee068a045c15d0076074c0ea808b012208ac3f58020812305740ea81cf0116020c069828d183639342578495024605dc22c803b03a2024472c880f0582036c05980e48123022c041815d1836048c0bb84591c9a12bc04881d5076a074c1d782f101fe20fc3f787f1004103fe01d817708b2306c0ae808b0106393424a84af03aa073c069828d01fe02cc23b8bfe811705dc01d85790afa01a4033808b00c6019429a83af076a0bc40e888e111422324475816d034706ac5c9417783462fb401d817701060ebc03383b500c60bc447081a310a506ae5c882c716bd068e0bb80831836006648e8069003103fe0ea81cf01a60a3472684951836048c01d8091016603fa0bbc15d02ee0262059c605016505de0ae8c1b010a239a0aec00b0072020a091c1cf03aa0acc06940ff97f62f6c75d8b6a81cb2fec06a8bda81b715fc2bc85730afa3c245de80d580c209a2059c03705cd02465e08be9006e0ba2047c09117d50216089819880a300dc3028e18803315fc2bc806309a1000660d8001003201440478c4705be30f2028c1770033306c047860700320144312873080a3306c04780010032035416f808505c600ec5fd80510106013403f86f30e7e02cc0368bdd044a))))) (q (q (q (ReplayFast.packedGroup 6 0x37241d682b50576011c4ad41b394b61ebc54183c105f609ec567864f145902ae1e5893b0f6a2a9c0e783ef08260be418c87af15060f0413d8a2d1b66193c0558921159d05c60b8870c82e709ec169417183b617cc28b817102e6297457081b303f6027c3d98aa9060608d46a3863d09de3514340867b1a9215846a5423585b6098c3138d6083f709441298aa907e226aa0d9cae1064a29744f783c301aa289c5428233060e0f343c087b5178632e44a58aa882e71b540b8c51703b617cc06a87c5164227b452d8a2515be1adc1e185670b5a0c941e684130f6a0eb41bb8aa706be0cdc3b787730eea1dc43bb871f0dd61d3c39687db04fa09fc3648665059a0b1421781fb0b6e05a40b9817104e622544488231046e08d415b82b50dda196c32b80b10bbe1e7434381b3162e106c27b8e930c5e14d219bc2c1066d145e0ed85f301aa0be418c83170b4a0cdc28b8a5d13de2a145548ae1078608cc13d825304e61d243a5875b0ea619d416945178be603540ed8319062e1b5419bc5a50f8a2c8452d8a83154e2b7c35b8325099e1dbc48141db8e1a0f340ed88a28647166c6ff86c083b729cc2f9831706320be406a8323155229744f78a27150a268c13d83c3041208cc09c83cd03b602dc5888dfb0c9e2ba414c43238daa17cc18b831907de03544f68a250f5e26845538a8307da082409c827b066e0c8c1e6878118ea2e8c0b083b70b36292436080ab0c8e1aec28b8a708fa338843108e5c8f8f0f2c2a6469393461a3e513820913dd188e104862281ab16fc1f980d48be724f436a893a848f39c412381e48a9b073c2f9442f8a9a2b7a0b6c42f02d9007e00f868e8be7168c247454d944a2b144848b1c8a5b04bc1db442f8be610ba00ec01d065a15321bbcaa70a5a296a1a4c401039e0f641a4412f86ee04ba1a4cdab0691079e0f3824d0c261afa09dc13b157d1a0e0e88dab0d050cc61fa83cd0a42182430386be825f04bc349833086c30f941b045a987ce16a472889028f3b0f0c2c6879c8f8b072c0e689ac8f830c942d683eb02ea240c4b281fa8f7707b40f182b48f6f0f9c2d44449827a11244a8413d827204f23d7ca5b04662a0a3c0c781141e1afa3d5c23319710eee1dd833a8f4f115403b46918c5e1a422b3c3e507da2b82267c27b07821baa098c5671c0103462df81cf1b561684068848b0262133a347c68f06351e961eb83b68efb0f0c3be86ee8f370fec2de87970cd21b4a3a3c6570cb60bba373c9a10acb153c58e43a187ea1d1a19bc1390786072c37383370aca0e82373c3c302721b9c12747978b7a17f4177866d0da51e563558e928f1f31dc7408e6c86730c9419c416f87ce16a40b78e52803f17e400f83308f130ecc725470f8d1e1c3a045c3d7011516a62d486c8827b04f44f4477d827e1b323a3c3c908251cc636f8a248e5f1b5452e44e387f6138a38bc13f06751c5636a8aa8889304e409f89968247290c22481228e1f166c35043a18ed20e82386cac50daa2b1a2d2c5a5151a0f9c55441db878a2c840ed89a28947193c3288dfb15750bae1e6841083b704e40ed87230eae128a056c2eb01590e7619683b685b3183412642d585b20e7416a41f587d207d2377c3c30b1a04fc0ee42dd87ca0b72373c7210ed20cda1b0c1750b560d844b281f68d9b36d419d46b987e2328a335c3bd05310c6e335831a885b0f4c21686c48d67381c1a746a587a61a7c2cd86c483770fb441e403d83760d3c01e83508d130f1c2f6c3870821157e2f6855f0ab22bfa2f6c9970aae262a298c5ed0c6d134626684d109ce14c22f9c16f02d62882179c5f30bd61aca115c22d04560bca1aac49104450d3e1a88355049502b6056834e8693168c0e78a2d0692190c06e46838b3e37ec32a83488c2f14042c044cf8b7e369426741f58e4e1d6c0fa82d102d209441bd42cf84a20b3a1aac3510c2e0d5226ec5bf09b90b8e19382e28cff1b54513467d8daa2a1233cc9a30daa2682333ce03163910b61a9861308591936224829c8c730fcc4f045d3891a174a319c49b03590b5e1f5866305ad12c62cc84b08b4b0f8c1f58ae08a270fa4393875b03f20b5c2d285128c63289c36a8a248c471b544f646198b6a2862246c6d9091915de31085768b6b19a42da45e58a862bca2e7c58d0b9d17763bd834d14e9176609d8aee8ba7173457b45cf827607722e6c6d515f10d2606980dd0b8218a4247433f879e0d2415b857306961b12152c3cf067e0a922e3c5bd0da21b3c33482ee8b6b19b440e45b1879e1a7432d86be8b3b2b8436a8ade8b27297436a8a5a8aff16e44a3457d864e0dea152c2a5076d15ee07e81fe89a3122c26845778c461b4a2bac44f0ad716dc26343af8b6e0eba296c25315bd148631b8e210c461b3228cc4250b01144e33086d08a1f255c45f86cc876b0ffc1da4507953a094c56944e992ae13a2281c5ad1c0113b6038880889d3372c4ee84ca89c71aac36944e182d207da26ec3ab0652133e07e8d92895f111429643b58cde19ac1da43af875e14d2255c4910cd21932254c44f09050d6e1ad856703f1128e14e864f0ca237ec588448f9b4a059a1b1c69f06c5123636f8b2087fb0ff466e44858852128a23dc285076d0d6e0e687270eb60d6c0be40fd81fa399223acdcd1521117e0e983291b3d11263ab8722873f0e7c168444180e2) (q (ReplayFast.packedGroup 6 0x322c12680e11a591016009801b08b202642a0405787e6125a01ac405006a10143f085910aae21d2018c435083e10846bc84211ad60fb42a084590842006c0098099022e00c46af40358ab621e2018c42119d604340898c710842313c05180310bce106400d8013013600d43bc8cb3191a1ee402b812703b203843898d350dc6093446787dc880b150422c801b00260fb404c8117086a177c22e84211abe101467545df883e35742028ce68a9b180c2ef43ed8a9a108422e84671afe0fb46b4454d8d2215341f6c0130036150422c85ef0bce108420f80350ef23a1c31f8539028a17541f646918842107c6bc84611af51536210841f0a9a11846b24541883e10842a0843508ca11ac6bc46878b7216022a0c5e70bde1164210854108ba1a1a2a0c41f08b217bc2f3863518550fb61f6888f0a82222a343c63518591a0e2f385ef0842107c341443588b217bc21a468389de120631b84808d03084410689528bd717842f5865e8ceb0154014873689ef1a7c27b430d893a0c32295cced0a56325a109c213104d116e22d8ed50c6510c601b84308be716542f94665822e0272008c011105622ba102c205010107ce0f98d1e8ca73a7c2a84647820e3952320c4210d2118be6328ec880ff009403f427f84fe236c48b820b11850b4e16987cf0c1b1834107820913ad18365088215135906e630f826b0372365c02845f3879a1b022efc2911c31092630682ad0491169633b8641052a194a2c5c48b1bb510ce0dc84330e021d0a155c02910a1002615580088acf14942a8c61f1c7915366b4845d1acd151e3d78ac489ab248c26a892c8a6b136c48d451f822e027a28bc3cd0d7d141e1278ebf01b513de19383891151128e36e88c488e71b5c46341418caa0502224c6590d361b121b1c26304c21784239415782ae0d8a173c28905cd05de1e4817684b31824760422b8786096202fc03700bd02ce11580b2887b0b044c44103878a040a21ac5e70c7510be2178821042e202a217c20d0422201a1f6c5470aa2222205dc14901750f3e2db853486f715742ad898e85330a6421e43778bc2115a1b9c3d30d890dc61d583a306a50dbe2d186c486d70f1c72240118b860042171c1d105c50d9e21a8d8c8177140405d429980960a62008c011113e085c45a40118022083444e434f87a62074362433782be0d3a064c0c900410ca619383fb06f502ee19480ba85ab0f3c1b9421385aa084c10c89a685ab27d410689b685a70b5416982d512b2085c4d442d584360dba169c21106cd0b16308843a840f15742a48206824b0c9c09242b79a42353c1368c2885330f3c0228049059109fe3ef8219042622d2047c0cd011d08d62ae823484fb0f8c48142358aa6260a103c5531329005600a8370830f03dc0c34165802e002c0b241fb88021a0a0b1c59b0b7a105c35e86c31bfe0e8c33686d082470fe406c40ab81ee1f4a023c0b70ca2048a006c0471b9a16f41fa8dfd0d9e19a433680ab001a2b1443681db14ce058c3e389ca83b70fd4103416381aa281c6e68a8907d228e4436886f0b7a37f433686690cc20fd436783c502c62ab412981730eba1d4c1e684a302ce290c2cf80b71575058e7018ac103b6153c4bd400d808e16f46fe86690cda0fd4367800d039e0f2c6d5854c801b011c6e683f50b7a37f4334866d0156081c1e680471b9a16f41fa86cf1bfa19a433681fb001a058c287841305f208d44e2886910ce2a3453182330f020cc40b383231a0a167c5508507027e02dc3288a16846b011c1fa8dcd0b7a37f4334866d0156104c17c800d0d9e198406a81630f8a143c01d87811b56123c2cf859b04fa0fa411a8a69137e29ec19283c3027e240c47a833a846b08cc1e0827b046a0f044e88ad315aa162c09f871084fb1f144d689ff141609461e1823304f60f8c11ac253177e1f5a0b1c85d10b626e451e8a2f07860c941e681670646167c5298a51027e1b342c5400d808e37342de8dfd0cd219b405583f50d9e08d40e783cb1b921ba4208831906d600741db842b051607940f5800d02c508d602385bd1b9a37f4334866d01560fd410383cd046908de65d870919c108d602385bd1bfa19a433683f50d9e08d470186e900761e041988dab091e166c0b08449190a08cc53f854314f508d67018a5703b6153c4b541fb808e373455385bd1bfa19a433680ab01aa28941f48a5b07ea19840fd8adf06ee0c9448187730ec205cc54182078792244a0b9c2fb02e507ee0238e030dce076e1c581aa81570fd436787f90f8e23b449d89050606242c1fa86cf1bfa198446180ab0a1e243c19283e304a6240c3b787730e3e1d8416982d504f209ec06f88fb0792076c46d81fb03e200ec19883b7025e32ba0fdc7fb0ff21bbc191893083b70744296820681571fec3fc8e03126a02ac1e4832302e3150c49840ab927623b4482830312160c7c47d8233079a1e041988d12808f1c340b883cb01562c8449e80d5108e289c58887b5039a2aa41f481db008e29745548ae104a60c941818a85048e08cc1e0827b0ca22b3c5e18bbf1b66147c4ab89dd022a132a0edca5d16420f2c49e87b515520c0c4238b1107de104c18c8a8504660f0413d865105321dec3aa8135128506ce53a88d5145902ae36a86b702e20f2c49d80d5144a1ed40e683ed154e02ac56f83250366011e065831903ca) (ReplayFast.packedGroup 6 0x18140178ced04d60a3c10e80a30e6a0bb439f849d044a017a030c15d19d211ac679815d19d218140148053005e33b413582691872018462c84bd19e20aac2ab885919ee125424d828d0a46001202fc05f19ed0576679802f021b3ac46764061805e33b4135860500c215340288005051a0434679852302ba33dc67884690555057601781a719d9043624a84ad0aae33c2030c0530e6a1cec39f86f9044a087c67b846900bf12ec678402f80be00bc2328c24805f017c017845d19d100be02f802f08c233c2017ccf302ba125430f806104d60be411883b9000e001461c8293047600bc219873518b21cfc11284bf19ed017e67981b9184a017c678847f021a111427b82bf19c906e6014833480bf33cc1358ebb18b2018c0dc8c3900723c9408287350f16017c4978ce8837309ac3d48cf7061a33a423e86211d0e33e2086c61f04d6044c0868c3918b20a3c017843303721254674815d19e501763de805d09ef09ac29c852b148d0aae1558e350891127e035806f0a5510c60db81b118f202a464b439d89f6162a1b7c3d906dd0dd610081ff0ada10c2178c02b0c5d003e007800b033d097624f860304760dd42d2401b87ee0a04178825d07ae006c24381d30739006e1eb83f7050200046f3801a831b16e40c687948893014c2ad403d87de00f21eac3d309ed08be2cf844880cf019c4e9401d83a6007200fc22f003d0b161ea87ba85330b1414c436787a20d9a293c3fb0a4d09a6017826889bb08bc26e44d587f613520a0c5b91bee050428642af891613ac15745f78b72143436745f58dba26ea2f8c6dd11dd17be36e86d714bd17a62dc85cf879a0fd420dc5cf1bf90bb601782ed1c3108b62fe841b0bd221ec2f785fd0bd221ec1e6822d045e0edc01d885e8bd31b7420dc41b0bfa17e4116822f10ee0f3436a889907ea0edc01d885a883717d42fb85f10bd217ec20d45fd8bea17dc2f885e90bf61b7c370841b9db6106a2fccedb0beb1ff42fa86dd0ff117d63fe86d5152a20021ddc325077517be1fa86dd0dae226a149c29318660a4461a45e785fa101a2efcc2319a609b46614293852a0a4c65c45db8d4e16d217ac2f5096e0bc2144c17507ca36620a0c289028117462758d3a879703dc781406787962b7c03384e58dc22b321e5ca991221019e0338adf1db62442033ca75145a0f2c0e7877b1b66019c48887b509ca0edc1fa85c68b9f059c36745c78dae2b8a286c6a70d46108a258c59f089207442df858b09f6122c2668e6f096201ec28686c48963122c2668e6f00f612c21f6c44f079d006e140801b062a0bc46d483ed0569134624584d08b6716cc1fa86ce8b6b16e436545a187a61b022bec5b30b2a1b3c0b386d08af7165c3f345638cda19a4211455b84de08922abc02b08d2014c61d40bd852602f2054c0a90082004a284cd9308630e8c0f541678c521b0c321816683131814284843080f7190c3158422804b013c012807a830306040c480c28a8316f42488669099904260848e548027004c2ed436780260d9a16ac01305a90d3e009834e8647004c19141638026058a29ac0130e8d149e00987968a3f004c3cd431b80260c6a279c0130b69139e009857a89bb004c26e44db8026186226ac0130b8d03f600980fc876b004c1da40e78026039a177c01305dd02ce00980b2896f004c62d4195802606520a5c0130295125e009881c890f004c4aa44818026392221ac0131bfd10be009856282cf004c0b34423802617f2010c013004110862348632883f0ac432344198916375a207c87f094d103611e8e2f00fd0aae02982aa8537133c3c34091896e024470740c984660a6a061c01301860322202c013018a3aca1f6c0130c26316a15bc00f1cfd026e66c8c2304de334a00dc281062a0bd2009c01b1196004a00dc01b013509362e08dfc81c30fbc070403d870e0df2018c3f50079006e4658013003628640184155878a173a070c3870149011e1e28046807b0f34207401b8036232c009803180621a0c36b88028063232c0098031110a1b6c441401b9196004c07082b700360934217401b87da0554211841f007a13cc2d0801a807b0fb42fa85e7007909361f6824d02a90fb6465840d00250ade3e98155097e0fb20aac0e10062055405587f481c3101407084e701c210d42f785e70842107c269848109a6232c00984210846107c15b85bd0992167c2598da5020e0002070c8cb002600c420c80e109a60fb220cc419097e10d62de8bb51b4a232c21a8012883316f421184210832132221ac5530dba166c44644199196004c20284ef081b1b743ff409b8dc2026a202c8cb002600c436e888287db17bc2f38421083e120215bc7ff09b61fd2125c4d509b214d201ec92907d9006e06684b28027225c00986df10f1004e006885d15ce1fec009888b0ab2207a009c3c70bde006c1c6881504ca092c19383ef0a4e15f400983190079092e00d85ef102a0994434838d0bf221c41298d5303561aba009c5ef0bce006c00989c3081a099418c863704960ada0f6c5a1019a07b21f6c65f14590a7e200829e86c30c941b0424d8bde179c210841f012618dc24340e191021364441409b8dba21f201ac5950ba100c600d801308b2150404d8435006a00c422e83ed0a82179c009841f19ce101408b810d0226147c6ae8c6f189a06fc0e0838d1962))) (q (ReplayFast.packedGroup 6 0x96a00dc315003502760a38060812b0fd41e6859f012902661ff83151b61006e116801a812b08b420d4081845a173a03fc22d0bd101f611685f680f708b40a04077845a02a2039c22d096101c6116818080df08b403d406d845a158a035c22d0a190196116816680c708b42be4061845a101202fc22d0185004e116801280bb08b41b3405b845a0d3a02cc22d06450156116816280a708b43204051845a14d2027c22d0a4d0136116851e809708b418d4049845a13ca022c22d09cd010611684da807f08b426a4039845a03f201bc22d05dd00ce116848e805f08b40ca402d845a052a015c22d092d00a61168486804f08b421a4025845a10ba011c22d084500861168020801309ec16b400792ae22fc365400599e6001c674803919aa0024612878d004a332c0178cdb004631e467281c1000a1de404e866500d204446788ced187237d4751823c800b00e466a8025199600bc66d8009184a008c63c8ce503821e340038ce908fe11dc6788ced1bea1e6422d8dbf000a06b411e8495187204440d04023807233540128ccb0f1a0024612800719d206243c58e1f0c7a11dc011402580123094672841519f100260038ce908d600246228cf8801300243048cf8801333e401c8cd519ca009424c8ccb04da0024002800719d218040298531069a1a84282851505e206945248396804b00e466a800719d20024002860118f2129c029802b036e3ab2004cce500723354004826d04de332c66d8249069633e2004ccf719ca00e466a80530012332c24c8c791a3e1bcc67c873f069611241248cda801300e466a8cf70c3a3394029800719d200ac5dd802f0c0a336c2078c79001233c40128c39014e316425e82a3021e33b43f48c97037a009c146853f1c31009e035831f06420b04172840b04ae0edc3a282290f3e159a012c2b100821c1408a84ad063e04241f8828701ad002601c8cd500a6001c6748605081e31e40178cdb0c3a00ac206817b187231641588107001221cc18f40239bea33b2004c00719d206b424a803919aa00bc66d8053005610342108c39000a0104291841f19ee05ec62c4007800e309467980091dda3352004c00919e6001c612847d0046336c01b80630cca07046724023801233cc0178022800f002467980070047332c24c8ce4800f33cc086802919e61194003827104da336c66a8ce505c23a7462c8c9703620174030400788ca01542228029000e325c29581b10409001e0038cd500ca33ca003c00919e61194024802319e2001c16f8c39000a180c14a8674804700a430f8050801333cc63c8bbb006631640048cdb005a33b4237804d184a009c0118cd5005e09bc665804b00be071c0398505192e06a409382550dea37640a182d880472eec0268c25009e01d4011805f008a332c61c8271051e028c04a80a3004e1c2c74186ff1baa1bdc05c823902720092016c00919b600cc62c8c79007e33c40038c39005a01640038c39014611e4305802f1996038c6eb8005092a02f437e87c31c2a05e467b403f8066316402d800919b6182c63c803f0c4218ec222845908fa30940138335036e335403e86f31c3e02d429580659d3a339201fc03309a6111a004c03318b2182c63c8bbb00123094026803f08fa38546768cf7083a016c30d8063000e17fc08b8c3919aa026401680a3044e019464b852b024e1132031cbbb009a3baa004c03318f2009c0db800918b2182c031800708f238547588c3919ee33b423284de80c73164678846d021a0186027807d0de6387c6fa84b519aa3aa467b400998f206dc013803318b2013c0048c9700e601c46768cd508ca3b42004cc79036e009c019807902d2071403c80091996017466a807704da189423789691cea11b4678405d98b2013c03a8ced0a5611943724009801601e4004805d00ee14e42958627115a39d408d405d801220c4312846f04ce39d40e384191bc900ce63c803300d6018c037806d192e30946768cd50352009c24f846500c238a42a84033977600cc665805f19da0aa466a8c7900ba309401381b708ca3b4a030c05300f9017e025846f0f7e099c00c81c680bb11f431e403398f200cc02cccd50073096467c4033805e336c01b8c2504da00cc676846f098a12f467b8cf10072041c61c825d09e20012019c02f19b600dc6128033036e11941368eaa80a3118c7154039805e336c6798037184a09b401480530c1611b401c846f19da1fa464b805118f2012409480590a4a194c2a8844b06b21e840d286f10df607f42dd807f0a6630e427c819b088603440af4059805e336c6798037184a09b4014803908de33b43f48c9708da014463c812900a62eec02c86f300fe020461c81a50862066c730819f07f236aa02cc02f19b633cc01b8c25007211bc676846d1e4901460178cdb19e600dc612826d00a607ca01cccf3005e336c01b8c2504da11b4472403780c6042c497402f977600bc6768061184a00dc674804d19e500de01b805119e100de01b8c5900c230940178ced04d6119c1868c3900720414679847700b9014601b8c59005e12f46764037858e00dc135805919e233cc02f80510e721d94342830e80bf00bc6768061184a11dc31282911d8e001202cc061184a017c61c803900b200bc676826b0976044c67b861d044a1d046ea854d00a2001414684ad01ae028421f405f80b2) (q (ReplayFast.packedGroup 6 0xae61c88c94856f08cc1298cb6820f041c6d942ab878e067415b8327070e1aca074c0e900990aa6074804e81930c1c064424b8dc2092a152c3070f550a8637089d8851f166c54b81408187030c6e6828e84e31b5c138428f851e09aa14cc3f71c750a3e14780c30487373409942298dc2284a099c6e1045902ce1ff831508be00041ff8315050208a40998725018e090c059428f8f96030a085c45f067e196c0008369073600a407882f48187042408580c3037e084618f815c8187042406a810b0212030c108807f0b460a3c36e8962851f1b743404211821604240618217042201fc2d181b882e70f8c12981728217095c084828f0216030c10882698dae09a2147c1090186095c10b8473042e084406a89af0db626c2130c6dd138d030e061824f8aba1b744bc41c58dba0982061c1090186160c03f80c30b0604241e686c30d82183c0e2824f037e0a8414c424f818607142c18109079a1b0c360860f0b0e1624147824f0543197c0e78354838b1b5c0e242998b0e162436b89e6851f161c2c48929049d090636e8abc81d71b7449640c38212090407580c283e71b7450040c38b72030c0f942718dba2a1a120c26b01d703ac2ae8240849f1b744f242418dba264a0eac6d70dba2c4a075c10903aa03aa0efca7d02ce29aa0eac07f0b4616e406181db0aba0902075c1090dae03ac06a826881d71b5c08481df01d60a540ea8a2d14ea183c32f86450b46073c11140eb83be095c1e680eb05222b9c05485a7051e380436e8729163609c454340eb87d2169c12b824f0e3a1c9c0fc81f71c02037c0b4829301d60dea0efc1df12520a5636e89f083bf077c0eacae703a90a4e36e8ae283bf0fa42d3825703be0a44127871d0e4e07dc0b483ed06f50a4636e8ac8851f155456c428d835e02dc326428785f61eaa138c71f02a909be2d1807e848b18b422040238052060415d82b9050a120412280228483154c4a68999008e25c20efc4f903bd028e10a80a2847b24941204127824e2862042c3c30479010e02180848073074401c400985fe0022133c1bf02b501a6238806883cb0c4c1b541598412141a084c6e10aba1b744c340eb889e13bc294810881af0b0c0be40d18dba2a4a057c3d30d3a1afa017c5bb01d602bc06280bf01a200bc10040af8b7603ac0ac80d7005e0344057405d9b6602fc49485a3039e28b453a860f0cbe124433483550622017407989d482b30f440ac81e484971b7457640af9b260eb40578508844716dc11187c8821f15dc08742419cbe01ba0dfc1b10f6609ac0d885b9018606c41fa85b90d9e1a8c353826704de0e842e485f1049627841e48411007606040ef82410d7e0fb477881bf0bbd092e31e808b0b86092a137c5b91c06001a133c1b104d60fd413381aa84db0a941a586be84cf16dc70182670da109ae36e86d7127d043e087863484af1b5c36e89a484830f2415682a104ae292435f83b7048a090438742698dba28a212bc2ad0542079c12b86be84cf049c2d8839284c31b5c555412787ea049a125c4f5049633ba12ec6c30d7e166c1cc425b947e059c52a42238b36088a12cc5b909c5092624484830c163882016c5b7005904262db82590996132475c853d02121ab41244259889e374212bc343076d09566e589dd12ae098445f84ec84931924339423d864a04e419d423b87ae166c0a086c10cae009c11cc66d0bb508b636b86dd15f508a62dc86570cb60ed40358df6844f3a0470342258876185414c421f80d616d210ec59f00b50816025807a83bf0f5c2b784ff0d82077c361420389fe06020e9c1d30c2d07f624584c701ca01b2084c5b9021102ce1da80b2836b15bc0da41f38aa6157445540af8ae202ba0c5c4ff0d29060e0c5818283bf196c35041d58aa615744cd41c58b0a07120e3c32d0f4907162c38b0a838306dc10684a283731b744d74183830600820dbc6dd11b906c637086dd123106b6706851683531b744f5415f84a6057a0d3c6dd15b9068636e8a80833f1b74511419b8dba1b5c58f4085949602141b7419594ea130c51641898922009a0c0c65b0cae008a0bdc16d192905e636e8af482cf0c943be41638786077a01cc5c10b1613f41ce84010071057e667879119c104b60968de0826f10040e883cd049a04dc0568ee501a505761fa8dc482b724dc0ae815b0dbe009448a415d92721b5449b415b926a1b7449b414b84860d4a0a3c5b50bb600ca0a1c06500de14ca094c5b9025105062dc84f90b361af4361869b02530e8c1d4807d0c921b42093c66900f9046e2758ee88227122c174411189fe0caa019c6d1068e0e8c01985810c8a1b0a022c3d70d4e01ac015865b04860b2201cc437087201b401c804509a20d12016c5990059043e304860706dd043622a83ce81fb16ec07e41098d560424271410b8b76015c1f98db30ef601dc1014109898214f2082c5a309f21a7c0ad851c81fb168c07b82010a1222f405f802e81df168c04040eb8a0206440a68e2481c716e404a40818b7a020206bc37501a303bc07580208073162c27e80388187166c04040bd8b7a0252034c06906ee14ea041c253010502e61f78688816b0c6438c40a987de17b201ac5af006900b6245822309f207540e9802d031611544a2402d805a008421c851a814f185435e40a3877e34ac127406387fe018a050c3270712) (ReplayFast.packedGroup 6 0xe1401b8053014e286a00ec7870e3e1e143ad87270b7a13ac774854100ea2a8414c827b0b5613842de848b07f6167c00e806500ea0b241d9832f0a3101d62cf806500e900de32a8659006d028e02f8d3a807f1b04361860f007d01d611782c70551013627585bd09160fec2cf8ee90992019400e838106fe01d4197805f009902262a78a20809b13ac072804c803f19c408d4007891a028c36f8adf07ba2a0c0038a2508061254000834913da08540d781030e3a02943b68aa701ea02240b48d99003e2b12060c6d91641028e2468403092a000402cce030dbe1592003c0070dbe2b1420184950002007e5738559162d001e20185d30806125400081a5066601641c883e1041e073400f858f01462ebc0528dcd000e0bd4531401f80b20ccc20184950002083c06083ff0dbe019c4f682ef039e0f645168a75032a2c742f5860f0d2e15fc00f80e681e3019436740c186661b7c1078a83154e0b0410781cd00ce04c4003409987b2091a02cc3e10806125400080990b1e056402c848c8133026424640a5860a0bf4541409981321b7c51689ec81331b7c01f89ed0c1e29d202dc7850e4e036c02cc6df0ccd01162b484ae807724a41884001800200ce58786df15d500a601d8307019209e414e40018002006e36385d2800f2a9c5418ac505362b7a000c01b03d600cc57c89811522000456580071482094c04c838f0d4a2bbc014854315e6095411280a515c900a63528aef13020b6c2a18af30176011406380c10052060c0438244808b0164353805b0ade0a0c02281bd021a052204ccacb14822a4412980990bc2098c6a98d4f06f218f43058308813b23d41444007803607ac0198af9130202ac50885bd00022b2c49489d70cae196c04c809d028a001c07841458b7a158436540f19252275c4c080ab1422195c32d8a41013a2a441298d58813b2bdc5488a410606094c16d806b0d6a334c5798d4702ea0ac46578c4b037a0764644409995962904548825300aa354c7608d7280ab22fc35a8d4e80a30f0c38b40438eb61db40f8400187ae0004327805900862bbc2a1804f9c062bca021c59b05c500062de800107f60f5c0218389064e013c60d847b013a0c9c1eb86a9006e00ac0a5404f80a20272021c92913ae0f5c55880430162013c04c8af70f3a1c8c3bf81530a862b9457986ab0449013e1fd83d70cae196c15882a7009d010e00083d71252010c02a809995de166c36282c700b30a1425540559562275c1eb8505027e015402c8399013237ac64740998a0a0fec0b281bd03c6099415e83b1070a1aac2f240598d8a32446c2856f037a18f41f685e480ab35d46b783991bd5010e32d803e80672be46e68af900b22be457b8a6d0ca22a4402a804313ae163c05b83c514861d640f481e1026a1e0c3a8876d0b7a2b2c04c8af3031208e4577815315ca13bc2278225012609241d785d70a5e00ca04cc2890a860bc202aca6d15ee2a4432883111c06275c05b8af30b1e0f14521803f0eb2178c0f481e1026a150c57782c700aa18440a2405981562842021cacb1b661dec4ef80b1026a2ac41e0832513f2290a001c1150005006e02186df1642006c011c0ab1449006e49489ed1642082c2de801b15be0bbc58e823900b20c3458b401b9642380c1768b1c80030ffc18a828107ae006c0788001038e379c011825f0cde0262037c539036a01bc361424581e61e9a112c4ef0126113c77782e0821f16c401f40a5844a18f42148d54813b0fec1be80a5048a1b4a021c1eb0dbe2c846e68a83154e0bf40558a2507c2010c4f6820b0205010e5418aa705fa02ac51285a30ef6367409a8ac500862b7c1dd87670eda0a2402e8b1c808736cc3bd809d01e6021c2d18d9d008616f41fd831d024213bc2a3810f1a25054e26b8484829305240a9802086271c9c1ad43118b46367450a8194851f13e4147430f93ae29b40238474861b059c56285b102821b2c351806b0302105a0a0c669009201b4035811080b30f5c0a0865700b10c2e1858305146d0a0e1418492861313bc04984a885eb0c2408141898b6e166c27c8141051e0db428e85eb0cbe0624334834685e32bbc5738ab085df150c1b08b1715ce2b12176c3d7164200fc2f085e300b2150c58b40b794da02dc4eb42e3858e1b12027c0011bce013a16cc54b15c90a6658a86ef158109e6558827907a60a620f5c1eb05b20b2c17141998332129425f85d485c7009445986d511610b7e06f8e6885b30b640f542cb9db607aa13ec3250f820b2c2d441f184a6020c13e81f1073d07ae457867905c6076c45782e30f9622bc4ba89a112ee264432882e305be25441e280b714861d443ea875b01aa25841f481eb1346198c2d686c883d703544b083e913420bfc13d85bd035637f400683870cc225ac4c6897e829b0f44159814d00c207aa14dc3df064a0a6c15f42e98a86267216fc2df134203bc172c6d513450b7e16f82e3930a1b7c4d042df85b20b7c76d80250daa22ca170c2490ae90b6616c82df9db622c20c4c1891bdd071e14083f7038d0b6676d86df114d0b5e36e8b0c859f020c383817285930fec36982cf07090b1e34b869b009d02be1e982e3049a0e1c069864b0d5200dc01580af0c260e9a161c59b0d3e10b2160cd91057f0ef41ef85e685231b5c14842958dae0a5215dc7710105088606186dd0441)))) (q (q (ReplayFast.packedGroup 6 0x2bbc079805f027e16340288e0f0ece1dac213817d0f4615a4285402f864a0fa42d5817512da0a2406f876f0eea39bc26787b10089009e7018023000e2bcc1fd81a5000216f424584eb0a862bbc01380f300e203cc275848b0b7a167c33484c500ea0ea42c0839d09fa017c0fe4023804604040038a9100d22ac402e8acb0072008c4c28a6d01ee0f2c0398af3005e064401b8aeb0b3e028a01bca6d13ae0f1405b80370b1e1d640f481e115ce1762039caf91522198c3db87d90ea6151457786a5034603e44eb803715d501a60118101000e01745658325130a29b41e0803915f20f9c35b802315220bfc13d866302de2bcc2dd806915d6167c3f689d70396144406f82010322028a034ca6d04f60bfc35b865101fa29b44eb80b7039612e202ec123004500e60558022806f0f144e440238ba6001c00489850c1a0f64047805d0072261200ecaa915c2094c52e4017826e1f4a005c0ab01e9002600480d50ba602ac004c009000e29b40058017071a06ac33e40178012001c011400980120074005800714220e340d5867e801300740058009102a001c0d280010ba601ec00b8af2801300740058009071a06ac01b86d5155229740af8ae0806f23e4004c1a5000e000454882ff09d6290418e8009159613a46cd4009800e0f5400485e515dd00264ef89d70142002200ec00b000e00745088a07006e280c18b806913f500de50382ff13f608cc01b838b14160c9412983e304e61d243b6835e803b002c00e87cb00b501a618382a50e12336202dc5d3003f069400f8000809b04fc3778db5067900de1198236803b002c00681a5000e000455887ed13ae00dc565801d0ba500de0b3836115de00b4579401d800e2a442de81a5000213ac3f689d707d20bfc55883fb003a2bbc0c68af3006e122c1b282d8806f00dc367401d8dde150c38e8af30eb60964036866105bd002e36a800b003a0b942ac8ae7163100a62ac8b18803b0034003800b0b99002657c8a91008e2bac2db859f0916074c05180df03761d8c004400b803a002c4ba8ae70ab229ea005c02901de002c4b089ad011216e404a8a1d008e3734501400b803a00a4005804d00b616e45268661012a2b9c0778dcd00d201cc0238559154101ce2ac8b0880d327444e289b902d60b3a02dc029017a00a4005801d00a70fd41e985bd1432010436786690d7e0de432f404d95ce00c616589970b3e01fc1744029803a001c0188a910052007c5754029800e0c3c00389850a9e2bcc0038029130900c60038985003a00c405380398a9e2bca018c007130a2bac02389d7002e2bcc014c1050ab22bba00bc54315ce2bba005c01d07a60c9c014838701de380c161803105560c5c19480e104ee005c0058336805300a40038a11130a00741e9801f014e00e45488af313ae0fa406d87290e3e05540748aee8053001c5758651000e00e44eb80b7078a06bc023872315221d5c0148a40807300741e985a3007d007600e800700a600e4006898514222b2c0b5804d13ae04e41c8878f057101362cf804c80a70074003800d130a167c2de848b09d6153c57982590d5601b40e980f3098a017c0fe832f047e1a340c5404d839e0f6406681ed0b7a122c275809109661604089812c803b001c00e8023801a29b200ec01d000e008c01cc00d1561008e00681d715d6194405b81af0e461d5c0648a40803b001c00e8023036628b453a860f0cbe28b43228a750c1e168c0e785bd0d96088c1794023800e00742d183d9007d007600689d6800f1b7c06086df000e2c3c00f848d0dbe001c5878a83154e029400e8adf00461fb44f6820b04f60f7c1de82bf0f0a1c9c18982dd01be01b458e401d8dbe001c587859f003a289403986df003a28940e88aa71506001c587859f08060d242e08069030a26844f6821500720afa00ec48d0dbe2a0c55383df003a2684107805b057d007636f8a83154e09ec05283bd000e2c3c2cf87ed13da082c00e83d307aa0e2458b858d009a1c743a881dd026a0e0c361823101cd013636f801d01422c742d58389064e0f4c0038b0f0fda27b410583fb15062a9c13d80a507be1c9c02681f4803b1b7c0038b0f154e029454187ed13da082c1ef83bd080e1b7c0038b0f15062a9c05287ed13da2b147018b1d0b56082c1fd827b07be1e143c387270a261c7c0fb80df0dde05a4029801c81d31a9434f822f006e03a2026c1f701be05a402640f981ee16fc2758ee9047a39ba039c3f901ee16fc0ff848b09d613340c9818f1cde017c11e85d080d30f4c092859f03a20bdc2c083d301ee065c2758073099a3ae42158e0f00d20c7408e40398f0e1c7c1fc80f703fe065c0c9818f00be00e42a7829881eb07442cf848b01b203dc2df84eb030e0f2c77483a30b0205fc49280730849039624580e481cf193c33540718da6131c354803706ca115a013c4eb004e0c740298071023d00e627580391c1d03960e980a38b6e13ac1578e6f047a1154051407b80f6195432c820500d61a64088407b8b3e0dcc173821d0d3a19bc03d40a78b72167c24584eb00da074c079805f1a76039432a8141043d01b62dc859f091613ac7748e6f03a6150422a805f01ca01b403584ff047e1a1a013c22f0b7a167c77485410cda019403680270f120e7200fc5bd01f2007a029c3a9074a0fec2cf848b0b7a13ac26485410e36) (q (ReplayFast.packedGroup 6 0x5a01cc1a5044100de0a186c2806709ec17d802e80630f041198338805f0c941ae4029935e0864509401984420ccc00c8ae7040e01ec014402b8dba2832010c6dd13f9006600b85250031007e36e822880371b744cf40178036005c00f8021004f12541104021852e066a00fc01b002e0b5c2cf80810335005e00d8009002e00ac013820d005e007c24a80c3071a008414a402f804e083424a80c3003e277c239402b8036005c24a80c3071a003c015802f003e125406189df07d2169c1c683c7013e0a5413882f904f606bc1e2871d051a1c9c32781f70d8605a42b783ed0c7a3382017c95f037d00ae00b801b0012009e134801f892a0a5c0614017802e006c01389e107ea07541c6801e804f03ac071826a804302ec0a788cf017e03140308183010e070a00bc01b004e002406184eb091616dc1e3859f002e292436081d301e603b432c86550d3200ac01084530ad6019425b806f007a3a02014c55d04ad009e00d826b01c6030a00fc0bb002e03cc0768021029202340e4401b8dba1b84573855315e1005e2db859f00da0392007c00f049e005c14b81c4802f1b84068400f8dba2a2a004c00f0156002200ac6dd1219002600b81bf003600240e88291080203740698629002a0f240c283a11d4e1cf409781ac802b1b8400a4017803600243708291002e005200ec6dd12f9006e00785c100121b841108095002b1b74559400f85220026004840101b2003c004840113c206c2009c6dd13b1003e00480ab0012005400d80af0fa603ec2008ea7037e0f1c0e8800f09ba004c0d5824d009209b41ab401b8012005420083c7063e104a00ac6e1002a00665738206802b074406180190469002600486e10c7208b2004c26b07a600540048220802b0f4c0e883f302ee104c20883870442167c00a400983f604ca003c1d10802037406987d31d4e02b42964001800e007c00080d5000202ac2e940018012001c1eb801d0632000414081e507e2042a000c00900360074013800715ce24a400086310052188c34740298c6216742c9816b0052140c36a872b05762a9a013c1db000d00760038009003a006c1408315005e009c2e9402f8196168c1628a74804f00040d282d3000e02cc1ca8036803b174c00081a500360e5400e82d3006e002457380070b620f5c0178cd7004e338c01c80330062031c08a844319be126c66e403199c630dc01882bc80730eb4142807c804f00040d2801b006e002457380070b620f5c32b8027055a01f464a83ab044e0d4201bc19d02f500c625083fc804f05a4003801b00020694013816c8037002400380b5003500be017830b154e0c0452d401b8036174a017ca9115ee0c0c520401b8012043c003400b8ae615e40788346801300342e9801b00122bac00e80011596275c2c7800b01561832005cab113ae04e41e181dd0e421da404240098012123405587308013007400d8001034a0e4400381ef041e0024005823b0919009e2db865b00d614e429b84530405006e00d802715f200042a7804e804f000402c848c801706940b0800b18ee04ec4e54001800e007c1658001000e0c64399800c8047024c40d401f819e1974011401d9252001a005c161027a31da004c16d033a0ae2003c00700122bdc00f8009005e2b7c00e8b21000e2bdc005802714b62054553825315060bec1f5838d079a2b9c2088b170a862c7412a8ccf1aa600c4118827300861d22018c3710d3a0152013c00b001200745908a83000e2bdc0178027003e2b7c52d825304f60bec4d083e70b5a05ac04187730eea1d84396817305a2380433080df041227b457385a31b6605342ee8051022a027a017c00700122bdc1f783cd0bda002a013c7cb154d007e06a8a24803b00240038af707ea002c57389e1162e15644d0400b8012001c0068af68013002c3e5800b003e00241c681ab0cfa1c5401c800b003e00241c681ab005e198c00e80270c7a13bc274867b1a99009e00e8d4f004e098c27484eb0bd500be01c802f0016002400f838d03561b54570801d087a1f443c9402f8016002400f838d03561cba013cd6f0ca219dc58884eb1ad9008e2cf85d08013002c06a8008802b2924360865506820edc151828b00ae0054718400980161f2c005800900b600dc004805b003e002c01c802f079a102436a8ae70d26143c0188023008a009c12980410b3e37ec03f8659033a05b42908cae8083002402d800b0072007c0178ae70daa1a4c0188023004e011412984090a1e0f340298041024e1afc3038d56805f06ac017405b803e177402d809f0015016e6d98115020e007c00581a3108e168c0a681b300a3132c228855e808b282c10489d08073002c1e680a9003d00de0ae802f8daa1a4a013c9c50412280a011c9fb041226e200fc00d0017002c02d80228017008c0d280010016001c548801f0046069400080270cc62be40538af30a862bbc0ab82d8804f001c0138acb14da2a4417f801f07a6008c0d280010fda167c0048213063a094c0b9875f0e9a09d403c802f13ba352c6a38e210ac21a741b9402f8b3e046409084ad0d85009e0038023003e0f5457785d30142179200fc0070b9a009c00f8022804f008c0d280010016001c2e68007152228445368023034a00040138ab115960c941f4827b0fda275c1e281cb0b3e16f424584eb005e2bcc016806d03a6) (ReplayFast.packedGroup 5 0xc108400f80061b742a189328013000c36e83611221000e2a48013001e000c148800300261524004800f003a00840718038801f005c18b801a8013004c1fa800313c20f34198815d01de1f2c374804f0012143c010807f0b3e0904011820d001e1b7451d400f8026000c1e683190f021f2c00786e90bbe045c00f8cef04a6136455740238dba2822010c0030a921b74561401b8d72005a001c0130036000c01085ee8007000c0d580128037004c1e6800306661ba40228e5b0356027c3e58411006617bc134829505f20c640e283db039a08341e18781006e09c2001c3330a92000c1c9801b0bde380c021401b8026006c010c22104ae211c045829504e20f0c115813904661c4200dc0131c0603bc014801b007208ac09c808b0e422b44016401b8a92006a001c0130716009c0958045000617d4010820d0bde004c03f859b0dba096a001c04500260e2c013812b0f960f3419980030056104c0ae83ad07b609a414a8033038a094c01d804103ce0d8c04680c70136008c31e404180660c941e185890b4e07340e282b50162058c38e872703f209546668ba901ad00ee1998781050e09c2015c003008a004c1c5802702561f2c1e6833305f20c643c0802b04d20a5413881cd078600cc1f281c5006f0c941198ba5066609ec15b8acf04c6193c12e403385261b6c2e3402b80260f3419983190f02102400180450716009c3e5807f0a1e166c01580330dba2a8c0b38a8e80671b740ef82b7009a2b5a015c2610dba019c15b89c080070114009838b004e04ac001815d04d2083414a40038b96004c1c5802702560ccc18c802b04d209c4106823300060a52015c013079a0ccc18c878108120be41c5802702561f2c2a4826f0a1e2934330802b04c2083436e8040805700ac10686dd00ce2704019825304662efa015c1b9005607cc0e58250804f004c3e583cd066615240cd83f502ba03bc055850f06321e040138029041a00b401b803b056e010e36e8a588077152436e8aa4806f15240d3402d8a920682014c5490351009e2a4819e803f1714668401382661b8400985490dba01441218016802704240138013003e15240bc8e030dba0a842728167005a010a013c7ed0025007e2a481790fda1b741508049053e00a2009c54902f2380c2dc8027053e004c01d86dd054213940b380430b3613e414781290d821a5c01b81468027007c013820d0076004a019c3c1006501463708ab2809f1b744e640498f9a085c10d89d8808b1fb401d4027804e092a021c6dd15e1000e6d9809900050106502829f154900a60eb820d005100fe1eb859b007d00f619285a880170ea400540178666))) (q (q (ReplayFast.packedGroup 4 0xce36c893e802f00840f7802b007e00ec01c8017123216cc05c8032802f00ac2018016807700ac010804111620a5c48c83e11066231401f859507a6018c361869f0d3224cc2a1815b008a23f447881030075011611c818080830104021c02b0ab221244994041807e00840ad85430d3e24ca01fc02b007e008200bc0171c4620cc458403f8b2a168201dc097125900e60158039123215ec14b88c5116208240cc88dc807300ac2018017116220cc14f8e22802f00ac10a820f118a23741e88703002e1f4c03b8ea6806f001c1c6801915ce156401340338d163a82016c02b0daa0022010c0211db62432001c003121d00ae001893a8053000c4954027800624c2011c00311b500860018ac4803f000c47d401d8006230a00dc00311d9006600188ae802f165c15940018006000200ac597002a1eb40ad401592e6000c006815102e10036001800d122d004e001890a801f000c482400d80061b7c49d4009800624f2003c00d000700240078003052e0062001c00700060052003c007001f000c1354007800e002600181b0800f0ccc00183f50012074406980dd0c523a9c3e9812f079a06ac0ae8007076e0a8c0df8de90a2d002600980090fca005a004c003036e003c00980030012099a007c0130006099c01f800e802f000c0e040139b9a) (ReplayFast.packedGroup 3 0x2600b827f0022001436a800907ea27840034017801a00dc1f982ea802b011c6e6800e800b00040158595000a03fc46e4005805600844588015006a056c01088b10066005c5398911000a23f4477809d00610016019802b004a24fc35b8021116229cc488803502b6005c1e180050f6623bc48387c104fa00bc166803c800b0084458802b000a005600a88c4800b00cc01088b1002e0014499816714e62442002c02b0b2200143f3893e800b008445880330d8e00e40028a730d6100e6424802a806724640198a95005500d601a802a8043010c2a7815a802f00ac0108017123217cc34f89330a8600d40ad4017802e)) (q (ReplayFast.packedGroup 2 0xe008800d00120074002802d0b7202540148003002a007a001c00d0022004c003802d07ea16e436786a30d4e2934330800b000616c40c0852100960b5400d8517001e0d0421e4007800e0032009c0111c0600b2008c15b0022004c5738543004d00460ad8009002e008c00683cd06c2000c374854f0031) (ReplayFast.packedGroup 0 0x4658001005a000c003800d15ce09bc013854302b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23797 : (runProg 6 (evenMask 217) (s23797,get4 s23797 0) p23797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h44 h52 h60 h64 h80 h84 h103 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u58 := (R u64 (R u60 (R u44 Z3064 44) 60) 64)
  have u28 := (R u64 (R u60 (R u44 Z3071 44) 60) 64)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4046 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),(R Z5218 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1595 93),Z6554,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2528 49)⟩,⟨⟨Z165,Z4556,Z165,Z165⟩,⟨(R u93 Z1070 93),(R Z5495 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),Z7206,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u64 Z2854 64)⟩,⟨⟨(R u103 Z346 103),(R Z4819 u8 8),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1206,Z5774,Z1206,Z1206⟩,⟨(R u109 Z2122 109),Z7492,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3375⟩,⟨⟨Z541,Z5002,Z541,Z541⟩,⟨Z1410,Z6194,Z1410,Z1410⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7789 u59 59),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4124,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z802 u8 8),Z5298,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6694 u59 59),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2602 113)⟩,⟨⟨Z194,(R (R Z4735 u8 8) u84 84),Z194,Z194⟩,⟨Z1122,Z5567,Z1122,Z1122⟩,⟨Z1943,Z7311,Z1943,Z1943⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z404 u80 80),(R Z4863 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5865 u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2187,(R (R Z7516 u28 28) u52 52),Z2187,Z2187⟩,Z3454⟩,⟨⟨Z563,(R Z5047 u120 120),Z563,Z563⟩,⟨(R u29 Z1483 29),(R Z6286 u59 59),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2364 109),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z5368 u84 84),Z926,Z926⟩,⟨Z1762,Z6950,Z1762,Z1762⟩,(R u49 Z2682 49)⟩,⟨⟨Z276,(R Z4759 u8 8),Z276,Z276⟩,⟨Z1148,Z5638,Z1148,Z1148⟩,⟨(R u103 Z2015 103),(R Z7403 u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z481,Z4904,Z481,Z481⟩,⟨Z1337,(R Z6018 u58 58),Z1337,Z1337⟩,⟨(R u44 Z2244 44),(R (R Z7555 u52 52) u59 59),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3500⟩,⟨⟨Z605,(R Z5098 u120 120),Z605,Z605⟩,⟨(R u29 Z1505 29),Z6354,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2424 109),Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4314,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z983 u84 84),Z5421,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1823 44),Z7085,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2787⟩,⟨⟨(R Z321 u8 8),(R (R Z4785 u8 8) u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1180,Z5701,Z1180,Z1180⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z7438 u28 28) u52 52) u80 80),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z508,Z4932,Z508,Z508⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z6110 u80 80),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨(R u44 Z2264 44),(R (R Z7676 u52 52) u59 59),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3540⟩,⟨⟨Z696,Z5156,Z696,Z696⟩,⟨(R u29 Z1556 29),(R Z6426 u52 52),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2506 113),(R Z3975 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4054,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,(R Z5243 u120 120),Z778,Z778⟩,⟨Z1637,(R Z6578 u52 52),Z1637,Z1637⟩,(R u113 Z2550 113)⟩,⟨⟨Z174,Z4652,Z174,Z174⟩,⟨(R u93 Z1083 93),Z5516,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),(R Z7221 u52 52),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z2916 u58 58) u59 59)⟩,⟨⟨Z383,(R Z4828 u8 8),Z383,Z383⟩,⟨Z1216,Z5797,Z1216,Z1216⟩,⟨(R u44 Z2151 44),Z7497,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3382⟩,⟨⟨Z546,Z5014,Z546,Z546⟩,⟨Z1442,Z6218,Z1442,Z1442⟩,⟨(R u45 Z2333 45),(R Z7844 u59 59),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5309 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R Z6833 u28 28) u52 52),Z1723,Z1723⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z221 65),(R Z4741 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,Z5580,Z1132,Z1132⟩,⟨Z1962,Z7316,Z1962,Z1962⟩,Z3043⟩,⟨⟨(R u65 Z434 65),(R Z4870 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5966,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2194 44),Z7522,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3462⟩,⟨⟨Z567,Z5062,Z567,Z567⟩,⟨(R u93 Z1487 93),(R Z6299 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2394 45),Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z931 u84 84),(R Z5377 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1788 u39 39),Z6955,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2719 113)⟩,⟨⟨Z286,(R (R Z4768 u8 8) u84 84),Z286,Z286⟩,⟨Z1155,(R Z5649 u120 120),Z1155,Z1155⟩,⟨(R u103 Z2025 103),(R (R Z7408 u58 58) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z3237 u59 59)⟩,⟨⟨Z488,Z4910,Z488,Z488⟩,⟨Z1347,Z6038,Z1347,Z1347⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7573,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3508⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5117,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z6366,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u64 (R u44 Z2454 44) 64),Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4404,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z5449,Z988,Z988⟩,⟨Z1831,Z7090,Z1831,Z1831⟩,(R u103 Z2827 103)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4792 u8 8) u84 84),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1186,Z5716,Z1186,Z1186⟩,⟨(R u103 Z2058 103),(R (R Z7451 u59 59) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3321⟩,⟨⟨Z512,(R Z4942 u84 84),Z512,Z512⟩,⟨Z1389,(R Z6126 u28 28),Z1389,Z1389⟩,⟨(R u45 Z2307 45),(R Z7697 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3566⟩,⟨⟨(R Z720 u80 80),Z5173,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z6454,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2510 113),(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z784,Z5263,Z784,Z784⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6618 u58 58),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2554 113)⟩,⟨⟨Z182,(R Z4693 u120 120),Z182,Z182⟩,⟨Z1108,Z5537,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7284 u58 58),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z391,(R (R Z4845 u8 8) u120 120),Z391,Z391⟩,⟨(R Z1226 u8 8),Z5810,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2179,Z7504,Z2179,Z2179⟩,Z3390⟩,⟨⟨Z551,Z5024,Z551,Z551⟩,⟨(R Z1462 u124 124),Z6242,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2356 109),Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4150,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,(R Z5330 u84 84),Z883,Z883⟩,⟨Z1736,Z6887,Z1736,Z1736⟩,(R u113 Z2616 113)⟩,⟨⟨Z247,(R (R Z4747 u8 8) u120 120),Z247,Z247⟩,⟨Z1137,Z5603,Z1137,Z1137⟩,⟨Z1971,(R Z7356 u52 52),Z1971,Z1971⟩,(R Z3048 u124 124)⟩,⟨⟨(R u65 Z447 65),(R Z4884 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,Z5982,Z1304,Z1304⟩,⟨Z2235,Z7527,Z2235,Z2235⟩,Z3471⟩,⟨⟨(R u44 Z574 44),Z5072,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1493 93),(R Z6310 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4254 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,(R Z5385 u84 84),Z936,Z936⟩,⟨(R u103 Z1798 103),(R Z7029 u59 59),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2750⟩,⟨⟨Z291,(R Z4772 u8 8),Z291,Z291⟩,⟨Z1169,Z5671,Z1169,Z1169⟩,⟨(R u103 Z2029 103),(R Z7415 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z498,Z4916,Z498,Z498⟩,⟨Z1354,(R Z6058 u28 28),Z1354,Z1354⟩,⟨(R u44 Z2253 44),(R Z7584 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5133,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z6386,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,Z5467,Z1001,Z1001⟩,⟨Z1848,(R Z7139 u52 52),Z1848,Z1848⟩,(R u103 Z2833 103)⟩,⟨⟨Z332,(R Z4799 u8 8),Z332,Z332⟩,⟨Z1195,(R Z5734 u120 120),Z1195,Z1195⟩,⟨(R u103 Z2065 103),(R (R Z7466 u59 59) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3337⟩,⟨⟨Z524,Z4959,Z524,Z524⟩,⟨Z1394,(R Z6146 u52 52),Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R (R Z7719 u28 28) u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3575⟩,⟨⟨Z729,(R Z5189 u120 120),Z729,Z729⟩,⟨(R u93 Z1581 93),(R Z6494 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2514 113),(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z793,(R Z5273 u120 120),Z793,Z793⟩,⟨Z1659,(R (R Z6666 u52 52) u59 59),Z1659,Z1659⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z190 u84 84),Z4706,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1117,Z5550,Z1117,Z1117⟩,⟨Z1935,Z7307,Z1935,Z1935⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z400 u80 80),(R (R Z4855 u8 8) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1241,Z5846,Z1241,Z1241⟩,⟨(R Z2183 u108 108),(R Z7510 u59 59),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3422⟩,⟨⟨Z559,(R Z5038 u120 120),Z559,Z559⟩,⟨(R u29 Z1470 29),Z6258,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2360 109),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4172,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,(R Z5347 u84 84),Z904,Z904⟩,⟨Z1756,(R (R Z6944 u59 59) u80 80),Z1756,Z1756⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R Z268 u8 8),(R Z4753 u8 8),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1144,(R Z5613 u120 120),Z1144,Z1144⟩,⟨Z1976,(R Z7399 u80 80),Z1976,Z1976⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z471,(R Z4893 u8 8),Z471,Z471⟩,⟨(R (R Z1329 u28 28) u58 58),Z5998,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨(R Z2239 u108 108),(R Z7540 u52 52),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3491⟩,⟨⟨(R u44 Z583 44),(R Z5083 u84 84),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1500,(R Z6334 u80 80),Z1500,Z1500⟩,(R u109 Z2420 109),Z3739⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4272 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,(R (R Z5404 u84 84) u120 120),Z960,Z960⟩,⟨Z1818,(R (R Z7080 u59 59) u80 80),Z1818,Z1818⟩,(R u126 Z2777 126)⟩,⟨⟨Z297,(R Z4778 u8 8),Z297,Z297⟩,⟨Z1173,Z5692,Z1173,Z1173⟩,⟨Z2044,(R (R Z7428 u52 52) u80 80),Z2044,Z2044⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z502,Z4926,Z502,Z502⟩,⟨Z1360,(R Z6078 u52 52),Z1360,Z1360⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z7621 u52 52) u59 59),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3533⟩,⟨⟨Z682,(R Z5144 u120 120),Z682,Z682⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6406 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 Z2490 49),Z3882⟩⟩,⟨⟨⟨Z141,Z4536,Z141,Z141⟩,⟨Z1042,(R Z5477 u120 120),Z1042,Z1042⟩,⟨Z1856,(R (R Z7200 u59 59) u80 80),Z1856,Z1856⟩,Z2844⟩,⟨⟨(R u103 Z336 103),(R Z4807 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1201,Z5746,Z1201,Z1201⟩,⟨(R u109 Z2110 109),(R (R (R Z7486 u58 58) u59 59) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3357⟩,⟨⟨Z534,(R Z4975 u120 120),Z534,Z534⟩,⟨Z1406,Z6178,Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R Z7735 u52 52),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3589⟩,⟨⟨Z748,(R Z5201 u84 84),Z748,Z748⟩,⟨(R u93 Z1591 93),(R Z6518 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2518 113),(R Z4030 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4048 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z773 u80 80),Z5230,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z6558 u58 58),Z1606,Z1606⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z166 u8 8),(R Z4576 u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u93 Z1076 93),(R Z5499 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z7207,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2856⟩,⟨⟨Z347,(R Z4820 u8 8),Z347,Z347⟩,⟨Z1208,(R Z5779 u120 120),Z1208,Z1208⟩,⟨Z2133,Z7493,Z2133,Z2133⟩,Z3376⟩,⟨⟨Z542,Z5005,Z542,Z542⟩,⟨Z1411,Z6198,Z1411,Z1411⟩,⟨Z2329,(R Z7810 u59 59),Z2329,Z2329⟩,Z3613⟩⟩,⟨⟨⟨Z35,(R Z4126 u84 84),Z35,Z35⟩,⟨(R Z803 u8 8),(R Z5299 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6787 u52 52) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u1 Z195 1),(R Z4736 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R Z5568 u120 120),Z1125,Z1125⟩,⟨Z1947,Z7312,Z1947,Z1947⟩,Z3037⟩,⟨⟨(R Z405 u80 80),(R (R Z4864 u8 8) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1254,Z5954,Z1254,Z1254⟩,⟨(R Z2188 u108 108),(R Z7517 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3455⟩,⟨⟨Z564,Z5050,Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z6294 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u126 (R u109 Z2365 109) 126),Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4210,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R Z5373 u84 84),Z927,Z927⟩,⟨Z1763,Z6951,Z1763,Z1763⟩,(R u113 Z2708 113)⟩,⟨⟨Z277,(R Z4763 u8 8),Z277,Z277⟩,⟨Z1151,(R Z5639 u120 120),Z1151,Z1151⟩,⟨(R u103 Z2016 103),(R (R Z7405 u52 52) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z483,(R Z4905 u84 84),Z483,Z483⟩,⟨Z1342,(R Z6022 u59 59),Z1342,Z1342⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7559 u59 59),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3501⟩,⟨⟨(R Z612 u80 80),Z5105,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z6355,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2435,Z3818⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4382,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z984 u84 84),Z5426,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,Z7086,Z1825,Z1825⟩,Z2796⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4786 u8 8) u84 84),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1181,(R Z5704 u120 120),Z1181,Z1181⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z7439 u28 28) u80 80),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3317⟩,⟨⟨Z509,(R Z4933 u120 120),Z509,Z509⟩,⟨(R (R Z1384 u28 28) u59 59),Z6114,(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨(R u45 Z2299 45),(R Z7680 u59 59),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3542⟩,⟨⟨Z714,Z5160,Z714,Z714⟩,⟨(R u29 Z1564 29),Z6434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2507 113),(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z780,Z5253,Z780,Z780⟩,⟨Z1643,Z6586,Z1643,Z1643⟩,(R u113 Z2551 113)⟩,⟨⟨Z176,Z4656,Z176,Z176⟩,⟨Z1091,(R Z5517 u120 120),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7251 u52 52),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z385,(R Z4833 u8 8),Z385,Z385⟩,⟨Z1219,Z5801,Z1219,Z1219⟩,⟨(R Z2161 u58 58),(R Z7501 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3384⟩,⟨⟨Z547,Z5016,Z547,Z547⟩,⟨Z1445,(R Z6234 u80 80),Z1445,Z1445⟩,⟨(R u45 Z2334 45),(R (R Z7846 u58 58) u59 59),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4136,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5313 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R Z6842 u52 52),Z1733,Z1733⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z226 65),(R Z4744 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R Z5583 u120 120),Z1133,Z1133⟩,⟨Z1963,(R Z7317 u58 58),Z1963,Z1963⟩,Z3044⟩,⟨⟨(R u65 Z440 65),(R Z4871 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),(R Z5970 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2198 44),Z7523,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3463⟩,⟨⟨(R u44 Z569 44),Z5063,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1489 93),(R Z6302 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2395 45),Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4220,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z932 u84 84),(R (R Z5378 u84 84) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,(R Z6965 u52 52),Z1789,Z1789⟩,(R u113 Z2720 113)⟩,⟨⟨Z287,(R Z4769 u8 8),Z287,Z287⟩,⟨Z1158,Z5658,Z1158,Z1158⟩,⟨(R u103 Z2026 103),(R (R Z7409 u59 59) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z489,Z4911,Z489,Z489⟩,⟨Z1348,(R Z6042 u80 80),Z1348,Z1348⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7574,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3509⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5122,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z6370,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u64 Z2455 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4406 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z990,(R Z5450 u120 120),Z990,Z990⟩,⟨(R u44 Z1833 44),Z7091,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2828⟩,⟨⟨Z328,(R (R Z4793 u8 8) u84 84),Z328,Z328⟩,⟨Z1190,Z5720,Z1190,Z1190⟩,⟨(R u103 Z2060 103),(R (R Z7455 u52 52) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3323⟩,⟨⟨Z518,(R Z4947 u84 84),Z518,Z518⟩,⟨Z1390,Z6130,Z1390,Z1390⟩,⟨(R u45 Z2312 45),(R (R Z7699 u28 28) u52 52),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3569⟩,⟨⟨(R Z721 u80 80),(R Z5179 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1568 29),Z6462,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2511 113),(R (R Z3988 u8 8) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,(R Z5264 u120 120),Z787,Z787⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6622 u59 59),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u113 Z2555 113)⟩,⟨⟨Z185,(R Z4694 u120 120),Z185,Z185⟩,⟨Z1111,(R Z5538 u120 120),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7285 u59 59),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z392,(R Z4849 u8 8),Z392,Z392⟩,⟨Z1229,(R Z5813 u120 120),Z1229,Z1229⟩,⟨Z2180,(R Z7506 u52 52),Z2180,Z2180⟩,Z3412⟩,⟨⟨Z555,(R Z5025 u120 120),Z555,Z555⟩,⟨(R (R Z1463 u84 84) u124 124),Z6246,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2357 109),Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z894,(R Z5331 u84 84),Z894,Z894⟩,⟨Z1737,(R Z6932 u80 80),Z1737,Z1737⟩,(R u113 Z2617 113)⟩,⟨⟨Z255,(R Z4750 u8 8),Z255,Z255⟩,⟨Z1140,(R Z5604 u120 120),Z1140,Z1140⟩,⟨Z1972,(R Z7364 u52 52),Z1972,Z1972⟩,(R Z3049 u124 124)⟩,⟨⟨Z455,(R (R Z4885 u8 8) u120 120),Z455,Z455⟩,⟨Z1307,(R Z5986 u28 28),Z1307,Z1307⟩,⟨(R Z2236 u108 108),Z7531,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3472⟩,⟨⟨Z576,(R Z5073 u84 84),Z576,Z576⟩,⟨(R u93 Z1494 93),(R Z6314 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2411 109),Z3725⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4256 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z941,(R Z5398 u84 84),Z941,Z941⟩,⟨(R u103 Z1808 103),Z7039,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2757⟩,⟨⟨Z294,(R Z4773 u8 8),Z294,Z294⟩,⟨Z1170,Z5675,Z1170,Z1170⟩,⟨Z2030,(R (R Z7417 u52 52) u80 80),Z2030,Z2030⟩,(R Z3263 u125 125)⟩,⟨⟨Z499,(R Z4917 u120 120),Z499,Z499⟩,⟨Z1355,Z6062,Z1355,Z1355⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z7586 u28 28) u59 59),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3528⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5134 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6390 u58 58),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R (R Z2485 u80 80) u128 128),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4520,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1011 u28 28) u52 52),Z5468,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1850,(R Z7165 u59 59),Z1850,Z1850⟩,(R Z2835 u120 120)⟩,⟨⟨(R u103 Z333 103),(R Z4802 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1196,Z5738,Z1196,Z1196⟩,⟨Z2069,(R (R (R Z7477 u52 52) u59 59) u80 80),Z2069,Z2069⟩,Z3351⟩,⟨⟨Z529,Z4960,Z529,Z529⟩,⟨Z1395,Z6154,Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R (R (R Z7721 u28 28) u52 52) u59 59),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3577⟩,⟨⟨Z741,(R Z5194 u84 84),Z741,Z741⟩,⟨(R u93 Z1582 93),(R Z6498 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2515 113),(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z796,Z5276,Z796,Z796⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6681 u59 59),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z191 u84 84),(R Z4718 u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1118,Z5552,Z1118,Z1118⟩,⟨Z1936,Z7308,Z1936,Z1936⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z401 u80 80),(R Z4859 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1248 u84 84),(R Z5849 u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2184 u108 108),(R Z7512 u28 28),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3427⟩,⟨⟨Z560,Z5041,Z560,Z560⟩,⟨(R u29 Z1473 29),Z6262,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u126 (R u109 Z2361 109) 126),Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4176 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R (R Z5348 u84 84) u120 120),Z906,Z906⟩,⟨Z1759,Z6946,Z1759,Z1759⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R Z269 u8 8),(R Z4754 u8 8),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1145,Z5620,Z1145,Z1145⟩,⟨(R u103 Z2009 103),(R (R Z7400 u28 28) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u126 Z3202 126)⟩,⟨⟨Z472,(R (R Z4894 u8 8) u120 120),Z472,Z472⟩,⟨(R (R Z1330 u28 28) u58 58),(R Z6006 u52 52),(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨(R Z2240 u108 108),Z7542,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3495⟩,⟨⟨Z593,(R (R Z5084 u84 84) u120 120),Z593,Z593⟩,⟨(R u29 Z1501 29),(R (R Z6342 u59 59) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2421 109),Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4294 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z962,(R (R Z5408 u84 84) u120 120),Z962,Z962⟩,⟨Z1819,Z7082,Z1819,Z1819⟩,(R u126 Z2778 126)⟩,⟨⟨Z298,(R Z4779 u8 8),Z298,Z298⟩,⟨Z1175,Z5693,Z1175,Z1175⟩,⟨Z2047,(R (R Z7432 u59 59) u80 80),Z2047,Z2047⟩,(R u64 Z3272 64)⟩,⟨⟨Z504,Z4927,Z504,Z504⟩,⟨Z1374,Z6086,Z1374,Z1374⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7625 u59 59),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3536⟩,⟨⟨Z692,Z5148,Z692,Z692⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,(R u49 Z2493 49),Z3883⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4538 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u29 Z1044 29),Z5489,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,Z7202,Z1857,Z1857⟩,(R u64 Z2848 64)⟩,⟨⟨(R u103 Z341 103),(R Z4808 u8 8),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1202,(R Z5749 u120 120),Z1202,Z1202⟩,⟨(R u109 Z2115 109),Z7489,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3359⟩,⟨⟨Z536,Z4986,Z536,Z536⟩,⟨Z1407,Z6182,Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z7742 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3591⟩,⟨⟨Z750,(R Z5203 u84 84),Z750,Z750⟩,⟨(R u93 Z1592 93),Z6534,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2519 113),(R Z4032 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4050,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z774 u80 80),(R Z5231 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u64 Z1626 64),(R Z6562 u59 59),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z167 u8 8),Z4588,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1077 93),Z5502,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,(R Z7209 u52 52),Z1867,Z1867⟩,(R u64 Z2860 64)⟩,⟨⟨Z380,(R Z4821 u8 8),Z380,Z380⟩,⟨Z1210,Z5782,Z1210,Z1210⟩,⟨Z2136,(R Z7495 u52 52),Z2136,Z2136⟩,Z3378⟩,⟨⟨Z544,Z5007,Z544,Z544⟩,⟨Z1412,Z6202,Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R (R Z7834 u52 52) u58 58),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4128 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5303 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6791 u59 59) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u1 Z206 1),(R Z4737 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,(R Z5573 u120 120),Z1128,Z1128⟩,⟨Z1950,(R Z7314 u52 52),Z1950,Z1950⟩,Z3038⟩,⟨⟨Z406,(R Z4867 u8 8),Z406,Z406⟩,⟨(R u29 Z1255 29),Z5958,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R Z7518 u28 28),Z2189,Z2189⟩,Z3456⟩,⟨⟨Z565,(R Z5053 u120 120),Z565,Z565⟩,⟨(R u93 Z1485 93),(R Z6295 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2382,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,(R Z5375 u84 84),Z928,Z928⟩,⟨Z1765,(R Z6953 u52 52),Z1765,Z1765⟩,(R u113 Z2713 113)⟩,⟨⟨Z284,(R (R Z4764 u8 8) u120 120),Z284,Z284⟩,⟨Z1152,(R Z5643 u120 120),Z1152,Z1152⟩,⟨(R u103 Z2022 103),(R Z7406 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z485,Z4907,Z485,Z485⟩,⟨Z1343,Z6030,Z1343,Z1343⟩,⟨(R u44 Z2246 44),Z7570,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3505⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5110,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),(R Z6358 u28 28),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u64 (R u44 Z2452 44) 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4386,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z985 u84 84),Z5434,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1827 44),Z7087,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2805⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4789 u8 8) u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1182,Z5712,Z1182,Z1182⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R (R Z7442 u28 28) u59 59) u80 80),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3319⟩,⟨⟨Z510,(R Z4937 u84 84),Z510,Z510⟩,⟨(R (R Z1385 u28 28) u59 59),Z6118,(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨(R u45 Z2300 45),(R Z7688 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3547⟩,⟨⟨(R Z718 u80 80),(R Z5161 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),(R Z6442 u59 59),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2508 113),(R Z3981 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4058 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z781,(R Z5254 u120 120),Z781,Z781⟩,⟨(R Z1653 u80 80),(R Z6606 u52 52),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2552 113)⟩,⟨⟨Z178,(R Z4660 u120 120),Z178,Z178⟩,⟨Z1095,Z5527,Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R Z7259 u52 52),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z386,(R (R Z4834 u8 8) u120 120),Z386,Z386⟩,⟨(R Z1222 u8 8),(R Z5803 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,Z7502,Z2170,Z2170⟩,Z3385⟩,⟨⟨Z548,(R Z5017 u120 120),Z548,Z548⟩,⟨Z1451,Z6237,Z1451,Z1451⟩,(R u45 Z2336 45),Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4146,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5317 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,(R Z6850 u52 52),Z1734,Z1734⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z232 65),(R Z4745 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,Z5593,Z1134,Z1134⟩,⟨Z1966,(R Z7318 u59 59),Z1966,Z1966⟩,Z3045⟩,⟨⟨(R u65 Z441 65),(R (R Z4872 u8 8) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z5974,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2215 u59 59),(R Z7525 u52 52),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3465⟩,⟨⟨Z570,Z5068,Z570,Z570⟩,⟨(R u93 Z1490 93),(R (R Z6306 u28 28) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2398 45),Z3696⟩⟩,⟨⟨⟨Z88,Z4234,Z88,Z88⟩,⟨(R Z933 u84 84),(R Z5381 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1791 u39 39),(R Z6995 u52 52),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2731 u125 125)⟩,⟨⟨Z288,(R Z4770 u8 8),Z288,Z288⟩,⟨Z1164,(R Z5659 u120 120),Z1164,Z1164⟩,⟨(R u103 Z2027 103),(R Z7411 u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z491,Z4914,Z491,Z491⟩,⟨Z1349,Z6046,Z1349,Z1349⟩,⟨(R u44 Z2251 44),(R Z7580 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3510⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5123 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6378 u52 52),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R (R Z2482 u108 108) u128 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4450,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z5459,Z992,Z992⟩,⟨(R u44 Z1836 44),(R Z7093 u59 59),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u103 Z330 103),(R (R Z4794 u8 8) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1191,(R Z5721 u120 120),Z1191,Z1191⟩,⟨(R u103 Z2061 103),(R (R Z7459 u59 59) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3327⟩,⟨⟨Z519,Z4956,Z519,Z519⟩,⟨Z1391,Z6134,Z1391,Z1391⟩,⟨(R u109 Z2313 109),(R (R Z7706 u28 28) u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3572⟩,⟨⟨Z722,(R Z5183 u120 120),Z722,Z722⟩,⟨(R u29 Z1569 29),(R Z6470 u52 52),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2512 113),(R Z3991 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4084,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z789,Z5271,Z789,Z789⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6658 u52 52),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z188 u84 84),(R Z4695 u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1114,Z5546,Z1114,Z1114⟩,⟨Z1924,(R (R Z7296 u28 28) u80 80),Z1924,Z1924⟩,(R Z2942 u125 125)⟩,⟨⟨Z395,(R Z4853 u8 8),Z395,Z395⟩,⟨Z1230,Z5838,Z1230,Z1230⟩,⟨Z2181,Z7507,Z2181,Z2181⟩,Z3413⟩,⟨⟨Z556,Z5036,Z556,Z556⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6250 u28 28),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u126 (R u109 Z2358 109) 126),Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4156,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R Z5334 u84 84),Z897,Z897⟩,⟨Z1749,(R Z6934 u80 80),Z1749,Z1749⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z256,(R Z4751 u8 8),Z256,Z256⟩,⟨Z1142,Z5608,Z1142,Z1142⟩,⟨Z1973,(R Z7390 u59 59),Z1973,Z1973⟩,(R Z3050 u124 124)⟩,⟨⟨Z459,(R Z4889 u8 8),Z459,Z459⟩,⟨Z1315,Z5990,Z1315,Z1315⟩,⟨(R Z2237 u108 108),(R Z7533 u52 52),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3488⟩,⟨⟨(R u44 Z578 44),(R Z5074 u84 84),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1496 93),(R Z6318 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2412 109),Z3729⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4258 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z957,(R (R Z5399 u84 84) u120 120),Z957,Z957⟩,⟨(R u103 Z1809 103),Z7054,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u126 Z2768 126)⟩,⟨⟨Z295,(R Z4774 u8 8),Z295,Z295⟩,⟨Z1171,Z5688,Z1171,Z1171⟩,⟨Z2041,(R (R Z7421 u59 59) u80 80),Z2041,Z2041⟩,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z500,(R Z4921 u84 84),Z500,Z500⟩,⟨Z1356,Z6066,Z1356,Z1356⟩,⟨(R u44 Z2255 44),(R Z7591 u52 52),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3530⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5138,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R Z6394 u59 59),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4528,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z5469 u120 120),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1851,(R Z7188 u80 80),Z1851,Z1851⟩,(R u64 Z2842 64)⟩,⟨⟨Z334,(R Z4803 u8 8),Z334,Z334⟩,⟨Z1198,(R Z5739 u120 120),Z1198,Z1198⟩,⟨(R Z2082 u120 120),(R (R Z7481 u59 59) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3352⟩,⟨⟨Z531,Z4961,Z531,Z531⟩,⟨Z1396,Z6170,Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R (R Z7724 u28 28) u58 58),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3578⟩,⟨⟨Z745,(R Z5197 u84 84),Z745,Z745⟩,⟨(R u93 Z1583 93),(R Z6502 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2516 113),(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4102,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z798 u8 8),Z5280,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6682 u59 59),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z192 u84 84),(R Z4733 u8 8),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1119,Z5554,Z1119,Z1119⟩,⟨Z1937,(R Z7309 u28 28),Z1937,Z1937⟩,(R u126 Z2990 126)⟩,⟨⟨Z402,(R Z4861 u8 8),Z402,Z402⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5853 u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),(R Z7513 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3451⟩,⟨⟨Z561,Z5042,Z561,Z561⟩,⟨(R u29 Z1474 29),(R Z6270 u52 52),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2362 109),Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4190 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z5358 u84 84),Z907,Z907⟩,⟨Z1760,(R Z6948 u28 28),Z1760,Z1760⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z270 u8 8),(R Z4757 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1146,(R Z5621 u120 120),Z1146,Z1146⟩,⟨(R u103 Z2010 103),(R Z7401 u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z475,(R Z4897 u8 8),Z475,Z475⟩,⟨(R (R Z1333 u28 28) u58 58),Z6010,(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨Z2241,(R Z7543 u58 58),Z2241,Z2241⟩,Z3496⟩,⟨⟨Z594,Z5093,Z594,Z594⟩,⟨(R u29 Z1502 29),Z6350,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 (R u103 Z2422 103) 109),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4296 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,(R Z5411 u84 84),Z979,Z979⟩,⟨(R u44 Z1820 44),Z7083,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u126 Z2780 126)⟩,⟨⟨Z299,(R (R Z4780 u8 8) u120 120),Z299,Z299⟩,⟨Z1177,(R Z5694 u120 120),Z1177,Z1177⟩,⟨(R Z2051 u39 39),(R (R Z7434 u28 28) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z506,Z4928,Z506,Z506⟩,⟨(R Z1381 u28 28),(R Z6094 u59 59),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z7646 u52 52),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3538⟩,⟨⟨Z694,Z5152,Z694,Z694⟩,⟨(R u29 Z1554 29),Z6414,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2498 49),Z3902⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4540 u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1056 29),(R Z5490 u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1860,(R Z7204 u28 28),Z1860,Z1860⟩,(R u64 Z2849 64)⟩,⟨⟨(R u103 Z344 103),(R (R Z4809 u8 8) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1203,Z5756,Z1203,Z1203⟩,⟨(R u109 Z2116 109),(R Z7490 u28 28),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3372⟩,⟨⟨Z537,(R Z4987 u120 120),Z537,Z537⟩,⟨Z1408,Z6186,Z1408,Z1408⟩,⟨(R u109 Z2324 109),(R Z7761 u59 59),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3593⟩,⟨⟨Z767,(R (R Z5204 u84 84) u120 120),Z767,Z767⟩,⟨(R u93 Z1593 93),Z6538,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2521 113),(R (R Z4034 u8 8) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4052,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z776,Z5242,Z776,Z776⟩,⟨(R Z1627 u28 28),Z6570,(R Z1627 u28 28),(R Z1627 u28 28)⟩,(R u113 Z2549 113)⟩,⟨⟨Z172,Z4596,Z172,Z172⟩,⟨(R u93 Z1082 93),(R Z5505 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z7210,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2893⟩,⟨⟨Z382,(R (R Z4822 u8 8) u120 120),Z382,Z382⟩,⟨Z1214,(R Z5785 u120 120),Z1214,Z1214⟩,⟨Z2145,Z7496,Z2145,Z2145⟩,Z3380⟩,⟨⟨Z545,(R Z5008 u120 120),Z545,Z545⟩,⟨Z1440,(R Z6210 u52 52),Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R (R Z7835 u52 52) u59 59),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5306,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z6798,Z1712,Z1712⟩,(R u113 Z2605 113)⟩,⟨⟨(R u1 Z207 1),(R Z4740 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1131,(R Z5577 u120 120),Z1131,Z1131⟩,⟨Z1957,Z7315,Z1957,Z1957⟩,Z3042⟩,⟨⟨(R u1 Z408 1),(R Z4869 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z5962,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2191 44),(R (R Z7520 u28 28) u59 59),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3460⟩,⟨⟨Z566,(R Z5057 u84 84),Z566,Z566⟩,⟨(R u93 Z1486 93),(R Z6298 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2386 45),Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z930 u84 84),(R Z5376 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1787 u39 39),Z6954,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2714 113)⟩,⟨⟨Z285,(R Z4767 u8 8),Z285,Z285⟩,⟨Z1154,Z5646,Z1154,Z1154⟩,⟨(R u103 Z2024 103),(R Z7407 u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3211⟩,⟨⟨Z486,Z4909,Z486,Z486⟩,⟨Z1344,Z6034,Z1344,Z1344⟩,⟨(R u44 Z2247 44),(R Z7572 u52 52),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3506⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5111 u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z6362,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u44 Z2453 44),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4402,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u84 84),Z5438,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1829 44),(R Z7089 u52 52),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2810 u39 39)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4790 u8 8) u84 84),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1184,(R Z5713 u120 120),Z1184,Z1184⟩,⟨(R u103 Z2057 103),(R (R Z7447 u52 52) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3320⟩,⟨⟨Z511,(R Z4938 u84 84),Z511,Z511⟩,⟨Z1388,Z6122,Z1388,Z1388⟩,⟨(R u45 Z2304 45),(R Z7689 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3563⟩,⟨⟨(R Z719 u80 80),Z5164,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1566 29),(R Z6450 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2509 113),(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z783,Z5258,Z783,Z783⟩,⟨(R Z1654 u128 128),Z6614,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2553 113)⟩,⟨⟨Z180,Z4676,Z180,Z180⟩,⟨Z1107,(R Z5528 u120 120),Z1107,Z1107⟩,⟨(R u109 Z1906 109),(R Z7278 u52 52),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z389,(R Z4844 u8 8),Z389,Z389⟩,⟨(R Z1224 u8 8),(R Z5807 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2171,Z7503,Z2171,Z2171⟩,Z3386⟩,⟨⟨Z550,Z5020,Z550,Z550⟩,⟨(R (R Z1461 u84 84) u124 124),Z6239,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u45 Z2338 45),Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R Z6876 u59 59),Z1735,Z1735⟩,(R u113 Z2615 113)⟩,⟨⟨Z244,(R Z4746 u8 8),Z244,Z244⟩,⟨Z1135,(R Z5594 u120 120),Z1135,Z1135⟩,⟨Z1969,(R Z7326 u52 52),Z1969,Z1969⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z4883 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z5978,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2231,Z7526,Z2231,Z2231⟩,Z3469⟩,⟨⟨(R u44 Z572 44),(R Z5069 u120 120),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1491 93),(R (R Z6307 u28 28) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2409 109),Z3713⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4236,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R Z5383 u84 84),Z934,Z934⟩,⟨(R u103 Z1796 103),(R Z7003 u52 52),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2734⟩,⟨⟨Z289,(R Z4771 u8 8),Z289,Z289⟩,⟨Z1167,Z5667,Z1167,Z1167⟩,⟨(R u103 Z2028 103),(R (R Z7412 u28 28) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z497,Z4915,Z497,Z497⟩,⟨Z1353,Z6050,Z1353,Z1353⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z7582 u28 28) u52 52),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3512⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5128,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R Z6379 u52 52),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2483 u80 80) u108 108),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4452,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,Z5464,Z995,Z995⟩,⟨Z1847,(R Z7131 u52 52),Z1847,Z1847⟩,Z2831⟩,⟨⟨Z331,(R (R (R Z4795 u8 8) u84 84) u120 120),Z331,Z331⟩,⟨Z1193,Z5733,Z1193,Z1193⟩,⟨(R u103 Z2063 103),(R (R Z7462 u52 52) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3328⟩,⟨⟨Z522,Z4957,Z522,Z522⟩,⟨Z1392,Z6138,Z1392,Z1392⟩,⟨(R u109 Z2314 109),(R (R Z7718 u28 28) u52 52),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3574⟩,⟨⟨Z724,Z5186,Z724,Z724⟩,⟨(R u93 Z1580 93),(R Z6486 u59 59),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2513 113),(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,Z5272,Z790,Z790⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6662 u52 52) u58 58),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u113 Z2557 113)⟩,⟨⟨Z189,(R Z4696 u120 120),Z189,Z189⟩,⟨Z1116,(R Z5547 u120 120),Z1116,Z1116⟩,⟨Z1925,(R (R Z7305 u59 59) u80 80),Z1925,Z1925⟩,(R u126 Z2978 126)⟩,⟨⟨Z398,(R Z4854 u8 8),Z398,Z398⟩,⟨Z1235,(R Z5843 u120 120),Z1235,Z1235⟩,⟨Z2182,Z7508,Z2182,Z2182⟩,Z3417⟩,⟨⟨Z557,Z5037,Z557,Z557⟩,⟨(R (R Z1465 u84 84) u124 124),Z6254,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u109 Z2359 109),Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z898,(R Z5335 u84 84),Z898,Z898⟩,⟨Z1755,(R (R Z6935 u28 28) u80 80),Z1755,Z1755⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z267,(R (R Z4752 u8 8) u84 84),Z267,Z267⟩,⟨Z1143,Z5612,Z1143,Z1143⟩,⟨Z1974,(R Z7398 u80 80),Z1974,Z1974⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z466,(R (R Z4890 u8 8) u120 120),Z466,Z466⟩,⟨(R Z1328 u28 28),Z5994,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2238 u108 108),(R Z7537 u59 59),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3489⟩,⟨⟨(R u44 Z580 44),(R Z5077 u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6326 u52 52) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u109 (R u103 Z2419 103) 109),Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4260 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z959,(R Z5403 u84 84),Z959,Z959⟩,⟨Z1815,(R Z7068 u80 80),Z1815,Z1815⟩,(R u126 Z2769 126)⟩,⟨⟨Z296,(R Z4777 u8 8),Z296,Z296⟩,⟨Z1172,(R Z5689 u120 120),Z1172,Z1172⟩,⟨Z2042,(R (R Z7423 u28 28) u80 80),Z2042,Z2042⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z501,Z4922,Z501,Z501⟩,⟨Z1358,Z6070,Z1358,Z1358⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z7620 u52 52) u58 58),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3531⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6402,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3881⟩⟩,⟨⟨⟨Z139,Z4534,Z139,Z139⟩,⟨(R (R Z1015 u28 28) u52 52),Z5474,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1854,(R (R Z7191 u28 28) u80 80),Z1854,Z1854⟩,Z2843⟩,⟨⟨(R u103 Z335 103),(R Z4804 u8 8),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1200,(R Z5743 u120 120),Z1200,Z1200⟩,⟨Z2083,(R (R Z7484 u59 59) u80 80),Z2083,Z2083⟩,Z3353⟩,⟨⟨Z533,Z4974,Z533,Z533⟩,⟨Z1402,(R Z6174 u80 80),Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R (R Z7725 u28 28) u59 59),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3579⟩,⟨⟨Z747,(R Z5198 u84 84),Z747,Z747⟩,⟨(R u93 Z1590 93),(R (R Z6510 u28 28) u52 52),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2517 113),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z799 u8 8),Z5292,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6683 u59 59),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z193 u84 84),(R Z4734 u8 8),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1121,(R Z5555 u120 120),Z1121,Z1121⟩,⟨Z1940,Z7310,Z1940,Z1940⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z403 u80 80),(R Z4862 u8 8),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5859 u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2186 u108 108),(R Z7514 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3452⟩,⟨⟨Z562,(R Z5043 u120 120),Z562,Z562⟩,⟨(R u29 Z1477 29),Z6278,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u126 (R u109 Z2363 109) 126),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4192 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R (R Z5359 u84 84) u120 120),Z908,Z908⟩,⟨Z1761,Z6949,Z1761,Z1761⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z275,(R Z4758 u8 8),Z275,Z275⟩,⟨Z1147,Z5633,Z1147,Z1147⟩,⟨(R u103 Z2013 103),(R Z7402 u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z478,(R (R Z4900 u8 8) u120 120),Z478,Z478⟩,⟨Z1335,Z6014,Z1335,Z1335⟩,⟨(R u44 Z2243 44),(R Z7544 u59 59),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3498⟩,⟨⟨Z599,Z5097,Z599,Z599⟩,⟨(R u29 Z1503 29),Z6351,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4298 u84 84) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z980,(R (R Z5414 u84 84) u120 120),Z980,Z980⟩,⟨Z1822,(R Z7084 u28 28),Z1822,Z1822⟩,(R Z2783 u120 120)⟩,⟨⟨Z300,(R (R Z4784 u8 8) u84 84),Z300,Z300⟩,⟨Z1179,(R Z5698 u120 120),Z1179,Z1179⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z7436 u28 28) u80 80),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z507,Z4931,Z507,Z507⟩,⟨(R (R Z1382 u28 28) u59 59),Z6106,(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z7654 u52 52),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3539⟩,⟨⟨Z695,(R Z5153 u120 120),Z695,Z695⟩,⟨(R u29 Z1555 29),Z6418,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2505 49),(R Z3973 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4553,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1057 29),Z5494,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1863,Z7205,Z1863,Z1863⟩,Z2850⟩,⟨⟨(R u103 Z345 103),(R Z4815 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1205,Z5769,Z1205,Z1205⟩,⟨(R u109 Z2121 109),Z7491,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3373⟩,⟨⟨Z539,Z4997,Z539,Z539⟩,⟨Z1409,(R Z6190 u28 28),Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z7770 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3594⟩,⟨⟨(R Z771 u80 80),Z5217,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1594 93),(R Z6546 u52 52),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2522,(R (R Z4036 u8 8) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23797 ok23797)
