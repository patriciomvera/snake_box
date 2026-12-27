import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 7822338308443889827870) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 1130537656821645332) (lf 13490495625) (lf 13490495625)) (node (lf 15906726059) (lf 9002686729286012026900) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 138553498501216) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 891809493645049904) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584194665) (lf 8560181053094384680996) (lf 7584194665) (lf 7584194665))) (node (node (lf 954848892909928580) (lf 1671244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705081) (lf 9298122889031309770816) (lf 8120705081) (lf 8120705081)) (node (lf 761939) (lf 1107999867945271376) (lf 761939) (lf 761939)) (node (lf 9298276040562678857908) (lf 9076843028238220197958) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1288063580369010702) (lf 94568469331996) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12819292319) (lf 1130500272888872972) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 7674737322161552801800) (lf 7315693637) (lf 7315693637)) (lf 1024097))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 1044920335768289302) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623227781164) (lf 8560172037099036901396) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 112710479093899) (lf 3482023) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447589) (lf 7896107278036934131756) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995510293) (lf 891813891691561016) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856721) (lf 8560181054193896308774) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546408279781031942) (lf 138550008840236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564861) (lf 9298239994716249522262) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 1130538762238869612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905775308983)) (node (node (lf 1351717) (lf 7084360458003596869660) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115726917) (lf 1130537656284774412) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7449944167) (lf 9003074032256896827400) (lf 7449944167) (lf 7449944167)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 112162400469046) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 1130512369127571492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 7674584207470803320854) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 8855301942174068244526) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 936856485035114564) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 8560172056890246201400) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825393673) (lf 109963377180726) (lf 3825393673) (lf 3825393673)) (node (lf 4362575925) (lf 747682759421771784) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 7674512142180183867400) (lf 16980353237) (lf 16980353237)) (lf 8121131113)) (node (node (lf 1324114369164140550) (lf 8855392004271011168284) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 127007083520135) (lf 936833944174329870) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 9076842996352382992396) (lf 16577781959) (lf 16577781959)) (lf 3178765))) (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783085) (lf 136352864600136) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 936839992360697894) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 9076689879462610255894) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 94568603549726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8855301946572114755638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1062958374113345606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 8781587035567761784900) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 33537050976269) (lf 131955086458956) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091053) (lf 1071941932593037320) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 7231916385199915925512) (lf 942183) (lf 942183)) (lf 2056435)) (node (node (lf 1417261) (lf 9297969747952281223198) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 792718756500865044) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 8707601871202370748430) (lf 132506789404873) (lf 132506789404873)) (lf 3408159)))) (node (node (node (node (lf 1161938600137375748) (lf 3359023) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103915460010125) (lf 9298239963929923944478) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 747682760361295894) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 7231916391796985692180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 6641611587432091074604) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933395) (lf 1044931880975925296) (lf 5704933395) (lf 5704933395)) (node (lf 7584194609) (lf 9076689887159191650340) (lf 7584194609) (lf 7584194609))) (node (node (lf 954862087519248516) (lf 1966192) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184567) (lf 8855392028460266979400) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 1071984265065775208) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 9003056057440805912656) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 109961632350236) (lf 14966579351) (lf 14966579351)) (node (lf 11806208975238779568176) (lf 1130511268005314572) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 9002902895471056437256) (lf 6778560549) (lf 6778560549)) (lf 991297))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 131953073193006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 1071941933532561430) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 7674737328758622568468) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835717) (lf 3309941) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 9150503889449974857772) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 1044936279022436408) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367919587536) (lf 9076861025044543668262) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615985488007) (lf 116559910174766) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 138001057775643) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1130538762373087342) (lf 6510321693) (lf 6510321693)) (lf 1117028513516142774)) (node (node (lf 99517413499013) (lf 9297969746852769595420) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565911115702276) (lf 698140415144149006) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449927751) (lf 6051198665889813790732) (lf 7449927751) (lf 7449927751)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 138550679928886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1044925283906158628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 8781397859094644441110) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95667109314694) (lf 1277980) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 9298059828740921819182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1062957274601717828) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 8707755016679445807160) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 153935386165256) (lf 138550679928886) (lf 153935386165256) (lf 153935386165256)) (node (lf 4094074909) (lf 828747552714588168) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 7231799291609604079624) (lf 16980353181) (lf 16980353181)) (lf 136905775554793)) (node (node (lf 127005875298439) (lf 100066161770526) (lf 127005875298439) (lf 127005875298439)) (node (lf 126457260597382) (lf 1062934733740933134) (lf 126457260597382) (lf 126457260597382)) (node (lf 1908841) (lf 6051207674188580175886) (lf 1908841) (lf 1908841)) (lf 3211535))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 105564995961004) (lf 123158993305676) (lf 105564995961004) (lf 105564995961004)) (node (lf 7583965257) (lf 1062940781927301158) (lf 7583965257) (lf 7583965257)) (node (lf 131407344877742) (lf 9076843001849941131286) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46731190509587) (lf 105563719991326) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 9298113876334496874550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255881) (lf 1098987171132375110) (lf 15101255881) (lf 15101255881)) (node (lf 139104933028053) (lf 8781695121958818873412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020038606860) (lf 138552693194836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 1107970729612066824) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 7305739390291907379208) (lf 1925349) (lf 1925349)) (lf 14020088509751603462204)) (node (node (lf 59926672416805) (lf 8855256897381701435422) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 1130511268542185492) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 7674728318260832927758) (lf 136905372803273) (lf 136905372803273)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 828747553654112278) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 9076590799171296296980) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3260777) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1071953478740197424) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 9002947946860493013028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838659603) (lf 98967589650476) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475188) (lf 8855446071655795523656) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827019) (lf 1108013062084804712) (lf 1827019) (lf 1827019)) (node (lf 65428660084791) (lf 9076861048134287851600) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 15100797085) (lf 138548935098396) (lf 15100797085) (lf 15100797085)) (node (lf 106115557171377) (lf 1130517865075179532) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241445) (lf 8781587002582412951560) (lf 15638241445) (lf 15638241445)) (lf 8389599345))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221931) (lf 109963242962996) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 1107970730551590934) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 8707800032884510294036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891447050372) (lf 3309943) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 7084360467899201519662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416787) (lf 1071957876786708536) (lf 16443416787) (lf 16443416787)) (node (lf 1085498367650955440) (lf 8707755012281399296048) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 819742003734659206) (lf 100067638165556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 1130480481410842632) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 8707493781512778776584) (lf 8389369933) (lf 8389369933)) (lf 1112522164304265398)) (node (node (lf 125356406571173) (lf 8855301932278463594524) (lf 125356406571173) (lf 125356406571173)) (node (lf 954875284611965060) (lf 1130494775464869902) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6912794663) (lf 8559955859918876213260) (lf 6912794663) (lf 6912794663)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 131954281152576) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 1107975678689460260) (lf 7449747527) (lf 7449747527)) (node (lf 925807) (lf 8707691947592964833302) (lf 925807) (lf 925807))) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 7822320306140008218676) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134423) (lf 1098986071620747332) (lf 14430134423) (lf 14430134423)) (node (lf 66528305913909) (lf 9076861034940148318264) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 253979) (lf 136352327729216) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 891797947497889800) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8707538817509052563464) (lf 1843297) (lf 1843297)) (lf 136905775456441)) (node (node (lf 126456052375686) (lf 117658348077086) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535120453701) (lf 1098963530759962638) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 9076473702282449567758) (lf 66528037642313) (lf 66528037642313)) (lf 3408153))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 131954281685166) (lf 131955623329876) (lf 131954281685166) (lf 131954281685166)) (node (lf 12396716473473078755400) (lf 1098969578946330662) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 8781397866791225835556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704687637) (lf 136350046027806) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 7896107289032050409536) (lf 3825655861) (lf 3825655861)) (node (lf 16711950549) (lf 1044949473161969744) (lf 16711950549) (lf 16711950549)) (node (lf 139104664461525) (lf 8560226107782356140102) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12684861581) (lf 136354475212896) (lf 12684861581) (lf 12684861581)) (node (lf 516151) (lf 698139315498287116) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 9076626821371245559816) (lf 1990891) (lf 1990891)) (lf 1139548161054572732)) (node (node (lf 90671650296583557193433100) (lf 7822284265248361283614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035271) (lf 1130517865612050452) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 8560226076996030562318) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260709)))) (node (node (node (node (lf 1089541) (lf 3309873) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 891797948437413910) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 8560117993903508357140) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9887652997285959254020) (lf 3195245) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716973740197) (lf 9297969755648862617644) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 1107982275759226928) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107185) (lf 9076861023945032040484) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30238650327059) (lf 112161729380396) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 9298239987019668127816) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1099008061853302892) (lf 2056403) (lf 2056403)) (node (lf 136905775538391) (lf 9076870070726705397868) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15033680028) (lf 9297933718055750565916) (lf 15033680028) (lf 15033680028)) (node (lf 869299194305118384) (lf 1130533258238197772) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 8781695088973470040072) (lf 16443547845) (lf 16443547845)) (lf 8121098337))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 136351522422836) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 828752501791981604) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 9003056024455457079316) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 8855256906177794457646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 1107986673805738040) (lf 14832803989) (lf 14832803989)) (node (lf 16577896691) (lf 8707908134668730171440) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419851398) (lf 131953475846196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 1130484879457419272) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 6493920521460625080328) (lf 15101305037) (lf 15101305037)) (lf 66528440393785)) (node (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 882790748645785614) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 7305649320498383061004) (lf 15638257831) (lf 15638257831)) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3244369) (lf 4765048839) (lf 4765048839)) (node (lf 11216124835161333678124) (lf 116561655005256) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5033746447) (lf 882796796832153638) (lf 5033746447) (lf 5033746447)) (node (lf 909359) (lf 8560172038198548529174) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 9298113875234985246772) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430036119) (lf 936857584546742342) (lf 14430036119) (lf 14430036119)) (node (lf 112434676557187077582258228) (lf 9002902928456405270596) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1302683) (lf 131954818023496) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 1044920334828765192) (lf 12685058221) (lf 12685058221)) (node (lf 1843409) (lf 8707601867903835865096) (lf 1843409) (lf 1843409)) (lf 16712114361)) (node (node (lf 11611234443) (lf 7084324430306089467934) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 698140415546802196) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 7231862345302922264590) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440925))) (node (node (node (lf 109960357789828) (lf 3318163) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 136353804124246) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 828759098861748272) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 7674674287159932289060) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626117) (lf 1474612) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639543) (lf 9298077853035035983936) (lf 8120639543) (lf 8120639543)) (node (lf 136354475983060) (lf 1071971070926241872) (lf 136354475983060) (lf 136354475983060)) (node (lf 9298276040563618513076) (lf 9076734941847163109446) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 738675560435449868) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 8707745983091911983112) (lf 7852597349) (lf 7852597349)) (lf 974911)) (node (node (lf 97318390292621) (lf 7822320294045380313118) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 1130533258775068692) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 7231799298206673846292) (lf 7449976939) (lf 7449976939)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 155653) (lf 155653)) (node (lf 130304007577765) (lf 7896125284738862252062) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 1107970730417373204) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 6493992585651732906004) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 136355548954736) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898653896) (lf 1130512369932877872) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 8707755005684329529380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087519248530) (lf 1736788) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11511308769138242404404) (lf 9150666030031676768320) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 680011) (lf 1130538760359821392) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 9076861042636729712710) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 95667980976156) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 828747552983023628) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 8560181037701221892104) (lf 7315693605) (lf 7315693605)) (lf 1024065))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 109962840309806) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 1130531059885998102) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 8707745989688981749780) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835723) (lf 3178869) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447573) (lf 8855337969871575646252) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 1130512370469748792) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 8560226090190170095654) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100615985488019) (lf 105564793733166) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 9298240000213807661152) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1099009161364930670) (lf 6510321749) (lf 6510321749)) (lf 135805995245751)) (node (node (lf 1315079681447600132) (lf 7379508363183486566428) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11953868503918762827780) (lf 1107970729880502284) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7986815079) (lf 9076861008551869251592) (lf 7986815079) (lf 7986815079)) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7010555477762724118670) (lf 117659958689846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 936838887815544859) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 9076536757075279380502) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938911367) (lf 3473791) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 9150449847353957941294) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 1130517868833275972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 9076680890955053170744) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825377289) (lf 112162400469046) (lf 3825377289) (lf 3825377289)) (node (lf 4362575917) (lf 1130494775062216712) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 8559955857719852957704) (lf 14832803997) (lf 14832803997)) (lf 8121131065)) (node (node (lf 10847144912193109417990) (lf 94568603549726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044231) (lf 1130517865209397262) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 9076861010750892507148) (lf 16577781927) (lf 16577781927)) (lf 3195149))) (node (node (node (lf 10134610055) (lf 3539285) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849709) (lf 138551887888456) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436448841) (lf 1130517866820010022) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796782) (lf 8560226081394077073430) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 95668115193886) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9298023804341949300790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101255893) (lf 1130533262130511942) (lf 15101255893) (lf 15101255893)) (node (lf 139104664576213) (lf 9002947964452679057476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237020685) (lf 136353133035596) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 1130534357481406472) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 7305703361494888349704) (lf 942187) (lf 942187)) (lf 2056427)) (node (node (lf 26941055131685) (lf 7084369466302363254814) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1130500273425743892) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 8781388847497343172622) (lf 136904835915977) (lf 136904835915977)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 9298275992726942973982) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 1130494776001740822) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 8560081965106489327636) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 7084333445201925619756) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 1130531061630828592) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 8560226089090658467876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 2031736) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 9298113886230101524552) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810635) (lf 1130534363923857512) (lf 1810635) (lf 1810635)) (node (lf 66528440148023) (lf 9076843033735778336848) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 105014031999119) (lf 112160655638556) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691389105) (lf 891797947766325260) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 9076689871766028861448) (lf 15906709733) (lf 15906709733)) (lf 925793))) (node (node (node (lf 4630683653) (lf 3391803) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 136351119769646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 1130534358420930582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 8560181044298291658772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552966797) (lf 3162487) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 9298077842039919706156) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 1130531062167699512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587504) (lf 7305793455477668479024) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118208171532423) (lf 131953073193006) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 138002668584987) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1108019659154571380) (lf 6241820749) (lf 6241820749)) (lf 1117028513516011702)) (node (node (lf 125906229502117) (lf 7084369465202851627036) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 738675560569667598) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 6493920523659648335884) (lf 7449927719) (lf 7449927719)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 109964048269376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 1062939682415673380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8781442895090918227990) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988618) (lf 94568469331996) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957927) (lf 7822239241346715402292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540278906820018198) (lf 1130533261996294212) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 68727329415221) (lf 9076689898154307928120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153935386148872) (lf 112163071557696) (lf 153935386148872) (lf 153935386148872)) (node (lf 4094009373) (lf 1130504670667014152) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 7305586267904576503816) (lf 15101321431) (lf 15101321431)) (lf 16712130805)) (node (node (lf 100067236438150) (lf 109961766567966) (lf 100067236438150) (lf 100067236438150)) (node (lf 1035945575462789254) (lf 1130533258372415502) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642341) (lf 6124994650483552600078) (lf 66528037642341) (lf 66528037642341)) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475564880044) (lf 131955086458956) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7584096337) (lf 1130533259983028262) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 9076861016248450646038) (lf 1974385) (lf 1974385))) (node (node (lf 3557007381) (lf 109961766567966) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 8855401025763917086774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950551) (lf 1130537660177088582) (lf 16711950551) (lf 16711950551)) (node (lf 139104933028021) (lf 9076843027138708570180) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663780156267462668) (lf 123159664394326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 1130538755527983112) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 7674674271766769500168) (lf 1990885) (lf 1990885)) (lf 139104664527037)) (node (node (lf 59926672416781) (lf 9297978755151535980574) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 891797948303196180) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 8707745986390446866446) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 109962706092076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1130504671606538262) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 7231952420594004721684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957888523) (lf 3309929) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864341) (lf 7822230229749414133804) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 1130534360165761072) (lf 16309182611) (lf 16309182611)) (node (lf 7583965233) (lf 9076734923155465437220) (lf 7583965233) (lf 7583965233))) (node (node (lf 3691241495) (lf 100067101294636) (lf 3691241495) (lf 3691241495)) (node (lf 136352328261814) (lf 9150593976835685220424) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056415) (lf 1130538761970434152) (lf 2056415) (lf 2056415)) (node (lf 7986798647) (lf 8781713156148537688168) (lf 7986798647) (lf 7986798647))) (node (node (lf 15101075615) (lf 6420241642551826022428) (lf 15101075615) (lf 15101075615)) (node (lf 12953559225) (lf 1044920335097200652) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 9002947931467330224136) (lf 16443613413) (lf 16443613413)) (lf 8389599329))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 105015240155303) (lf 112162266251316) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 1130538756467507222) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091597) (lf 9002947938064399990804) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828892453707914) (lf 3342711) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759972) (lf 7527082325669036064814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 1130534360702631992) (lf 14295916693) (lf 14295916693)) (node (lf 1085497268139327664) (lf 8560226095687728234544) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963857191810515078) (lf 105565196386356) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 698136016694919176) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 8707502788712033533960) (lf 6241755165) (lf 6241755165)) (lf 2039929)) (node (node (lf 125355869642884) (lf 7527172387765978988572) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026932878649892996) (lf 792718756098211854) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040927463) (lf 8781316788803793485836) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3408207) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 136352327729216) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436399631) (lf 792724804284579878) (lf 5436399631) (lf 5436399631)) (node (lf 7584210991) (lf 9076626829067826954262) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 9298059832039456702516) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038151) (lf 1130537660042870852) (lf 14967038151) (lf 14967038151)) (node (lf 68727329169461) (lf 7674737355146901635140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 112163608428616) (lf 221203) (lf 221203)) (node (lf 12953559213) (lf 1130512367248523272) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802128) (lf 9076473698983914684424) (lf 193520556802128) (lf 193520556802128)) (lf 16712130745)) (node (node (lf 1035927981531652230) (lf 131951999451166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 1130537656418992142) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 6125057700878335901710) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424537))) (node (node (node (lf 4899020805) (lf 3473755) (lf 4899020805) (lf 4899020805)) (node (lf 131954281685164) (lf 138552693194836) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085556937) (lf 1130537658029604902) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 7305703376888051138596) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801187861) (lf 138549069316126) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 8855337980866691924032) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711852233) (lf 1130531063778312272) (lf 16711852233) (lf 16711852233)) (node (lf 139104664461493) (lf 8707800060372300988486) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 103914386137229) (lf 138553498501216) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 1130484879725854732) (lf 4228243487) (lf 4228243487)) (node (lf 133056612319460) (lf 7305793433487435923464) (lf 133056612319460) (lf 133056612319460)) (lf 1139548160517701820)) (node (node (lf 90673421238059478307651620) (lf 8855301933377975222302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614601) (lf 1044920335634071572) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621465800) (lf 8781587005880947834894) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309861)))) (node (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 26941189349415) (lf 131952938975276) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 1130512368188047382) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630956) (lf 8707691946493453205524) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887797112474035109892) (lf 3244397) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101716973740181) (lf 7379562415175108132908) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 1130538758212337712) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 7674728331454972461094) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47830836371475) (lf 116559775957036) (lf 47830836371475) (lf 47830836371475)) (node (lf 516147) (lf 9298276015816687157320) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1130537662727225452) (lf 1728667) (lf 1728667)) (node (lf 136905775538359) (lf 9076897092324469669996) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 123158188507292) (lf 7084333436405832597532) (lf 123158188507292) (lf 123158188507292)) (node (lf 1613893) (lf 1071941932861472780) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 9003056017858387312648) (lf 16443547813) (lf 16443547813)) (lf 8121098305))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 138550545711156) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 882795697320525860) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 9076843000750429503508) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3154239499) (lf 3391869) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424645268) (lf 7379562416274619760686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416773) (lf 1130538758749208632) (lf 16443416773) (lf 16443416773)) (node (lf 16443662547) (lf 9076861030542101807152) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 136351522422836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 698140414741495816) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 6789068426640514777096) (lf 16980386013) (lf 16980386013)) (lf 8121147497)) (node (node (lf 1324087980348203014) (lf 9150503880653881835548) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5839069255) (lf 1130511268139532302) (lf 5839069255) (lf 5839069255)) (node (lf 16577847527) (lf 7674584201973245181964) (lf 16577847527) (lf 16577847527)) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 1369155862660497452) (lf 117661166649416) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7449665551) (lf 1130511269750145062) (lf 7449665551) (lf 7449665551)) (node (lf 132507192090799) (lf 8707745990788493377558) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 7379562420672666271798) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650839) (lf 1130517868967493702) (lf 16577650839) (lf 16577650839)) (node (lf 112434528969722038816768052) (lf 9076689904751377694788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269907) (lf 136352864600136) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 1130531058946473992) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 7305658325498614562824) (lf 843877) (lf 843877)) (lf 16712016057)) (node (node (lf 15772000427) (lf 7379481342685233922078) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 738675560972320788) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 7305649321597894688782) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473693))) (node (node (node (lf 109960357789828) (lf 3375457) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 1130504673351368752) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584211025) (lf 7305793448880598712356) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136348821) (lf 1490998) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 8855392024062220468288) (lf 4362543157) (lf 4362543157)) (node (lf 136353804878024) (lf 1130534362313244752) (lf 136353804878024) (lf 136353804878024)) (node (lf 9298276040563618382004) (lf 8707908146763358076998) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 34636696838159) (lf 86871887822876) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575599) (lf 747682759690207244) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 8781532959386884407304) (lf 7047258181) (lf 7047258181)) (lf 210014640652350)) (node (node (lf 130304007577771) (lf 7896107270340352737310) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027399365) (lf 1071941933398343700) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164705535279146) (lf 7305586274501646270484) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3227943))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 90119) (lf 90119)) (node (lf 103915728511117) (lf 9298077834343338311710) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 1130538756333289492) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 7305649324896429572116) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177462849682) (lf 138554572243056) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728595) (lf 936845489918836784) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 8781541981979301953572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087049461892) (lf 1753174) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 9298239982621621616704) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558296054108602394) (lf 1062977065811017832) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 8121147507) (lf 8707908152260916215888) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671546511) (lf 98966515908636) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 1130504670935449612) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 8707754990291166740488) (lf 7852564549) (lf 7852564549)) (lf 991345))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 112161863598126) (lf 34637770711055) (lf 34637770711055)) (node (lf 59929625468997) (lf 1062934734277804054) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 8781532965983954173972) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293049477) (lf 3195253) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702859493557) (lf 9298059827641410191404) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262509879364) (lf 936849887965347896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057660081) (lf 8707800042780114944038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118208171532435) (lf 109962840309806) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 9298276037806919712880) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1130537662861443182) (lf 6510321741) (lf 6510321741)) (lf 135805189939383)) (node (node (lf 1315106069726666756) (lf 7896017197248293535772) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 11953940561512800755716) (lf 1130538755796418572) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274567) (lf 6051171644292049518604) (lf 7047274567) (lf 7047274567)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 936838892849070116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 6494001593950499291158) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206178758790) (lf 3244417) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633258007) (lf 9298023799943902789678) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 1044942876092203076) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 7674737348549831868472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153933104447496) (lf 116560447045686) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362575901) (lf 792718755695558664) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 8707529810309797806088) (lf 16980353229) (lf 16980353229)) (lf 66528306077753)) (node (node (lf 100617059360903) (lf 95668115193886) (lf 100617059360903) (lf 100617059360903)) (node (lf 126458200129735) (lf 1044920335231418382) (lf 126458200129735) (lf 126458200129735)) (node (lf 15503777959) (lf 6051198666989325418510) (lf 15503777959) (lf 15503777959)) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 116561923440716) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510223437) (lf 1044926383417786406) (lf 6510223437) (lf 6510223437)) (node (lf 131957436268718) (lf 8707800033984021921814) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1946329107) (lf 98966650126366) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 9150485880549023481910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150857) (lf 1071965573368102982) (lf 14430150857) (lf 14430150857)) (node (lf 139104664576181) (lf 9076734940747651481668) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164980977407000588) (lf 138552156323916) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9298023808193998979228) (lf 1098963530357309448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1594336947366314084) (lf 7674638242969750470664) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2072701)) (node (node (lf 24741897609229) (lf 7379517371482252951582) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532526851584983048) (lf 1130504671472320532) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136905372803301) (lf 9002749776382260445198) (lf 136905372803301) (lf 136905372803301)) (lf 3473695)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 792718756635082774) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930667) (lf 8707655917696434176020) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 7822203208151649861676) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 1062946279485440048) (lf 16309199059) (lf 16309199059)) (node (lf 7584161873) (lf 8707800041680603316260) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080563219) (lf 2064508) (lf 2080563219) (lf 2080563219)) (node (lf 105565532897460) (lf 8265105225299742343240) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 1099005862830047336) (lf 2056413) (lf 2056413)) (node (lf 7986896983) (lf 8781713142954398154832) (lf 7986896983) (lf 7986896983))) (node (node (lf 8191210140077751713934) (lf 116558702215196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575609) (lf 1130512367516958732) (lf 12953575609) (lf 12953575609)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645)) (lf 925761))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510375) (lf 138550143057966) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 1098963531296833558) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091621) (lf 8707754996888236507156) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 774704907278172292) (lf 3252619) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915996881045) (lf 9298239971626505338924) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 1062950677531951160) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8892402629997261095088) (lf 7674728336952530599984) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118209782210711) (lf 136351119769646) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 138005084799003) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1130538762775740532) (lf 8389369941) (lf 8389369941)) (lf 9150697582724241866934)) (node (node (lf 125906229436549) (lf 7822239228152575868956) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 1130493675953225742) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 6789068428839538032652) (lf 7986798663) (lf 7986798663)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 112163071557696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436432455) (lf 1071946881670430756) (lf 5436432455) (lf 5436432455)) (node (lf 7584211051) (lf 7305739397988488773654) (lf 7584211051) (lf 7584211051))) (node (node (lf 95668115988614) (lf 95667980976156) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107957911) (lf 7822284277342989189172) (lf 101717107957911) (lf 101717107957911)) (node (lf 1540295949585891350) (lf 1071964473856475204) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 68727597867093) (lf 8560226100085774745656) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 882790748243132424) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 7674521149379438624776) (lf 15101321375) (lf 15101321375)) (lf 136905775554745)) (node (node (lf 126456052433063) (lf 112160789856286) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200121478) (lf 1071941932995690510) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129454227529) (lf 6493929531958414721038) (lf 62129454227529) (lf 62129454227529)) (lf 3162391))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 131953275027628) (lf 136353133035596) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750395977) (lf 1071947981182058534) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 7305658340891777351716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704491029) (lf 112160789856286) (lf 5704491029) (lf 5704491029)) (node (lf 1515577) (lf 9298239977124063477814) (lf 1515577) (lf 1515577)) (node (lf 16711868617) (lf 1107994370387132486) (lf 16711868617) (lf 16711868617)) (node (lf 136905641205941) (lf 8781713136357328388164) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312397) (lf 136353804124246) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 698136016963354636) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351)) (lf 1139548161054703836)) (node (node (lf 33538124849165) (lf 7379562407478526738462) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 1130512368053829652) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465828) (lf 8781532962685419290638) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195173)))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128656552321162) (lf 882790749182656534) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129722466349) (lf 7305739396888977145876) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42333143932939) (lf 3342697) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 8855247897879028072492) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 1098975076504469552) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107241) (lf 8707908128071660404772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838725143) (lf 105564659515436) (lf 5838725143) (lf 5838725143)) (node (lf 136352328261812) (lf 9298167929425630068808) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826971) (lf 1071986464089030764) (lf 1826971) (lf 1826971)) (node (lf 7986667575) (lf 9076861061328427384936) (lf 7986667575) (lf 7986667575))) (node (node (lf 15101075613) (lf 6641602571436743295004) (lf 15101075613) (lf 15101075613)) (node (lf 12953559217) (lf 1130531059214909452) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 9076734907762302648328) (lf 15906676933) (lf 15906676933)) (lf 8389599297))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 97318524477583) (lf 116560312827956) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 747687708499165220) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 8707908119275567382548) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 7379517380278345973806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804037) (lf 1098979474550980664) (lf 14832804037) (lf 14832804037)) (node (lf 1990771) (lf 8707800048277673082928) (lf 1990771) (lf 1990771))) (node (node (lf 963870386419851410) (lf 109963242962996) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 1130481580922486792) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 8781289765007005958152) (lf 8389369885) (lf 8389369885)) (lf 8121147509)) (node (node (lf 125356406513796) (lf 7822320292945868685340) (lf 125356406513796) (lf 125356406513796)) (node (lf 1026937276696404100) (lf 1130500273023090702) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577798375) (lf 9002677717688710758412) (lf 16577798375) (lf 16577798375)) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3457359) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446959) (lf 138551351017536) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747471) (lf 1130500274633703462) (lf 7449747471) (lf 7449747471)) (node (lf 909419) (lf 7305793441184017317910) (lf 909419) (lf 909419))) (node (node (lf 3422724115) (lf 109961632350236) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 7822338320538517733428) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038103) (lf 1107993270875504708) (lf 14967038103) (lf 14967038103)) (node (lf 112434676557187077582389332) (lf 8560181070686570725444) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 221195) (lf 116561655005256) (lf 221195) (lf 221195)) (node (lf 12953559197) (lf 936833943771676680) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 7305649318299359805448) (lf 1843423) (lf 1843423)) (lf 16712114409)) (node (node (lf 3154485291) (lf 136350046027806) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1107970730014720014) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 6493992582353198022670) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375389))) (node (node (node (lf 1188989884648439812) (lf 3490139) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1107976778201088038) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211049) (lf 7674638258362913259556) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339626131) (lf 1409068) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 7822338327135587500096) (lf 4362543159) (lf 4362543159)) (node (lf 16711950537) (lf 1062963871671484496) (lf 16711950537) (lf 16711950537)) (node (lf 139104664330421) (lf 8781587036667273412678) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121506572181645) (lf 136355548954736) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 698140415009931276) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (lf 9335178535360133824700)) (node (node (lf 90673421238059478307651596) (lf 9150449838557864919070) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 1130531059751780372) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621449416) (lf 8781695092272004923406) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3326245)))) (node (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 936833944711200790) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016382146554406048989228) (lf 7305793440084505690132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270128132100) (lf 3309933) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025331) (lf 8855301941074556616748) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158293) (lf 882806692436803640) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192074417) (lf 8707745999584586399782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47832446984211) (lf 131952938975276) (lf 47832446984211) (lf 47832446984211)) (node (lf 417835) (lf 9298239989218691383372) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1108015258624950299) (lf 2056395) (lf 2056395)) (lf 136905775440087)) (node (node (lf 15033958558) (lf 7379481341585722294300) (lf 15033958558) (lf 15033958558)) (node (lf 46734412161093) (lf 1130534357749841932) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 9076842994153359736840) (lf 15369543845) (lf 15369543845)) (lf 14167657960940944228416))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 105565330604086) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 891802890870751259) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 9076861015148939018260) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3154370575) (lf 3416479) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 7527136368864564609070) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 891820488761327684) (lf 14295802005) (lf 14295802005)) (node (lf 16443662515) (lf 7305793459875714990136) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675913) (lf 138550545711156) (lf 1543675913) (lf 1543675913)) (node (lf 2056347) (lf 1130485978969063432) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 7231790284410349322248) (lf 15101304989) (lf 15101304989)) (lf 8121147449)) (node (node (lf 1324114369164197927) (lf 9298077833243826683932) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12027736550504451858438) (lf 891797947900542990) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911047) (lf 8707745985290935238668) (lf 16040911047) (lf 16040911047)) (lf 3293449))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667154990) (lf 123158724870216) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1504246260973486094) (lf 891803996086911014) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 132507192058031) (lf 7674737329858134196246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 7527136373262611120182) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 1044943975603830854) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187076642734132) (lf 8560226106682844512324) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1269899) (lf 138551887888456) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 1062934733338279944) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 7674593206973476683784) (lf 876645) (lf 876645)) (lf 1121531563521933496)) (node (node (lf 15772016811) (lf 7822203200455068467230) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 747682760227078164) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860028488) (lf 7674584203072756809742) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3522845))) (node (node (node (lf 13422895238) (lf 3408225) (lf 13422895238) (lf 13422895238)) (node (lf 16308936883) (lf 131956428636256) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 882802294390292528) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584210993) (lf 7674728330355460833316) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283269) (lf 1572928) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023605) (lf 9298113881832055013440) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354475983048) (lf 1098992668690514000) (lf 136354475983048) (lf 136354475983048)) (node (lf 9150688575524852891828) (lf 8781695123058330501190) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1288046537603203086) (lf 7084261378811794538524) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953575583) (lf 1130494775330652172) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 9002893888271801679880) (lf 7047258149) (lf 7047258149)) (lf 1024121)) (node (node (lf 95119232770189) (lf 8855337962174994251806) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1130534358286712852) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 7674521155976508391444) (lf 16040960235) (lf 16040960235)) (lf 3260711))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 9150666011339979096094) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 738675561106538518) (lf 14027399305) (lf 14027399305)) (node (lf 15772246187) (lf 7674584206371291693076) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1130517867491098672) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 9002902910864219226148) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822230220957683957892) (lf 1835104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136901614297269) (lf 7822338331533634011208) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (node (lf 8121147479) (lf 8781695128555888640080) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095703) (lf 100066027552796) (lf 12819095703) (lf 12819095703)) (node (lf 4362543153) (lf 882790748511567884) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 8781541966586139164680) (lf 7852564517) (lf 7852564517)) (lf 991329))) (node (node (node (lf 4630618117) (lf 3277113) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 117659421818926) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1130533258909286422) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 9076680871163843870740) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479093893) (lf 3277173) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 1130517868027969592) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132506789224625) (lf 8707908129171172032550) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782145171) (lf 112161863598126) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 137997836312584) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1108016360619688046) (lf 8389402717) (lf 8389402717)) (lf 1117028513516142806)) (node (node (lf 1315106070263537668) (lf 8855247889082935050268) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11953940565910847266820) (lf 698139315632504846) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047274535) (lf 5534689831825006821388) (lf 7047274535) (lf 7047274535)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 136351656640566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1130517866685792292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 7305658333195195957270) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86871016292486) (lf 86871887822876) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633159703) (lf 8855337970971087274030) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 1130531062973005892) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 8560181064089500958776) (lf 2007157) (lf 2007157))) (node (node (lf 153935386165268) (lf 136351656640566) (lf 153935386165268) (lf 153935386165268)) (node (lf 4094074925) (lf 1130500272620437512) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 6124994647185017716744) (lf 14832738461) (lf 14832738461)) (lf 8121032761)) (node (node (lf 127005875364007) (lf 98966650126366) (lf 127005875364007) (lf 127005875364007)) (node (lf 117661167575174) (lf 1130531059349127182) (lf 117661167575174) (lf 117661167575174)) (node (lf 9076870068535266164902) (lf 8559955861018387841038) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 117661435084876) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965261) (lf 1130531060959739942) (lf 7583965261) (lf 7583965261)) (node (lf 131957436235950) (lf 8707908120375079010326) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29139004465171) (lf 100066161770526) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 7896125297933001785398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711868629) (lf 1130534361642156102) (lf 16711868629) (lf 16711868629)) (node (lf 139104933028069) (lf 8707908145663846449220) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164998020038606868) (lf 136353669906516) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1130537656016338952) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581)) (lf 8389566573)) (node (node (lf 26941055082509) (lf 7527091324072197799966) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 882790749048438804) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 9076536752677232869390) (lf 132506789388489) (lf 132506789388489)) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 630859) (lf 1130500273559961622) (lf 630859) (lf 630859)) (node (lf 68726792478797) (lf 8781442893991406600212) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624500363) (lf 3228009) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 7379508371979579588652) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1130533260654116912) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 8781587017975575740452) (lf 7584161841) (lf 7584161841))) (node (node (lf 3691175955) (lf 95669054717996) (lf 3691175955) (lf 3691175955)) (node (lf 1116998273120780468) (lf 9298122893429356281928) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810587) (lf 1130537662458789992) (lf 1810587) (lf 1810587)) (node (lf 7986896951) (lf 9003074071839315427408) (lf 7986896951) (lf 7986896951))) (node (node (lf 12953313437) (lf 136349911810076) (lf 12953313437) (lf 12953313437)) (node (lf 12953575601) (lf 936833944040112140) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477)) (lf 794689))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 97318524510351) (lf 105565196386356) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 1130537656955863062) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 8560226080294565445652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918820095354028164) (lf 3277175) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322458773) (lf 9298276000423524368428) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 1130533261190987832) (lf 14295916741) (lf 14295916741)) (node (lf 1085498367919390896) (lf 7674737344151785357360) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118209782145159) (lf 138550143057966) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 698134917183275016) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701)) (lf 1117028512710705334)) (node (node (lf 98967590576260) (lf 7822284264148849655836) (lf 98967590576260) (lf 98967590576260)) (node (lf 1026937276964864197) (lf 747682759824424974) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986798631) (lf 7305577262904345001996) (lf 7986798631) (lf 7986798631)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 5436432399) (lf 1098968479434702884) (lf 5436432399) (lf 5436432399)) (node (lf 62129856929839) (lf 7674674279463350894614) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 783713206178758790) (lf 98966515908636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 7527172400960118521908) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134471) (lf 1130534361507938372) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867061) (lf 9076734934150581715000) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 237595) (lf 131954281152576) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 1130511267736879112) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 8559964864919107715080) (lf 14967038111) (lf 14967038111)) (lf 16712130793)) (node (node (lf 126455515504774) (lf 116558836432926) (lf 126455515504774) (lf 126455515504774)) (node (lf 1646665) (lf 1130534357884059662) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 8781325797102559870990) (lf 66527500738633) (lf 66527500738633)) (lf 3375385))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564880044) (lf 138552156323916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 1130534359494672422) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211053) (lf 7674593222366639472676) (lf 7584211053) (lf 7584211053))) (node (node (lf 3556941829) (lf 116558836432926) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558581) (lf 7527172407557188288576) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101239497) (lf 1130538759688732742) (lf 15101239497) (lf 15101239497)) (node (lf 136905641074869) (lf 9076861041537218084932) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12684861589) (lf 131956428636256) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 1130481581190922252) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (lf 1139548161054703804)) (node (node (lf 59926403915789) (lf 7527136360068471586846) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 936833944576983060) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 8560181040999756775438) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3227941)))) (node (node (node (node (lf 80273610948740) (lf 3244337) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709976289488437388) (lf 116559775957036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1130511268676403222) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 7674674278363839266836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 9150395803058917769260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1130537658700693552) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 8781695104366632828964) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838921751) (lf 109962706092076) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 9150666034429723279432) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130534364192292972) (lf 1728715) (lf 1728715)) (node (lf 113038991888536552793096246) (lf 9076897090125446414440) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12886196380) (lf 7527046286976412385308) (lf 12886196380) (lf 12886196380)) (node (lf 12953526449) (lf 1062934733606715404) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901)) (lf 8389533793))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221927) (lf 131953475846196) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 792723704772952100) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 8781695095570539806740) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002839869819446395028) (lf 7822239238048180518958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482325) (lf 1130537659237564472) (lf 16443482325) (lf 16443482325)) (node (lf 7986913395) (lf 8781587024572645507120) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 116560312827956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 698139315229851656) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 5534689829625983565832) (lf 15101305045) (lf 15101305045)) (lf 66528440393833)) (node (node (lf 1026919682631049348) (lf 8855337961075482624028) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276964839556) (lf 828747553117241358) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257863) (lf 9076473701182937939980) (lf 15638257863) (lf 15638257863)) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3539279) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446957) (lf 112163608428616) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449698375) (lf 1130504672680280102) (lf 7449698375) (lf 7449698375)) (node (lf 7449960495) (lf 7674728322658879438870) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570207763) (lf 112160655638556) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 7896161325630509187124) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650887) (lf 1130538759554515012) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582389300) (lf 8707755023276515573828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1286299) (lf 123158724870216) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 1130517864806744072) (lf 16980123837) (lf 16980123837)) (node (lf 1843421) (lf 7674584199774221926408) (lf 1843421) (lf 1843421)) (lf 136905641238713)) (node (node (lf 11745468587) (lf 138549069316126) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 1130538755930636302) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 6789140487533087719438) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391773))) (node (node (node (lf 9195012228) (lf 3539291) (lf 9195012228) (lf 9195012228)) (node (lf 3691421747) (lf 131955757547606) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 1130538757541249062) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 7305739405685070168100) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283283) (lf 1425454) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023607) (lf 9150503900445091135552) (lf 66524816023607) (lf 66524816023607)) (node (lf 123159665344712) (lf 1130533262801600592) (lf 123159665344712) (lf 123159665344712)) (node (lf 9298276040563618513108) (lf 9002947965552190685254) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8117414155484147122316) (lf 138554572243056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516127) (lf 1130485979237498892) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 8560172030501967134728) (lf 7315726437) (lf 7315726437)) (lf 974959)) (node (node (lf 97318390292645) (lf 9298023791147809767454) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 1062934734143586324) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 9076861011850404134926) (lf 1925227) (lf 1925227)) (lf 3162407)))) (node (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 98967723868206) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 1130517865746268182) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630434348) (lf 7674728321559367811092) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9887797121271134789636) (lf 3285391) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 99517816152213) (lf 7822320301741961707564) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045637) (lf 1130511270958104632) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507191877809) (lf 7674737338654227218470) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47832447049751) (lf 136350985551916) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455200006170) (lf 9150666041026793046100) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 1108015261108060268) (lf 1663131) (lf 1663131)) (lf 136905775440055)) (node (node (lf 15033958556) (lf 6715425576528734748700) (lf 15033958556) (lf 15033958556)) (node (lf 46734412128261) (lf 1098963530625744908) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 8781713103371979554824) (lf 1892455) (lf 1892455)) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 109963377180726) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 891802896575283236) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 7305649325995941199894) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 3359103) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339772698647) (lf 7822284274044454305838) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416725) (lf 1130512371275055172) (lf 16443416725) (lf 16443416725)) (node (lf 16577880275) (lf 7674728341350577111096) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825393685) (lf 105565330604086) (lf 3825393685) (lf 3825393685)) (node (lf 9224227824150015983770) (lf 738675560167014408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 7305577260705321746440) (lf 14832804045) (lf 14832804045)) (lf 66528440295481)) (node (node (lf 1324114368627269638) (lf 7896161312436369653788) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 127008023060679) (lf 1130512367651176462) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8707908114877520871436) (lf 16040911015) (lf 16040911015)) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667154988) (lf 131954818023496) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1504262754050588686) (lf 1130512369261789222) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 131957436268774) (lf 8560181045397803286550) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161207443) (lf 1294366) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 7822284278442500816950) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130531063107223622) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 8707800059272789360708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1286173) (lf 116561923440716) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1130533257969762312) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 8707610875103090622472) (lf 942181) (lf 942181)) (lf 2072827)) (node (node (lf 1053937981860438154) (lf 7084360459103108497438) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535120437257) (lf 1130494775867523092) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 8560027918612425900046) (lf 136905372803303) (lf 136905372803303)) (lf 3359007))) (node (node (node (lf 13422895236) (lf 3514795) (lf 13422895236) (lf 13422895236)) (node (lf 12282388627) (lf 136354475212896) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 1130511270421233712) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856716849) (lf 7674737337554715590692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810733704834072708) (lf 1638472) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 8855401031261475225664) (lf 8120639541) (lf 8120639541)) (node (lf 136354475966664) (lf 1130537660848177232) (lf 136354475966664) (lf 136354475966664)) (node (lf 9298262528114529304756) (lf 9003056051943247773766) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1288063580369010710) (lf 9297870667660967264284) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12819292335) (lf 792718755963994124) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 9076680864566774104072) (lf 7852630117) (lf 7852630117)) (lf 1024113)) (node (node (lf 103915728511141) (lf 9298059819944828796958) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 1098963531162615828) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 8707538824106122330132) (lf 15906726091) (lf 15906726091)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p38619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163c855c3ff07691cbe2da85b10f7e20c442483bd098a1cba837c5b1009a136c83782db026a04dc06880d91c0e007403a87b90f7a22e443c87a30ffe00240df80bb030a3772837c5b1009a39e485582bd03821fdc45b87b700ea050c83750ab9cf2136c0a1813701b2381a854c21d037d429e2d881c1077a0af4262872ca14b086406750a383d636ea850c16d213f00dc05b509d846e3eb284dc237039d426635b8716a0b7416c40050978016166484ac4bb0769424e0b6800b002641b2848d081211f1d047484205840a07e419f508da0fa1ccc16d84db0e55422e2dd8741211340fc7485087822e0ef2842cf4f1089420e0a08e40a103002c00984bf0556041283fc8790ffd41f639d8e92a0f70114838d07100e941e62bb85d8a0ef16ec39890758ae219a226ac4d509a21482839c879112541c600e906f9c0e03640108e7d20ae00640b6906d897a04020b9c20502e640ba835c21f037d41a66ee9067830a04d2832c06d1ec9418e35c85990ae541862cc84bb1fc9417e01b816d203541761639040a0b720c444a85d4a0b30f3c1f485d90af639f282bc01f003636ea82ac5ad09920ef20c4c18920553e5e2d187470e2a1dfc3c185db1f2e0c0a829c8790f790ba62e0806107950b9e173832b05d141462c687550be1413e2c687570be1413602780830011412e10c80cca0930b040e08ff10bb51f2e05f87fb115a1f2a823c4d907954116007800b0261410e0058132a083169c02a81c0a07f1ae43a6872ca07b102c03f42bb80ce0f2215bc2bb06460ada7a6c06d1e9940ee26b83c4a0730ff42c785eaa06f1e3c3c18a80827300bc03b8011016104d609c801302691c0601c81ae8df7036407f46498e0215ac37d46458c9215a432248079142201a81ac5a50bb140ce2ce81b6a06317f4330502f810a02b2816c37f05c140ae06c8132a05315a4330502790622252812c02503de0692811c0d90209408607d82b4a03f02140584eb58d721bf2395c72b0ade1cba759ceb51d6e19b4759501d8b86074a7e3c37b1f8d208e45a882283b3083c10b81d9015d406e04280aea03305740ab80ae891b12343625017911a405645c88a4a0270214063501183b2005a807c2c10381403610c8662a01701641de48a7913e229a804c279067d401e19383390419401601f8100a00716fc2b94ea18096013475050018cca1eda7ffc0df09a212527f6c3d91fd93ff62df805f039d3fee7fd893d0d9a24da7fdc6cf0da225a23f6c0750fda3fe645c87b89fef223c40bc8ad102d3fd62eb8ff3837e3fc6332888a9fdf22dc4094fed9fc23fae03a88b70f6d3e8e0098fa29fd30f8c1eb8b529fcf075c121485f916a217a7f2c401006a0ed27f1c5730ec21afc2904fe18fee210c0e0870b07793f7e1ff85ea9fbb16cc2f64fdb916e210a7ecc50f0a3e110a7ebc05d00f13f463b08fd09fab0a7419f4fd38af60f741d24fd18d7614827e7c28f0afa00a40d346f58dea1dc205bc0d9020102ce059800d016d3f360a8836f022605fa0c0c15106e602f40c04fcb8bd211d43594fc98de21b8c2b94fc783ae09841244fc5899a1ebc3f147738a8a1dca081c75f0ee21dcc35c85930ae5001e081800f0211000e00380030842026a03fc07f001601f27e1c05d00f93f0601f83b08f4b00243d287a29f7f180c20a47d3916a1f4a7dec58f075d3eee2c885ee9f7319e42d085da9f6f15f40d24fb585ae07427d9c69f01993ec635383f10be53ebe26b83ca9f5b16e40e74fab882e11fa7d4c35503313e9e38b855f0bb13e960c281331f4700540634fa185020cfa7cfc27905c53e760c280c5002a04ca7cdc8b711153dc60ab8f709f33036409b4f9791223e5644f88269f27010400b4f918b2a10ec1d74f8f87d63dda3d4c7a911513e365e78bcd0a413e2e2ce804107653e2643c883e9f0f06147c2c131002a03127c1c73f1e893e0645c87ec9eff06140654f7d850e0c3a7bdc4d907de0f1a7bcc3f11eef16dc1e44f6989b20fbc1e547f5830a3da23d6c7ad0fe908ce119822d067d3dd67a183a69ee710542904f718a420ca40bb4f6f8b8a09127b6c01502753d761bd83988fbf3d743ef4f6b8f621f927b4c0c7002a04c27b3c5fd0cbd3d962e283c89ec7170c0e84f6181ba04c27afc0d902613d76460887a9eb717141e644738a7211cc2214f5990761f1645687c490a32304428489b915a226a7abc53908853d5645688c49ea714ec1ae8f518ebe1dca7a7c8b910713d362e281d090d721ec432c8c110c921563eb887c8f631ec442a4805917a20123d7c7af10d12096435887f10493d2e41f88790fe53d261a98f369e8f207445a87d89e43159479088369e8b00042bd83a50bb23d0e41c88b911193d060ac815d018d3cfe0eb82448beb159c39445f38be6159c2fa4f3d8ade15c432f4f3b8ace15a432f4f398666093279bc1d704253cd603180c68faf22f43eb481b917a206a799c48709993cc614c8f2a9e5f01ac1e44f2d84f23cae0eb8359067d3ca60a7853502cd220605e88ea8f6b1ed443284cc902316641da46678fd6199645b87f6819b19942b686668197032c00880cc8f671ecc40847a18f4222042b24f278456230c406c8a1101920264608808917722f445d4f2591821f7a3f3c87f0fcd22fe46088be9e4715944458f21916e220278fc41108813c7630483390a41) (ReplayFast.packedGroup 6 0x1946ee80691c82195c2dc8e7f008a1d6c09e8e07210243ac14d8e91057a0b6474985ad20aa1adc458429b988e31141888313039a0a6c151837b067e08ec89bc45b1d1d43ae26284c91d260b643954657a07a39fc6ab8e79008a002c85880691cde195c0a18e070b6242b403a90eb0f721ef474988b910f2136c41c87ff226642d405b84f9057a064409a51358b1617f434a8642a26742fc85d5131857e42d2897d00f0d6e439e38b90e710011c8639082e6a25b00c403c45f78bee355c81e8e8a9163211c43c88b10e6a1c5a87bd0b5201e0af487b8e92a25700c403b5129805e01da893c1bf04ba3fbe7f787f6a24b00bc03c51238806436a3e6c8b70f993db67b680c4a243156c88fc2bf0381447621f83b6887b00ec21e511b8abe156c26490550586438e42390e30e2d42fe25e84bf217e39f288cc2a30629445e26d82db0269445615584bf0df9444e16d8312a2230e5c043816d032e0c541898381221f0a8c14d833ea21b17e430e4f218bf23c82885c16d015d442616782d50409441e0b68196a20716dc88151058aae12e427f510387ea411a880c185018d43fe11a8faca1fb0b1c82a90b520ff41fc42350fb830a404a87cc58b00760fac21ec43f076510c621e84310a41433e2c790cea1ef136c09b50f58ff222e441c81410286390470380d9006e05b485d8100a1e7086406450f189463a42862c5b507ea3eba858d0831cf11c460b68037015d17de74587110bed07ee11781fb0116077a388c55b0e22431474990b11cde4324875c04b0582432c0e050bf8b0a3a42858c5b9218a3a4c85890bf1d1943163a78710a1631c442bf87551d213f8635e833e8e2342e4875855b1cfe013438885b90b6616d47378e8f1d2642b403a87bd0f6e21e445b87ff1fc206fc10f86531cea1a8c54147119cfe1c4402690eb0aea42b403a90b11cde431473a90ef8d4617b2858ce93009a42b403a87bf1062212482a8e410f7a21e440c90eb0aea3ed48588e78a1db37740a18e07030a40aa388c7111cfd43162ad87bd10f21ffc0df8219043e3a3c853c69520611c4602690eb0aea156c85680750f7e1ef4418887910921ffc40c90c51cde06fc85386b91d22161473e87111fbd43168628575216317b40e7866b0d4642c410c825d1ce943ae74685811cfa3e3c73f8e8d0b0239f42bf8e910ab6013485683ff097601d43df883110920ef426284faa1d30fac2f750e7906222ca441c8b911061592872c13d1c81438e43c88b08f531ea441f50e1916e22aa86fc4d9210543762db83eb21b7163c2f850d9807e408a86bc4c105561bf20fcc0850191021e01b816d010e07e405645f79d1642e42fb50d58b1617b2869c04b201f16bc80750d18bfa190a867c3eb0bd5431673c88a585b20742397c021074d17de3978e8b1cfe229473786570bed1c4634a86a3218a3a3a32bc04d215a1d3c3ad80751d2639e43de82c110f21ffc85a45f79cfe42b42d8804d00ea1ee43df87bd117220c443c888310921ffc1de90b5037e08648678e930e2215942fb86571d1e1a542d98662a19f16c40df8219219d433626290c7857a04da452c72f1d16431c45250c98eb639e2863c5b90e9e3a4c85fc7771d1e42de34a8f66914b3a2c2dc872f0b16229473c81d10bda0b6434a8e930eee3a3a452ce8b0b721cbc45282bd03a12b96335906e914b39fc02690ad00ea1efc41888490f7222e441c88a515ca3a4c2d69055077a390426290be95cb42b42dc90c715ca0ffc73e83a7216e3a442518e070282432472050b78d721ca2858c6a3216d427635c90b0914b39fc4528e79213a39bc85685b1009a43340df82190e6601d43dc87bf0f6e22e441888b7110621247f08e93219f16d485385710d6a159432b8e8f0d2a198a866c04d21971fdc45b87b7215a01d284ec04d0b723ed472081d105b23a4c82a8843116e1edc85748a58e66013485680750f7e1ef43db883110f222dc42487ff213a39bc2d88fe11d2616d445290a6a13b427486381410286390470390c989b63e62863c2df21051cbe74590b90e5d431610f8e74a1871f5c3f041dd83ba0cfa7fccff9107143062d782c7038142e62db90b387ea0f22397ce8d1d1639fc02690ad00ea1efc3de883110f221243ff90b3057a42d4737872f1cf20b6416b8e9320aa3902397ce8b0e5e420a855c03f215542c637e8497097642e2397c04d215a01d43de88790ffe42cc15e90b51cde1cbc858909ca16b16c40e050a38b723ed284ec73d1d25229635c87431d211cbe02690ad00ea1ef443c88190f7e20c442487b9117222943978e6f0b7242d474985ad20aa0ef472084c51f6a39e485f87551d221adc3b386d50dae1ddc24b828705263a3c703909d01b239d408283870d1200dc851825ea17f16e47da8e79009a42b403a87b9117220e40a18e07205606146ee845b1d1e427473a90bb09f2064c85ec38712a142ee24b84bd21730e9c73e50b38e5e42cc73750b7870e39d285ac72f1cde42c472090b305b2050473c50b38b720742858c5b905be0742837c38704b91cbe02690ad00ea1cbc83750ad8032008400e90aca0df3a4c2d887b90f7e1ef445c883110f2220c42487ff077a07040df8711043215942fb85f91d1e16cc334472f8b6201343a7906f1c8242bc3de872f10f20af43ff81c0a15f01d409e8019004242b67038e7d097a)) (q (ReplayFast.packedGroup 6 0x4141839163026e39bc0319175a15237728b8cd571cf2050c6ab8e7f021239e40a08e410e66013403e83db0b4a381c11890a120ae01d43df8831112a45be34785da8463013403e83db097a42fc73e915f206904266ab8e7f009a01f41ed85a5021239bc26a8e79046213141de8847108621e445b87ff11261edc85a82bd062245bc72084db1d2645cc74882ab22c34584703516f80fa0f6c09e8e0705563a4486bc5790e8240d2118c4d51cf204247378e7f00fa355c1ed85a50462390486b8e07003a45bc74991710d1e1cec2ed51738af21cdc81a5171809a01f41ed915ca2df013403e85a5222e444c0c283851bba08743479126a2cb01f48468a60a1af08c472084d51cf204247378e7f1aae013403e83db0b4a172406c9151081a12f401f84f9016e04141558e910af2435c7498737206a222c45b87f7216a42a415e8ddd00c604da86bc191222d08c626a8e79021239bc73f8d57009a01f41ed85a50b9243f47498231081a04f470387c71d2215e434787410bae29e44458117116e1fdc8205073a11e1f1e35c859921ad08c609e823089ab01f43a3890a8463454470341099cfe355c026807d07b6169426a8e790f8e13141de884710f220640848e4100d20b5c0e88313039616fc1c282191d1e19e412e410980fa39fc2d28d5707b601343e384c5077a210c45b87b7108e21e444984d51cf2172409e8e0704621034272803f00ea415c849816d02120aac7488579206a1cdc74988a58b8622923e3c4d51cf239fc6ab90730f8e3902839c4d51cf239fc6ab804d00fa0f6c2e4813d1c0e454420684bd007e41ca26ace7f1aae013403e83db0b4a459426283bd108622dc0a081430f6e3904703806909aa13948b6d0a122d7415c03a51659cfe01f46ab83db0b92459420681411c8201a40a18e07097a00fc05b902b032213e28b4c68f00f9459e03e87470bb5459603e874714c1458e03e85a307b601341de9055098a3904034813701b2455e8b18e068f8f013416b8069188e311409b8135002a003c06c80dd02f2381c8b187b7030e061445b8ddd0f8e116c74785bf03a6086411d80bf067e020c1c98dbb061e05c479580aca20b0eac27c44d581b201346238c45220a13548ab801920ae022400b5163809a01f41ed9161803a01d28afc02122bb224c8adc8790f7a01d28acc06d1eb544ce03e85a3079e12fc8998e91107e1cdc43c889320b141ce03e85a5049e13e42ab85550d1e456474990550e76211c83985daa2b301f42e48c47188a170c16c872d207e15ac35f8e91076e14843a0842f1d1a1acc3b68feb8ece2c92118c07d1cfe0f6c2d29151098a0ef4423887911263fac00c802120ae39f425e8fc1076a10fc2ba82311d193fae03e8e7f0b4a0f6c7f5515780fa16941ed91511fd713141de8feb1085454603e83db09f6125c25e90bf097e39f4748874100420e9c897cf432069432603e85a30e764162813c7bf204e175a858d0270f7d3a2e2bb82318d0a175a03ece8b00fa16dc11883cf216245446ab50b19d1601f42db8231079e3cbc86490b1058e44bc74951538f7a096c43c8818a20701ac881514d8b6e453a797cf2f1c814326858804b225e3a4c2d781c1100220c44598231079e3a2c03e85b7229a43240358e41027a381c8408e910d6e1cd48a98716a2ab01ac26f83caa2a713141e2512f9d1601f42db912f046142c6745807d0b6e08c41e790b11cdd453603e8e8b0b6e08c41e7914d22a301841e4514f879e0f228a6ce791aae01f4864806b210544be1e7903a8e73012c2d78739225d432603e8231079e3ddc74550b180da0f2203ece8b216201f4864513b8d3a17ba03ec07d2276355c02f8e6f00ba390415f8e7f0b6242c439980451d161d3c3aa8e931d22132435b8717115e227c3fe9130a27742c473f82311d160f5473e875b215644ea8a5c385032d45261e7807e913322e444c407d9d1642c43ad807ca28f161425186daa16342c473f5145916e1f1a858ce8b207a42c286dc1eb0b02109c88650b19d16436c2d98e8f0b6a42c286dcd571d1608c41e783d521b639f27f7cfef04b5450e06791418432096a7c2d0b5037e0af410c8f84a27f4394703407d84620f3c89f807d1aad44fe73f8e7904623a2c1ea8e7d2156433a89ec4bb09f542ae2c790aaa277433c73c5139830a04ca87bc05921ed44260069100a1c739f401a8078a19f050c70350ab897a42aa414c8c110520c7a857ce41215b39e42fbc1411aad08c674585f7046242b43ad80671bba01846ab806b1c8201b47378045215d432e1cb8272a15f16dc1fa90af1cea17cc34e8e8f207642c63bb8e92a15f0fd42db90af0f7a21e43ff90a90b5e40ec74950ad80c2355c03590b0916316dc86742319d1640f41184657858e438a14dd0bf1fca39f2118ce8b0bee195c3ad8e8b1aae42b42fb8657053639bc73f85b12212432c73a80631bba01146238c45072e0c541898279057a0b4c45882a3067e116c747869d046209c2458c5b11c0e44e40e187f9117220e422d8e8f0b661a742f685750b1e39f445883a6a27308641138e8f0b661a742f6826b0b1a0d6415c50cb80c6377402290cb215144266ab8e41215a0a6c73f8e6f008a01d42d887bf0f7a20c443c88490ffe0ef408b90b4a1e30af488483050386086413450eb8d721c9a458c58f0b1a43c473e429b9aae) (q (ReplayFast.packedGroup 6 0x1f42d38c47188a15ec01085d9111a222c45c88b710721e8c3fb83a52176410420b84f9057a043c2ab85550e5a00242b886bf01023dca259c5c100fa169c83883e91cfa15ec01084b30bae222c45b87f720821d0415e908889671d4c03e85a7096620fc43c88870ffe06fc82082bd0e5a12e435a8e8f0c9e1592259c75300fa1d0474882ab096541c603e909107950a8e6ab83930312042473a8c47188a01b42e283cb1e9a073c1f4813d05b20b2c1198e7d1c0e3a4c010816f22660a8c0034fa78f7e20c444a83930312042473a807d00da17141e58f4d039e0fa416c82371cfa3a4c747857b0b4617de33a85d68727355c73c8393008a012402390ed1c810e4e03e8e790bee3a4c39f85a3031242bc1c985c50b7a39bc747867520910e4e0c4806b0bee3a4c1c98d570796050c1f48e071cfa0084899916c8bef042473a8d570bee012c02480471cde39046ee823521bd17de0c485c10726355c03e81430282381c720806b22aa03641f481371cfa0af416f857b004239bc8b585a721ea07021c9c189021239d46ab807d0f7e0e4c41880450096012402388951cde39046ee85c5046a0f2c86f8e930b461cfc82c43938312042473a807d0f7e1ef44188879112a1ffc1c9806b0bee3a4c2d1873f201e416473788b38b8a0f2a2fbc07d0b8245548b190590b42169c74785f71cdd0e4e3de88790ffe1efc4188895031201f472091630c0239bc03685c507260f2c74985a320b118062d3911e87270e4c0c444b380fa42742c986811d1906266ab807d1cfe169402684b3098a0ef4423884310f222dc44987b7031240d42bc857b1d2239f425d88b322d5062603e84b30312136c83e418980fa41f472087331aae39fc026818900fa169425984c5077a211c43c87ff021239d47d38e6f03820af409e8e07072e0c3c155908e83f718040fd4fa79cfe042473a82d90b8607440e680651f4d12ce73f90731c8212cc6ab804d20e122ce01d88b28967420c73784b31cfe355c026807d0b4a1efc3de883110f222543ff85db037e19ac10c8653019a3a3a841ce7f031241cc72081091cea0b5c03490c9039512ce259907ba2ae3a4a839c4b31d2639fc0c48d57009a01f482a84c9108e21e444991731d221d6439d8a78896739fc0c4875309663df616d872a943f0e147be45f7846e437a259ce7f03121d4c6ab804d00fa16940848e750b9239042598e6f0bee04f47039151081a1f1c74885790d8340d444588b70fee210c84390408bef39fc0c48e410ea6355c03e85c9027a381c8a89073081912e6845807c89671d4c6238c4505b2170c39681cd0d8208cc1c883128313355c026807d1cf2062473785f71c8212cc26d84c51d261cfc16088aa896706247378e791aae013425c87bd096621e474987ff201d12e673c81891cde17dc7208d570286458c703907b01b2013403e90f7100220c444a916b206a42fc85044b380fa16943df87bd106221e444a87ff038206fc15e8219096641e42ed8e8d0cd6194c74785bb206112ce50f85bb1d1e194c8b341899cf2355c026807d0b4a062426283bd108e210c43c88b711261edc2598e930e7e45cc81a8e910af6446c73e8e410976050c8b68e068967355c0c48e7909b6420a0c4ce791aae01340848e7500fa311c62290ad1c8201a489b8e930e7e447441887bf0286381c06c902b031204dc1c082dd22d600dc102816d214202b425c84b322e1447603e85a5112a43242ed81cf0b7e447289bd0c921bd44763288e8ea1bf01a416f901ca19308d47d3c237226e377250fc07d0e661d1439686b91d2122ce03e85a5206a41e42ba911d1d1922ae2d381c1100220c444a88b31f4d0e4e2e0917e8213355c03e810907261ccc50f87530eb245ec7498e910d1e168c2bc86b70baa222c45b87f71156432486f91650796131426c87171c8245d615e82c71e9a39ba8b2c3cf22e9437e2e285bd1cde41ac7474a1f8212355c73c90df1cf204246ab814102863904703806b01b240ac09b8381030a377402383cd1bba39e4127807d0b3e17042e285bd05c639bc747824b04f2087433c8a1f05f6449a1c9c1090726135c749915712150e4e6ab807d07260f8473e83cf02121354703813d1c82439603583c6a19301f403680671cde45dc6ee44d5897a13ea1c9c1091aae1354703839309b243921c9cd570212135470381431cf245ec00e813d1c8245941c98e9300ea43243df439380d6170488982db07260c4409b903f01ba0ae2864c831112a43228bfc06d079945f6282886990d222d443844d58212355c03e84d509ae13647498e410b4601248ab8a6122ea41628abc73b00f9135626a8e790212355c03e91571c8201ac06c8137057a0b5c16d8e6f1d26169c02581c1100220c444a90c909f6298425f87371d21455e03e804922b239bc8ab856f0ace17042de91151d263a3c748873720ba3fc47dc5157a2fa455c03a5175a2be0fa473e515780fa169c3de88790ffe455c8ba517d8042415c73e909307d20f228bdc04b009239bc720917985ae3d328bbc5a7215145c60448520a2c71d1c03e515780ce0f32118c57b0b4219e42eb41099aae01f473f83db021245c43a987591d263a448b9889310f21ef48ab804d0ea63a4c03e83db0eb23a448b9888b116e210c82a8e410b4a0ef4262889310f21ef43fb873301b208c48af8e7d007e) (ReplayFast.packedGroup 6 0x4fc73c8109093639d40778733072e0c54189827905aa1e8c14d8e6f00fe100473e802b2112034c03e8e7f0b4a081441887ab100241348788dba840b39fc420845b074a3a3c1028e8c853703bc72084a11c0e04fc14d449b9c8212847039089027e39e4077807d0212126c737907320f912860779163021239e4018807d212201da24dce7f00fa16943e38831100242d408b903a85370a6c73c443da2c603ba14dc10920e641ea0a4c5a520d23e6c81a41118b2a10f2077c109229204247cc8e41053622a473e81111c0e39fc03e80ef0ea61d64749883f1d2103be08480711f320a6c17681490f9e230443680ef1cea0e5c0888e071c8222a473e802b211201f473f85a5188e31146218313062a0b4c16687a30cd6174c44688b910720e9c1d284a10936103c28240ef82123e64720908901de01f473f85a5206a222c45b87f7108606fc1de821d098a1ff46ee4f99a11203bc03e86c11cfd1e8e1388f2b04e51b062d286c08223042401881111c82195e02e80768223042414d8f991cea01fc2008e7d0f46016c6ee8e7f01de195c844807d0b4a311c622839722220c4c18a8dbb004e04442e9866b04e209cc796c37f1e591e8e89581088223223444588b9116e1e8c421904d02220ef27ccd08901de01f473f85a5021240d444588b70fee210c85a81bf077a0af410e84c5022e3774720805b1f310a6e14d83cf1ffb01fc084429b80fa03bc73c90891cfe16940848c4305363cbc81a8e07111604fc45b8e411efa1fdc02e90f71cfa003c7d2c40100f103be03e8e7f021239bc02f80ef079e0f4c8714f9790fe20ba077ce6f01de0424703803100be01da413c287020903be737807d1cfe16940778827108e21e44498e6f00fa42242e9810900fa1a3c33a8e751d1e221e11b8ffc904f04248398e9300be01f473f85a5077a41542628e4105ae3e92077c10900be39e409f8e41115639e4844813f1c82042473f8e93104e03bc73a807f110e13a484148c5830a0312077d08900fa39fc2d28109206a420c446888b111e154445c88b7115a20e442188c5070e1a3c1de879d1f2e03c414980ef1d220e9c8435089821201f42bc857b1d22421e8308e7ca10701f473f85a5021240d4446888b117222dc41c8843077a131427c84fd092e100473e802b074d209e73c813f1c8239fc08488271cea01fc2768886904f3a4c73c807d1cfe169408485c90eba0e1c34790610bb639f4446888b112215ec01588b9116e227c41c8843104e0e9c1de80f10e2a0c0a823c3d3208e39f2839c05f114941c64188800a0d31fdc42181c1219a0ef2209c413088d3a3634c8e8ca0b30b2c19f429b8536042403e85a50bb2222c45b87f70c02390402e80d921ed0a6e084807d0aea15ec14d4ff39f72087c7f95047a0c2423a44ac05b00f108160848c47188a105c21382051b751f1e03e85a5112a1f1a81fc21f0cf23fd281dc3bd108e21e44498fa78d1e175a32bc07d0b4a1d4c3ac8e931d221adc264865720a922a601a84011fad20fe35b85790b4a00ac25183a7107e21e444988a90ba61dfc36a4fa5821204dc00780769ec700ac3fc8801117220c441c88491ec53df6015888d111622e445b883910863d8e1d283a7077a128424d840f10d3141443484cc9e5f1cfc8078d579fe21762102c205027122ae16f8f62910f042402e8077001e04cc0c28ddd2192116c0e785bf1d1d1ff602e8fa48f8f45a42eb47bd85b21d4c189464f85b2170c0e6408b8116032225cc1d1039e0b2c11941099aae01f404083cf07b639fc0848045009601247378e410b8a411a084cd5700fa02041f08e7d07b639fc1e781091cea12e425e803f076a15d42b385950b323a3474883c5098a135c26c8e931c82168c8ba87370d6e1c5c457889f0ffa224482085d51cde19b4036909b1d1d12e63278d5700fa02041f08e7d07b639fc1e787bd09b201ac8bc83cb1cde167c2e085bd1d263a3c3e388011062225425c8e910af21cdc42ec6750ba91f1e03583cb0b7a3a3c2cf81c1037e0af411390688f7b44fc6ab474d8b8240ea327cd5700fa02041f08e7d07b639fc1e7864f097a00fc1da8567215a3cba327ce79219e355a26ac8bd10b912ce3a687c68727170c16c903e85473f44290818981be1252040c1091cea355c03e8c47188a062404084c509a6135c26c8e931c8201240a08e79054645d44558e6f00da17147a681cf05960b4411a813d04660634703839102de065a151c07d0102062426b907c810306246ab839322f60e4c0c48d5700fa020472084b309aa0a8c74985a30c9e4582396c227037d193e035807d1f320af416b8e6f0382200441888950bb241642bc90bf1d221d6427d42a389aa06240408e4100d60e4c6ab807d0b820b6c81f8fb51f323a447378e070af2169c00e85d91e860a8a26ac07d20fa1ccc0408e411efa0e4a259c1890102390403583931aae01f43dc87bf0f7a3e9c45c883110f239bc41c88950ffe169c0e082bd1f3204dc703800f003a0a8c74991570bb241642ba85790af63a4484a8e7c854701ac7cc8e0700fa17048aa903f07d23a4473e857909460e9a040c393031201f41518e6f0b4e0204749905d100220c444a84b30bb241642bc857b1d2239f425cc759227912ce83d8081854639bc6ab839303121d4c09e8e070966020473e83e909a9020609e8e070b82)))) (q (q (ReplayFast.packedGroup 6 0xc399896d17562eb46e983f71bb61ff42d8840b0802377c6ec87471bae0e5c18a83131bc237246208de305aa44446e2802b1fa620dc3328fdb21e2428a16acdc90e660e5c18982bd062a09e42d88bad175636947cb9069106e13243328de7038616ec16a82190f4609a434c8359042a18143344c41884231046d24de18e660e5c889873b1bcd310620b841f0272081c6f0496d80fe102c03e845300fe3a0c03e807f000639ec4b683f71d0125b607780510e660fdc61f8c411c7e1d1c73b839721ea3ff470291111b7225b408690ec9ffb169c02880d3005625b46dc8ffd1fa620dc33280090176070a73dcddd1cf53a1e20f8fd29cf739ec741c3f71cd939ee077839b00ba0fdc74090af1b7103be1fb90cc800701fc205807f079e01f4077800317562eb46e98ddf1bb6421420087fd1bb215ec8678f971b4a37748488dc9111619947ed860120aa375c6f383970ea60c4c8788314800703bc03f807d0802114c001496b8aa20662001c3cf1cda3a042d38e7b216a39dc1cb857b00a2000c71f896b21da36e48949091111a222c44c8f4f0cca43d40e1821904d209c40f082070cd63a0c20f86211fa61d9c0158e872102381287ac2bd058e0c4c3a98e88a1db020c7cb8027084220dc41d91450f8a02fc04e821903c209a24b5c179033a154408a896a800739b474085a700ba377432b8db9003200c404190f500053ff620b841f0272081c741496d80a23ff24b5c96d09ea25aa85ac57b0bb222344458f4f21da3e5c02e9129216943de29d876ca1eb01440bc80bd026604d406882bd0f4e1ffc0e150ef8aee1a0c2e950ed80a2199430084531c7d438e4468f4f1f2e44a46d250db80aa1802867cf4f111a4242866c4011cf53fb67ef86911fd943260b68006a17f05b424b8006a1771a347da4e7188aa0f342de8e70a16b114c6dc50af8106014484284531cf6009c7cb88370cca00240e080d1218d3ff604180271ff937962a8841708e103de2eb8fb50af237648308de481c303dc07050ad8af21d142ec4f97804e3e5a851d0551bcd42762c283a693cb045c08a89e4a1373d0c1d0507f838241fc1de5099897a0ed2848c68d0ba5423e2bc908d8d1a175a845c57b1cdd422619082eaa10f163c1d950858b4e16c474050838b6a1d442f8407b80be01ea83ec5b50e9243aa7fecffd1f2d41ee2ad83a4a0d3009c2d28f97209b42141de45dd90b220ea2edc5dd0ab6176a824c0d30046020c3d250479116174a81fc579042d3a1622a84531d0940ee2608810a04b01841e34e758e7e39d261ecc3f188214823d5c4210749113e2c581638d2a17ba0b0c7550985000e229844f1d0230f46dc8e7b1c0a39b40418f9700a220dc41d8009228a1f1406b80d5000602fc0b18161044608943d54ffd801220da7f9cf431f693fb67f88fb49eeb3ed42bd802b1ee93f7e02891769f77169c0df4fb58af6175a7cec5bd07953e6e39b85d49d2f1a4433f8e969f3341fc6dd4f9788423f4a7c3c5790e8a17727bdc59507653da63a787551e5f1b142b94f1d8b663d9a749c2bd0e61378e22984511bc53a4611b8e8f8b7e073a746ce730d223a0273fc2bd026939f62db83ca9cf316bc7f64e758b4e412221ec037087939be2d3903e9183169c7f948bd8b4e45ba45cc5a71e5d22de02b911a916b018c7c348af80c63e723fac0630fe922b63b18f1c9143016c03b489f808e45da39cc2c10e71225e33990da9113012c854488580aa448243fc58b21dd21e63ac911490ef016487e483580b244c237ac75f0de920c62c78fde82cf053c0b34169829e05a20b5c14f02d505960a78164830705440c1417f82a205fa0bec15102f91fa641a87e88fbb20d43ee482f90fe20ba3dfc8310f7d1e9e43c87a6908f21e442345fb914217ea427c8a1109d212e450884a903b22d440e482d917a20b23cfc8bd0f3d213645e884c90db2304436481f9182207a43ac89f115d216645688588f8722e43e14009916e00222fdc8970bf51596444856490e722142b2450590ee1412438c8710a0921be439850490db21b4282482f90ea1412416c86f0a090c7e417831e905720b418f479f90560c7a004c79f00111e9e3d380089c8315c43204e078b7a0f126eec05d225136ee02c90b4891b1d842464d578b0640923b9c75f0ee5311e0358f7a988b01a47da4c4380d63da2455c5b91f7503860ad80e08d8b1d84362417782ae05da304c7630c111dc63af87708edf1d7c3b7476d8ebe1db20c6c15903191dd63af8774908701a4455483f8b82455241cc0692145200603290fe8ffb014c02c8dd2845f10dc1d9410986660cb4171407d8ffa39fc03e8109045e01740298ddd221201da3fec10907ee3ff210bc5a71aae0702108c211064a085a117c109045e017c40087fd00f92006084822f00be390402b8e7f0ffb17141fb83c8845f39041178e6e8fef018403b47c78cda174a3d5c505063e3e5c43a422f8212015411744a18e6e426224dc7a5111910f60b680ff05370054056422f80fa03be1fb807e811716f41e4407d887a39e403e80ef211a022a102c5fd0c7d022e077807d1cfe042482380ef00fa41f40778e410942381c09f8e79093639d41178733072e0c54189827905aa08140458ddc845f1ccc1cb831500fa0a94847408b8212016c6238c45067e08bc0454205988a311c72084a11c0e) (ReplayFast.packedGroup 6 0xe2c78888ff1ec30fac2288f0287171a9c1fe85ee83ef164402081b51c7e12e40fb81ff1e3216dc2dc8f031d52116c6fb84511e220ff41da86a70be61bbc1c58d211a3e43c403181851ec20ad419f80fb1ebe0de40cb4f6184f23d8271fc5911bb2368c8938ed11c7e446a304c4110c1138fe1e78dd91b460f7c1ea8e3ea2e716dc2f744b98b223c640d9800b22e612e4754517584f20b928b9c591036600f471e80411dde002c00681b11bb2368c0b98dc300363c648b98ed1224e0aa48998f1b1e061614251845b074e37246fb51739c7a37640a18da2a2e33c448b5c4451bad05ce8b58172a2df37646d1804b008e3aa44008df6a2db0fc4781516b8d4e156420284809d0b37646d18e8507aa00ec7774fb18ab21202462c063118905ce78881731f623aa416688011bee3c6422d8f0307ea23fa8b4c1431c790b366ec8da3079e0f7c1ec8eef1e0600ec2c783b521ba01b41664fb19e323ec422a8df6a237050c77790ab1c793ec67d8911b22aa0fd47815157830a39aa88dd0f1030a43f60319012a1e306e47688e6b05ce0afc51f4fb19bb2368c1e783df07b23bbc781803b0b1e0ed47d88067059b139c73e4173872e05cc87e8ea882e737646d18f11224e05cc1008e99003e3c646908d1f22ca37dc04290f11cd61d6c0c2806306260c5406282d3059a3caa0b9c17322aa44dc78145e79bb2368c00c801f03663a620b9d12702e6163413985e70bca1dbc5258a610f2a298a1c8c58f1ddd05ce6ec8da322ae446c74c801f02e60e447544173a2aa3c0c78c8dd91b4645946fb817322cf44cc71e51658b56012c8b1c22722c301d480081bea2af00dc71e915522663c0a8aac4511e3145468768e6aa27f1d6c20285f2a27b0fc415d51378b6e1d6c1fa85f0a26737646d1813d2263440c73551198eb617b225cc8011bee116c78185b91bb2368c6908d1f220639ac0a0813d1da238f425c83970eb64462897c13d1cd5449e1e78dd91b461d6c2f98fb10d4e3c0c1ec8f109c7f3c0c78885b71c7d3ec66ec8da321ba3ec477783df1e2144866ec8da307b20f547888eef0d4e1d6c81c511f80d23a021c5d11d1cd6348468f8299067e0e2c169875b062544766ec8da3028204f476882a71c79446e0ff82a1035d44567bc8f10a2270fac1d951118b8a073a87fc1f7067d43f641c8e6b21e337646d18d211a3e04f471e875b22213a166ec8da3079e0f641ea8e84872320046fb8f1921e20e4413986a721eb115478850f38aa2067a878c5b91a42347c25c8f19100237dc0368e70a1db04f471e4233841208040d987010ace15a414c84b9046600440e681df05a20cfa104c2a10411438e34883d70bad433e2f885b30d5d43362108a56a18f00cc0d950b580be4492857c02503ce0692851c02b051e069a848c40b00663f5a438c85f10e142162cd81b4a0d3017c2854ffd84f20dfc1724ff784b63fce7fb85da9fdb159c1e44fa586b23cda7cac59103653d6e7c08f59911a175a796c8410f5a069a747c57b1ddd3a36028821d0b4e449a104c209035d3a2621b8f109d0b3c44777858f045d3a0e01788a080f300cc03c4e818b7216440e881cf036a3cb40d94e7b8b3a06d273bc10d001139ce19682129ce3116c7814e6d880e01fa71fc6a70bdd38162ce81b29bcf08040d94dd99bb237dc03f83f7080e379678184531e21378e0d38e989bc342ac7774ddf80b6142a6ecc05b1bb23bbc01a8fa49bb3228403f83cf07ee102c2038f031e2a3c442d28dd89b93372441b4ddd8e8e17626edc6751e3137660178dc30d1a22426ebc4211201209e01683a7034e125c4134dd58b4e3fb2285c03300ed112e1e783e907de3bbc78886771f690a363dc87b71f0219940d381a5037e07041a3828d03aa0db43cf882105911116222850b0895374e3328dc91b7600548634dc98b62016433290f3037d36e631b86ac9b4b15ec8978f96975b08fc74748919fe63e5a443c38105c903de24b80ef850e001a001c0ef00fe10046ec840b1bbe01f40018bad1bb60f3c2d2805f2252378c6d288871f2e37547a78691111a03da077c07f081601f422980ee8ffb0de41cc47a3900e20aa181c279056103be001805f00fe0f3c03e83f701de1e8c2bd830320e644a47448db90b463e5c7a7888d0ffa3a3439d85d28ffb017c7488dc8860701fc3d180ef07ee000c02f83cf00fa37242df88871ce63a343fe85db111a3d3c7cb8db9005e0f3c2ed888d1e9e223c40b8e770af6378418182bd1bae074a181c3cf0bb622347a78f971b7222447ca888f10b23774702816d000e040414380150606442c1c28dd29bc30f3c24b84ef09e60e844b8c46512e137761e785db11223e544468f4f0af600ac1d3838701e20c0a43ac71710ea22426ebc21920dd374e6f2819e9b933d6c7424dc5911a174a260c4c1076d31062b6863e975b000c02f8f5a8ffb1d1c73b47a387ee102c74043ed9e86174a001c7a31ba601f403f800307da376c2d887fd1baa0f3c20584011bbe37643488fb5111a222c7a786651fb63e5c0e083bd1b4a377408b8dc887db37541e783f900c20fb46ef8dd90b4e1a448718fb48f4701f4229807d0f4639b40308e7092db1604041802703d602747ac83a48f4701f403f800307ee102c73983cf1d023a348428fdf0cca222c7da80ee85ab16cc2c586950bd9000e03f83cf00fa)) (q (ReplayFast.packedGroup 6 0x3d3c44984811e22114423d8f971e0615d42bc8eef1e36010422590949d1f00f415790848f9b0aa40da4481a0a6224c2198e990bce19ac24045e7885a3c640b98f150b42175c7da85750af23bbc78d83fb0976134e02083b489031ee47a7855902e63c5424084d307f63a3a269c42d1bb2368c0438dc3003611fc240841707f60e94777447b8036168433b843da04e01d2219c1731e2a15f46ec8da3009210b40438dc300363c642d0843d00e910b6219842d1cd510ce0b98f151bb2368c1f18f1107b6311c781442d879e05cc78a8dd91b460f8c78883db1e060f847778d211a3e04f471e84bd0ab23f0427b842d08660a7e26984cf0a41021e0b98f151bb2368c04383cf07c60f6c1f08f111e063bbc01d84371efa0ec42b384bd18864542119c4170749021e0b98f15010e3a642be8f190b420a7c119843da0a6224c2fb429f9bb2368c0228049008e39ac87d8df68467179c6ec80751b45061e1f783c8824315641cb819e810f179c6ec8da3010e37dc0238075010e37dc23d8f031e3205cc78a85a120a608cc4498ebb0cf23ed42eb8eef0aea3df487a4087810e38f423d8f0300ce404c068cdd91b4604f48ab40879bb2368c01c847b1e06021c6fb8067010a005c06c8e6b0092179c03a87b70f9a199406881731e2a404c064818702f208642628fbb02423aa415e8f4c830f019c06483cd043217148aa40878072179c0c380871d75061e6ec8da3008e3c640b98f150b4219e411080750f76414c40b889304b63ed42eb81e11dde15e481982af1e35021e6908d1f040205b4043843d055a0a7c88e833f1cd60e3c0c38196846737646d18047007205cc78a8f190f6e414c332889304663aa48b6c2271f75179e23d8f031bb2368c00f80211d323bbc2ce8f7d22da08042f3516d9e3205cc78a8f110cee1ab448441fd83fa0cfa7bec3e7045d376e15380fe88f737646d1804d1e3205cc78a85a11a3a11ec01d80371dde38f42bd8ddb0bae04f47be4ddb82e6376c78a51559f763aa223dcf1908f6116c6fb42339e3205cc78a85a11a42347c10081b3046615d42cd8ed10bb21d1478d510b8af644c2884c4bd1f813e3e2ce83fb045d11ee0428dd91b463c6423d8021003a3bbc71e910b086e461223dcf8f1dde455478883fb0ab210dc23d4f8f9e3205cc78a85a10af63e3c7a7904f911a17da7c7c08502e63c542bd83a5082e442c71e81731e2a15ec6ec8da3009a3c642d08d1d027a3df42fb4e8580c64402738c55909ed12d62c783fd045d05ce73881731d763c646ec8da31a42347c7c78f03009a44241e78e8507aa0f646e18eef1e22006c8558e3d096a1ee43db8f810cca41ac75485b900ca460c74c81e7215e068c2c3828f1e36413c76844b5a15638f46ec8da31b86006c8b5813d1da239ac3ad81850ab213fc0cc819d096a0d540bb51099e323e3c78185a91bb2368c02681731d764424777858f22da3aa410f8451037e3c443ff83fd20a608bc8c3c0750036370a8b6d1091dde3c647c78f031ce205cc6908d1f00ca460c8b6918588a23c428c1c0411d0145b62c783fd045e370c75d8e990422079c5095167807e40ea117c03b045d442678c8f8f1e0616a46ec8da3009a39c40b98ebb1a3a008403a845708a21ee43db8f4f1f0219947ed906b077a3aa48848e990b1242bc898c3a7074a14ac243842b109e21ba884c0651bb2368c6908d1f1d0200f471e912f00ca348468f91091d013e3e6ec8da31f1e012489850a383ce096a7c7cf8f22cd40be6ec8da3003a16dc2c481a721460a547688f1b07ea413a7c7ce7109723c440338dd91b4645b481780211f1e3bba8b6cdd91b460f7c6f0502f82e63aec78c8e7109723c440338dd91b4601d43dc87b70f763d3c332881720d63aa48b6902f1b8545b68b6803d007e3a648c0c1ff1ddd45b66908d1f1eee0fac77781ff227b3a0474c502f9e3205cc75d906b1d5239c403385b7205e073a835c5ab20d540be01b81731d763c6473884b91e2219fc10c825b03c205b48174e7182e63aec78c8dd91b4637dc738866522da3aa422a845b1e223c0c0368f789ce344f4768917b1bb2368c0b98ebb008e3c643db87c10fd601d48bf8dc30106460471e91331ce146068bf8dc3079e37646d191811dde0f7c1ea8f111e061d6c2ac84ff097e3c6c2c290af1eee3a640059176a30345ec2c7803f22ee0ecc74c841703ce02728bfd17b1d0a3c0c8998e3d006e45dc74c8de11d0a3c0c8998e3d0b12069c0d2828703c210f28bdcdd91b46006400f801d1d3238f48bbc59122df0a9c0da516d8b562222878c29121e144f678c845508b644f48b68f10a2d737646d180750282050c7358e3d220642ac78183d51ddd44f66ec8da3227a3c628b1c1411cd544f622d81411e0639ac893c06b1eed3d8620b8e3f8b120e9225cc5b7227907de2d5801b22c505ce0b981f7097238fc6ec8da3215638f47b091272237050c76850f18b0e069a7b0c1f711fd38fe7888dc31bb2368c777844507be433225cc1f70d4e3ec20fbc1f71d3243c41e78dd91b4605cc6e1801b22de3c6403a87b91e9e07fc7b08eee83ff16243d541f79e3212e40ff8e3f03ee16dc78184511e2210143538a5f0be615643aa8a5d0ede1e5c53141f78b2207dc78886a70bde07dc878c4051e2107de0fb8eef02e6370c230916a83ef38fc2c88f1903ee) (q (ReplayFast.packedGroup 6 0x15e40b88ea90b4e37646d18df70106006c0238087097a0ed41d885670ad2167420b8e99104a1ee43fc8075037e22241f182191d763c4434f8662904b37646d1801b0f863e0404d81a702be03ba2fbcdf707f60fa46f244d3a15602ea266c69b0bdd0e2e01c81b2817738f46ec8da30176446a17ec28f03450a3633581711d5237dc10e906e817738f41468f1502e23aa42d38dd91b460bb400e8df7008e0bf403a87b720a619944498fbb0382089405d8f0307163c4485d8eef211a15d42be85791d323c6c02087cc81af167426940d589b20f3205dc01d008e01d43db8fdb0f720ef405d87a501a6035c06a82c9104a13321c5c0871bb20e2c6d142fd9bb2368c17e8086871716f4621912e85fb04f41f183db1cd63c4478185bd18850a366ec8da3003a05c47548df7008e021c2d991331e0616c43ad828d1d7642a43ff905300ea0f641ea8f111dde1a6c81c428d9bb2368c8998f03010e16cc00e8df7008e44841468074855b1a6c788428d810e1a743db86650f7205c47548dd91b460ab474c85b305da00746fb80471a3a0bf478185b108a606fc78882190176198c3d2856901a60e2c14685891ddd0bf63ad83f50be50ab60438591055a3aec34e875b1fb90ab62c880870b6637646d1801d02e23aa46fb804722663c0c2d8875b111217c43ff83cf22b505c66ec8da305fa3c541568ed1107239ac87682fd1e2a0ab476884331d3205c46f04433807a45da0b8c2fd1e2a0ab4768917b02e237646d18df7008e10cc3f9905300ea0f3c3ad85f28867021c0b882fd1e2a0ab476885f71e36161c8bd8dd91b4637dc2198ebb008e42bc0d38dc3050e45fc03a816d0f72001c7a784bf892e0e9a156cdd91b46458c6ec8da308663aec1568e99003e0bf478a8df7008e45ac3dc8f8121e23c6c0a18e3d215612fc77790a10b1242bc6e148278b12209a156cdd91b460bf478a8d211a3e1204156911e8bef16343ab8fdc891b0cfc1b2c6bd05090bf60b884331d760b763478908859b00ec1d842a587d2426211ec68f1f6908462be90ae8413167402083b683bf02247df41718cd637dc2198ebb010e16fc0ef8f150d363c441048ed105fa073c32d85f71d323a0477781711b86084411dc1e711e905c6043858f2006348468f82091da216fc17e81d10596073c11e823b067e08648bd8dd91b46011c01d82cd00ea1eec40b825b04ba07841c2817105ba12347e482a506c90b762c783b507d60b72740cdd91b46348468f82091da2021c2df82fd03a20b2c0e7823d04760cfc8bd804707be162403a87b91e9e3e041d381ff034e125c6e1828702e23a040038e3c9d0340bc16e45f79a42347c04385bf03a20b2c0e7823d04760cfc78885911d02460c15080391dde11140d88dc306a60d8421089650f06252a17ec06d05bb114c78142099bb2368c023838705ba37646d180870b7e348468f81cf0432097440c905322d6006400f913c83bf19ac6ec8da3010e16fc02381df0bee073c10c82091d32007c2be8f191e060f241e780750f721eec8298f81102e224c0d3825d05fa176a104cdd91b460824156c03d22d1082604385bf039e08f40e882ed1bb2368c104832305ca050c71e816f055a1bea2fbcdd91b460b7603491628413021c2df8dd91b46348468f823d04760cfc0a08e6b00d20b740e841df9bb2368c33580870b7e011c6908d1f1da2077c0e68f4d03a208f411d8f030026002c78c8e990bee0cfc14c82850ad606d20efced11bb2368c33580870b7e011c6908d1f05ae0b441658e6b03be086411d81c5067e082400c90291d3200e4020803d1b863bbc71e808307c2034c03a87a50f7140a600c8dd91b4615f478c8f0307920f3c81442099da237646d180470bee3c0c1e483cf04123a6400f857d205301d43dc87bb20a63e0440b8893034e09742ed8287070a1ccc18a42099bb2368c10482a11b8606bc81981e122a53ece40b825a8bef37646d180471e323a6410482a11b8606bc0f085f69e3316941ed8f1883bf0b2c16880870b7e37646d18047039e0044005806d1e060f6c2d281df1d323c6600f81fd8afa10f20efcd211a3e077c0f085f71b8608240fe45f78b4a37646d183db0036020c81987b920a6114c3e188931e2202747da85d7082e3bbc2ba83fb0765077e0d781b3054215a40ef833e890339ac6ec81411b45112e043869d20510e466ec8da3079e0f541c885ee8867021c11b85bf1bee073c0368f03085b114c7d98f1082e715c42b486fc810f17dc2198e6b085a021c6e18f1902e63c542d08dd91b46224c82990331bee018c84a8dd91b46021c6e1842d1126414c8198df711163c640b98f1508963a6487d84811d7543ee2be85a10cf23d6c85745f79e3210b40b98f1508963a642be85a10bed40ce00d804700e9179e06c82a70209112e78c81731e2a19d48199053112610b478c81731e2a16847da85d70bce3bbc2ba85791e22010478d845109763c0c22583b4a06710cc735842d010e370c78c81731e2a16846ec8da32066011484ac04b009a3aa478190951e2219dc4488eef21eb13641f488b2a12b17146215033885a37646d18087230d3dfe00d8074890310cc7358f1902e63c542d086650fea3dfc15e823503823aa2219c42d1bb2368c0438dc30036012403a84331d3237646d18049085a021c6e18f1902e63c542d087b920a6) (ReplayFast.packedGroup 6 0x1edc7c08665031609040fc8dc304d63c542d3857d1f6e3eec0e081a703da0794156c27706da09c6115880d105509ae043809b02e2062c03381f91b86037c6ec8da301763aa402580d11d32007c03a87b91e9e05241f883eb23023c42120c0df1bb2368c043809b01763aa402580d11d32007c03a87b91f0205c40a482411b8642bc10885891e2a0fac77742418316026c0b8806703f1077e2d3857d0d22175a0c5c0df1bb2368c043809b01763aa402580d11d32007c03a87b70cca05c40a482191f760fd478a41719e06062c0b88087013602ec75485b101be37646d180d11d32007c02580b90c96347403a87b90f6e3d3c7c086651fb606940d38dbb037e0ef41a3827706da075418f879f101608ac1298f191e2a10141ff8f111dde11341d283a7083a121c417418b82e2034474c85890afa3bbc1ff8f1482e323fc06fc09b010e37646d183cf02923c0c1ed80df1e290526033808a81bf021c2d98dd91b460f64156839081a3021c6ec8da302e203441e7808b1e060f6c1ec8f151e2216cc2c884cc81a305c46ec8da3010e026c05d8ea90096034478185bd01160f3406f8e3d1d1e3c6c1fa8f150af20fa41f784d909da13947778f111cd6052441b86652082180415e8ed1223a0c420a4cdd91b46008426c8e6b010e348468f8f97074a370c20b81df02820a7c7688175054e001a06fc17101a23c0c04385bd079a37646d184d9225d03460b88087013602ec7548d211a3e034478a8591029238f413580df048239ac138829905520a8478d830f0366404419f818b05a604c2187cdd91b46007404d800d00820c3c777427184d637646d181491c7a00740688f150b2205c4043809b01763aa40da800d008200e477782711e360c3e6e4822484e3370c77780870b661d5c2f6869b22e109066ec8da3029243b206fc26b1bb2368c0a48e3d01a23c542c880870b66026c0b88d211a3e003c0da829905520a84897801501be1b142b98605067e09040c580ce84d737646d18149223638f2112c4a3213905260688f15010e05c404d80bb1d5200f48bb848101b216c46ec8da30096026c0c291391ebe131415e907e81a305c46ec8da3010e026c05d8ea9009603447688481028638f474781851ebe3c6c15e8745207d0346043809b01763aa42d881711bb2368c0258149223a0a9c1548e6b1c7a3c6c068857904d63e146ec8da3010e026c05d8ea90b6205c40258d1d1ec63bbc02081b30196404c11c8fa48293021c04d80bb1d5216c46ec8da3009634741128e6b029238f406882711e36166c3ac81b50622010415e8eef038215ec7b142719cd6021c04d80bb1d5216c46ec8da3009634742bc826b036a01048228eef057a3d8c0e0426b8af237646d185b10096021c68e85670ad2167477784a31ec63dd40df866b201905260b88dd91b46021c04d80bb1d52012c01e8e8f01b206d478d85750e820522112cdd91b46021c04d80bb1d52012c09e8e3d007a08920b8cdd91b46021c04d80bb1d52012c005806700c63c0c73581711e2a0f6c09e911d1c7a08960da8e8f0aea3c6c3a086c082e3026c0318e6b0016164488e81b4817701945d6409b8136200c6ec8da31bee011c1128eef004201d482988930f6e19940b88ea904d642a40e08ebb057a09c478a857b0bb21ccc05d8397061d02ee04d88031bb2368c6fb8047044a3bbc01080750f723e0405d8287054e378a138c1711d5237646d18df7008e200c1128eef004201d43db866504d6070415e809b0f723e0405d84330eb63a641888589050e069a135c09b100637646d18df7008e0894777802100ea1ee47c080bb02e23aa42ad85a71e2a10cc74c81a7050e09ac3ad831084d7156c6ec8da3044a3bbc01088031bee011c03a87b91f02026c05d81711d52169c78a84331d3206940f0859f0f6e199404382bd0376086410e8ebb0d3a09ac22583090bd9026e4018dd91b4637dc02382251dde008403a87b70cca05c47548087013610b415e81c10376169c10c821d04e110b64018dd91b4637dc02382251dde008403a87b91e9e02ec0b88ea9090210b42ad85b10b4e0e9c1d28f031e2a125c03590a11b86108488a442d890202ec06c842d1e0601ac26c8136885b200c6ec8da31bee011c1128eef004201d43db866502e23aa40df821921523aec21680868903120476842719d763c5434e8270851b15c437e409b9da21bec4018dd91b4637dc02382251dde008403a87bb102e1ee43e180bb010e057c0b681951b86020c04d841708423c4423f869f051a3aea37dc8031bb2368c6fb8047044a3bbc01080750f723e047a780bb0df600f474c858901ef0e9c07b81a68df7200c6ec8da31bee011c1128eef004201d43dc8f811e9e02ec37d81411cd6036405b8827092e3a641d382af0b0a3c6a37dc8031bb2368c6fb8047044a3bbc01080750f6e19943dc8f4f017605c475480070df6125c7358885074d200e6ec8da3044a3bbc1f08f1507be3c44043869b079e3ec22fbc083037602fc269c1190f49089605d81711d5237646d18df7008e34742698dc3215612f478a85f71d32007c1118075079e0f8c7448fc0844715f400f85a7008e1ee43db8f810cca3edc0d3889f1f76070413b834704460894414880303e917de05d803f097a134c6e18df70b3a082415284371bc9134e2698f15017600fc2fb903b1e36))))) (q (q (q (ReplayFast.packedGroup 6 0x8947df907f173d26567b681a516f1074e8168f8500320c9c19c8213132a2a740e98aad087a3de67a08bc4887b0134342857707b6169421e4aad809a07ac00c8083155a3de46628041007e31245f98d5701cb1fac3f780090f8a039404c4f7987aa25b2556c6850aee0f6c2d290272065074e00c8aad03d633743428f790ff2205412d8219215e00fc5f5900d177a3f7c62e813d028616fc0e98c1905ae3282857c51f0a1e112481d8cbc9ef315dc28f815b0a2a143c28d815d1e9e3e046ab8c3d1f2632f465ac42707c20e92556c51f0a1e16f41e483cf07ce11245568f4119692ab60f5896d155a331410c868504b640cc8298818996b07ac81d8bb8955b011c4b68cc5155a08747dd900120652ab60e78c58953b26540f58f85064e0ce4109851f0a1e111c88f84231f7e33c4020868500fa08443f587ef102e096c10c900d1782011c7bc4a1d879e0f8c0a48cdc932b07ac8168f8500320c9c19c82130a3e055c2878335143a06842c190af0fd6446c54e8447155a01340f283d507b2330467e803f05722fbc14a8995152202540728008955b147c28784470b0642bc3f787c50fd607ac00c83270672084c55683cf196a3de600c81571232232c2118fbf012a00fc00480e517dd32d60028047013a108c88e4aad8b0642bc3f990530fde1f140f581e52066001404e84231f7e2f0466c83eb02912a7650e8583215e1fcc829902d1f0a00640ae81591ef22a740f29033009a012c555cbbd21a2317254ec69b064e446c2d981eb0672084c54e83d50d3616cc5558cd1007e20c45ff875b028632d2555c69b0a1e0c9c3ba8aa98d121d9c5564a9d8a1e0c9c3ba8583215e1fcc7c481eb00320ce4109832f19d22aa43ad8399153a3282554c51f0a1e20c42248cbd084e0ea455486cd1555446e2c190af0fde1f142d981eb0032163488d809d000a07941e7911f0d3644863aa85eaa23f07ac19383390426147c28784471231446e2c18019064e0ce410984232236447c1e783fd07d607940268cd8a23f105c25d8fbca23b2f040a48cd8a237109c2c685830b6607ac193832f1f7e1a6c88d85eb0eae0e6464e8a9d8d120e1c54e511b879e0fc40f2804d197944567fc8074943b07ac81683270672084c28f850f143a1a2450d869b088e01f4876c423142928760f5902d064e0ce4109851f02b6143c0ae8f930b22112487691151ebe1dd450a8a1d1f7e184434d8a1aa22b07ac81d8c9ca1db07ac193832f05da0e641c38a10a1d305740ac90d1847e033a4b6c42712d9227644e8f8907491ad635a87a0a177031c1244a9389460a54549509d9f02205284cd099008200d459f5099969a00cc61d502d86720cbc81690959e820922846c2d7208941fe20290509873056c0ac8143027a30e460382d7026140fe0628b32a05b0c9c19c8213205a40fa837c22104b540fe7b688f4a077109c50a5039819e3e32816c3270672084c28f815b0a1e05747c98449205a33345cd842703d62462816cf85007a00cc1938339042640e4597902d16e140e60f588f4a05f135c172502d82ba05640678b6d08b611545c5813d171e311c5ba4f6da05a3db45cb502d83ce07ac6255029a052088410e8c6ca053147c28a850f0a362ebc10f8f8ca01b05740ac80ce9f93033c5d94f6388a63d8a7e0d00100e93efe7df8423083e2e1a7dfcb8f084e33027d8cf4104853e160ad815d002d3db60f48b789ec73d045b6417d822a05f237ac54106ba1bd27afc2a9036118be04b81688c4b189431785729e4f1194292809702d210b47814f1b86c615247238f510dbe3bba78ac7630c061482095c5290c090496092812b002d3c460a7852910590abe270848b09fd092e157824a9e0714942154eef8c5a188c2b946f38dca1bcc2b94ed18ade159c37e4ebb8b32459c1da80a702ed3aa676e8d8d07aa3bc274cc69721a13a261e883df1ad13a062a186e91c8d39ae2ff84149c8f0d8c3b84e3d890e12a2690c5491a4137de2b886fe8497166c0db424784960cb41234de5890e21b2115c0bd0cb208aa6f1c53b1ea1378632c8f270ef537661ab8f509b9301940e54dc3907e22cc17144818b2e06ca22fc22b0902117a146c593051a190a6d1c2d700d23d7a6a3cd470455356e2cb81b09a8f1f9c4074d2186c63d42215c40f085534763758770838b071481646278c62189c2b9485386c2214a288c511088d2eb62ca83b49187145c223488586c2215e29d877090a714ec3d9484f80ca0922417c7dd10c520ae05e8182904f0834412c5970369202e207845e9007019400b47b38c6a3d423d8cf6b08bd1e7e415880d04511bee2dd87268d8317041e244c7817a196422f885310ae1ec441687e91186060c263877a8c0b03ac0b344b189621482300c5b30bdd13362dc81cc89031ecc42b444b885610b642787da883b166c0d84391807e3dea1b6c03d035d0c3e18485f285a716440d842ad817a28a2135c26b055a016402b8d46855b09ac6ad80551a9509ae024804b009a391a120c589215d05d62c790e8820f00dc083815702ea14820f6c5b1037d07963f690ae831706140318f6c82e3045c6dd40df8afa007c3dc87b71f0219947db81a71f760d1c0ea809a81a3007c3f682108137169c0258fbb055a0702043c09b0172021c3258dd91b46347405d8ea90096034474c801f01be05c403380750f72) (ReplayFast.packedGroup 6 0x6a60ad815d0352005a816c7550bd93f263a885ec9f7f10142f74995932a1dc2374c6e90ee13da615e8dba9b470c240cb4cf58b160cd428d8451192217f47b482d48d6b30346d18c52889f16e42f741a98d6a31f45bf8339065e06a42d985b90b6e324462982451902113c5a28a93081632147ec842107a2295a227c05902ba05641ea81f71f9106a635a8c7d003203942c58b7f06720c9c0d48031007a2d141068c37089e32445568cf5190a1a842f74cf587be11440ff8c811082440c3df8c0d15cb012403a4aad87ea10143e0cc8108a23212227c58b0a3e143c34a85fd089e190c202844283531ad463e801901ca162c5bf815717c21f0434a85fd089e0f3c1fa8405081632046428fd9168a010c02684210c8601d40d487b91466262c7a780f307451f065f080e519222ab40198b4515522b5464284510f82320256ac58b0d4210142f54aa995523242556c6b50086102c64880e50b1617c4554c74f15231ddc64c46b581ca162c01a803f168a2f841ff86b50be21d6c55346b586720cbc0ae81590b6616e42db8c91048a320422d8fc88b07056c0ac8132835b0ffc3ad85f081cb0c9c19c82131f0a03946468b7f035a31f40208c3703de00fc5f08035168a00646ab87ef0fe61f1482986b51912160c642842307c6027400280748b07322461b8d570fe6414c5a283fb0b060c3c640804d07b601d2187cc43061d160e6448c371aae3e0444687eb0cca160c5a2859f15220f6c64090270b8a17046488c53193219b402581c10e121752548cc3703de284a35ac041186e32345bf8d570fd6199401f8be1006a2d1419383390426056454887c10d6a32042dc8c531b7604f415e904518192a461ff8b7f191a30dc0f78be1064e0ce4109851f0a1e0cd42238c851f7a108c25d8c9505720a5454846b587fe163c61b8c8d1aae1fac0f7858317c20c9c28783350f82320435a869b132a1dd464a82b9052a1d9c54c46b5991a147c28a850f0a3622b464885730bf216a435a47c1a2060c3e09e8c0c835b03945bf8c8d1f0a0c9c19c82130a3e143c1cd842708920c3c0f78c37007a2f841cd81570a1e146c0d681b10b36325426184a315aa03ac4dc41ad80662d1401e8327066a06b455483e107aa322464085b7226e1f0415a4aa994ae00f45f08033168a056c0ab8159027a050c6068c79208a04cc18284e903352a9e0a18c788f830f3c828430f8a1e147c1cd844901ca2dfc64683270672084c81d40e581ca0c3c3e04997884224623e0caa7152633842298cf4861f0394193833904263e141878cc90f822d740198f6d0a1e147c2248b97132e022c1f98919084233d24cbc0e51f0a1f045ae803318963db41878cc9172e345412087ef102e265c682867920de2a9e7a08bc8932f03947c287c116ba00cc625830f19922e5c00c914d04821fcc7c481ff12db2a4c67a47c19e820394193833904263e141878cc900322e5c3e08c4b007a25b468283e10af62f2481987b90f6e414c7a7866511263e5c7ef8cf518d23e9c2d185a51a3e338426b83ef116525b6664896d079e0f547bb8ce092db33243e08c4b0b222fdc4b687b91e9e089468c8f5f132d2a7657285ec932f050c656496d827a01d4612804d220633823e0c2410fe6414c4b68d050f82338402683d500e925b612087f320a60f84819807521f62f240258d15201a08fc63447c184821fcc7c49053229a40cc0ff8bc9097233d2187cb970032010401a803f1eda312c5ae8bf70f8225b409e8c25061e34147db87eb0cca056c0ac8143208a04cc65682bd09b20b5c6708dbb18d10c3e00c813d184a055c0ac910319c2013403a83d9028633d48228cad057a20e42ac8c69033636ec1c2830f0ff619ac40b825e92db2e5c3dc8f81034a068c10882fd0aea161c1438d05195a34643ab832709760ebc3b986488f8300d45ae8041189600643e087b91f0208441ff8d048f830f3c03a804d07d233820e9cf411665061e041809c81cb0c9c19c82131f0a40b40c381d303d6147c2878a9d01ca111c8768b5481cb061c193833904263e148168a9d03a607ac00c851f029a055c287846101ca0e6c2c084270892265c2ac8f41154e2ccc2948553010625b443d809d079e1f043e2808b10762d441d48aa90012122422c886c81cb0c9c19c82131f0a40b40c38a9d03a607ac00c9099169a00fc6ab83fb01162d445548f411666020c0724aa982ba014c02b8b3322022cea072c0e5166d2a760e9851f0a1e00d42248a9d1527055c0ac8a92953b00d40f58fbf12312a4e2ac819883a700645978035006600c45c38f6d16f2074c5c985b31526102c8284a9396e22de45c383270a1e0cd428d8b9f0572130c54949958b1a44820e9c5810d0a3edc3f98f811f1222347438b8f080e022c5c583d30b4a175a0c3d02d1f0a074c54e8b8b0b7a2aa45c98aad030e2652556c6850b7a00640ad815d1f262ab4813c5bd030d2ab65c383e10aee2e3c7438f4f111a175c2d183cd09ae2e8a554d02d03a62a745c585bd216526560e98b8f0d163e1400c815702b23db45bc8583132a1fbc40b914b04bd2a760e9902d1f0a006419383390426143c21e8b930b662a741ea83d9170e2e3c020869b10623db43aa877515522e7a54ec019087a2e4c02680750f723d3c7c08a9d16f2160c4ca4a9d8032056c0ae8f93007a2e1c5b88581074a)) (q (ReplayFast.packedGroup 6 0x3bc0ac83e307b62e3c82b807d19b2079c10881491f3a1fac5e084d911c2020c0238e771839039e16e815b02ba039c1c88f9315132a241f083e319812a265aa83dd16990e4607382dd079e03bc1c88b2f16c22cfc5aa86790b42079c2be821107ae1fbc7c08b51102e223412d85d5043e2d0445984d709371cec5b4439182b605741f083e307b633045c78cf900fa336433c81e704221fbc40b825b043e318487a8017183a00fc09e8bee81cf0b741e780ef01ca0ce4193849b041a45ec1f083db01ce2e1c5c584350722455a073c327066a437c0738c4d199a079c2ca843507220ebc5fd84bb1a460ae414a8a0e81cf3dbc073867918762a245dc40e78cf23dbc19383350b2a42bc21a803f075e12ec15c80e717b62e9c544c1e70422427483740e786720cbc7b7824902ae039c0f38bab0442260c04b80eb1565039e33c801b23021f0c7c082111756020c023822101322a2407387a4a303205409e906f04b62ea487a9028a1bf147c28a850f0a3630f465e8ce503ce15f41088595215e10d401f83af0cf216843f78f8117d612ec40b888d19d2096c09e85d50e6e086410f8c1919da437c62e517b89360b741e780ef01ca2cbc5b08b3f0cf216840f3857d04221fbc7c08817111a41bc2ea8b331ede2d441e98b4d0b2a10d41d784bb0e822d9224dc2dd079e03bc0ad815d1f2645ec5978b61169a19e42d083d316a23dbc599815d02b6005c01e8b3701063e4c5a680270af61d346238b6916761cec02780d3093617528bfc097121d45ee0ae815b1f260f841ed8cbd002e00f45f38c47027a30527b7c339065e05740ac80cf1ede0aea8bbc23108b62ee28b8c0470092310c5d4516b8b7a197a8b4d027197945465c3911b8b2a446a899c3ef14bd2a8e25d83ae85bb03bc55182dca1f7086480650ed97ce04f46ee8c14954703bc55180e50cd62a4c8a890ed226643ec78c807d22c7114c7a08baaa1f7147c28a850f0a3630f406890fb0096011c6728c5d01762ef28adccbd1e3230ea899c5c90a3e056c287815d1f26110c2069133197a33048aac4531e822ee2899c01b219a33642d2804d226543b607280ef15462a4c8a885c90d6219ac8aa801b02b605742fe85bd22b61ee48298f4f1126176c87685971f26458c2b991691f2e3ed411285a319fa1ae468051698e761d0466a86b919a143b603e873b1f2e43b461d84d707d20f2a8b1c15b02ba3e4c00b803d17de3e5c5f3515b803640cc03a804b0092377460490e9175145560f3821101a21fbc0238049102e096c10c8ddd201a2ea28a8c66b22a2456c5bc857d003e45543dc90531e9e3e0444981a722c6175c5c385a10b460fa45cd90ed09ae3e728b1c66b0bb61ccc1438b79003e15f4193850f074e08c47da84970da22e6c2cf85a3173e17f487681030c91455603a804922a9456e8a8815b02ba005c01e915796e204f48aacddd16e945460ad815d171644842d2804d1f262e1c0109133a2ba3ed2890cb7917163c660268f1895472a4c55191330b921ac2551d15122662d84077867915462d34597915522422d528aac3ef1e822d8419c832f166609241108ac6a2a344cc549914d96a22d842288b54a27b0164737513381ca17f45978aa3169a03bc347912116aa409c34b8b510b4a3ed444586650b4a197c06685bf04322d0402c81bea25f16fc32f51218d1e3e5c7a7888d1f6a167c2d185a516d22d4488ec4d707992a8e59780ef01ca0ce40ad832702ba3e4c1068b3f03ce15f410890fb1f022d8444685fd223a2a8c33585d70b4616942d387410e8e2da45a88b4116ca2d241c9c4d707252a8e2ca815b02ba190c21a8b550d222a8c88fc3ad002d44760ae815b1f262cfc2be85db206a1a445a88b5507ce022a88dc4351d3143b65d18c5101a243ec02580471a4e31d48748bd4a1a343442df85bb18e9434669385c318d941fe02683bc9f0717f480146b5a14a06f2187cc7d190a06a62ca907e81df06a46448f850d6a039419c83270a1e03bc1e78f83168a0f841f183db18fa32146408041007e10d41068be1075e12ec187856d0ee2191a7c1c03518fa0f745498c849bbb056c0ac84d9026503be0d48c891f0a40ec00c8b7f0a3e055c28780ef006a00cc0188a9318fa30dc5f08c8508863e5c21088410f5a069c075898a81df06a46448f8520761ad400c8b7f168a3e0c03a8ddd01de31e281dc57b0afa31f40208c3681df1ee47c08f4f0032434464c8753207643b463e80ef007a2f841128c950d720aa437e40ef8032055c61b80ef008543b600c8041007e30dc5f081a7050e0a5475a8c94a0773e047a78019092e0e9c63e8041186e40ec0d350d1a0a6224c2d1873b0bb1377682988930f723e047a790d118fa15ec7cb8c851bba16842d28c91204e3202868c041007e30dc7e78be09f07056c0ac804d009601246408c53181a171487a8c4309b204ec16f8c7d190a0b5c64c842118f2168c7c146b59f0a00640d48c8916fe03940ac85750ace16542cb859318fa30dc64a90d1168a010c1f090ed092e0e9c42087bf0f5a43c463c80750096012435a50ed99122d141f08c3702ae43b43f980ef81de069a876d0531f1207fc6428075009a01246408c431819434664a8c3718fa0c9c28783350a3600c45f090b389860ae42518295126d42be2ca83fb20ff10d41d9503b897a12ec5f082951929) (q (ReplayFast.packedGroup 6 0x20e44528c1d20aa34020d1c0e50bfa03bc0738257047626cc34a85b30cc60ce41978fb101ca03bc0738257047626cc04f8339064e0b740d1820c85bb1a542fe858b226a190416e8fd8834716cc8a7815d02b6005c5aa803d1ec9027e04f823b03460eb42108f62875b455465e41a3813e0eb42c1846708c603bc12b841701ce08ec4d980e50a3e0ce40ad83270a2a143c28d815d1f26083489a911f22a630f467281e7214a205440c87c31f02414c0d18075000a026400b80eb007e2faa8a9c51f0a2a143c28d815d02b201342288453189a3e340f380cf00ea08648a9511fa1ea2e2a2c1c15b02ba0e447c9890e875b027c20b80ef01ce095c11d89b301ca0ce40ad832702ba2cbc5a88421169a3e4c10691350b05027e07280ef01ce095c11d89b30a3e056c287815d013e0eb459f8f930886447c34a869314d5447e2c18b50875b027c11d8b51075a160e2288b60875b0c9c19c81a1041a03bc07280e704ae08ec4d9858b02b6057434a85b3226a3f6488f85ee813f039407780e704ae08ec4d9858b0a3e0ce40ad83270a2a143c28d815d075a0f3c1ec83df171632f48558f9317d6083461e81e7013e429467285fd0d2a16cc2c18640a14b05740ac867f20de096c8528bbc813f006c40a87c31f02027c07581a2875b08ec1d68f639ec62e2a87ac45117350eb612b83ad21ea0c9c19c81a1041a056c0ae8a151426447c7ec50f58476147c28a850f0a3643d40ae815b1f26147c12b850f088624028a1c5fd0b6640e634a865e9ef3147c19c8515065e143c28d815d02b2091481c43ad803603bc12b80e501ce08ec4d9858b0a3e056c287815d03c2079c8c487b91e9e0eb48a18f93088644d40ae815b1f263e1401e8f7908a2328465e8beb1ebe08946744f79999a3de465882251ebe348a8a1c51f0a2a143c28d90f5a2c630f21d6d1890f7203bc0f3801b04ae0394073823b136643d48a1918d22c50b762d9815b064e143c0ae9003002e0eb416e85eaa31b11440f0851f02b61454287851b02ba3e4c221913508a6462e7a08f8ca2873d3c0f381e10a3e056c0ab850f02ba30fc7c98443197a0e942c28ce904962fac4c58093228543d611d804d187e3e1401e90f4a31303bc0f3825701ce08ec4d98f7f009a012c0248c5d187e30647c28839007a328487ac14317d53de66268cb108662fea4d9c51f02b6055c287815d17262d646788cdd00360f6402690f51ef2079c6248f930886103466289b30126005c01e8bf32286461e3dc8074a2873d3c3d280e907453de65c98b5919e2337487a804d07b2006c03a87b90f86061c7bc50f5809a0f6400d815b02ba05642108cc51f2631240f380750f76205c229846722862f1211dc0e7047642e45ac918702ba056c00b803f17e604f487a8c20a30f03bc0738257217233c45ac8b9302ba056c11d8017003233141208c49007a2fcc8c3815d02b6005c00c8b9319e20904624803d17e645e40a18ca8a30f04f4610424187be09028c0c817070e097a8a7c58b066a146c2fe82d50ae61d5c3a886c4a1f701d4800906aa14700fc5f75095998230ec33f90a29ecb2fbc0a18ca49e9733e41ef8ccc847742e411d42dd8dbe1dc2120c2411e9607fa11dc25701ce03bc19c815b064e05745c98b5919e2319416e8cc51f26083411d8c4885bb012c00d842107be01d43dc87b71e9e19941d2855b111206fc87d8bc484af039c07782dd04ae2e4c6848b59212a3d948a78c65009641ac3fc8f811f0a00fc01e8cc5048231228a7c15b02ba171400b803f007a331462482410fe6414c7bc914f20653d9607780e704ae2d6484a82dd07de3dbc5c98bc51a122fcc8c08f6518c946060418047003641ac3fc87a5188e034c610509581ce095c16e8339065e337484a9180a30b056c0ab803d1bb5460e8468c20a303039c12b82dd1a1205740ac845b019e2f12551c3fb154545ee6368c5d20af116c5d7491d848a4032487c01b00422e1a12bc2dd1e82415a12ac25704aa2454129894e84ab094412a891c84af243c12b892aa0af03bc19c832f049223dc7d6902884af095c4914ea18cfa2b1a4cac249039d199e33381be85bb03942fe869722ae0b722c1c3270a1e26521c8c01f00362de216ec0e50722446c07380ef17262d64662801b05ba312412085890fe6414c2c181e52066012c5e290e918c9160e1e783d50116337216ecb590d2e165c16e85830b3e16f42df8ea118ca01d43db8f410de5160e2fe86970b2e160c320424b807a092a379c66511122f122c1c3270a1e06c43798770872303940738339064e08341c8905717261a5c2cb82dd0036409c66e804d1f7e167c7c2803d17e604f403a8c210f6e160c7ed84c520fd066e2ac819aa0af415c07251578b66197a82bc5b31f7f1a5c7b3439181ce03941938339041a0e445ac4e7782660b921c8c5b30b2e1a5c7df42dd82ba056c7c983cf01160b743008b5885bb0f3c16e83d50c02337216ec3cf0c023312073c0e50672056c193815d05ba039c1c88e771f26083488d4e77879e022c55983e107b645a2559cb5107a62d321c8c0e501ce17f416e83cf01de0ce40ad8327066a146c0ae8a890b2a3e4c1068391165e2cfc5aa81e7004a08441eb87ef16a21f142de81491f3a2ccc26b8187082e15cc1d786470dc61b121c8c327067205740ad82dd15123e4c10680e7079e) (ReplayFast.packedGroup 6 0x111c1e783d907c60f7c6708d051992163c8898fbd001603947ce869d09ce22c22f6c083008e31a422a8d15231a309400d84610a3e143c0488447065e0cd481987b90f6e3d3c08c8453043a338464685bd0f56070482085af1a0a021c34e85ed05c205d4520842119911eae00d84610a3e143c0488447057e0b1c65680870bda34147cb8cc90f56312c34691888f570fa47c545ed8b7a1a743a881750bda33242ba87aaa31b31a400d8047231e40cc3dc87b71e9e114c67091910cca070415e918ca323156c2d385af1a0a347c41f83eb0f5633228c7c3d907c633848818d04a31b056c0ac845319c201ac0984119a28a19940dd80bf023200228c4c3e30b4e07f28b1c21d124d4036033900c943b0f6450e45dd8bba0e928aac5770bad454e0ae815900ca033a8a5c05b1e8144de3c791358f0e2542890c2450195447e6428cf920d63182888c11f0e2a30c287acc8907b6320285dd095214b1154851c45319c942760369110a12b147c28a850f0a362f047c68451177941b60ad815720d940e60ab8159032d3a363ac87709033056446f809f0a3e0ce4197850f1032017c121807f11ee100405e844317722db46eb8bc09cef056446f851f06721454197850f0a36092447b80bd17662f047c6902908a201b45de48198cd6055c4648831013e002c19c832f0d2a39dc486862d0c6a18cc47a81b31202025c5bf888116da01b4121881916f539de34a815702b2452c33581571192002c0ad88fd1cee23e407f80eb17c22fbc5d38bf31d1a114c5ee806d17d539de193832f07320c2c6abc77d121526ce0ab8159033122068908b929063027c0058b4513662ccc0328e77064e0ce4418821316ba2cbc0f5806716a22d040318b3b02b2270c7ca8b3f1aae1fac33281131b7520c65a28831110219f45b048819cee027c4d98b332072018c59d806516820cbc19a8b4905c20afc47d4831813e2cbc5a2800b110220c281cc5b3229d20c604f89b3166601945a08b45008a3fbc5b08e7712c20f3c20288309fdf087c7f7906a92c3162c0b1c5b302c520c65aa8e77013e26cc5998063167601945a0806716a22cbc28f850f10ee11445b48b610b6a1d3c34a8831169a110c21089609cef027c4d98b33165e39dc10c8e969cef2ccc5a28e7716b13d965a883d7156642bc5aa4e7780ca2d04022806716a216c40df87fb102e39dc5ae800b11023d6e347825a9d2f056406549b3965e2d1404f800b06720cbc05c89b316a201b45a08243043a3d6c5ac8fdf0ff6205c73b8b5d11023a5c12d4f5b968a027c4d98b5100da01ac19780b90672090c5a0821d1eca3d6c2c591369ecb2cec5a0832f066a2d241708f63857e28827adcb45013e26cc5a8806d1682087419780b90672090c597832704262d740f58a0c9d2f19ac33c8b610b7a40c273bc1eb0d0a096a6edc0bd138522060f0888094332acc5ac49b382ae05640cc855908a62d524cbc5fd0b7e0cbc19a858b229e0b54801871b05c924762c585ee9103079c2408b3e8d37056c0ab801d0722376c5b842118d3618020d1c1bf0432032a073c8811249027e549809f02b605740d180e7171e027c40a851f0a1e110c19c832704211fbe2be8f5a84770f5c1ee8cbc81cf147c287809f102a110c073833902b60c9c0ae80170066084610680ef82ae0bf2073c23b01ce16fc07285fd01de40e45c940ef81de08ec07385bf039e086404f815b02ba068c40a8b8707ba1a440ad815d002e2de440a8b87005a15ec0188b71042222945d185a31f6a3dd4446888f09463e0440b8b9f034e09743ac8287070a0c52108c03116e22de4193833517060ac414788f881cf26cc04f823b01de056c0ae891d01ce2e3c67c8cf10cf2265c8888017043200cc03e82111f661fba4cbc0e719f205740ac8cd908b6031c5e040e7813e039c077809f047626cc48e851f0a1e20542218339064e08347c28019006239dc88882191432265c6628c3b199a425484e821094332e4c5c383dd143139de28f850f0886447c4cb8a0f997a1144666491d81ce247440a8257141e0f7454ecb9303ce3122507c81504ae056c0ae8a0f1072005c00c80311432079c6248e97189a16844484a1982ae2de45c98b9b16e2162434885a11eea08c44468f8107ee069c0798988941f43d40f38451189926ce11d8339065e05740ac85b92176073a48ecb8f03ce01f212bc257170d08ee7a0823a9073147c28a850f0a362e2c0f38c3c8477027c40a883906720c9c11d820d0a3e055c287844305f920e61978339048603bc5bd8b6d1033087447b481582b6057401a80168b07114c5dc43ad92a6235404b891685fb2324480809711e90b7619c832f1239095e0f38c3a8477039c04f41a38066005a073c0331f09027e19c832f02ba056412b823b013e33640d18cf901ce0914067845b1781039e12b809f16aa08ec2c180ef171e039c4d98339064e0b74106807d03ce33642dc815b0a2a146c0ae801705fa20e445284e1183a34042648a1885fb01f40f38cd9009a0c9c19a8ca505fa0f3c8288cfd05660a4450742fd83ce01d40f287b90b123e0466082fd21450b76077825701ce08ec4d9809f16aa33642c185b9034633e42d4804d01ca162c0ad815d1f2633040e781d107aa086403a87b70f763f6c40b907f098a0b7465283ad0e9e2a721d6c15b065e0cd40ac8e7685bb)))) (q (q (ReplayFast.packedGroup 6 0x27c02280950bfa1a5c88d82ad21ea322463e80750af61ee47a783a50cc6105c2b38e98855b095c4b68095200e446c34b88f7200e027c0228159133a220450d89d303ce0ab45d5499d84a61a3c66e8c49198a0f540d1496d813e02540ac8e7711be23dc40c80bd12122ecc5e286911781095e04f809506720cbc0368067048625b48038257133a39dc47b8819153b23d4129890884af027c036896d065e019c19c8243008a002c04a8b5d07ce095c6328c3518a62dec54e8c5887cf0f9c0d44257813e011412b8c911a1231345cd8ccd153b0f8406842578722401c04f804517ee1ffc8298075163e089c5068c2504ae0f8454e4c2599120f8463e4bf78b5641ac0df8bd1844e2eca5e4cc6518da08c462c4b9787ce25ea5aec5fd0b7a1a5c3314b1f978a0f845dc4119978230745c78c610d36006c041821d02312a462bc86b917a11a6e03a90330d35267604f806700da01ac04a8c53176632245bf8c0d190a169c00d83e322ca40cc64887b90f6e414c2fe85bd1e9e19944498f9720ba31f464c9063211e32524b6c09f00ce26746448a9112da39da548cb7f013e019c5d9806d18a6011404a8a9103ee25b46484a91879e0f844bd8c7c933b027c1978067067201b4121896d132f40a447b497b886a3e2a4b6c32f013e019c19c806d048602542fe85bd0cc61a5c40c484f98c208745e047cd80721f32327c339065e193c42788a4916322c45488c9091631d6c16a41cd8b723a4411b8069132e0732456c03d0375216602081ba902b090459948018cea2c7a3f6c7a9228d1f362cb820b03651eae21c90188e931a8c2c586428ccf1a8c2c5917287d70c9c28786450c86164c3b84369990a42945d943438b76198a0ffc09f00b601840f1cc851766114c64041bb8406120207bcf4f1f0203da0bac59b0f99047e026802100ea1ee43db84591e9e3f6c898907e823304643db411d805a38fc42087ad0349025604a896c81df00ec21b901881cb0ce4193815702ba02bc0598039041d037e353913e812b037c03f809481bf025420080e4812b02545cb80e5007604745e480df189605345ae801f008e03bc08f83f918d205d465687ab00ea45943dc87b7044634547c086651a0a1a74878900f116234643a48d1e82eb047c5ae80e502ea0f8c68285b7035b163c0d6417581ca02545cb803b023e0fe46348b5d01de04745e4804701be312c00f814d00ea45941118d151a0a16f434e8174823f04740ff40ef96ba047c0ae8095172e039401d81570672037c193820f016a105c6258c8d023a2f24023801f029a0cbc03a87b90f6e1eec7c08665102e21640778ce10d2611c41fc8c6904863f7c854821d1a0a156c0dd825d04b60fac0d3827706860da40f1899d105214a43ea816887f3056c0ae806d002d03be08e80ee81cb1184287851f0882332408e8bc901be312c04a8b9701ca40640f0802f16ba0f7c02381a38b1200b43f681a4823b037c6258095172e118428f850f02ba056408e8c8d01ca07841fc8067034603146648441043208e411a802d0b12406468a8c69005e16ac5ae804b0cce06921fcc11d191a05641fc823901950fe667084511a29068e04a8b970076056c0ae8067002d047606f8095172e118419c8327049e083c072c51f02ae143c0ae80b3015a00ec22040df812a2e5c230851f02b6143c0ae803901ca047467080df01df114c5e440df80b62d7406f83f918d2047467085b1008a03bc04a8b9702b220043db8665034520060228075003a424c5fb411d808a03bc1fc8c69012a2e5c01c84610a3e055c287815d00c2019c0358b5d1792309408e8cc90882008405a81e10402323410e8dd500ea34143db87bb0b2216dc3328817037e06ec12d85af057e19ac68f8fc9195904760338bc901de0fe46348095172e118419c832f023a08046468243043a0fa451140ef81de1eae5ae811f87c60f7c8c78d0519923094855811e81df03bc0308ce107ae40f4682447b80723e121fcc0ef00ca01b40ffd0011791037e04a8b9708c2147c01c850f01bd047e09e8bf6823b00e428f81570a1e057405a8e05088103be04a8b9702ba00e4230850f0a3e056c072cf9301bf110480c4095812203bc5e480df012a039463440df81be0fe45ae84610a3e143c0488447079e0f7c7c58cc8812b037c1fc8b5d01de2f24230851f0a1e0244223815b02ba02547c98dd71991025600d804b00ea1edc7ed86650f72147c2878091088e055c0ac806700c6338461285b11b760ef408f811d139a25ec04a87a481bf0fe45ae801b01de053462581ff1a0a0f8c2be87ab18d2012c23d807501a2037a3d5c0ef17920244072c15d02b2019407282350189090611a915283ff312c0ff8cc90f560ce40488327042a09023d5c58f07f22d74230851f0a1e02442238515066a146c1e783d90f560ecc7de8ce1115a002c2db90c509763cba120c4610a3e143c048844702ae0ffc1d641ff87f22d7400d80ef17920f7c12081ff191a210440087bf18d217b6025807487f303bc8a58bc881df118428f850f0122111c04185ed16ba11542298d1519c216f40308815079233241fc8027084234147cb883b0f8a02740f080ee902b018440a45ed812217b4820809f00da4002820c5ed2082115468a5041846e4274800c45319c117b604884551a2a1eac81990010bd91eae230851f0a1e) (q (ReplayFast.packedGroup 6 0xe403a8c4d04463de2068c0950f560274672851f0a2a143c28d815919f2114c0658f8c813b012c04a815702ba19e48358e6f1fde1ffc2bd81e120a601d400c80b5087210fc5078cc0812701bc04a8c5318ba31b433c8f190f9a30d2037c095013e002c022825700de0194049809d01a2314c5bd8c5d18da006c228807518c2414c44990af1791034604f806f00ca024c04a8257013a034403180e9121e006c00e8b7f17162dd408f8b9b16e244f40a08579170612cc5cf40e98b4e027c022800b012a01d43db90530cca224c7dd80e9043e1f0432990af1f6a31f2074c09f008a169c03a87b70cca070415e8fdb00c633946148877077a050469384c519621d4c39540d1813e01146448b9318ca342400d90fa813b027c00582ad013a283466e409d87b6046a049ca93012602542fe809f00de018c0328257013a03440748cdd18ca308443b83431a2103a612b806f013a027c022800b01d21ffc8298075121e006c00e906d16e103a612b806f0126027406880950bfa027c031806520620d0c0748c5d1832417467640e9813e01bc0318065008a002c08f8391003601d43db8fdb01d21a446308c1d10ee3402074cc0d20aa3262068c09f00ca011410c80d119ba317466c80e91f75034604f804501a22e4c632801b0b624582068c09f008a03440748fbb18a61a4448440e9813e01140ab81590ff61ffc40b905300ea006c5bf81970d220e1412e40d1971e318400d8fc11f75027650e8cf107b63362049c0950bfa192c04f806f00c6019412b8045001619ac34b855b0c9e027406882191436027c022825700de0194031866b013a15ac0498b9316f6047c2d28fbb0d7219945cf888b0af2175a049c66b013e01bc03280b904ae0114038851f02ae143c00d80750f721edc3dd86651fb6205c04980e9088610344a988d5012e096c6448fbb18a503a647f809f001602540d98637041213bc4d94093813e011404a815702b2401c47a88df05fa23fc46480931fb218cc1d583770f4a0e6c486890301d214d424484a710b63c9445f818320aa1dea327c66b04ae01c404a81570c4a15cc2ca85970c62103415683ad1101156e04a86970cd616ec1c88cdd1716317460c8cd919da006c1f18fc120b90e4604a811f00360e445068c65184221dc68843918b3e0f6c78c80750f6e414c7ed88930bb6175c7da87330af20e446048c1d1cf230c21c8d05518a233546958141097632e41548ed0823f2e4c5ba8b7b17460f6c43b40d18ade02542fe8668813b33745c58c5d1832336400d83e300ea1edc8298665112641742ed8ced0e821ae4674406f84ae03440378cdd177a32045c58095023640cc3db86651fbe31743dd88170b2e027c005809d0bfa16fc2ad8c81012a336434888191211046e1f1811b19b102765c58bbd012a33948528cd9013a046e1e783e112f632f204ec679044202542cb90330f76205c08f825a80df02540688257013e0114005809d07b601bc0348391003601d43dc87b70f76414c7a78fdb102e224c3278bb3023642545e690af22ed046e0228069175241545ea8bb30b4a02542cb864b0bfa046c8018a9121c5193e04f8069012a165c005845308b6046c6068c1d185217f42df855b8d2e198c10c81b303c23d6a08dc04520aa046c2ad81b921a202546608cf91a0217f483190d719f9156e0dc90d1001602548578fbf1999046e0dc90d10b4a02542cb800b066a146c2bd8fb5074a40d433584170e8e156c0da82a902361b147c18d2682370c9c287864f0bfa046a2adc68f18f10e462d283db012a05345b683910f721edc7a78fdb077a11642298b8f215e243c8858b8687232dd434d825382822e0a037c09f00160254037890f00362db422990af171d01be038809f00de16941ed804502b201d43db86651fb60ef4262825307222eba129c3db0b4a027c02280750f6e3f6c1de84c50cca0cbc19c824300e201bc0ac825318a60e4673f8dba84a7114c04a8fdf22f6318434b80cc83cf105c0f2c57b0749027604f8045001602546448b93178a006c50680750f6e199404e8c2100d231942d88888813b02546448bc51726027c22d8d0901a2095c038810b00de16fc04e821920621a5c4b6409d812a002c506845b1a1216fc0228597013a047e0f081b2813b02542fe808300360c9c28780750f721edc3dd87c31fb6205c04e905504b6105c688866b0237040c31f40d184ae027c022809506720cbc0ac900707220ab403a87b90f6e3e047ed8b1f04a60864121824900d203446448c4917262f1461081e503ce020c3d2855b1386046c1de40d1813e01141c880750f6e45147ed90070b4a0ef40688bab16f2301c04180bf02360022068c09f008a01d43db8fdb0b4a0ef48a287b901a22ecc5bf8c0d01061e9408d80be81a315f478c85a5012a0534068869116da047c8a88b8e963f337464088391f6e30fa156d007013e002c87a82ad14370f6c506ca1b07b233c2156c3cf19ba2e2c1f183e119b232f488d90de84a7401c12b809f001602540ac896d055a26741298a1b10722ef46ed8a0c94370f6c1ea90af1989094e12b82ad0a3e1454287851b11ee094c50d8c3c84a7027c022839100ea1ee47c0899d163e194c1298fb71a112c7e803809f008a056444080d103ce376c5e24a1b9756116c626499d99022ecc22d8c90855b095c4b68391200e) (ReplayFast.packedGroup 6 0x16240268021012a056403a81430f721edc6548f4f1f023f6c1d38225034e125c68682870b261d6437e86b91a2241548c14233823e33140c1c5890042055c0ae807503461ee40f08f4f046602d208fc09501d300ec04dc43f2031024e0378071012a055c0ae80930136047c00c8021003e0bf407480b50756082c040411f8136024c0378095023e060c12b839303060ee41fc803b22d2330212bc06f0126047c15683f9007600dc01c8c7d199a19e412b42ad80de024c04d811f030602540ad815d055a3e4c1d5807d19f23214630857d03f90ab662c8f4100960ab403a43ab8b2a3df2156cc7d20520ab20c1c09505fa002c80c411f8136024c03780950306047c005804500ce1eac64284b318c1047e0c1809b0126025408f83938726318402583ab07d63d04259cbc11f82227a1f5c09507270ce419783928757025419c832f190a0e4e7d88b5c823f060c2bd839b0136024c19c832f048a047c6298c8519220fbc7b78bd114450e463d58094823f3d04814811f008e01d4156c7b720a619944498fbb1791047e5d7811f03fb012c737418380de024c1fc8039006e01b42bd809b012a0e440c18be117b62fbc118843917f617f48748697174e011c0d181e107d5060e049806f0af6026c0c187b91e9e3e040fe83a68447409c64241fd80da0fe401c857b0559060e1fc8037007215ec1c885c500da057403a813d008e060c874811f046244046064183808e45c45e0411f8a3e1454287851b2315026e049806f023e060c005803b006e00e404d81fd0d22088c87482570af60e441188fb50bb631345fd85a30e66050c6938cb105b2407410c83931076210440b87ad04ba287c0d34393846208941c98d228723002c44688931e9e3e0482983a700ea01241568ddd17b10ab60ef8c3884af056461d8be70afa33342d085d7111a3e047e7813d193a423460a42238d2200ec01c8037012a095c61d8be7177215f402380750f72414c7c08893034e175c14a85a30b42334466a82231999095e348800b007200dc12b815910823d3c3df888d00ea3ed402380490b462ea45ea82df2089095e34882570f7201d402380491bba2ea212bc57b074e3e0412b889320a601d40238bab03be2e9a12bcf810af60e9c24b80951f6a176c2d1873304ae2f6c60181a7050e1b445ff85931d69095e7da85a304623e042bd83a7012a08940ef8c4d18a2313c111c5fd0d72164c80141fd80de047c0c1800b007600e401b8c3718fa40ec5f0814d1766011c03a87b91e9e3e041d381df81e2069a0a6c1592025026e0c1800b023e024c04d8075009601246ee8c08813701bc0c18039006e00ec08f80930122414c44981fd029a012c04d414da0a6224c3dc8f4f012a314c62c8bc917ba1a442fe85bd044a3ed463885a30b2631d435c8572813715f43dc8f81034e3edc1a3905311261edc332814d03be46247dd867703aa088c04d41fd987630dc61a857b0d22169c2eb4183823e024c037809502b605741fc8257082e10fc1c882ad00ea1ee43db8f4f0cca07f47e98c59113e005c0338182872301bc08f825701260fe41c882ad00e90e4604a843f082e1ee48298f4f112607f47e981df18b10ab60ad815d008a005a12bd01900dd047e049806f012a008400f80e907d20442074c7cd1875024e037809502ae057404985fd023e03a400c8021003e007412b8691055a10fc25942ad82ae057405a820b18762f6c2ca84bd076d095e1c8809481d301c404a815702ba0ab412b80af0f5602b41d581e10416210407480808757105c0f282fc84af0ab412b87b900ea01141d542578d22024404a851f02ae1454287851b02ba3d3c7c0864f0ab63f4c20b80b503c2082c7db82571879193e04a851f02ae1454287851b02ba165421f83b7016a12ec0f0820b1f6e30f4627804d0b4a15e403a90b121c5156e04a815702ba12ce8ad8489841602b2156c095001600ec01c84b3055a105c2448f4f03ca32f417e8c3b0d223c62259c0390076002c048851f0a2a143c28d81e109123d3c7c08fb7187a095c61d4489a30e0eae0ae8159009a012c0238aaa855b055c0594257829a01342d280750f6e414c7ed889309120ef208fc09502ae0574640804d0b4a046c03a87b920a63d3c7c08893023e07f405a903b0bae19ac1f541fd882e10e421f8c851fa631f208fc09503c2082c7db8c368237055c0ae811a81d31eb47db409380de056c0ab81590126047c156825719ca168433c80e9046215ec44688931e9e414c1d38075092e01140248c1902620b5c6508143213e2faa074c09502b6057465e803b002e03a402281fc84af024404a814d02ae057402685a500ea1ee43db90531e9e3e047ed8893077a0eac2598489199a095c21f8fb703c202d2244c5a50af6438c24483a489671694048814d007600e46668c4d0af638fc8718489881e44c21d5c0950cf211441188391007600e48ad4391a0320bf621c843f19810ab604a815b02ba0064010801f04ae03a422d8803030503a628f81570a2a143c28d815d187a03a465e425782ae057466680e91899060e0ab815d177203a45d5411f8126047c4ce411b8032046a08fc0651e81024e19c832f048a024c6408c9108b63a5c5d9411b8042007c63e8c3701d310fc068c20b016902760058f408127024c0258339065e09140378091029a0274068800b0032))) (q (ReplayFast.packedGroup 6 0x42bc67c4081812601bc04a8339065e0fe4040809f00ce090c0d48e7700de007c04a858b0b6e0f3c35085eb064e0cbc3ad839902ae05640cd40d180ce3d02040c0810137019c0a64081812a024c1fc806f06720cbc12181a9003e0f3c04a811101023d2c3a6809b07be11545dc409b8eee3402040c09501261eaa00fc11b01260254037833902b60cbc0ae801f0d42034404083f907e212e41218b5d20522b1c00b804500d61eac81480750f721edc33291450cfa147c28a850f0a362e6c6368f8d0bee30a2040c09500de024c00f80d10d42020408d8391013e011403a87b70cca026c0328c5d20d63c74672409b810202540378093003e0e445c5811b01a2027c02280750f721edc8a28665177a450c0418ce517ee088462e80bf00d2306408687a4803f020408d8093012a056408c81a319b2026c3e68c3f003e07dc672867f047e32f40c18045008e404c5de423f812a056c0ab815d087e005c05a804500ca078403a8bbd0f7608847d941f7812a450c037409b823202543e681a30102317402581190126025461f8183013632f20d1c09302ba056c00b811900de025487c809307f2046c19c832f008a019c12181a90f9a068a0d4c5b7214d068e0d181a91982447c0108fc08347055c0ae8c4d199a007c0d1807503c21ee405a8f4f1ec106a60ab815d0cfe06a40f080b5082e07dc83587ff20a601d422a8021177107de61a8c59003e445471f41a99fde30d40d18c58823307dc049811b0102027c08c8045035107de049811b0102027c08c81f7008a0254037858b06720cbc2db83f900d6019c8898243121e01d43dc83fd047e094c5ba423f866a0cbc1708159047e31646048baf0842020c47684d3128508fe1f58141182a08fc5d443fd813e02548a78e7687d732745db823f8842458a08cc04519b20fe40358067183a04640a08ca483ef027c08d8093012a01bc19c832f03ee08fc2db83f900ce090c49290a7205108fe04f80450102046c0d4c06f012a2e2c8a1801b00ea1edc33281a883ef3f641ff806e83530114672906b18ba019485d408180de020400d801d0352243c8558b70835302540498081003e00840d4809b187506a604a809302e3055c0ae848881a3007c010815702ba06a44878c3b08720342040c093012a05c43d5808102e20ee408d81f7047e425485d845b19f108fe0ac822380ca404a0fbc339065e056412280cb0772425485d83eb18c102060b8809500de162c2fe86950b6607dc31f8641087207841058081012a10fc21c85b30d2a17f402686630432088c11f81a3061f160c6604223812a10fc026807503461edc62c866503d902060268071010201d43db866508a6198c5d58219047e07b461a41f7812a05c4049815702ba02bc31e80ac82e30254037914311fe046c03781710a3e1454287851b03ee3e34229840519f107de228845b080a2f020b8c04d00ea1edc332809f00ca05c4228906b080a31820b8c04d00ea1edc7ed809f00ca07dc1de80630cca31b40b88c2883ef16a42d88c6c823701bc04a822302362584648411b83ee046c3e0422380de07dc6428095023632045568c910b6633d20fbc06f080a02540378093035231f401086a1023632040fb804d06720cbc0ac8223082e01d43dc8f4f12c238fc6488c3708b622ac8908bb28447025403786a1096506a61fe81a883ef0f3c1ea83d9061d046e08d83cf0446019c5d9806b181a024c03785b7012a056c0ab8961192204f422a8be1190a040456a84e70789046e11180671766024c1fc8c53009601bc04a83f512c232440fb8b7f02364592111cf85012701bc04a800b013e00ec0498c7d08fa0f541ef8c81190a088c2db8aa915a911f6005809f006e024c5f0806f012a193c23e8aa68c9f024c3278c810016027c00c806f012a314c34d8c9122ca05345d9469b8b6e42da327c00b013e00dc0498be1012a01bc0a18c7908fa450c64882dd0ab7116c5d9447d914a22c2049c00b00de0ce419780930b7211f44ca800b029a027a259c559090511f603780930b720eae85b809481270eac049809500de450c0058c5d18da0b7482b43ab8126025403783ab05fa450c0dc801900160b7484a83eb809606e403a87b70cca41ac851911e85fb002c04f840505f90eae005809f00760f3c17e83ab07aa0f7c66c43ab997a0f6466042fd8d4210e423e4093812601ba12bc0f1046703b4467411f882e0784059409d80163dda049c00b217101be038809500de024c1e78111013a0f6c1f08a89197a0e44005803721d90276049806f012a0f3c0888cc507be33c43d583d519ba002c01b8bf3027a3774610409380de024c644811f198a008412b8c6505fa337411985b1009601d404e86f30f6d08ce049825718ca012c037809504661f3462442fd8126095c632804b00de322408f8cc5004202540ab815d05fa002c0338233178a01d462487b90f6e082c7a78665016a42a420b907a85fb024c037815b02ba0bf462483938072005a17ec06f04ae024c632804b023e331401080750f723e047a7858904660e9c0d3803701e22fca12bc09300de056412b83f9006e2fcc0a182fd195201248c142fd812601bc08f8cc504ae0fe401c8c490b1200840ab807503461ee40f08f4f074a105c0594257812a055c0ae8cdd04ae3124156c20b007202b212bc04d023e3314119803717e6) (q (ReplayFast.packedGroup 6 0x2745b0806f16b20254193850f02363d3c073864502c6007c42388930ee204640378b590b422a8c07b8b4c803f025404e8b61023201bc5ac811b1e9e039c32185710b42056439987470e762d245b491170e4e1ca459d84c509ae0b6400f83bd16a1058e04a806f16b22d8408d8f4f01ce1914193850f02c61dc2074c019007a03a20b1c09516c204640378b5902363d3c07386430ae219147c085a115462d3433a8163167e092c59b802b1eea079407881830dd62a0a0c1c157036e2a544d38039012e2cba0b1c06f16b215ec01683a7034e125c14386fd0e9605363bb8b68823f006401f81a7023b0a5459b40e7886a039a08dc88d00de2d642d080950cea175c7da857d169a4264857411980de2d642d080950aea16542cb8593169a2cfc5b280ef111a03de33a8fb481df00b408c8b3702ae03da074c225166d039e5a68417087207940138b2e81a301bc5ac8003012a07841038203165e2cfc0128fb6813b3d9c04a409b857e085a049c4350c7d01be03785b3075501be037874f0b6a025443f800280df026c5b08093168201bc5a8809500061a8c28a832f066a146c0ae815916d2031c0318b3b05d6138416384c90ca22baa04dcb6100de2d4422d8b32812701bc5a88095000609040e680819666116c5b0406f8006025403783f10ccd01be2db809500061a8c5aa80d1166611547b38b60803f015402b8c5c8007007c001806107ee024a00fc003003e02540ab8831168a01bc1e783ef07ea0fa45aa8b59169a1a442bd808107f2006401b8039166e2cfc08c8b650b26026c44682310bae2d842d185fd20061ae45b4409b9e9e3e047e9811f029902061f48b4d07ea2d645a283ef16aa1a441e78b410b4e37547da8b331116019c33280810b7a40341e6821909b206fc02a8b3a8103019c16e406f80de007c41880950222000c0408b5915262a22040c8310b1616dc04e80810bdd01be00f8831000602540378b5901362ccc5498b5512c211545b0406f803e02544188a9316aa04445a68b4500061a44074857b001603bc44682310bae2d842d18f9d09ae2da2001ca9301ce007c001806f012a20c40888ab3169a15ec5a885a5168a2d5434890e3111a03a4077cf811e9e15ec00c803700720e9c59b81df167d03a600f8831012a020452f40e78006024c54980ef00de000c04a8339065e056402f805b048603a408d8c5d19b22ef47ef821d0d221fec07388170476096c2ca811103c206cc41c411b80de2a4c197805f0672016c12185150a3e017404a850f0a36046c5e08baf17520f5c22888771f1a2f542fe85bb0cd1046e001806f152603a4197805f0672016c121805d008a0564073809507a60f5c6608c61183a16547f281111fbe12f45c787f920922fba074c05b03c501be549806f19ba007c5ac800319e2046c049d125013d000e037815b02ba024c0748401080e03bc0018cdd19e2005c08dc05b08a62f12077c00b005e027a001c09506720cbc0018171013e017c02d8243012a055c0ae8489013e07fc02d890911ee1a440b1400386720cbc001809f03fe401c02f805b153a090c47b4003879e025419c81570a2a0cbc28d815d015a02bc0f084170c563e1402f805b00ba046c121834309c2000c2be811d061e32f2074c06f003e02544188b5116b203bc074840c81df169400f8831168a0f3c1fd80ef1699046611282951e5903be2bd80950872055c3d580b30072078459f814d1f0222347d34093879e01bc00f8095012604644188b4516a22d645a08059030603bc34b8b4d21162d820c1c01f023201bc4188095081a00ec0404119880e046404a809f00b6206473b4119823202520b1c84f1909024e04a809300be027c08cc02f0101024e33583cf00de007c04a815710622d445ac85a5012603bc21c8081169a02cc01c8fb503c22cfc4468f810299024e5a8815b02ba10345aa803b002e01942298b3280df007c04a806f0816101404986952299024e00f806f0816101404a858b229a16cc88c85b3012a007c20583ff169a20c41e7815702ba046415680928233162c816409396922cfc0168589067a147c0ad83270a2a0cd428d82b316ca43c43f98f89074e089424b8107166d01be04a858b00de113c03780950b16180400f8339065e09140498119001601140b1805b132d046e08d851f0a2a143c28d8cf919ca114c7c6411b86720cbc122811a82c7007c04a815702ba20c45b08b41022241ac5a6914d0ff210e47c080b503c2082c59f814d805a16240d24119803e025404f8f85005e0bf48a64093968a024c04f802f1f09024e6408c9100b6156a037c01f012a0ce428a832f066a146c350869500de16e42da82450126027c418805b00ba1384175811920520da208cc159138a289c8888a208127025434a86a1003e024c005808080df025434a86a1003e01bc04f8081005e4532049c09f224a4532037c095001601bc040c15702ba02b431b80ae80df025434a832f0a3e1a8400f83390a1e20c402d805f048601bc0ff844320522494493811b08c633e2037c00b066a146c8308f7b0c4a1b143a79122803f02540ad815d00de024c0409143003e1a8400b80651ced007e04a801f00de02042dc83cf1239020604a806f003e0f3c2c58163012a024c00f808102320ce419782451526046e0ac80cb2176425422d8cd8823333941ea83d9199a) (ReplayFast.packedGroup 6 0x5c62a48e4682d301b445941638a6618ba0a6c52d01da0d3c0b3413b8e361c7c312411f875e151c75d411d8a1a05da08dcfc502fd046608a817e820f1bac3b740fd848a0924042880281df14d40b440e98c7a1dca073c5510339034e217843b0a4103460258fba819f0fcc89240b5807e130204ec5770f8d02062da874f0be101be26b872a80a70f6c1f08cbc8047168c39b85d8803f0a540d34009800602540ad815d00de2d6400486a5003e0f3c54480ef00de2d6400180950012007c1e786a515122d541eb8b5100a6044459785950d322d842d0866b0baa22347c0802316ca020408f8025034e0a9408e4023801219ac0378b59012a000c34c8b610b42007c1e786a515122d541eb8b5100a617544468f8102222cbc2ca815b02ba459c84b84bb166e3e4c1d78023167e18cc7e781a716920a1c3ac864880a71d0439d8b6516d2425c2e08fae803f01bc5ac80950006002434c8b610b4219ac0c1801f0e661d1c3a0873b16922d945b485931ebe1ae459f88790afa2cdc2eb8029111a3d3c7c081a7050e1bf424b84bb074e2d3200fc06f16b2025400180b5003d00b60358ddc803f025400180090d322d840a6801f0012000c04a869916c200b45a0805316a2116c40a405380da4472016c06f16b2002433585db1116199404a80030d322d843528b5508a22d440b1817100de2d6404a800300121a645b085a102b605740ac805500a22cec59984df02760af435a401f8012000c04a86a516aa1a645b0801f16d2170408c401f800602540048699020d00260378b59012a002400f8b51005a002c7b28053019e40d4446888b013a19945aa816308a62d8459985bf0b76018c5a08b6920ba2cea067c06f16b2025400180b58af615f45a6808190b22cfa029c01f00de2d6404a802d00163d9400485670b3e014c2be85790b962cfc5b281831ebe1d1c5a44053803e01bc5ac8095005a002c7b28b510012014c04e8b5502c62d842dd849a80a701142cf87f9108a22341de85d7016a2d8422d8653166606fc0328b40805b007c5a880090ada159c0378b59012a056c193833502ba3e1401680cf00a60f3c55983d31f2600fc21a9099166e190c31f83af154603443b2849716ca0ae43f88295114e24e42e886dc80a701bc5ac80091f0a033c0168003003e2d44029859f013a1fe4422888d077a176405a8f410101033e2bd857d213102d62df85bb16822da43858dba813b00242b6856700de2d6404a8f4f1f02039c0688642805b2d5400f8b51005a000a029c05900a620545a0402d82ba0564228845316c22ccc11c80ce803f002401685bd16c20cbc2e08b690b8a2d0419c833500ce01ac599824d16760bac11382c7003d00b66ee80090b7a0cbc2e08b690b8a0cd459d82eb03a62d041638b6106720cbc05c8227049a007e3288ab8801301bc5ac809d16c2007c1e780e9169a2a2450c82bb1666310c59d8009167e00b407e811b016a0f2c26b814c816b013c0378b590b4202540ab815d001601b48408b41166e089c06981bf0ff23e043d280d101062cbc21c80b48237007c03780e914322d645448c4316760f3c15d8b33013a2d8419c832f066a2d2408d806d1682093417082271ec5046e037801f01d228641e783cb09ae2da404e81078eee2d8207ecb6501d22d340048b3f005a007c1e7806f16b22a2450c82bb1666310c59d804f0af602745b085a102b6055c083811b01fa03fc00583cb09ae139c5b487370cea2a0a07ec28701fa069c1fc87eb16821994396411b8b42056c0ab8101000e002c14383cb034e135c3f58f8116d2223439b86b70baa19343d0410796ca2cfc5a683270a1e0cd428d90b3166d002600f83cf00de2d640748a8914320aec5998b4d18862cec027857b000602540ab850f0a36080c0838b65023646140dd87cd166e130c00c8b2f0946034c0418a17131a002404b88370751046e08380950006080c2cb8327066a22b415a81b0820f025400182030b2e007c03780e914322d645448c431676092c59b8f5f027e2d22074c01f079e01bc5ac815b02ba03a4077c57d0af22cfc5b290971f2503a600f83cf00de2d640748b6501de2d541eb8b51212e0f22077c09501d22d9421a8595154503a61cd809d16c201bc5ac8327066a1b1c0749099007e010459b82b9052a19d449c40e9803e0f3c04a8111165e01bc5ac809d16c216840018f65175a12f459b802310b22cdc1fc8b4102b6057459f8295034e005c3f5804500ce199408d401f80de2d6404e8b610b42056c0ae801f16aa19dc0838b650af2175c4468f8101d22d340778b3f02c6047c00b417180de2d642d0815d02b206fc10c8227207d058e33b85a10bae222c332800b008a11445a883f900ce2d0408dc72d166503be0018859012903a60378b590cee16842bc85d7111a3d3c04a80ef11222cfc59780e902e1041e0378b5916c216845aa86770306046c5a6857b11223ed4597888d1e9e3e040b18b3f005a12fc083416382ae05741258039166e02d401584171fa5041e0378b590af60cf428f815b0a2a146c01683a7034e0a1c08380f1166d046e0378b5916c22d5433b811b02c5060e0378b590006025410180d10fde2cfa0b1c4bb02ae459c4db8b0901da2cda08dcb5516c20fa408cc45116a1007e0378b59013a2d842d08003012a007c10180d1167e3e042be904e803f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aba5e0c35d0a7634725dec1131f9a0bc43e34bb9804216041d34bb7880e44925d9c039040206cc2b380f8910f0aa44434baf8cfe3fba197c335065e0b825d5c2bd0cca36ea5d4c20103352e9e1008438913b16c48054897884e009c44e889697471e3451e4b9f8432074a14ac2951c2d00c6018807a97370c841918b93907e05a41704b8f86a22cfc1cc4881802622025c5c165170f21542a94b8386ae1dba29ec53d02ed2dfe32690c302fd2dee0fb90c302312de61ab85ca8e2716dc1e2464f817a1c4a249c0651f5900a6133864e803f00a400f412b869204aa141c28309252dd619c80030c160c9c1094b7180c6374a263c377098d2db602c8e7896d301ac6e14b5d8566459c1584b5586420b923b9c4bd0ee52d4625d82b486d70dac08c4b4d80d60f2a5a4c011001602b25a2c90b0efa243221fc5c50ae50fd621f83f4968314942918a6495672acc2614b3f86560c841594b3b809639d2599c015001e02c206dc0db02012cbe2a48774891f149c2928a6e87570d6c1d540e1891e03821c8c15907212bd6292852315e92c7e2cb864695f316342c882b295d7163c1da49b98a52149429189b895ab0b0439f8a46958f1e1c53648038202200a55cc62d0c660eda559cf8b056d27664ec816312f9038613d80e0937b165c86344b78a4e14a429289bc896312dc2584aad8b2a0eba1fac59507e92aae195832105711f7e030807887d71f7c0bf42a185420faa554c5a10bad2a9e199832505712a8e1e5856f0929094612888fc953b149c2928af8952b15bc2b386f6887b006c21e4a9385ea23ea128c8f704a223d2548c3730231201e08a87c702311b46368880685970cfc16582428df3166c37c472d801a1cb2544c00d0016031a144c1b5002615ac14240c5802a004c06241f1850a0cfa0b5c14f051207c40b5443b86be10ea3bdc3710ef5107620e8d5b0edd287e1ab882986f220a250ec3570dd106160c2824c8e331c6438e8626943703c414b4a198b823f8a507c0f11c790ea631b83a8941b15bc83a49c590360a5a4e1c2f1052d02960528176936f3f4437f49a786c20cfa4cec5970c7d201e1a4880702cd032600a801301910b2617882c8932f1f5c0fb49959e8e07da361c6c309220a124b6c63511121dba49cc28105c5124e24986c4921f005405740e986c203a2467c6ed0c39227e1be8311073120a618483988dd31504374480781e6227a3edc6330ed91f061ab87708f4716dc2b9472d80160322145c3810e5907c6147828b0f4607c2144c34705110c763e087d885131f543ed8829100e0c7414481f09167075c79b820f045b00e40d24109845a0422458c53503ed059e1a4852f01e6059a456c0411cf522961328f5c913f3d1c14b4891801e004c03b48898426083c443c03921091b7601e80b68db33f3486181628abf1b742af86d89103002c080487f856a00f4159438b82da0e2a427c011001602c241cc37702fd20c63408b5e90332d9c3b38b5e902b16442c682b684470924111824490070ac428181b28c83165c320477b8e2a1dea0eec76303b904a62b68640824704a409180168fe70d447ae43f98ec20fe23f8c249048607462df81d08fdf0d7468e47eda25644a40bb47eb8916130c27281108f8f1f8c3e0c7d3028d0e2e281838b0561068636381a08a070ac42cd82b4872309e41c844a58566165c23e4429873a129428184288a8f0e641be819883eb151c0fa413180c604c23d6c54f03191eae29780ed09591dce29f84408e5b153c096818c8e27194c22746f38b261634354411b890e046a35ac52f0d691bb644d888e868b14bc1a286b581da059a34dc0ed1c79199e1bd82610731198e89580310026040232dc5bf0cc1193e31a86aa8c9b0d3c794454387a6360214cc27905c104761ac829904020a9c08e430f8a860c3a322c535029a03b44178e3c8c7b207c3ea405d80ba016c0c6462f903e1f3a156c63105590eae2a183aa8c431c3c38987a1208d187e13d82b28c0b0d742e546018c6a041a2aec6210aba187a2fbc6eb02e117ae31a8d208343068415945cb8c661dca2d4c10b05c9144628385108b130cac15845878ec6076c19f458386b206ac37682b2887702ac21d455b82b609ec79544b3818612ca2a3c8070fb5145623a8db8839f0d6431881ab042903e603481ce81eb03d407c801689bf066c15844d386b64082260c4a31ee912fe2fe820e8973045c0a344b38182005a24dc27d0d8912263f681b688fb0acc15a803d0365113e0c083731a8d10ee2a38176887300e47ca43fd8bd21ac21fcc27d067d0a661ac829921fd0fd601d83b687e3075c1ac80031e6208321f5c299067d0eae07d817687530d7c055821287230e0419f43698072379a1a1c51708810c3e1ac80fb015605da17ec6c911050b7638d871f0ae50afe13c8886855b0d6413181ab054b075c10742538cb619742b9424b881201ea120c5a722a908fe1a58f2684770f5c6d242258b4a438a10bc3dd1121081e1ee8dd4823f166408f409d8b420272011c5790045007e2c3801e83ff1194781405380a62aca0fbc3490c0907b6031913883c7012c8b641df80a242a20b1c34b02c5041e1ae810681df0d3c07740cf80c2033a0e9c05903d907362cd8f5e836f00ac11241a9807e0a920d2c5910369068e02b9054816b166405a419b808238120c1c3571bc5) (ReplayFast.packedGroup 6 0x166c37c843f0ae631d464f8c5b190a167c6368675199d173603083b9079e1d8c28e833d0652144c198850d066e15d42bb843f1432314c2e68cc30bba31d466586f919020b8c64f839918fe0b041c38a3c8b9b035c25d8c9c845f018468083cf16b62d3c0cd88ad1f16035c11785770af217342e78b5f16ce18dc3778a82845f01845a7859d180e16f45b185130a1a1d8c28e833d14322dac2cf83cf01ae34045ad8c4b16ae2e5c1178b5f113617e443986b709762d9a625c3cf01ae125c603859f115a0a1c33b84bb16ce1cdc35b86db202a22342ea422f980e16f45b18f8b082e066c0f0859d1a022d6c19d8329172e08bc1098b5f18964432030ccf907c201841e787df0ec21d8c2b985bd16c6144c286851d067a28643bb8b6a94432d8c5a1833b066209145108b4680c333e41ee83e1079e01143ef8b56808b166c2cb85670af60cc419b82bb1fda0114035806d00c22cf45a18b5f16ce2cd42d38c8516c617e4113856516d632f41708c3a8acb1adc16385651a1b41c40e14cf99a0233e45ad83cf0fbd34062c887a299f30f7c1e78cf319f232f46898c471a023d346428d058eee342a510c21f144132163b185bd190a1a7c32f4d01997a0cc419b8cfda0ca0baa67ccc47187d30ee3b085c1187533d67a6902f02d133b68508bec987f30fc6554ce98282305a672c6830bae22347a78ce117d204f460b44c19956327c65b8be50d061302670c0211d0d10fe3b18761087d3366657808702820b7c613461991320bf430c42df89b60b7a66ac60f11052d4606b84bd16a133463488677192533365ea8cc99e8632b216fc7610b860b7c3984cc58ec233062e187268bcf00f42f34ae587c21be46398cbd18ee008c44688931e9e414c656849715c932f63b0875319692b9601081b717be00f4153810501b22b94605497b8a26167428687630a3a0cf450c8c7707c61be41f48c1d18e62f7c011801d1126414c09e80751816011465e443d8b3a330463183fb045e25ec5be843d18d5330637c8c730af20f6c0268c07008211441128c6f1116224c2dd8fdb20a631dc0d18075181600745ef82a7097a408a65ec4d9078d32e61e981b699131d843af8c8881271d8c3af866b0d221a145ab809316bd32d62e084d70e4d32b62bd83e10e5d3296675873719dd302665283e30bae1a446044ca58ec6147419e85130a1a321c66d8cff143216f46818cfb0e6e19e42ea4ca1990e3f7c8358cfb19b605245e145b180820cec19485b0993b15dc2bc8d1b19fe2e5c67546f98ec21d7c15487590df101be2d3804b03820af463f80210af6326464b915f0bb2008c3998c9b00de435c6414c998af61d843af82a90b361bfc37c84970e660e9c63ecf4317a122d645a8c8321ae325c2ce87610ebe0aa425d86fe916b301c2d3804b03820af4445889320a622d464985bd0b76320c64d905d181e31f45da84532066321c7c78b80916b078c5da888b1fb616742d3804b03820af406882190ec6147419e85130a1a22d4607905d022e326c83f8a19190532562eb90b10bd932463db90531fb6224c44e85db098a1ccc3954c8d8b4e1d843af87b720a63f6c449889d019a19ac2ed85d70e661c2c2bc8d2d19130aa437c4c858ec60cec19885bd0292090c33445b19f1e42bc10941df96b6331c0108c671916337c5f385b10fea2f1c0ef87ff20a617b263ecfdb113a1314833420b83c2301c0258c8b0b7a342c63e8b950416341c3398fee98fb301c2de8d0b03c2012c645833b065202441098fef172e19fc6794c498d32312263cc7610e4e1ca426282bd18f12c6e3af8b1b0efe2c5a63ccf9911391e8e3b187610f4506fe20b81558072080480f415382a605543d3418b87b601342d28c5b18fa335c0c58c790bb5062e1ed804d0b4a222c3328fdb037e07041de8219057a131483b8ccf08b6062c5dd4c7da1a63fc463e4c818d4a312263ec5a71cea31e683c866b1892332a63ac7630a3a0cf4289850d19ae286465f4c71803600745b94c6d8e7e416c8694c6982862fb2632cc070b7a319460e814317f931963368c1d02862fe2630cb5101ad317600d85771969316621383a498a7318c62d8c5f172e31aa628c141184d313e02588b898931d8c3af8c48989b1d8c8b54c4b8ec61d7c335866d16be31261018640987b012c3b18761180e15cc2ba859b187a30fc61d8c331a5a1d1404d4c3f8282308a61ec761187a30ec6894c3d8ec20f8466b8c3b89ae1cc261cc3db07c232fa61bc5770cda175261acb6b19de0f5466b4c319686317c1ea8c5a984b125c27b4c1d8b3a06a260cc7470e7632ea60ac4d921c9204e12d8813102e199444781d30baa15e46394c0d8ec616f43344c098cee320c2de8c92980f1d8c3b0859d0ae50f9e2ed8fb90d22345c1f38cfa97ff1d8c5ff8c57193e169c1188fb5196619ac8b54bff8ec614743b0833d0a2614345ff8a190ae6167c2de8c07199e335c39f8fb8980f15ec11885d90e7e34a2601cd170462332a5ffc5970b362fec2d38c6b18e61a147c34bfb9d1642b468d4bf78b4a169c62f4bef97de2efc5d8913d179d2fbe3328fdf18de116c62f4be799be331c1ea8b5a8bbb15ec2bc8cd288e3107c2c085dd08e12f6e02c8bc880a3014410e8bc880f3017c03c4bd9861622925eac57b07a640d25e8c5a70bb12f3615387009793169c7fa4bc58c6e)) (q (ReplayFast.packedGroup 6 0x1a7c682465b8cb6077c33585ad00c23ed4446888b1e9e19947ed81a315da304c60c8b4b20fe1c546dd897295db01842d6866b1f6a222c7ed81a30af60fb44468f4f12e71ddc030875f12e6293e53187810ab229724b9c32906621d7c23c8407206e2104452839919021a7c68b8c2b18de2d8c5d98c5d1739210652787398f02295232dc1df00c20ca4198875f193e1ddc667869f073231fc1c38a4b14aa11e43c08a4e87db016445c41df8eee08bc3af83ed198e342c39c8d0703be322c32d8c67108225cc58886f90d4e343c3b38b25116e13b45918b210f1e1c54582830915d92c46633870306620cdc65582e3058229124b9c40716b600842c0806112e618443b383a51a1e20dc37c866521a632aa4b9c75f0f161e144b988b789ea2a1a420c0610ebe1a243bf878b0ab22c52344c0610ebe2c643c085591621077e1178cc70e72341c3b181df225e319a0efc689049e08bc1dc806106521d7c0dc8a8514be21dc3c1877d080e308c5288a831052077a39cc0610ec61d7c3e685970c7e19045ca841703c2009c39c83a510761efc3e28c67030e02ec5e3473980c216146878e8f0df22fd4655873d116e308c60c87388f7f01643e68b9500c220dc4208fdb0f7e068c7bf8c2318322d6a1f6c7770b5a01843b1875f0e7630c4667857b17ce345c3e68597190218fc5ce8c93082e009c34783ed07492f9e2bd873b0b5a01843af86810ba622344458fdb034630ac60c8be716c5196e3b182370cb530c639d85ad00c21d8c0668f3b0cbe08642df8c31111630e462d857b0ba61a043478c6b1902315261cc73b00c222f44399034986b2d7c6408b4690e715ec2bb887298631994618857b03a6316a618c0611fb6068c332873b0b5a074c0308c5b181630645a18c3118aa32041b48c6b16fa1a041f68c5c9863008434785d3111a3d3c52f8a83074a13d47d54c198066101c7eb4be79e9e16b483f8021150a0e943868cd4972f1c0c35386f9183122ae01e916e80f700cc203807a8e73050c5ad46a78e761cd4687422f880a08ba33ec5e114e1110e66b8087084e2e9221cca630ae61df42ef8a60845f018447f41618bc615ca030c3cf00c24524117859102c23e2c0408c350872110c108867d0eee2d8a33ed149079e05847c58439045e018422185910422020461a83d5096b1ddc667444388860f641ea8cc288872d5c1e88b4e88831d843b18572887345241e781611f1601841178591010230d45a98cbf07be336c10881b18eee339a0b0c22f079e1474286816101ae08b40d88c81174e11220d8c22f079e16448a4806102c2035c04085130a3208b42ac84f709c2131427f8755088230d419d8331036200f485081b30d4e07842f788ab0b6630c4122843916a6328c39c8cea887310e45b18b470cfa15fa21cc059087106c611783cf02c2035c116855906520cc422083990b2213fc3aa8337056a06c421d819e88831d6c27f422d8a3a143422041618a3a143411681610883110c3e6844082c30584117803d034a0cdc2198e8f09a616440d983290ab212d41008547033d12d6116855902c208bc01e81a5066e10cc74784d30a3a0ca4198850d089206ec5cb443987aa333c63f867d1fdd08b60b090ab045d05861178591079e05842f985f10b661a9c3e68439040208b425a86ae845b08bc1e781610be61a9c21c8201065208b418787cd0a3a0cc42868519098611041548559172f0e640cf46a78a3a1434353819b08861a842244161845e143428c8b97115a05825cbc329066e1bbc3ad82b48d4f0cec28e83290a1a18dc22386a7042508be5cb914900c20f3c194833717ce2d6c66f819b115a3e2c06b83d9061e33cc11784bb097a048415a4b9780c2452461c83cf1f162e5c2ac8c52987330e45a983d3169d314e0309149172e0f3c194833719422d4c1e98c53169d32860309149172e0f3c194833707c20f6c65f8c53833622b406b822f061e12ec25e819f072e0ad25cbcfe916ae0f6c66d4a2998963e2a117c5b1033501861e780610fbe08ba2e6c33b065206bc0da8597042515fe10f8a2880c3018468083cf0b9a331c7c580d7041621646258d07172e15fc25d8d0e841734042ce843f18ce082c0cd4c4b8a3a143442c8ba9088d2e5e2e68d0100c2331c2ce83cf180e16f46858b971a0e17e4289850d0ec6147419e8a191a26035c24b859f115a0a1c25d8d0f0d6e314c62586da98a71cd46894c4b8f42228a2e6c061079e0f8c2e68c47811630de46780d70e76144c28687630a3a0cf42ce8a1909761d0469648cf8e661d8442e8cb519ad2176399873f0e6e327c6448cd28b9f1d8c28e833d0a261434667859d01ae286425d8d290e6e3492045c3b90ec6147419e85130a1a022c0cd859d115a301c7c580d703c210fc50c82870b3e16f420b84970b9e217467d8d290976349435b86db1146199443ad05d188e30aa42ecc070b3e21740258f8b082e066c0f0888d1116226433288750c3b17e4336861c90eb0ee443a8cf710b2328243ac5130a1a1d8c28e833d0b3a28645cb808720ba311c61345cf98a631bc2fc866d119e30da045ccc30b9e334c67c8c5b1e9a01b40b482bd0116131426b8ccf19ae168462586b710e933e60dc85a7009632146678c4b111619940e082bd188e30ec60b82c719ad312e2ea8c370cf221ce6658c8118fd173e1dc87630ec2) (q (ReplayFast.packedGroup 6 0xcc43af8b4f164e062c1cc8c81106220645428a8114e61a7c23a848f0aa612645b1887b08ae21b20c5d0371081054e2d280610bb2222c7ed8665111a3d3c449832906621d7c0a990370886316c86d8c1703160e64420444385be33a20a9c04d0daa00840a9429380c21d7c527407b85b609ac0ef822f00c21d7c6638d1300f60a4c08584db149e11843af84f309ea2c446408d070ece29cc53d8a81093e3ccc4358552852739b461f8b5a80f7077c1178d1304d61d8419883370526159c393872909b6308c170844300f62d6a221c14119550a4e0ef822f1a2609ac16d87630ec20a4c22185c30ae5110e655806118ce110c7368b5a888731e42dd8d0b08b62f1c0a08c2309b603640f642939956331c36383290a1a0cdc28c82b509862fd414984a314690b6e16d822f04d6343c3af859b0ec2077c689874b0dee17746838cc700c21474286844319160da45ca8449084e29b43be8a6e8887093c65583290662110a2eeccab00c20ca41988c811916110e588839909de2bb216dc26b03be0ca419882db0af617744398cd7193e093c3a583990e8e42f216dc26b03be0184221888d11163d3c3328fdb0bce32dc5968cd30daa2d9c60c8c2f106a0b6a36ac5a500421cbc0a0907f074a121c207852b10d1179e13581df0b36179c66b868f8cca1d8c3b085730b8616ec62d8ccf0cb2074a2f3ce8f0b3601843b0875f0bce1bdc24b83a7195a00ac42245e79d1e01843af874b197630140a18b6b080e293a221c5a500c2175c3c285d885b701ec639426b83be08bc03086f904d6343c69685a50bba1d4c4238c7305b6222c63c85d70b7619d469242db8ea6211c63980590b4a19947ed83bd098a3da4395426b8df2077c117806104d6344c66b85a50bba39b45b587410886174c4468f4f19721cbc60284970bce0b6a221c6810d1e021c6408c9a85b708bc68985a5186639b45b582db027a301216dce6d16d61be42ee806111560a9c1b6859703c2021c340808719ae1d043b385d3111a22647a7855d0e5e42fc221426b845e01843a988010daa0b6c1358bf485b70b6c66346d58ea6211c33586f900c216942ee883d18b609ac36a8bde908f1d842e182d90e5120f633586f90ea601843b0883d113a1314393872b0b760af445348459cda2ce241ec5dd0b4a211c449865a90031d4c11780610ec61d84135883d0b4a20043938729098a136c15e82d9108a016445e889d0cc2212410c8d0c908b316c5ef8c0b036e015c826480180c208bc3a9826b0a1a146437c84c3107a170c2dd884518b62f7c63784a30e822002422c5bb0df20184117875304d620f42ee85a5117a0af439584c5113a211c4498844917b1be4453cdbb0bba16940308665111621163a085d3117a1a0433a8d171902324a41eccc717ea0b6e0db88370cca3f6c16d859f0b8616ec6338d0b00b22274262883d0e550b6e3b087270e52131416c889d18cd09ae3a9822f00c222ac15385750ace165c18882db05b239b41358c7918cd09ae2d287610e4e13141dc826b077a211c449865b18f21a04635483d857a19640e147bf94c629643698a308dab06dc7a7888d0cb71d042e945ad806612d615388910209077e4b9865b03be19ac2d6822f00c21be420384b50daa2d6c5b3857b0e6e174c446888b1e9e3f6c65c81a316722cf445585e7092e2c5236ac1df0cb625cc25a85ad045e018436a88ab054e15d42cb87bf172e22344458f4f1fb61cbc0d184970bce001c6138c5d02da2dda3dfc8ab0b2e15d4153802100c2341c3df8c23034621147a7872f074a125c213800702da2e523dfc6f91a1e22ac2b382a70bce311458284f318ce20dc5d583108dab077c32d8973096a1be423c85ad045e0184286851909862c346878bf50b0a1adc0db84a3106e20f47ed88a7034641fc61184c509f21ccc24486d5050e1d9c68385970f7e06d4633800f00160b5c09b4b0d804201342d680610af645745cb44b5880e1be433585ad045e0184663885d169e17742e9888b11263f6c82981a3182e12d424b85e717d20074026806100e912d603086f9045e331c2ee85ad0cd621742e9888d202a334c35b86d50ece332c34b84b492e7196c0ef866b0b5a08bc030850d0a321be44b98cc710ba334c2ee85d30d6e223444590151fb6068c60b8c19169e41fc592849709861b5445585970ece332a4b9c6f90cd616b4117806112e63064586857b1646125c2f38be716ce2e5c4458fdb17652e5e3358061172e174a5d9c5ad17652f9e24b857b0cd616b439b84a30ba6222c7ed8b39176741fc592c4c51ce12c8e586822f0cd625cc60c86f90b5a01842868519162a22ac2618a58962b15ec03085670b2e311458a8b671a3631cc3978f4304812c562bd86b70e6e174c4468f4f202a32b41d086d519aa2d7a586c22f0cd625cc60c86f900c2143428c8d0f16b6161435b8b05107a229c5868a59098622ac2cb8d070d4e1d9c36a4b0d892e128c2f38bf4960b161403081b70e5e2fd424b85e692e71c0c1dc80610a261d7c28c84e112e6308c2648559161e1e0458649738a2601843818519077213842d6857b172e174c446888b1e9e3f6c0d189730ab23094656497380fe2cf232dc1df045e196c4b98b0508f22c466458cab06520cc43af8399070e2102582c22f0cb6077c4b98c8b19560184194833107322bb61c38a4a92e7) (ReplayFast.packedGroup 6 0xca42868091084205dc53280ed131508ee03d822d013608bc02b85a50476108410b8a650d2219dc2518c971a4a312468d423b80ae01ec116809b045e17742518902845f01843b0832906621d7c2cd86f70df21ccc3aa822f04760a4c6578b9906d216b4647429380c21d8c19483310ebe1f343238b85040616b45c0422f80c21d8c19483310ebe341c6558647040616b4645409b80ae038c03d822d00c2143428c84c301360a4c117843314ae13cc536443380c20a4c117846507470b5453084f114b90b5627984ef14fd0a4e27284e314ae119452e422f8e66018411782930e0e296c277846514e90a4e3838a66845f08bc1498d1305aa114469442938ec241f439385bb04d71144685422f9a0e41f4043409b892e16943468f7480af01ec1168061045e026c24b849f00ae009c2108a57074613cc27284ef106e3d3c5368a6714d219944468707052610cc13585a508d6085a219c7630ec21d7c2c885730b6a178431f808685273a3c030822504d610cc149426b9a2633143958f6918cd015e24f822f013601ec11680610ebe015c20f8a5714de13cc13542258b4a1a0c7da40579d1e110c25a876300ae22ac15385670b2e0db45cc8d0703c208046478691044a223c40b84511a2e450433440579d1e177422184b5092e00f4030845700fe13cc27786d50f9a195c02b46d5995e341c3a2897114d9115e22b8caf16be341c3a28ccc88af01843e68b3108ae2e522eecd1b0f9a2e8225ac57b0b0a343a221c4971d1e0ee421982930bba110c25a87cd0b0a346a2eec4330b2201842898331066e14642059091225a0204270805b05ca296c0c68a3f13ca1c5461944b580c2110c3e6872916bd0a4e3af841f14de1d9c149449f845e3a3c04d8497007a01ec116806119fe161425a8cf30b2210cc24f8cf70bba109c5c88369190e1b545ab8729809a008488a872e8bbb1d7c32a44b5845e3a3c03d8cff013608b42ee8cf7096a321c3648b9102721ca2364c75f084e19563b38a6e896b125c2ee8cf70b4a3a3c67f8585007a018434285d7111a3d3c39785e70caa2d5a22bccc921ad026e1178e8f00f608b41dc80610ebe026c67f84b516ae013401086c917222104679840d14b2298c366845690833a3c67f803d00c21d8c3b0875f0b2210cc24f8cf7084e20f441a449f8b2201843b1875f0376127c31f483d94de29942b986cd0bc629b2364ce8f00f633fc2c2822d00c21d8c19d876106621d7c3e68cf70e52321c36485910ece15cc2dc85b318c6091467d821f145920d63af88018ece298a364c3b90ebe33cc20685a50d0a29645318a570bae1b243078f228e5301ec11683b900c21d7c1b482010b2210345318a570c2e284a25ac09b045e01ec11684b5190e1ca45c88139840204e2394c09b00f608b411785dd19ee3a3c67f858500c21d7c21385e714ae29bc5328f4f0d9a22342058bd519e512d601e84b500f608b436ac5dd1d1e00f403086d5207a33ca36acca719ee33fc2c285a517f622347a785e70cab2e4403b80110e21179e0138c588bbb3a3c67f803d00c21d8c19483310ebe165c0dd863f1156321c653849f19e61d142d6c39905fb0e1c0c582fd1495127e6538c870ec61d8419483310ebe0e643a18387031610e417ec4f514a5026e117807b045a0bf420f8421093e026a247c5910ec61d84247450388a2345a24fc5910ec61d8422187cd091f114468b84498b6615ca221c5910ec61d7c5cc863f0d2a0e7e2288b9c8137108420f8e8f00c2110c04d8a59073e01fc2248b8517422e545988745009a115e8ae8bd488931f346578b5f028242846134057970a2e845ca805716ed026e01e807b0772103422b88910201015e3a28057013611442248b7d01762e7222bc421007a01dc02d816d0893114c5b744439d1e01ec1dc80610ebe22ac15385971a36110c3df42fd845e01ec11683b900c2295c53282fd0866110e2d6840c85fb01ec116875f14de018452b82fd0d9a0ef653684f50f0229a217ec22f00f608b43af8a6f0a5a01847478763165a0a4c68785a505fa346c3e685970c7e2e84335821685fb15ec2d286830bae22344458f4f1fb63a1c000844d077a121c4388e3c852732dc3b1876106620cdc2c885730b7216d41718c731a5a0b04520426b8efa29b2117c07b045a2fc416d826b045e29943af8a6f00c2295c37c8c010d9a1b4c5368a3309ea0c2c0c5426b80f62fc416d822d00c2143428c84970986166c149826b17e90b6e20f842117f21f345b942938eaa295c53684e514ce41f43838c0484d71d8c3af85a504d62dcc10b866b0d0618fc5fc426b8af601843e6836917f22f8c20f909b1d1508be03d822d17e208bc5f2876106520cc43af826b0dee1ccc3aa8bf50d1a08ec5b987cd06d22f8c1cc86b3070e2942135c07b17e20ee403087630ec20ca43af833718020ad43df81b5006615cc20684510b662ff2117c3290a1a1d7c19b85190b2e166c2818bf91802130c20f8a6514de1b4c51941538caa194417e8a7080f701ec16d875f0526054c3a08a8703bf1e043bf8a7f08f22a0a0a9c29309ea08bc13582db0d8e1d74399807b0af216940ef846100c20ca4198875f0bb222347a7844302a6327c5948021195a062c1d2849f09320e642078c8110da32bc43d87670aa62a02221c29309ea13cc203807b05b61b1c13584610652)))) (q (q (ReplayFast.packedGroup 6 0x1cbc24b83ef0f7d080e33c888f102e078419d83310ebe06f4122877718ee087c516878304b106f61f79064809f00ac0308763067614743b0833d0a260cc4286875f045a336c6618d0119e60ef40278cf70b2e18fc03d8627087e2864643859f0b7a318c1228d0319f6087c1188a2311160efc3328a270e2a06f2027c3bd03c2330c0158cdb1a0233cc2bd80610ec6147419e85130a1a182c2128cff0406013c67d85f90cda168404e888d111622647a7861b0bce2e4410086ad0f421adc3658d03146e06ac50c404f8056336c6808cf3084a33fc10183bd198615ec03087630b7a013c33586850cc2321c10082371722318c63e85e6809f0ef40158cdb0b7a3404679804f194e109467f8203198615ec03085db111a222c7a785e7036e2e445f882010526169c2d18c631a0601b44218c1f028244ac5ab429399fe33cc65382030526329c6798cff0406330c2bd875f1a061adc2138f4d18c622e416087a11e8a183c524442786620cdc17182e500da0352027c02b19b63404679842519fe080c661857b00c2109c6318f4d00da45e415e82d9183e340c35b85a3087233ec74880bb190e2f0c342804f0ba6222c44990e120a61c5c2628f9d07ee2d5c01080748873168c35b857b0bf23c8c04e44278056336c6808cf3084a33fc10183bd198608b42138d0119e615ec0308bd1111a3d3c2f38b910402321c342805120be2f0a213c4271a0233cc2d382030af601845f881b71e9e22342e9809d0cd63cec67d44279a0233cc2d3857b00c21d8c28e8761067a144c2868a19115615cc6818bf10b7a1adc0db8f2119f510960158cdb1a0233cc66180610ec614743b0833d0a2614342cd843f143215cc2cf85bd19f619b437c8d0318c615ec1988337194e0b8c1608c6d147e0fdc5ab43bd998600ac66d8d0119e615ec11680610ebe0ef45c8841919ee109c2f38f4f111a109467f859b087e29bc50a8c630c260902212c6c9198510663b1875f163d0ef60158cdb1a0233cc66180610f9a00e43808cf703660a1c2cd8cff04060ef41538bf10d0208ea1dec02b19b6340467980390366166c67f82030f9a33dc6618b2b045a01843af8ca70ece298c5378a8707ee13cc20c842509da2d5c5398a7b028212648be84ca8527321c3b083290ebe135c61d872710520bf211dc57b036e12247a785611b89080e39b87451a0632f465341eb8ec61d7c34a863e83771d8c19d83310cbe03342df824282c31ccc63387410e8e31cc6448c5681371d8c3af899c80f71d8c3af85970406191a015c07b045a00ac661809b17d205845c4845320be2eea0b0c02b01362fa47478cd3007a01ec661822d0ebe058463f81bb1996108c32a416181220584015809b17d23a3c01e807b00c2093c2e682a7047607840f58481199508ee64f8cd31986331c2d28691215a08be8c0888e813701ec015822d00c21d8c3af809b1996165c323863f03c2080c63f823b198e19ac3af890d03471e0c3be8ff304bd026e071807b0056330c11680610ec61d843af860b02c2331c2d285770d06175c445809b14c6295c52f86170846284c5c482010d5a068c347900319ae089462d41a380c214343af85190b3606ac26187bf19a5026e0158161198e15dc2d2806100f6330c34185d7111619941dc8761081a068c2b3859b0136335c1178c5b18f236ec2768e92845f038c83982df098204fc60b409b8056058466385770b4a018403d8cc30d06175c44582250136316c05d84531775068e0b0807b0056331c2bb85a500c2330c34185d711161d8c3b081a319ae026c112900318b508967ed86651b761c5444e409b8136330a0d1c02b00f6330c3b187610ae616ec04d4161805601ec2c88cc30ec61d842b985b3013711446674057845e0584541402b80f608b403087630ec21d7c02b802b0136160411285910346107c52b8a6f074a15cc41b859f0bc616cc2da85e114da29ac338860d1a521c143d041a3844a164404d858100ae00ac03d822d00c20a4c1de8497074e1be441b8ca71fb6050c5ab803308163f5c0408c1f0346340a1dec7610ebe1d5437b429381c61d8c3b0850d0ebe14642618cff106a128c41e8a730c2219f42b942258136015c01580e300f608b4030850d0ebe1464149859b09860ef42d2822519fe128c5398a650c223dd2112ce871e8608921deccf31a1e107c2518a648527026c2c08057005601ec11680610ec61d843af83bd052633cc20f8a6f074a29ac3068573106e19c42cf86651a161e8480185bb18ce344c3878dba85270ef404d807b045a0a4c20f868314d50a4e2d2809b0b02015c015807b045a01843b187610ebe10e41b48293172219b421385e719f629bc41b8f4f0c1a15cc44687a10b762f543828d02887316941de809b00ae01ec030876106520cc43af8c870d0a297c7ba8497094633fc37b86f909ea10ce1cc818a877b19ac04d860b00ae00ac03d822d00c21d7c3598369052633cc20f8a5714de1df41de42938b0216942eb888d1e9e3a1c2f38b908137015c03d822d00c21d8c3b0832906621d7c04d8cf70b2e191c31f82030cd6321c11d8cf30b4a3dd424b84a319fe1bdc37c87330b5a329a11dc7630ec21d7c21c822f8bc215ca04dc05700f608b4030809b045e08ec14985dd09462964219848f1a0d10ce3b187610ebe1f342cb8b950ae6178431f429381c6) (q (ReplayFast.packedGroup 6 0xcc46838cc70f9a165c03d8b95087e15cc645842118ce16f46858245008b087c493400180320114305800508c208b403087630ec22d6c5b18b4f0aee1a0c2de841f0ae6166c5b3804f00f243bc446888b1e9e438474383a1000218642b180f716862f2410c8c0c81ef16f47a6806d057a0f3426284d70e2e2daa03ccb5b0b4e2d0c0368e910d6629aa027c7370e8a2dac65e8b4a808b0014338801916b62d3c2d08045168e013c10b8b30809f0014230822d02aa115459a4045800a00645a7841f0ce2192c3058461045a093c3568a6a803300cc3fb40058056013c00c8005008a0a4c66f40458b2234045a98409042201e467340058032013c0158005008a337a068c59f0b6616d46738cef0bf21adc3d040458b2200ac2028081042206c4677400580323404027800500c21d7c02286f91a1e0fbc40040459a020184198833707de30fc26c883f14b62da46898715147d00660278005005601843b185770032011465f8ccf189a03dc2de866b169e19a410c806f0495011600c804f008a034407b81e716c503460158e6d16a5011600c804f000a00ac030804501a206cc37c8ceb0ebe1d9c3a08a63150e22dc3a984ed031633bc53d83090e2a29220d9c02b1946339c030832906621d7c0d9869f19060e643a382fc836701843af8a5f150a1e043be81df09ea29f2068c6810009011600c804f000a15dc03080450df203446928681004215dc3af81b318de169c0258241111a222c7a7866507de32f45dc81e50382298c69486cd0c1e18820d9cf4d057a0b6469485a30e6e1adc2e9888b21c20fbc38b84c502d103463b185bd0cd2197c10c866b037a0184572806f80962f22022c019009e00142bb83ef03660fbc2e4806106620cdc6598045188633d41708c2b18de28fc1618c3c808b17142e08c6f189e34a200cc04f000a15dc03085f90b4200641b6838b00de01145a38c7b01a2050460783ef09b220fc52d88830e1a326a022c04f00320e2c1b685a1000a19b42bb80610ebe01140688f4f07de298c52f8c470042079430b8a1304ce1e0c52540d18b4219b42bb80611eb10116002857700c23d645a780050aee01847a785e7166201141b4406f87160db42d080050cda15dc03083bd111a222c7a7866500de1be40de80d1169e2d9c2f381b7166206fc59c40d18df23d3c002857700c203440f18c5b18e6179c0db8b7d17be06fe1008bcc81a300143258f4f037e15dc03081f90cb203420fccc5b1762179c03381f916f906fe2bb806106760cc410c824d01a2316c2f3802116fa06fc0f2406f80c22d1c0de806f18a90ef6002857700c2174c3998c89000a01841d387411a5a09044238c72874f1ccc64485c90d4d0e2e1b685a1000a19b42bb802b00c232fc6418b5307160e9c7a7888d0482174c62f8733108e322465243a780c2179c5c68201110e1c0467582a7036e2fb21c5c0210b4219b42bb806106520cdc7da888d1e9e179c0f28b8d082e0804059838b0e010db601580f7080e01e6019864b00c20cec1988079112a317c5df824d044e2492125c1bd18b501161f78044819f0a9c1b6401980c2093c027801906760cc41f780ce847b086410f909d1685033e325865920ca09145114019800a192c2bb802b00c232fc44b8b8d046222344458f4f00322d4c5dc8497019e125c030888719d606dc5f682a72191033e0308ca30282306c0678ceb036e33b2067ce8f18d10066002857700c22edc02d805f17dd001601580cf197e338c3e68b8d004e092c66f8c81190600646738679000a2d4c4de81e100660184118888f102e41bc04cc8a1177d00660028b53137a07843e68b8d004e092c66f8c811906018434b809b082e079441d8f4f0f8a22340c38bbf01762fdc11e40058f9a2e34013824b19be320464180610ec600141188ce70d2e026c00c841718be07947fc85ec80331a5c89740058af61f345c6802700c222344498f4f0f86414c00c83a700ea078424b80050092026460d815f01da1b745f6424b9902320c2cb80610ec61d84350824b16a60ef462f85b90ae50ef63b1804b0bda1edc332906b22ae339a125cc8300c20cec19880330812092c1088c5f19ce091410f8ea0819f01843b187611a02033c6638d070f9a165c6408b95087e15cc645802718ce167c2de8d0b043e080c149c0f716b5080e0259160819f033c0f3c3ef0367419464240cf86620cdc0678c811a2e0fbc3bb8087197a135c5c98c3a81ef0fcc3ef40cf8526080c0678c8f01ee3d0c00c40cf80c21d8c3af80cf1a2e190420c847511fd033e0308231111a3d3c00c81b30042009c5af80cf173106ce00c857b00c20e9c0f381b3035e159c2cd8d1b036e2fe415383ef188632bc628804483cf0184194850d007a00e45fc817707de03b44c4401980c2120420c801903cd0a4e015806106760cc46658ccf18fe165c21f8c7518b6091442e821f1182288c02583f3169d080e03087630a3a0cf4289850d040603dc60182310f9a165c5ce843f1432009c6378bff1a5232640118d2481ef018464985a101ed080e3b1851d067a144c28682031926323c2cb8a190eee326a101c88b0cca1d8c28e833d0a2614341018d170b2e10fc50c8c6f10ea34a2101c0610cf244cc4468f4f0af601843b1833b0a3a1d8419e83290a2614343af82030b822864313859b0356084c68d80cf16be) (ReplayFast.packedGroup 6 0x3e2c3b98a29180e018401580450b6616ec01086b309e200cc58d86a7193501163058461008a1abc019404597c604f4607402b8002182c2308a29000a301c030802b008a16e4356803300d90116230860b06760cc412288af0d5e00cc6418453176900ce34589588057000428e860b08c23e2c0cd850d088e028c5148c070b661acc74281ba8043000419480d7097622b419b851d0c1611847c58773056a066c187800509fa0c2c0cf40058c1611840008c070336010428e85130a1a001422380a30156008406b84e709c600ac02285bb00650116000800503361474286860b08c2111c051802101ae00ac27184e70156312c60380770b6a011203bc0010082144c019c033055d00ae0008c07115a0f0c26c80e11f250086000819b000a1474286860b08c2111c0518c4b180e0104289851907fe0fa427480210056118430580458d5a0114036cc83008f114464940458ebe1a2c01ec9770f0225ba015c5bb09c2049487e40218002001427483e907fe066c28e850d0c16118422380ab0146312c60380410a261464010802b0b761384019c125033100ae28983310b8e136c0c6819880430004603859d0ec60cec3b085130662146480185c3049213840348f93024e072a002cf8b09ca0822000c061000a00040198d010056011484e85c51e9a01b421f82bd0b3600847488235079a131426b803d008e333c22a8bba808f338441b8f4f21c222340238d2508aa2f4a023c04708aa34a42d184a0808f2f3c5eb8737013900f66858455178d008601980451e9a01b42e28d0100020cc419b802120ca0f3426c84d709ca308c172813d17ea00f415390c90b9900860158001000a118411680610ebe011c20f80210d0629bc3c08470808f00cc022806d0b8a00040238c9f0282035460b4047800a000463f802b0d0600cc022843f0aea427410c8f4d00c245e416c8cd710ba168c7fb8ce503c2033a022c02b00663404000800500c2011402386830aee01dc63f8c5b009601bc7378219181a333a03bc0050056018400080331a020114023868319c23d3c446824118aa2b945ff4045805600cc6808001000a01840228047998e319c0108581083e012c88a83a4808b00ac000800508c208b403087630d0615dc0228c5b0b4e012c120806f1116086433281c1008e108c5c4836902aa159c5dd81e30cd2333a023c2bd00660014230822d00c2295c61d88cf19ae29b438a84ed14cd01160308001005600143418ce11e9e223412080331a0205842ed402b80663404000800500c21d8c3b080450056332c6838021084215ec5cc803900ee345c2de85730b36346c0238c6b0b4e012c03d8c8f040206bc03a87b920a63d3c44981b7215a2fe41538cae80f7169c3488c94808f00ac3b08763006601dc68b85bd0ae6166c68d8001199600846808d07000a018484e806d1d2202ec10c8c8f17961a4402380750f76414c40b889304ba008c1c280870f7a336203bc02b199600cc6808d070af6001423080610ebe192c33b85a100ee31ac21f859b1a3601ec3568fb514be2a14446915909ca054a03dc02b199600140198d011a0e19dc03b8c6b087e166c68d806d1e9a171484e804508422e6401c8061040206bc1e6828709b2135c0438ffd0e6e0a9c0de4077805600140228ccb08422e640198d011a0e15ec000802108c208b4030804b22ca39bc5e58155191d00ae02280331a0200040028461045a01843b087cd0b2e01ec04d84190c4e10fc2de802b08422e545ce8b8116fa15ec0fe402b8066165c21f800508c208b403d8d01000200ac0308cc7036231d463f8c5b10ba012c460404580660014230822d06760cc403b8ccb0362165c03d864b087e31fc122804518b501de0198d0100020014230822d00c21d8401080771a0e165c03d809b0832189c21f8c8b0b3e16f46338d0b0133087c101407780020084019800508c208b4030857b1fa620dc7a78665111a01dc04d81b30cd62aa203bc57b00660004030807718d6169c0258bd103820af43848c3b010d01de019800100c210fc2cd8d1b0046021c65e82df18a232ba019c00100e20014230822d0056018465f8033081a01dc67187cd219a2e3203bc02b197e00cc0028461000201c4206822d00c2107c52b4033800200ac65f8021000a01842c8803319c6160420f83a51076226c04c81e101a201dc67340d18ce2443204cc02b197e00140198ce3083e000401080610b020e9441b86650b221d8c3b082d30ae616d42dc80d119de317c67590d30552328a000c005005600042c88d0116a601dc03ccce71bbe06fa03bc7630ec21122019c02b1a0216440028461045a1d8c3b081eb19ce15cc2da877719dd0006015800116a6337c0198099171a01dc015807919c6017c5fb81de813304e404c41df800a1a0c0158217197d0266002802b197e337c0198c8320d2317c1038098837f11545df41878d6606ea03cc02b197e0014230822d00c21f3403d809b08322e34641866b03c2009c2108f9710763d3c3e2888d030e2efc03c80bb0462339a03ccbf7042d00060028461045a000403c801916be2d3c3e6809b03662cc433585a1042d04e60028461045a04e20dec23b05b506ce0028461045a1d8c3b087cd0b2e026c2b9866b0b3e16f410b8b9c83631d8c3b08ccb199e165c07bc5bd0ae501e6000800508c208b43b1833b0ec2))) (q (ReplayFast.packedGroup 6 0x18467f8c631452312c68185790d6e0fa4104873719b6125c36d82251145008600083ff01be28a200ec001115a0cf4198819b023a00140908cf28033000445682a9000a301c0cd85b50b7600645d48859003a33cc6838d0b07f63e2c06b866f0d1211dc019401d800222b4154801910b21d4c60385bb003a000445682a90046008468b87671a49008600083fb1f160184010802380020fec030875f14c5008633a877d0f022c5c23b8b12803b000442c8ba9000a22b40cd875f19f628a46258cf70cda08242778033007900660008c070b7616d42e08005033601842d88c8719b633fc6318cf319f615e489e400580020014200807e800b0014000859d00320084455802300560074680820b10b2341a00ec001180e167c0308ce319be2fb442c85b30b7200746418ce70132317a015c0230002167401088ab115a0aa400c800508c2301c2cf819b03c201843b187610056338c6758bed10b215e400e8c830d2201ec6048c5f111e400c40b8ce704b641bc09e8219177e306c16b8dc880571184000802b07d228a2015c0010b3a10fc011802112f6000460385bd19a222b4011859d087e144c28687630a3a0cf450c8021055200142cf819b03c20e6c030804b005601d482988930bae176c1f485790b9e3fbc64b4023800222b401082a9003200140cd81e1180e01845af8b5316ce216468085bd168e2d6c6688b63009e08f47fb402180320004603859d0ec6147419e85130662143419b802300422d4c5a5843f143216f45a182e316d60b04510402180460064000819b03c2301c2ce80610ec61d8401085b90b8a400c2e18cdf1906328c6738cd119de1cfc1178fb88043008c00c80010336078460380210416337c6418c5f0b66012c5d78ce68043008c00c80050002301c2cf8061008a1f340108b8d1906328c62f801b0d22080c0258e75043e33bc2dd8ce6804317240028001180e167c0cd81e10b3a010403087630a3a0cf428983310a1a0cdc50c85bd05c63344010804718f632cc04c8c56808f011c62a8c770e7e0f9c44788171526097a023c04b1cea326c7f78d28808b00040cd81e1180e338c6478caf18d616f4632804b1fde345a011c019000a11840008a2910b20fa46714019800a11840008c07003228a462588590412008c2818caf06620cdc2d985bf0b76341c2798c6b05c62b540434023800a00045d4885908c2312c1048a29180e22b40cd804102ea346c1ff84ef09e6341c2288d170b7600cc043873705aa11ac541401988c21d8c00087610b3a00648018c070b721ac4023826b0002066c0f080610ebe33440d18a8480330004603859d0032008c5a380930cfe2d6c2d98b628047006433580050002301c03080230d2219fc0228d0b1a2e31bc2da87cd073e34a400d8b6d08d60ffc1d180d6808b0004603859f00c216cc6838c670f9a2e5400d904b0405008e02680190cd600140008c0700c2323c62a87cd1702006c0118c8b19a201d43db8665173e0332011c5b30cf6324a00cc0610002301c00c8045009a001401185b30b76341c6338d130f9a008403a82250f6d008e01180050002301c2ce819b00c21d8c3b084511a2e342c3e685b5073e34a400d8b6d00ae3e2c31b8a5e808b2d6c2d980448033006402285c90772000460385c7000a0184026802300a201d400d839f0f9a140a028c7b717563242011c45118dd00662e480050002301c03085bb003201340118c6b18aa31dc3e6802100ea414c449843d0bb61cfc62b40238002013460385bb07720014030802b0046326c73a8c7b1f8222d2011c061004617b2015c5c900021674030801d00421f340438bf91cea22ac65740238002301c2dd819b03c201843db87bb20a619947ed8817112636ec0e9889d04be176c10c82f70e16323465d402180021674030801b18e222ac01040198002301c2dd864b000a167c4568287033607842ce8061164e2d1c5a18b6b00b239d45a582a911562d9c59c86b70e6e008c2bc8813111a086c80a88830dae1b6c296849d089a17ec437400588c20004603859d0c160014015809b00322d6c341806d00a22d4a036cb4706760cc421f85bd16861ab45b182450afd0146000819b0c160cec194802b042601842ce8c07000a026c00c8b5b0d0615dc0288085077201dc5a1806d17b616ec10c8b6b10ee231459e4077800a0064000859d0ec61d84801804480a32d1c5ad87630ec22cd40288b430b8a400c03b8b5280330064305802b013611846ef8186803300646ef80768033006403c409b800200146038d010b6601b4201807e80ef114c2288bce805700142308001180e28a401584031a0216cc036cb53008b11445b1402b805600045d484611896082451480050c161d7c20084bb16622d6c211868310322c72015c001115a2ea42308c4b04120eac514819b04ce13bc0cf4021972a2df45d28b3b170900162308001004200140158c4b041213bc343875f007900ae0158683000a2422015c001000a00841ff802b19150016000802107fe182c230800509de082462586b2800b0004010860b08c20014279820918963f2a002c00100420014882800100420ffc3058461033622b4104803317521aca019c33b0652084c1d58267033d00ae34589088043182c2308001180e018451480211a02082c2de86ad0d06297a010c00101ae12ec28e860b08c2) (q (ReplayFast.packedGroup 6 0x108e2b58e40883f02bc80941f19e7a07c21fec7611f410fe61fe83b485370a6c09943f386a60fca156c0eb01da2b5a020c38302b218dc1ac81d704c60ab402083f9027202a4129855b03f110661b78113082f03b45bf41c98bc207242e3425b84c6096a1fdc26107f5102613380ce880f0dbc08981ca880b29d43c08a7a80eb152403a42078ca602f40c08f6b040d100e232840f030202f432c87b087fb003c24a43fb86161fca1f9c26710510ede1b080e9075e2ab42cc876e85971d742f2825f0ae5047e13b82f30da1029e2a78125031902861b182cb023e0edc03040178142029c00b42cb807e459c5d682ca876f0fd416541c186c615240e08061007e02d41db859505950fbe0ea845e87db098402c43eb8dbe094a1f3c03b10210f361e283c70ace002c1d943c387620ebc0058fec877f0ebc55685990ed90d1629780ed00660d121dec03302990e9e432885a874712ac28084ac874312cc0c6439388ca2592168c1d7064609fc107839305a10e7e0eb82631111082e0fb863d04150e2e314857286db14ec3ba436b967e0a6201bc037121e04021b4c43515590cf631b804c867718d4357433186162874003430f86563ce20f2c1e501d603c44da41e5934603b456841e383ca078a17ec5930bfe15ca17bc05521810b7e7f0877080f7196403d42db86ba1bf216cc6b10bfa1aca16ac71b05020b92169c531081e1412168c2631e6d0b262a082c885970d8c59742c98b1a162c3b64137801e002c09b42c18b66164489d42af8f2229420b2c52f02c901161ee804485530d4c33341a386f2068a018c40b006104e6194813882d70d2c0b542a586fe0b2a150c151098d0a5e17c84b885270dd46f0426b80020a8212ec78b150509263c5825d049205e40738b790a4629c450e87871505097e14086c484bb0924292852913160d8c5a086e9158d096e0eb83a884971e1c54342498a4e2432120c75f134d01b61b0806c847b12547b9423b81d636b210ac2150d4a0832119c2b90eb20ac2045c487011508c62a287da83df380c6d581ef1c1901862a48060845f19a4357422d88f20ff2112c7150415086e3638296842f085c10d8e2907be387210dc3d507b2387a10bcd3f1a7a0f446a0421182263042036c26300d9082e13b82c8840f119c40542038406353472781431bf9080e1018d410282385a101c13f027a35aa100c2491f06090a0fec46511d907e62598248815f004400580ae838b09e40e241eb8a5610a20f3d10f0621046671e81e7023105fe3e3817e81e70d743b8408b8a5e03cc045411b822a046a0f3c85f0fc507963bf878d14a9078e52887831509077e03383c681ef17f407b41cb87d6154a0e0c03b07ea0edc2cc8774813b0d4404e41bf8b4615e47cd41bd897a43620ddc5670e4d05960768164836f06dc17f82fb14a506de517830114710076010801c813f11ec04f41b3801e410a0d8c7870f1e2bda0c3c379030d068e1828f9e83370d2c35a4187860a45d20bbc377023105d63aa8b8282730cec09c416187ae0f8c6b941559b4e10846fc405986a201620a9cb8702c504e6000820e8243000419d832904c2083a025c2610095035629480d4819f0d44067411d87b635d2070c55310aa1ad206fc0f1177903562a988550255034629f84c2819f0c2c1cc40bb81d6051a04ec5890731026e3198d2081330d8431a876e81270d843d9408b82ce20bc254408586d604543e3407b83aa02f4227407988ce10aa03bc54100eb18d46ec406d8c6a0a92030c36302ed016618287fc80af0d4413c83050569014613c830506f20b82027c0ed171501361308f4880970dec7f340478a8a1dc2022c3e10a8501061318fa4807b0d445ec40338fb2217c253402b85a24162011c5670ada190a010c0f101d6263200ec2331469006629d87c0800b1d043408fea800300044568329066e006400283fb16a100160108005003a33ca010c019000222b4194833707fe42ac630401d80320014653802119fe15e43a2801c80430064000859d0ec20ca4198875f09761bdc06b820909ea312c219401d803200146538001180e167c456819b00c20ca43af83370d8e0ad460e84bd19b6035c1048c4b190e1764446801d19f616fc2dd8c6307da340a00ec5c90c9619e428a8153150900660028001003a301c00c85c31a061d8c3b0859d20061ddc67d401d803a000460380190b861d8c3b0859d200622b4154859f050e010403090af07f6035c24b80211a2e34a469285770ece0e9c34085d3202e157a010c00107f63e2c20b8041215e007460380190b8622b4154859f033607840308777010e34b434085770c3a1d0437685d2803b000460380190b7200140cd801d0b6233ca00cc0050002301c0cd80210b62006467985b307fe1d6c7c58bc50be5006600c80050002066c01085b11a0622b41548cff0d6e318c2ce8c87180e167c14380610af21cdc5e8888d111640543328fdb0db63f7c82e84971786307c06b8fe507d22d5c66d907f098a2dc2010c019000222b4154824f10b2008400e802307f63e2c20b802b00fe0004603859f033607840308c3516ce20c43b385770cb61bb42ae402b800222b415480190042007401183fb000a301c1cd802b0b8e0ee461b8c9d011500ae00088ad05520064010801d00460fec030875f0d3e297c3bf8a628047000400288ad050e) (ReplayFast.packedGroup 6 0x3f3447541b988ca07ac48140c38bbe0c2450f824f0d32097406181b906ea154c43d88090cb208a212ed06509b21c8212ac25502e21b1c690860b0aa6285c43e884d09aa07ac509425b801a07e40c7840309210956236891683f323240fc825481c3246c070891084ab005447a42258aa621f43eb8163124107fe00681ff031e1e1c20188f0811b0d5c3af854f06fa056424586f50a823d443b885210c461054046808f051612320ffc787002a247c46d81f982c607c63eb887d08ca154a0eec4b7143a26e2092c1250829076e4ed81eb13b907262f086b081770bfc05d41b193ba3f3455b4181932605945464139a2fe2332092c607067d029e1e081c880ab015405341218d161262072c3490901028e1b880a281bf18041cf40c9802a2412055c2610fe5029e2d785648147045c112406d870607e2006c78f00721e3c0068abd014614943c3878b15862b042738abf0aa621f43eb884d09aa01b44cd81711a421b1c30581eb09da2aea006c78f001a029c2198a9d0191029e05380ab09ce2bd4064c55310f63c940c040ab880606c2053c00d13de14943c3878b13ea27cc2a9887d0fae135405384ed13d901b60b1816700d9029e27389f1073a02ac4ef80a701e205c436384ac815718042fb89d8814f25f40fb89de809f1494027400d8f1e003412940a38f022b12006c94b21e615243af854f02b2028c89a84e71e3617dc69081710ada182c363843d0a4a15243af855310fa213426a81ff012201840718105001a1054290848509522532051c45d0aa2033423f892304de196412a8eb680db2ac43008a8a809f025c027404181da2b3201cc4651295005622e801504c20d4c1bd839903ae154401c80e900da20a4055813903320104177406d807203a422e80150aa20dec036825b067a066405480a30a9e049405383a1049609841a9837b07321d4c21f406d8aa2117400a803900da03a4177406d936609841a9837b0732075c1858483015606640f884b48073117400a826106a6075c072803907e601644b6824a80730054072845d0aa226cc130835306f60e640eb8039019209ac03640c988ba0054130835306f60e6401c831080db01b41254039802a039422e855113660d4c1bd81d7007a120c1cf81210072139c06f403986f609842a7818f01921c6401c4121802a039422e803d073e0d4c2a889b304c20dec1cc81d71f8e012c3f8865d0022004c00581db0966029c28385130e220cfc0908365041e1fac06f40e588ba0054130835301ca20a412e40e588ba00542a889b304ba09841a9837b0732075c185848303ba07c47d18a8901ca12cc07e8f3b1e7a17f414282410c7d07c61bd82610a9e1d4c06441db86f60c2c2418c451e9a1d4c270412185121fc2072c37b04c2075c1a9804d024207c41114077800603945ba4015802a11740ec8077059d01d635986af0bbe06940ed8668802b005403a81738f0e242a03ac45d03b2099c2a8835308121804185832d06fa151c1d48781125e23cc2018964802b11740ec8551002a066403a824b03b2117403a826706a620a406fc78111e624f44b480df129100562a8845d03b20d4c168824b01d218d414a809902e613fc133835306fa0e640c789b3062204b4250866900290b4622e837d08ba0d4c0ec826707320b3c3ac8098859f1e04486405d80ba12e210ac0bd1259079e221875c83b31e2c48440c38e3a171a020c63702420cf4051837b04c2075c1a981590082030c19f82d1113d02ae21d80ab091104e6154837b04c20d4c7e3804b0b7e311409c87ad03ae26cc0cc82a503ce10ea00ac35306fa0e6444f8493002a1cb480d82150d5606940ec42158c62209416782150666404403282ea89271ac435784930b16178416784bf0c4d0b3e3918725059d12fe14082ea83b7076c25f447b86f20ff212ec78704b90a567a8876f0a823b42148c291052900e613081d706a600e2072c60b01c90b3e167847a89831e0452444b9a256142c15b44578a4a09244e641498ad617d2064c7f5029100e60268039041d005600a800f0192029a09cc76108ae04e225ac26105160772259c26103ae0d4c413804c8957159c62044a18516066224fc56b0ade17ba24eceb309323c1433c8f0c893319cc3428f0689231e044eb42d98d620b6433444258f0228b20eec37b06a63f1c02584251e7a3cec0ee9002884b0dec0eb87f11f8e004c212448f8f16274a244c20d1156084e10985970419120e28c86c3067d11ee2c3857288bb117423d825281c30d24070448184ee03ac4e1447b8bd643ca070c52901c111763c7878b129d0ee61dc845c88eb2b7c56e839d15b50d0e284834288bb103c232845c807300e480d445f9ff6117c4b3447191aa25540b38934848b091447c4447941a111c334446b85f228f2233c96912ca0e744ae445f92f21b4c49d44578c7618ac2b9444f8d9a12a2226c07f008504767548045023a3b4a224c6a509050e861c183a0888f0a142c344438ace1bfa21fc4910a9e052627084ed20ca052479f443d802a12447b9426383ae098c10644398a46149450044358c4e0482219c78113ed0bbe17789790f3225da177c7970f2625d2125c7810495094e3c78738848b0bbc47d402b80560ff412982448857004c005810488530d84374439f86c218d41cf8098884f03c40a341898d7e0622212cf3d0509))))) (q (q (q (ReplayFast.packedGroup 6 0x1e541574285950a1e6c52a417d878a16dc0be427d83aa0a4a0ecc0bd1199041e0a88106801b076400682cf0aa2026c5bc819e83cf02f4497417d878a1b042b781e682f70d3c08a814f090e03b435a8b7f0faa3c944328de502f605f213dc32316a909be2d481ea80830104131c0eb01e226ba12ec40f07dd08962f2822482d714b40b5425b8a5e1a6a06fc52d01bd09561ab88a4833b2de40ce83ae84a7025c489417b82f6116426541398272257a125c84f00c1092678f865e848f142446142418eaa0ada11fcaf908f908ae3e581c2820f041c0f542298ad6159c39842258bbe1a7435182138c1215ca105c5df0c49082633485b30d650806660829883fb11ac52941f58e0e1c544a341f18e0e25e20f5c373105507a6211849483bb0c8c84441db80d604ca0e5c5931bee191a06cc0d9200907062dd857283330ddc383811a81330d2c0fa40758146045c03a404f81d6051c04c804e831f0dd4115418b8046435204cc0990f9d05ce009800b100505ae243844e8257196405e83ee8057099c03b81d706f60d4c015847b083e088c152865d0869041e3f482d281cf1b9477740c9955a3ef435940798a66185404b8163085a01e2061c279057102e600c81830b260d5c29d875f06f609840eb82a900ee090416f8193032a0a74100841f151212ca053d065048d013e02781f6813314043da4093822e04544f3408d8c02024a006c00d1201017617d8341071100363c7800d03b1013e075831c80530d3c30b81d503e9005608b811513c500360278029002a063c00685510bee062a01cc1170e2a3cca006c00d009e00a400a818f120a01740b88e81007224cc36385250aa621f426a8a0f129901760148015031e094a00ac04f0052039c0068905011a17dc00a805c811b0b3c2a8800d143a0704046890502e21b1c292809903fa0ddc0bb87e10fc6135441180a70e2a028c08d8936814f25145078930813314942a9887b1e4a207c0bb89c90146271a046cf1b0bbe34842a48a1d06aa287c18483790e3e1a6435284f7014e1fb420685c505ce0b8c13f813280bb14942a9887b1e4a05dc24840298052013c4b590f301321544006805d0166023405c405d86fa0d5c50e86eb0616041c3f780cf094a1a8c352850704f609f43ae805d1dde13dc2e0840d0412401415b408d943a030c04684650a4a154c43d881f130e028c4c2408d811a208443388fb0e2a045c0518f33126d030e50e8a1f0612093c13288c9000e149400e88f911ee23d41ba81d5012e05ac6d640b9801a241204cc78113221e0400a85250449024e1ae86eb020e0c1c13c84a480eb18bc109404f809e01d40c7913680eb003448285250332076a027c029001a092c2a8804f0dea13e2027c78711b614940f880c2805305cc2928093013217ac21486010d8e00a406480390aa621f429280751342013c566407589aa1f5c09580b8805302643638601085217ac1b085250aa2099c1f980750192151c23087570aa600a443d887d0c9622fc3eb84d50ef6072c4cf804f1595072e0958a0f1359037e3698a0e812700340e5817304a6063c1f9837d120a1024292878111ba24f426083710e2a045c105407587e6099c06f86010126143c1b0863506761acc4b680750b660cb400784468397072c31a8d2112d5072e00685510f0210144eb8525033304541bb84650395054e1828302827323640b1891a81c3045c08a88e681ab0ab44d280f1137d02e650789ae811b1f5c2928163009e077437a891a809f13543eb8525090e03b40b28f110043106c253400d9202119400640158f020e4a006c1d9011a008400a8199001a1e3c1c18525226e139c4a68553009e21ec43e88d310a213542fb81711e3624cc363871d01e204e4254812d090a02e2046c0150f1e07aa010c253002b035400a8199001a09940c780b307061e1c0a9808d06ae0e64070803d066210744648097009e28d4010823f1b5607a46d440e1831e03844c741538f0203840c7899081c314940a940d5802a0664006818f0f021e1c06a808d123e00f4070898081ab00544cc8aaf007a035454c421385e2109a0ffc097089502e62a7818d09c202e41dc4139903624fc4a68139126507ae00a8a1083bb232c0e4c1f7122102363af854f02b215040468dd90c4610f20cec5950b322e0a0ccc551033a0724247800d039215440ed81990921076e3c388f083330d5c0cc88a50a923a320e4c551033a0764006846504ca14942a881730392101c47d41c99f5220a20d8c37f2011060632e81c882730bc413b83471435030e0fb8163152d00ae0eb826316ea084c000802a801b030c51280c3001a1e2c495400d83ba07fc276813902e21b1c690860b001a063c0618465143a14942a8855310f621f4792884d09aa076c7e68181036207ac55a41819a423c6c2ef8a1d03820c2450f844900fe097408e8a22827311940068a1d002a14940618553027221f43eb818102c6260a0ffc0c30849077606187871455030e061800d045207fc0ee8a1d031e092421c41ff818600340ff85250a521e1c4dd42298186003425b81ff831e115a0bfc11305f205fa0fac163012e07d2061c0c3120107e63eb819a8187030c0ec41b9830e001a061c1ff09da00340ff825b03f2063c6908f1b02e22874232801504aa075406186c70c16154c43d887d1e4a213426a81b91282) (ReplayFast.packedGroup 6 0xf7c7174075878e0044009823c80db0a742ac80f900860a744298bc109ea13c403f807503260644046806d0182091447e40c1800e0074168406d853a01d40c8885301f202cc04684f5178213c40038133036a14ec0c9824b0bbe1d543a786a31dde1dc4141832500da0302099c29d049605cc87b40f9849618cc10986a8811b0a7427884f50496023203ac29d09e213d403a80a1033a065a046c3af155a1bcc87b4075853a13ac2788bc100ea021648288df120623e404288fc80eb010c14e84f109d6214c5e08b79032a04d40598007011a28cc5328a6700ea2902046c01d011a026c4e4811713a1026e08a8113148502360aa8dfc808705d4319863501f2092c316862305ba0a740468f1b0bbe08b40308b33013605c40ca804309d61d642ac8133038d08b604681750c6a03e43168623053a3c6c2ef809b032a010c16e824b045a13ac2ac902b038f1ac417381c704d108b60ba80f90c5a05c436f887881f305d43168623053a03e402184f105ba02346d1826e81bb427417382e300d6037409940f9808605d431186350c661d2450f819680870a74278853b02ea18b431182dd0c6a18cc046824b03220e0400380b3008617a42ef87491f7a3bbc0da87550eb60a0c49c82d50ee203e4192806c808705d4319829d032202342788007032618d4125804304a209a4358822d06d201fc00e80b31c1636ac70482b91a710306003801d05bd010e169829d0496010c2ac86b0808705d404686351ab60a743198191016613c400383810a9a14ec316862305ba092c27a8e8d00fe2ab402180c105ae08d40c640c1864a0e040ee80c104990b7e12882691c1e1ddc70842d3853a05d40c8808d09e218b431182dd04df13ac482875d0d8e09ba168c0b31b5a34ec70c8e1305730f841d6417582ea067e29d829c82eb34846ec819f049605d42ac86a884df2324481808b11f105d6690817504de067a109c5df0bca092c11885cb0dbe0c94109424b84960a72153c1b31fad092e125869504df1d5487b424b89e213d42758853178219ac125823102e243dc0038d5b1c0e09bc0f283ad016601fc6978db11b523c646d7426f89e213d4125823121ee2ab4131826e8497092c15386990306214c13442a784c613ac27a8e0709e21acc3198aad052723fc137c07f0089098e2ac829c84b334845c190f7033d092e37383ea80f32bcc54d807915dd092606b8b5c84731b9c87b421989c60ec20d0c15f03ca19345694121893a048434686871d71054e82d90da81df0d440a9409184ea14d43eb81a10c9a03bc30580e30122137c2224211817a063c149880f0e061f9c13740218a6613540768487004220b2107c08f067d026e1b186e9013610ac12541f3932a03920d0c8bb100a0d343b481a103e505ce3aa86a8812705cc0498ae683fb1dfc3c28a0a837715ac0dd41ef921207843c689508083010413189a081e728dc07580f283c31e1448441d39d7e3b141ea8d6a838b387c09f8e56814b0d7c05241b59ab611320d7c639071506b600383151c310586243834482bb0fdc812412982ba07f2061c3590185047615c82790625036625e80d8808b04a408e804502c106ae69e8d4107ba350a0c5c29f154505ce04981131405057618082f5148d056e15882330625055e3c18a08826316641b64129823a04a41ef83d11b0504a66bb83d91da903fe17f880681fb0e9c79940f3946e03c44e040d18a7603ca054c5d114b5027e1bb8b7a810b0bec078808480ef065446640678ace04a2031c0631bfe39440a18d5080c7018c70d813d1add018e0a0813f1a89016e7b3824880a7045408b89e8801311dc359400580120c9c1bd83990012000c305833902b60c9c1bd8219070a016c0f0807716ea083c0548e83110e027c07e806300ca019c02983fb03560a9c0028bdd17c22fac0e987fb102e096433586851fba2fca002c2a7110e000c30580d1086e03fc35980030c16143c1938775026204f46168005184104c6305850f064e1dd45ac800516c903fe2d981ac81a3146c068815700df240c07688c880a72dd405480030c160ce4193820f02b6055c28d8219116622b40da80ff01a215d400e800317ba2f845f98b370d0a014c037405b8012000c305815b02ae016c7a0800b169206bc07f88c911ea23e40758f6d03dd016e18580090006182c4d9818316890026130826521963d0411a826100120dec02d8131064e055c19a806302e60714114872b0dde11f2098cf9f02b2056c098815911be23ec888890480b70024130832702ae0cd47a0817309c626ca004c26504c208d419a815d02b20dec00490cb1e6a0b82004c26504c226cc865823904ca05640ad8131001201fc0c5815902b604c4328821080130994130823902ae3d043fa806700b62d240c582110cea0022108c159146e29144e982f10421062e6148b61028232c2004c559001219bc04a400989ea147c305800903160ffc1688ca883171034239818a85a3050461042cf8b1e165435942af89562472156cf0b1b82108477541218242127433f86911e2509b613c805906f20c1439282e3038e09b2152c115082d0036006879c853b00344834123801a255a060c0c10245013e17f804e840b162c102429993ee1dfc4f9429596021dfc57f40b1864239ca044c0890161029e15d80a685171c6c12f42898efa1e2452a4285850a)) (q (ReplayFast.packedGroup 6 0x60c021860b09d224140838099125224b40cc88e2813307540c788ed0132231a0c7c1d5152205ae3f2880d031d041e470891f0332246a014c265053a064c0ca809109de099c12784e9053a241427a890d020e246c4af88d9005224a2083c17b090e05ac46388d7022a041a0b5c0ed029a1f543ec8f2510be2a440b588f081230a74277847904ce09941278b79032613a427a8195072a0e5c482817b012223c447988c711de1b34322409195221f843eb8091124225a40cd88dc81232a443f387e1050223243eb837302a222c40a6893712360754048831e82f724a446688e3125e14b40bd41ab83662d2414d40db832a260201ec30b04ce033c1958583007a0d4c14e819509ea13c42ab8559049206ac11780db0d620a5c37080f705250a5e1858353053a13c412484eb0ab2065415a875d00fe22042dd828d8796011206dc7550e9e177c15a887f0c4e036c24d422f865602c435980370eaa0ad20d5c1ab0c6e3c7c2ef822e850716f45a64281869e0d344c041c18d720702054ca79015229da102c205121109de13b89d4840b081448540558bf2015213bc20513a509be1e783a480470f94011407380e6008a136c3e10045093623480228497118c011424587be008a11ec3dd004508e61ed8022846b0f64011422d87ae008a10dc3d50045085e1e98022842b0f44011421387c6008a102c5d10045028e13c80a282a7169c0a941f78d2a08120c4c4dd03110346068829c83cf2f0414e412b86ea04aa0f2c7831641074e0f388f2838f3d4416d876c824b049429041218d5a048448441b582e21d540ca8102826308544784035806a04c20d7ced1079106862e285b9008903fe07f8022833b1e344fa419188de008a0c3ca3705fe0bec581408d8046023473e821682633dec09883b282eb0b1c162879e82e70eec011416783ea24120aac54d053904ce0c8829c824713a414e411f8512294c3c18a86820723f43c4890a81ff074c7448d6707b23af2072c1930539037e23b829c81470c1c5ae4079859e0ed2022c40d008a008a01cc39d0047071c091819300f200e40518023143a06d4238402394c2028c0118b7903c1008e09180a311d6008c06f81230146008c0728019030600e403c81b513120a340b9866b0a66058c0fb819c804706d40ba802281cb048c05181b502ea03a40728023943a008a072c0a301d200e403c81b5131203940b9853303ee24d2072c0a301d223ac06fc16712a5030607580fe814701e40da8989018200e456980a3007201e409181b51312037c27881a081bf01e40da8989018322c44ae4039818223ac01c8377024614ec3f78a6100321b940c18079036a262406f80ed033605940cc817f128203945bc80e9035e09b455040e5824614ec3f78a61036a0eb4429878514bd037e091853b0fde298403c81b5131203945838163153e214c06f40e5824614ec3f78a6116f2037e3c28b08807303044758079036a262401c814d12a900e65858079036a262435a831903362a9407680df12820c5c0918fcd0fc61ebc01c8b0f02fe13ac53040df87da2b2402c824f04ce193c58c40c182461bd4278815480f3048c0728123018214ec03c87ef14c21f5479288390f0a042c06f8fcd1281037e09180190dca060c02881870b863bbc484407980f228c2060ca630146048c3ea8f250182037a072c1931395037e48284eb024501e63ea8f2501ca01e40bb890480f3048c0c980df00f2040a06fc0df01ca1f6442f87d51e4a048c0da89890032064c50e86c7023e27ec12d89f8823f05dc52d410393fa1dfc4ff40e5824613ac06fca6103c201e6091807909c6241409187d51e4a03060c98177139501e6060890500f21f6442f87d51e4a048c06f817703c9030609184eb00f2028e3be8a6080f3028c3ec87d300f2298c14381230266060c00c80430c5a3b4437e8a6105021aec17f84fb02460d5c0c1853b0c46040c1bc854b028e042c67e84e080f3048c060885300862de40c98a1314ae01e44e540c182461f54792819313fe048c0bb821281471f5479281231282028c060804303263f344ff40c18146250413b81b513120d2414387d9103a048c53082f3023e039409980c11615039653080a31282048c3ec881d0fa606d44c480eb01ca0a5c36380190427138c58740a392821f6440e81b51312028c53086cf01c9028e4a081230faa207c27580a3120907960c989f8836b06d40e3c175149506d60ca812282eb1e0c0ba8a62835718dc004417582ea1e24530419d951e214c51b416782aa048c03c8a61122e214c0f0415594c21df44ae4079824601e43f0817709c6296a03cc1230fae058c4c4819514c21e24525402382aa26245e081e5000e008c56889f9160e14cc1bb8b7b01f1008e4c48043004601e40b38af315de27b41038aba82cf059c3ec885f0a5e00643638a0f01f313ac48240798e6603e2011cbc11462262429781670fb2217c011888501721b1c50784eb15e1008e4c4804300f2060c00c80230dce1b7c1d680b30bde15cc6d885fd1b6619d452f4079808601e20aac19302a905d63c6804312b105ce5678167160d055652580430f1a2422099c19503c903e649a8bc112b5030610d801880eb0f142b7856d00e901b61d78aad0471010e14e806d00861d6400c404380da010c14e8bc1061902360d5808d1c3e0f8c710408d87c2) (q (ReplayFast.packedGroup 6 0x179479742bd8efa27aa15cce21042634f2152c1b7062a03aa10bc2171c5d0a861168e58852335346a4823d1a9d08866cd82211af9085e71482171c3d092e125890083a70a440e941538af6054a14ec681121107660ec88c6849b0934484429b8f06234a135c26b05390a667a9829c841f083c14e406780ce0a720cdc19b053906d60da829c852f3d5c14e429590ae0a7210cc219053901b6036829c8013002414e401980320a72147c53d0539060e0c1829c851b214c14e42818a960a7213ec4ef053909d629b829c84df155c14e42578a720a72129c55505390826271829c814f16dc0534207840e08246ca823d1b39082613682451e15081e7758d7f04263b920fec22d047236520cac29d032a0c1400e41f38f0a242a0e5c6b103c5072608a80150f0627aa0c9ce571cba085c731419183ea0384729415782ae0a6204fc09f1201063e14e85590e9e13d4146417f832a0a720bbc71b1271059610486ae81f31ac407b8044812308546a54053822e024402940b983fa281c3be8a08813f0644484408b9aae03340bb829d0172242439989010a66064c07c876500321b1c0af89050116008404f89368117273c04588e481f30a743998165031e05fc07c418f8efe25a20bfc77f004105de05c8909053a1ccc0c981e702be24140b2877f004225a20afc4eb053902e605c829d008600a4066815f0326033c02c88e706ce25144a482a501f1057e06680430172057c480801d023605dc4a28931129200e436983a310c61f7445841778236033414e802902be00740038379061220a4191817709d6156406481390d6505de066829d0052057c00e882906460fcc18483790236001c0218aad039613ac2ac81390eba2e6c14941398e9e01fc17282e300d2023208dc4f505390336278829c81730a7427880b901ca0334021815f139e25a41b781131f9a2dfc3f0801d0fae00f409c40cd853a13c448480e50172240429989cf0efe25a47e681e70fc2265c49b40b9853a064c0af89010172079c08d803d07f62424066820702cb1dfc479411b857a046c46f40cd91c6106449740b982ca02e40af8497000e095c14e89010086006448484f5092e01b401c8e250cea1d5471040b9853a059429d80431bb200642fe85930c8602e4066416582ee2404299816503e505de472841912790596369890c829f1c1c4854145910244b2083c9010072240a06dc91f009e1e2448a404f853a065414e818f1242064c4708377009e241400c86c7123e26043c2890900522de4274891909c614cc48d80ed007205fc3d5891310c601643ee81c8809f051448a804f053a064c083404f923e051448a804f12221bd43be8920809f0a7406d8349053a013c0c988e0828b1e2448f402b80560aa208dc8fb11ea232436c89008233094c468402791ea025c46440218a5e03b4243814f022a0ddc0bb8b7b023604643f087e30e1a1f5c26a87d30f5e05942538145099600842c28027043609bc3d486d684e3241409a8007003a0384700420f8a6e13bc25e84af09762aca028c16900a10496107812484bb2a4c47e424984920972135c539082502ee05d8d9084cb099475642678cb236420a8c5af02a1097612e8ede817702ec77042659aca086c757425d9de6086c6c742498492085411a8d7884933b5c1228d84823b047418a42419c5e371c22a8e3683cb350c1168d3e81d707940758245047a35b20f2cebf1ad609b476640eb9ace084c76040c19cc6091472c40bb8436091477a404f822a030407582ff0176013c18d87d10e6a2712033c4f5088a3d5c033842308220f140f28572845f1d6c12041578f1a055a111c21b1cb906763c2819c82d705ac77b8d9304363b8a110c23d04da364a10fc1bb0101087678282451b2d084611e826d1b1d083e107852083e3205415b8a950be105ae0b58ed9046a35f20b5c24502d5068e7678d71046a3b2a028c051107e068a0f5cecd1d7e085c76241e58b160112002c26106f6075c1a98fc7044600145448f37041a09ac41241d587f23c520e9c28f1c65066e02284f1076905268418751029105e66bf82151b1505d67728ef9043636520b5cd89042a364a073c0e701a1054617b82c721cd04ae0b68880817b002c1da40999b363c2411a8efe81231dfc4f5407b80f60244110821d1c9102466e5821f1b9d01ee7228e4b044e373203bc2950f1a079201ac77d11b900a601a809106ee054403b802904ce093c03d80bd0cb204ac48c834d0132075413e827102ea1df413a894312c60de4184821082570a74298824b081e0a8409589050efa13ac48f407b84ca23da01ac26511ee02441bb817900ee00a41338265049e00d44b2892103a601ea01ac265012205e4065807700520a741ab81830d321a8c35280bd0cb237d46f9823d042637b401a8d348123039446f407b8cb2092c12e4077853a064c46f829d049e09941338b7900ee2414275809102d601ec0c7c77d123d02460c7892e80ef0a74127826504ce2de40c981950122066c0bd8077031f01ec4904077898a0ddc14e819500ee0a944c04091898a0a74127826504ce2de40c984f101221df448f818f1259024649081f10121063e0c789048337246c477818f125101de4828377053a063c152807682d71df4496409983aa05ac0f54091925e074c13e4029853a099c132824f09de02440ca81930052) (ReplayFast.packedGroup 6 0x7cc484400980520022060c3b1077e01cc82240b9885e2ab201dc02701220f9c08882590076057c5a2407381ca047a01dc0272142094c01d83b50ad63ffc16683e701ae04d427d815901ca10c41148337065201cc3ae409583fa085a048cfc3182a0112039c15b0619012e099802701ca241448188fd020e0584464402d805a2d6c11e8b4e805b084c1228cc6804f09f4104807f004e098c02580e5012201140168397071e01cc056808383b604d413f8b6880e7009c048826304fa01fc025802d072e03ac014820901ca03340a08073049a3632016c209005a09f403f8263004e0244022804b01ca03340418094815b0a44060826d0426395a04ac04521ca241405c8095015902e64828291022a02e2056c205018100b6104827d00fe098c0138091008a05a402580cd01860e5c06e802d065e02b4395820681bb033413e807f009602441048263004e01140b480c3072e0e3c00c86e30de2060c07b82530ebe039425881df05fa1704103816705c60c3c06e40c384fa01fc13180270122011402580190dc6060c305825304121d7c066800309620bf42e080ad040d024613e82090e26098c10480cd015a030a043c0911a91012e06680870096098c013827d00fe033410480df02d2068407f90510be205ac164858b0e8600443b38a8681bf033413e804b04c6009c03f820901be03fc0db812904f203ec086819681f7033413e85f304c60eac26980fb06b6414415885b3174e1f34357410d8702087c7cf40df84fa012c1048712809709f413180cd00fe009c02582a48187009c13e807f019a0824022821f022502fe46d808b12f102b60a78904815300a43584095822a237a013c027097600640668b44810308d411c8e62804f098c25d80cd004e020411881ee804f03340138087862a012e37a811e804f012c13e80cd041e06dc013809f040a3b32013c27d019a083c25e84bb004e0964040c0cd023d009e0db8111004e047a030cd6b1ad208b46b64027851a018447c88c91202009c11d404b8412241425e84bb04fa01fc06682750be6163c2f880810ada16cc2dc80871f16421c04a820f036e012c08f877106460c8417181f4812b0c54189811d0dea2aac55380c303ba191c0d986af030a09a2043c0cd04fa17cc25d8231023d012602481ea8107381c3584025804a0992039c0a9022a09da031c4c91b0101260248215047a3b1a025c58f21ba02040d140499d8208b475e4025804a08541228d62804b358411a8eaa80230124041801104c60924012804b15d600ec11a803f1c5a035c7de8511048e01cc262808709f606cc3ad8062810f04cc00e822f09f5020e1318011049200940258aeb007e38c47798fbd00761444123817300e72bac01f890502be025400e8299015a020a025c04b0022098c12484bb019a00441318249004a01248558e2d0b1e09640398eb102863b241cb811e80e73bcc1278693219e2422024c0111b0a098c0128249009200ec0258aea809300446c28049009708240b989048093012413185110096091c0088249004a42ac6a28aeb00e6021c04a801d053202b608f80e5032a052482284e0812b05fc690811e810f00441318249009600948558d451ade020c00e817f036d020e06b829903e101ce27d804b8022098c12480251b0a42ac6a2815f0eb61d3c48281c3010e13246a8404984c6092c6c7402584c600440128d851b1e08b46cb4025804a084c11a8efa804b3c1411c8ef2803723cc04588c68023098c008801b04220872008c26f0096020c1318f7700221c4c00d8095004a082414f815f082a15c42b48603038e0124357404b81063ddc38985b70576419400d839b01be057c2228f1f00e6002c008811f005205fc0b2804b0159020e0d7871280e7002c0088d2101d202b2024c029023d00965af824519ed006e024802500e6054404180bf20ca3a9c04a8c150e9a399c04382f70ff23e040868281099e082409e843101ae38d46df8e950352006c2ba8567034e0f24143842a821b305473380bd097a04f471a40bf821a020e01281511dce449c72d80bf004a3b9c38980490106037c0d7c15f0be5020e0128ee71eee1c4c0248445041204aa024c02500e6054483280831dce3a742db87131eee449c15d80111bd606bc20a8603009102fe09e8e2281070f3410c800b0792159c10483ae80e7341c665858f0f45012677682270b56396c0248073027a02fc71180830e2236f20d7c09504de0a7a0a8c0251af2365c086c58f0e263ddc0058209076900960a88d79045608241e1822b0412035c6ac857d09b2354426b8087099e057c14084c516be02542188d3120ca00946af82f70ff23e040d38287021a368484b81ae821b1cdc086422b84c6363c0ef8d331c0e11546cf4151842608ac0a88263017a12f4718813d182a39920a8c213098a135c26c808704c6399409e90651c623a9439d916702a21adc78740bd878e0f142b380bc8457084c1318ede83fb07f4116823d1c3907f671582151c4106b618a81b7035a385c1168e1483cb07946a041c3a15603340af875515d6035c0d982b7026600720bac07f02ea098c0bcc1fd1b16084c77c41759e0201fc6ce823504c63c2a089c17502f2091411a8eda821f08e41168d40821b1adc0a840bf817e0434087822a817f1e9c3d287ff0f92070c08980be859f1e0c53942c58eaa)))) (q (q (ReplayFast.packedGroup 6 0xe041738007031a019403f808c810b11d456f8add15c626ac243852b077900ce07f814501090056050874f0eaa012c010811b019a02c408a8015139e25f413d80ed052a00cc4fb40b182be2412019c115139e25f44f784870a5a053401c803281571e0c502405780ae064a050c01704c6046c02480450096057c06689050496064c09f8095018e44b40a2805f026602840f3802101890286399866b02e63b4c77881531d3d015e02b80df1ca9021670b8e13042a385203ec0cd03ce05c40034061826e04d409980b68097005c010811b02be0334131804b00fa03fc02287550e9e05ac089808500c203bc0a18d7509461ddc05d896104b20044167876715f902161318113008a06cc09a80b702de40ac8509023036a01a413c82b31f3e08fc042824b0eee02ea042c2c103ee02c203ec15f009606cc08d8fd68097057c08d804a80c3046c1254017823601fc050808504c600f408d80cd002e01843544017810a098c01e811b019a005c030c0ab1759005e131811b010a00f40308021019a035c03e88fd00120bec00b916704ba0dac47c407380e6352a03ec0a104c60214359815f04de094c03e811b019a0362040c0811cbe084c72e40d9846e16fc3348a0d0ad20752050c11b00fe0282063c42b2259028604280c701b200f4131811b0042033400b80070142078a06cc263010a033e08d8008818f079c01081e2815700fc0048016810b00840af8085120a04cc066839b0155021606690ab0236035c117802102be0212062c11502ad01f60109038807b057c066811b0179008608d815f019a01f405e80c500ce0084131811b007a02b2062c07d00a3057c08d8712807b019c01082630236033401e801903ce1d54075813f0282014404dc203010f34f411e8d4280a305fc003403d807a00a4072815f120a014c08d815f00fa0334028817c80fb00f4014806700420394131815f0236033403e80450eaa1d3c00c8113120a01ec041805302fe06e2041c0831cae088c6a64083810e08d41228e5480f703fc101807b0106050c043407b828201ea03ec03d0052019c0108263023601f4855824d0405020e6fd82351a6d01f608d80cd01ae019c0108263002e459c0bf8007200a0d4430f403d80ce0084131811b019a05fc01e807d002e0114003916701ae2e3a03ec03d0236057c03e86c10eba425c1e3407d80ce00f408d815f02d2008407282630d8203ac05682e7040e026c16189c8807b057c08d87130eaa00643a7817f00ce0084072826302be046c066803d01ea2bac005807d01063eb417380f104e1020e1bd8399064a09ec3f8407d8016031a03dc4c9027e34fa01ec15f0eaa0064482817f0042039408d80cd06a201640678b8f06560dec2c882b5047e21fc266803d0202014c2f780c50b6601ec0bd4067823601fa02bc23d042a397a010c15f0236008407282a6804305fc131811b02be033407281b3026a02dc1bc80d9010601143aa805702be098c07280d9023604d41bc8083008a1d5400c890502d603fc0bf80cd036602dc399806701d2027c0d282af00fa00440e98767004103a607280d902be04d41bc817f019a06cc05b8263023600a4414832316d2011400e813880cf039406c815f026a0de40bf82630236019c014882907e60c8c0d58b69052e11140228517082204ec2ef82c480cf039406c80cd04c6046c03380e901221d5488180f582d603c6481890d0da623e2033c15f036605fc08d81ab00ce00643738c150eaa066a06cc15f0366046c0668aeb01b1008656c89a900422782077ce1f1a82086c71440df8542064a055c8fd11920584481404d82760b9a000c35304c2075c1068001009a182c1bd83f10155014e08a805280b7095c2de805a802f005c06e40d984c60022030c06101b23b141098ec681b308e411a8ecc802f005c101813d028608d472640a3899201ce6a7822d1a99005e06e8061040604fc6a7822d1a950026013809100e600240bf80a102be047a004c091115201cc26c8027001204bc093801701ba04b406b819701de007200bd10901b206f401f80f5002e037a039c009012222a401380d7018601cc14184fb01ba240c07680f1119223e41ad80a2803f360c39985d5111a3e047e7801f00c21d646c440dd83ca037471582351c5d031e0638a890761031e5449013018e037e5d6826a8187035c06c81bd06b6028c27d4073804e024460a80091152035c27d8073076220445d680c301b206f40b780a281871aa412c80c301be05fc21d82730395037e354801d01ba24243288e3681870c1c15b4073812222a40138c1509f6094c137800901ae003c01f81b303da056409980e50186037c5568595085e01cc29082a303121d7206fc30701bd037606e81e481bf00740f2824101bb043c1098e2881871aa40908273076e078a039c3370ebe0ca428e8763088208cc16e85c7136e0b5c3ae403b804e13ea004c091004e035c01d8009026e04d427d8811175a0ed409980e501b2096409a8133021608a43ae82ed00e60c32060c1791e16367411a8f0080e72a9c0f181cf00e6051c3e88903119207e447a407380e625a407688dc80e70a6c07689028013094c1378091004e057c26c84d10182002405080d900e6039400c9045102101ce050875f032e05640698299003a06b2004c027012209bc0af80c100e641145d6811f0012) (q (ReplayFast.packedGroup 6 0xf1c0af811b0012098c00a875b001a01fc3a982070016091470387771b31002e00480150eb6098c0af811b001a01fc03580ad0016004c3a9820702d2363475182c704c600543ad811b019a005c082830711f5003600a875b0012098c08d82928013098c00a8753019a046c3ad800f00fe00f4060802101ae19ac3ac82ed0e660094004822d0b4636246aa86b70af206fc00f888d111e03740a590151eaa00fc3e98079175a20cc12780110ece1b5c006877900b900260078021007a098c00a80250eb6046c03f87530182057c6c1800900610096131801502361d6c03f8759042602641318015019a046c3ad807f0086009406e803f175a00b400840258236098c00a875b027a0024012403181462412010c0cd023600543ad8263001e01fc021815f004200fc5d686a9002200cc7038263002a1d6c08d8031004900ce06180608063098c00a875b02361d4c0ba815f120a1d642648ef7005b1d9c486402184c600543ad811b02be033401080bd01b9008613180150ea61d6c08d815f019a241400480bd02ea009409e8062801f098c00a87590eb6046c06680210ebe067c746801903ce096403e8171064e00c4036802d175a002c00785951fca02e406e82530316034a018c0150eb200840b8807d03ce098c3ad811b02be0334018803302ba007404a403380660074043403380e2091400e82b880630054010875900fa098c3ad811b006201c400b8045182a02b2018c021002a1d640b8807d03ce006413180cd00ce3504016c0410f1a03ca010c0310041008e3bb8d908043008c0af815d0042046c0af8023019a00b45d680330072098c00a875b00ca02b201cc263002a1d6c067403384c600543ad811b02be0c24048890500fe014c056402d8236057c00583c6804700840338263023600543ad8045019a2eb401f8f9101720fd40af8253004600b4018c0e503c500b6131811b002a1d6c022803f01ba03340af81b3004a0194185830900a60352012c08100e5008e00780a503d23dc2010c067002a1d6c08d802104c6057c008890512121a0434381731de100860af815d0042046c00886871211008608d801104c600543ac875b019a00f4010829d1dba3c243b384668043046c00a875304c61d6c103801102be05a43ac80cd088a016c60a83c7015a04ac00b8d8d044235741338d910aee015200bc13d1c5e09b470f401584c6057c08d80230e26005c010806701fe0974016803100d2046c00b815f00461c4c03380ff00421d3c3aa80151f5a00cc47e8387004a1a8c084834305160892019c023006216e408d87550042247412c81e28063046c00b815f00461c4c016874f0eaa005401080cd006205dc1718fff0646011c0f182570bbe082c78f82ca8063046c00b802300ce1d3c3aa801500420334195832106fe011c0188fff03c6008c3a7801504ae005c2ef820b1e3e0b12018c25f093e0d0c31b86a304a20092016c11b00fe046c00b815f00461c4c07f874f004203344828033005a441c86482bf04b900b608d815f00461c4c00b80830e9e241407f81410226132400a844522861ddc6c34023802e046c0af80cd004601140758169120a3054056813f0282026c1e386c1110204cc17380e08047008c00b811b02be057400480568047057c0ae815f0236005c00a8021019a012409f8095018e079c011805f110204ac0998905088a0194085804d01c1008e08d8017009204fc8968094802b09bc13180510046005400b80210236057c066804b005a00c43a582e901d602140a0813302e2241408a809f139e35d401c807a806300b402580510046046c0af801502d2005c399803101d6050404f80751aea35740a98d8c80eb046c00a805102be008400b8169004603ac10382c305ce2e8a016c02d0236057c00a80cd00ee05640aa8074810b01440118015002e046c0af80cd05d217040c780eb1102050409f809a80ef010c02880230236057c00a80210d8201da03dc0ab13dd01de0b482e7120a045c0e489048097046c0af804a80cb031403b402d8236098c00a805102be008c00b871302ba03ac016814116ad014600a811b1829012e3898014806300540af815c8047046c0af8015002e01440ae82630159005608d80170096098c00a807f01050056050815f002a008c018807b120a1d3c3aa8017019a045403289cf00fa05843c1897e80f700c401180a10e9e012c00b80cd0162019403d82bf000d00c60af8905006201ee08d8021002e098c03f825d01fd00c608a8023002a02843a7875504c6012c00b811b019a09ec14a8031057e001c03f80328063046c0668031139d008e00a80a10eaa046c0af80cd026605c44828115139e008c018c0390155008e0508263026603340af8905022a273c3aa81710e9e012c00b811b0046024c502852d0061008e00b874f02be241403280e30266033408a89cf090e172408d852b094e2184425807f0045019603284c91d7a04fc70e40659d8604fc713403380f6044a018c4870b920b9c13d8033094e218442580230062017c894828e804703fc08981410992008a019c0e3027e0a3c85a80fe802b00840af80150266241408a88e8802b057c482811b002e012c13180a10eaa0054042874f0042057c066811700ca00cc0cf80430ee201f404f827b08ea0712042c017023604fc03f80fe80cb045c0aa8085057e) (ReplayFast.packedGroup 5 0x2cc05781d705520394015800503a2404c1214001855200ac0008310802b1af435d82530249004e01a80be801b0034007c0090205003607280090206003400780091689003e0bf800904c6082401480cb051a2de40c181230192182c125804f1202103c00781d90a6607fc0b1400f820e37a2006c009168a002401480cb06ae004c482800d07320de4395813503ea03840c88dd1001e04c2006c0290306182c001862d06ae00645bc828d002e09bc013825300120e340e6800d06221bf47e8801507f9003648281830c5a0064004802904c6002c02c86e50bc21cac0fa80e101f20fa400640138052060c30580030c5a00645bc828d0ebe005c137802704a600240bf82631122102c33190c705b215bc7688495013a14840098015811e39aa009c19f0086071c305875f005200641ab838d00063f5437e401191a2022c4a4400f801e004c008830105f21e14570400f8022004c14287430e7a1ccc17687850602061c57f86f501a22bec37280150332003a00acaff0266008400f89b08027004417f8785146e29dc072801314e21bd43be8a84802706644e940118e8e1d0c008802d0046060c00c801320fa0052011c7330602005c012827d006643ac2e082630d721bec35880230ed606ec37e872b0ebe00c47788cdd1dfa11540178dee8063098c35c86fb0d62008c3b581bb0dfa1cac3af80311e0e33c422d802f1be100c62298451006100ce0b880d1000e010471c403183761cac3af82630d72008c37d86fd0ed61ac46fa8d09005f07ec1c881b10195008e35c82630df641f435440118e8e1cf401680110e86008a008c28d05da03940148b7906ae0be40bf839901660de40088905128604640708db6805b00b4144890505f20bfc072877d005228ec02c82bd03322ba200fc10b003d00b613e801680471ccc0118605036d008e1808733005a008c526402d802e00962f0800b036d008e146819f0ebe098c78b80230dea06da011c4fb004639a409f8e3b016a0ab40b680368047094c68882a3004636740a18e3b214202d4156402388020ab4017808880430e0410082be803f03f412d40138bfa004a007c19d140e1e240074017801200ea00ac2630151004e2c981c08023039409a400f833a27ca006c66b157204dc7348e431aa63c64730400b81ce0a62004c263002a1d643a9875b0236057c399800f0cd60024006816900fe081c0058013002e00e4056801f042609b40088e9a803f008c11e87771af5005e08d815f1c0e0032009c57b0af208841098ee28023168c2ea8ff105ed002e08d815f001a381c00a875b0012002c08d826300fe1d4c10387771dd1002e08d815f001a))) (q (ReplayFast.packedGroup 2 0x164004837b0ebe067c0c1801906ae18b430586fd00060052005c001001a003c0bf8009002209540078019001a05fc01380090052098c188800b055619740c086b1014e01fc064824b00de03ba008c0db1202006c0088fcd0fc21f5c0b1801280030014006800f02fe00240004005801a003c1bd817f0052) (q (ReplayFast.packedGroup 1 0x3c0008b791689000600780e5000a2404007817f004e0024014800101b6002c02c8007003a000c324845f1b6a025c0094003804e003400780290016) (ReplayFast.packedGroup 0 0x2448581e10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38619 : (runProg 6 (evenMask 217) (s38619,get4 s38619 0) p38619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h64 h72 h76 h80 h84 h103 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u39 := (R (R (R (R (R Z4791 u8 8) u20 20) u72 72) u84 84) u103 103)
  have u63 := (R (R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84) u127 127)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,Z5278,Z1133,Z1133⟩,⟨(R u108 Z1859 108),Z6224,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2714 113),Z7185,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R u93 Z1293 93),(R (R Z5410 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6458,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2851 64),Z7533,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1432 12),Z5741,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2298 45),Z6622,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2998,Z7785,Z2998,Z2998⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5073 u20 20) u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1591 93),Z6056,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z6848,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R (R Z5328 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1937,Z6270,Z1937,Z1937⟩,⟨Z2760,Z7251,Z2760,Z2760⟩⟩,⟨⟨Z282,Z3830,Z282,Z282⟩,⟨Z1344,Z5467,Z1344,Z1344⟩,⟨Z2154,Z6498,Z2154,Z2154⟩,⟨Z2878,Z7599,Z2878,Z2878⟩⟩,⟨⟨Z538,(R (R Z4811 u8 8) u72 72),Z538,Z538⟩,⟨(R u93 Z1484 93),Z5858,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6684,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3035⟩,⟨⟨Z883,Z5116,Z883,Z883⟩,⟨(R Z1733 u33 33),Z6092,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2576 49),Z6875,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,(R (R Z5354 u20 20) u84 84),Z1194,Z1194⟩,⟨Z1971,Z6368,Z1971,Z1971⟩,⟨Z2782,Z7312,Z2782,Z2782⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨Z1369,Z5538,Z1369,Z1369⟩,⟨Z2182,Z6538,Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z7691,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4839 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1501 29),Z5978,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z6756,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3063 64)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5174,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1801,Z6138,Z1801,Z1801⟩,⟨(R u113 Z2615 113),Z7025,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1229,(R (R Z5379 u20 20) u84 84),Z1229,Z1229⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R Z2835 u127 127),Z7368,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z455,(R (R Z4769 u8 8) u72 72),Z455,Z455⟩,⟨Z1407,Z5659,Z1407,Z1407⟩,⟨Z2241,Z6582,Z2241,Z2241⟩,⟨Z2976,Z7744,Z2976,Z2976⟩⟩,⟨⟨Z688,(R (R Z4872 u8 8) u72 72),Z688,Z688⟩,⟨(R u93 Z1535 93),Z6014,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z6819,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1095,Z5245,Z1095,Z1095⟩,⟨Z1834,Z6186,Z1834,Z1834⟩,⟨Z2660,Z7090,Z2660,Z2660⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3536,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1138,Z5308,Z1138,Z1138⟩,⟨Z1863,Z6242,Z1863,Z1863⟩,⟨Z2731,Z7228,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,Z5418,Z1309,Z1309⟩,⟨(R u45 Z2090 45),Z6470,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2855 64),Z7537,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1446,Z5770,Z1446,Z1446⟩,⟨(R u109 Z2314 109),Z6658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 Z3006 63),Z7805,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5078 u20 20) u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1627 u16 16),Z6064,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),Z6853,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1170,(R (R Z5336 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1945,Z6278,Z1945,Z1945⟩,⟨Z2768,Z7257,Z2768,Z2768⟩⟩,⟨⟨Z292,Z3848,Z292,Z292⟩,⟨Z1348,Z5478,Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z6510,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2887 u128 128),Z7625,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z555,(R (R Z4819 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1488 93),Z5910,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6696,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3047 u127 127)⟩,⟨⟨Z926,Z5125,Z926,Z926⟩,⟨(R Z1737 u33 33),Z6106,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2587 49),Z6903,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,(R (R Z5361 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨Z2786,Z7328,Z2786,Z2786⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1383,Z5549,Z1383,Z1383⟩,⟨Z2209,Z6550,Z2209,Z2209⟩,⟨Z2952,Z7700,Z2952,Z2952⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4847 u8 8) u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1506 29),Z5986,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z6769,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3080⟩,⟨⟨Z982,(R (R Z5196 u20 20) u84 84),Z982,Z982⟩,⟨(R (R Z1814 u97 97) u103 103),Z6150,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2628,Z7054,Z2628,Z2628⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5385 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z2036 39),Z6430,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7386,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z466,(R (R Z4773 u8 8) u72 72),Z466,Z466⟩,⟨Z1411,Z5691,Z1411,Z1411⟩,⟨(R u108 Z2273 108),Z6590,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2984,Z7755,Z2984,Z2984⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4887 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),Z6022,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6830,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3183 u61 61)⟩,⟨⟨Z1108,Z5254,Z1108,Z1108⟩,⟨(R u108 Z1846 108),Z6196,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2671,Z7129,Z2671,Z2671⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,(R (R Z5316 u20 20) u84 84),Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z6250,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z7236,Z2748,Z2748⟩⟩,⟨⟨Z247,Z3797,Z247,Z247⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6478,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,Z7543,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4800 u8 8) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5779,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2319 109),Z6666,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3015,Z7810,Z3015,Z3015⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5086 u20 20) u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1643,Z6072,Z1643,Z1643⟩,⟨(R u113 Z2552 113),Z6859,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1178,(R (R Z5342 u20 20) u84 84),Z1178,Z1178⟩,⟨Z1957,Z6286,Z1957,Z1957⟩,⟨Z2773,Z7267,Z2773,Z2773⟩⟩,⟨⟨(R Z296 u72 72),Z3856,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1354,Z5510,Z1354,Z1354⟩,⟨(R u108 Z2165 108),Z6518,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2891 u128 128),Z7655,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4826 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),Z5956,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6726,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5144,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),Z6120,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2591 49),Z6911,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R (R Z5369 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u39 Z1983 39),Z6394,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7348,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z406,(R (R Z4756 u8 8) u72 72),Z406,Z406⟩,⟨Z1391,Z5610,Z1391,Z1391⟩,⟨(R u108 Z2219 108),Z6558,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2962,Z7725,Z2962,Z2962⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4856 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5994,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6774,Z2435,Z2435⟩,Z3087⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5202 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1819,Z6158,Z1819,Z1819⟩,⟨Z2645,Z7066,Z2645,Z2645⟩,Z3433⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5399 u20 20) u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2056 u8 8),Z6438,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2843,Z7497,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4781 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),Z5711,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2280 108),Z6606,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2989,Z7770,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4895 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6034,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),Z6837,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1116,Z5261,Z1116,Z1116⟩,⟨Z1850,Z6204,Z1850,Z1850⟩,⟨(R Z2678 u84 84),Z7146,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨Z35,Z3550,Z35,Z35⟩,⟨Z1148,(R (R Z5321 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1930,Z6258,Z1930,Z1930⟩,⟨Z2755,Z7242,Z2755,Z2755⟩⟩,⟨⟨(R Z268 u8 8),Z3811,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1335,Z5441,Z1335,Z1335⟩,⟨Z2144,Z6486,Z2144,Z2144⟩,⟨Z2870,Z7559,Z2870,Z2870⟩⟩,⟨⟨Z524,(R (R Z4804 u8 8) u72 72),Z524,Z524⟩,⟨(R u29 Z1470 29),Z5784,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3028,Z7844,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5100,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1654 u128 128),Z6084,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2556 113),Z6870,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R (R Z5349 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1966,Z6358,Z1966,Z1966⟩,⟨Z2777,Z7280,Z2777,Z2777⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1358,Z5528,Z1358,Z1358⟩,⟨(R u108 Z2175 108),Z6526,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2921 113),Z7673,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4834 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z5964,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6752,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3056⟩,⟨⟨Z936,Z5158,Z936,Z936⟩,⟨Z1765,Z6130,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6950,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1223 u20 20),(R (R Z5375 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u39 Z1990 39),Z6410,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7356,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4761 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5636,Z1395,Z1395⟩,⟨(R u108 Z2224 108),Z6570,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2969,Z7738,Z2969,Z2969⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4864 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z6006,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6801,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u93 Z1076 93),Z5211,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z6170,Z1825,Z1825⟩,⟨(R Z2652 u20 20),Z7085,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3756,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),(R (R Z5405 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z6450,Z2073,Z2073⟩,⟨Z2847,Z7514,Z2847,Z2847⟩⟩,⟨⟨Z502,(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84),Z502,Z502⟩,⟨(R u12 Z1423 12),Z5723,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6614,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2994,Z7774,Z2994,Z2994⟩⟩,⟨⟨Z724,(R (R Z4901 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1580 93),Z6046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6843,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u64 (R u63 Z3218 63) 64)⟩,⟨⟨Z1124,Z5270,Z1124,Z1124⟩,⟨Z1854,Z6216,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z7178,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1134,Z5279,Z1134,Z1134⟩,⟨Z1860,Z6226,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z7203,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R (R Z5412 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u72 72),Z6460,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,Z7534,Z2852,Z2852⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1435 u20 20),Z5747,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2306 45),Z6624,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,Z7789,Z2999,Z2999⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z5074 u20 20) u84 84),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1593 93),Z6058,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6850,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,(R (R Z5330 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1940,Z6272,Z1940,Z1940⟩,⟨Z2762,Z7252,Z2762,Z2762⟩⟩,⟨⟨Z283,Z3842,Z283,Z283⟩,⟨Z1345,Z5469,Z1345,Z1345⟩,⟨Z2156,Z6500,Z2156,Z2156⟩,⟨Z2879,Z7606,Z2879,Z2879⟩⟩,⟨⟨Z550,(R (R Z4815 u8 8) u72 72),Z550,Z550⟩,⟨(R u93 Z1485 93),Z5864,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6690,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3041⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5117,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1734 u33 33),Z6094,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2577 49),Z6876,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3319⟩⟩,⟨⟨⟨Z87,Z3642,Z87,Z87⟩,⟨Z1195,(R (R Z5357 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1972,Z6369,Z1972,Z1972⟩,⟨Z2783,Z7318,Z2783,Z2783⟩⟩,⟨⟨Z343,Z3884,Z343,Z343⟩,⟨Z1370,Z5539,Z1370,Z1370⟩,⟨Z2187,Z6540,Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z7695,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4840 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1502 29),Z5980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z6758,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3065 64)⟩,⟨⟨(R Z962 u17 17),(R (R Z5193 u20 20) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1811,Z6140,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z7029,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1231,(R (R Z5380 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u39 Z2031 39),Z6420,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2836 u103 103),Z7371,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z459,(R (R Z4770 u8 8) u72 72),Z459,Z459⟩,⟨Z1408,Z5661,Z1408,Z1408⟩,⟨(R u108 Z2269 108),Z6584,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2978,Z7745,Z2978,Z2978⟩⟩,⟨⟨Z689,(R (R Z4873 u8 8) u72 72),Z689,Z689⟩,⟨(R u93 Z1536 93),Z6016,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2499 49),Z6820,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1096,Z5247,Z1096,Z1096⟩,⟨Z1837,Z6188,Z1837,Z1837⟩,⟨Z2662,Z7091,Z2662,Z2662⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5310,Z1140,Z1140⟩,⟨(R u108 Z1864 108),Z6244,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2734,Z7232,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,Z5420,Z1310,Z1310⟩,⟨(R u109 Z2110 109),Z6472,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,Z7540,Z2856,Z2856⟩⟩,⟨⟨Z512,(R (R (R (R Z4796 u8 8) u20 20) u72 72) u84 84),Z512,Z512⟩,⟨Z1452,Z5772,Z1452,Z1452⟩,⟨(R u109 Z2315 109),Z6660,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3009,Z7806,Z3009,Z3009⟩⟩,⟨⟨Z767,(R (R Z5079 u20 20) u84 84),Z767,Z767⟩,⟨Z1637,Z6066,Z1637,Z1637⟩,⟨(R u113 Z2549 113),Z6854,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,(R (R Z5337 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1948,Z6280,Z1948,Z1948⟩,⟨Z2770,Z7259,Z2770,Z2770⟩⟩,⟨⟨Z293,Z3850,Z293,Z293⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨(R Z2160 u44 44),Z6512,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2888 u128 128),Z7643,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z556,(R (R Z4822 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1489 93),Z5922,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6702,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3048 u127 127)⟩,⟨⟨Z927,Z5127,Z927,Z927⟩,⟨Z1749,Z6114,Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z6905,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,(R (R Z5363 u20 20) u84 84),Z1199,Z1199⟩,⟨Z1976,Z6382,Z1976,Z1976⟩,⟨Z2787,Z7339,Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4753 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1388,Z5591,Z1388,Z1388⟩,⟨(R (R Z2211 u44 44) u47 47),Z6552,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z2953,Z7703,Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4850 u8 8) u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1508 29),Z5988,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6770,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u108 Z3081 108)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5198 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z6152,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2639,Z7055,Z2639,Z2639⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1249 u84 84),(R (R Z5386 u20 20) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u39 Z2038 39),Z6432,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2840,Z7390,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4774 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1412,Z5694,Z1412,Z1412⟩,⟨(R u108 Z2274 108),Z6592,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2985,Z7757,Z2985,Z2985⟩⟩,⟨⟨Z696,(R (R Z4889 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1556 29),Z6024,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6831,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3202⟩,⟨⟨Z1111,Z5256,Z1111,Z1111⟩,⟨Z1847,Z6198,Z1847,Z1847⟩,⟨Z2675,Z7132,Z2675,Z2675⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,(R (R Z5317 u20 20) u84 84),Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z6252,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,Z7238,Z2749,Z2749⟩⟩,⟨⟨Z255,Z3799,Z255,Z255⟩,⟨Z1323,Z5436,Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z6480,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2860 64),Z7544,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4801 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5780,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),Z6668,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 Z3017 63),Z7833,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u80 Z813 80),Z5088,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1644 80),Z6078,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2553 113),Z6860,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1179,(R (R Z5343 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1961,Z6288,Z1961,Z1961⟩,⟨Z2774,Z7269,Z2774,Z2774⟩⟩,⟨⟨(R Z297 u72 72),Z3857,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1355,Z5512,Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z6520,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2892 u128 128),Z7661,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4827 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),Z5958,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6743,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3052⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5148,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),Z6122,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2602 113),Z6913,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,(R (R Z5370 u20 20) u84 84),Z1205,Z1205⟩,⟨(R u39 Z1984 39),Z6402,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2797 39),Z7351,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4757 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,Z5615,Z1392,Z1392⟩,⟨(R u108 Z2220 108),Z6560,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2965,Z7733,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4859 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),Z5996,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6777,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,(R u108 Z3088 108)⟩,⟨⟨(R Z988 u81 81),(R (R Z5204 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1821,Z6160,Z1821,Z1821⟩,⟨Z2649,Z7082,Z2649,Z2649⟩,Z3434⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3738,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5401 u20 20) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2067,Z6440,Z2067,Z2067⟩,⟨Z2844,Z7503,Z2844,Z2844⟩⟩,⟨⟨Z478,(R (R Z4782 u8 8) u72 72),Z478,Z478⟩,⟨Z1417,Z5713,Z1417,Z1417⟩,⟨(R u108 Z2282 108),Z6608,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2990,Z7771,Z2990,Z2990⟩⟩,⟨⟨Z714,(R (R Z4896 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1567 29),Z6036,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6839,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1117,Z5264,Z1117,Z1117⟩,⟨Z1851,Z6210,Z1851,Z1851⟩,⟨(R Z2679 u84 84),Z7148,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1149,(R (R Z5323 u20 20) u84 84),Z1149,Z1149⟩,⟨Z1931,Z6260,Z1931,Z1931⟩,⟨Z2756,Z7243,Z2756,Z2756⟩⟩,⟨⟨(R Z269 u8 8),Z3813,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1336,Z5454,Z1336,Z1336⟩,⟨Z2145,Z6488,Z2145,Z2145⟩,⟨Z2872,Z7589,Z2872,Z2872⟩⟩,⟨⟨Z525,(R (R Z4806 u8 8) u72 72),Z525,Z525⟩,⟨(R u29 Z1473 29),Z5786,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3029,Z7846,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5104,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1712,Z6086,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6871,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R (R Z5350 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1967,Z6362,Z1967,Z1967⟩,⟨Z2779,Z7281,Z2779,Z2779⟩⟩,⟨⟨(R u39 Z316 39),Z3874,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1359,Z5532,Z1359,Z1359⟩,⟨(R u108 Z2176 108),Z6528,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2927 113),Z7680,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,(R (R Z4835 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1497 93),Z5966,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6753,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3057 64)⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5162,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u39 Z1770 39),Z6132,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2612 113),Z6951,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5376 u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u39 Z1996 39),Z6412,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2817,Z7357,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4765 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5653,Z1396,Z1396⟩,⟨(R u108 Z2225 108),Z6572,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2970,Z7739,Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4865 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z6008,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6809,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u93 Z1077 93),Z5225,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z6178,Z1828,Z1828⟩,⟨(R Z2653 u20 20),Z7086,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3758,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1286 93),(R (R Z5406 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6452,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u64 Z2848 64),Z7522,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z504,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84),Z504,Z504⟩,⟨(R u12 Z1425 12),Z5734,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6616,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2995,Z7782,Z2995,Z2995⟩⟩,⟨⟨Z741,(R (R Z5057 u20 20) u84 84),Z741,Z741⟩,⟨(R u93 Z1581 93),Z6050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6844,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z1125,Z5271,Z1125,Z1125⟩,⟨(R u108 Z1855 108),Z6218,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2705 u61 61),Z7179,(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1135,Z5283,Z1135,Z1135⟩,⟨(R u108 Z1861 108),Z6228,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2720 113),Z7206,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1304 u81 81),(R (R Z5413 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨Z2853,Z7535,Z2853,Z2853⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1440,Z5748,Z1440,Z1440⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6654,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u63 Z3000 63),Z7803,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5075 u20 20) u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z6851,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,(R (R Z5331 u20 20) u84 84),Z1165,Z1165⟩,⟨Z1941,Z6274,Z1941,Z1941⟩,⟨Z2763,Z7253,Z2763,Z2763⟩⟩,⟨⟨Z290,Z3843,Z290,Z290⟩,⟨Z1346,Z5471,Z1346,Z1346⟩,⟨(R Z2157 u44 44),Z6502,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2882,Z7607,Z2882,Z2882⟩⟩,⟨⟨Z551,(R (R Z4816 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 Z1486 93),Z5869,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3045⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5121,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),Z6096,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2578 49),Z6887,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z1196,(R (R Z5359 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1973,Z6370,Z1973,Z1973⟩,⟨Z2784,Z7320,Z2784,Z2784⟩⟩,⟨⟨(R Z347 u72 72),Z3889,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1376,Z5540,Z1376,Z1376⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,⟨Z2942,Z7697,Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4842 u8 8) u72 72),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1503 29),Z5982,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),Z6759,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3067⟩,⟨⟨Z979,(R (R Z5194 u20 20) u84 84),Z979,Z979⟩,⟨(R (R Z1812 u97 97) u103 103),Z6146,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z7039,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z5383 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u39 Z2032 39),Z6426,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7372,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4771 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1409,Z5669,Z1409,Z1409⟩,⟨(R u108 Z2270 108),Z6586,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2979,Z7746,Z2979,Z2979⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4874 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1552,Z6018,Z1552,Z1552⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6821,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3158⟩,⟨⟨Z1101,Z5248,Z1101,Z1101⟩,⟨(R Z1842 u44 44),Z6192,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2665,Z7092,Z2665,Z2665⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,(R (R Z5313 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1867,Z6246,Z1867,Z1867⟩,⟨Z2736,Z7233,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,Z5424,Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z6474,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2857 64),Z7541,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5774,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2316 109),Z6662,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3011 63),Z7808,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z776,(R (R Z5081 u20 20) u84 84),Z776,Z776⟩,⟨(R u80 Z1638 80),Z6068,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1175,(R (R Z5338 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1951,Z6282,Z1951,Z1951⟩,⟨Z2771,Z7260,Z2771,Z2771⟩⟩,⟨⟨(R Z294 u72 72),Z3854,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1350,Z5504,Z1350,Z1350⟩,⟨(R Z2162 u44 44),Z6514,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2889,Z7644,Z2889,Z2889⟩⟩,⟨⟨Z557,(R (R Z4823 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1490 93),Z5942,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6704,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3049⟩,⟨⟨Z929,Z5131,Z929,Z929⟩,⟨Z1751,Z6116,Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z6906,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,(R (R Z5364 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u39 Z1978 39),Z6386,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u63 Z2789 63),Z7344,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4754 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1389,Z5601,Z1389,Z1389⟩,⟨(R (R Z2212 u44 44) u47 47),Z6554,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z2958,Z7706,Z2958,Z2958⟩⟩,⟨⟨Z618,(R (R Z4852 u8 8) u72 72),Z618,Z618⟩,⟨(R u29 Z1509 29),Z5990,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),Z6771,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3082⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5199 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6154,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2640,Z7056,Z2640,Z2640⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5387 u20 20) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2041,Z6434,Z2041,Z2041⟩,⟨Z2841,Z7492,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4775 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1413,Z5703,Z1413,Z1413⟩,⟨(R u108 Z2276 108),Z6594,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2987,Z7759,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4891 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),Z6030,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1112,Z5258,Z1112,Z1112⟩,⟨Z1848,Z6200,Z1848,Z1848⟩,⟨(R Z2676 u84 84),Z7133,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R (R Z5318 u20 20) u84 84),Z1146,Z1146⟩,⟨(R (R Z1920 u97 97) u103 103),Z6254,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2750,Z7239,Z2750,Z2750⟩⟩,⟨⟨Z256,Z3800,Z256,Z256⟩,⟨Z1327,Z5439,Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z6482,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2867,Z7552,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4802 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5781,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),Z6674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 Z3018 63),Z7835,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 Z819 80),Z5089,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1646 80),Z6080,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2554 113),Z6861,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1180,(R (R Z5345 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1962,Z6350,Z1962,Z1962⟩,⟨Z2775,Z7278,Z2775,Z2775⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨Z1356,Z5522,Z1356,Z1356⟩,⟨(R u108 Z2173 108),Z6522,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2893,Z7662,Z2893,Z2893⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4828 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z5960,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z6744,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3053 64)⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5150,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z6124,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2603 113),Z6914,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1210,(R (R Z5371 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u39 Z1987 39),Z6404,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7353,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4758 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z5618,Z1393,Z1393⟩,⟨(R u108 Z2222 108),Z6562,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2967,Z7735,Z2967,Z2967⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4861 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1529 93),Z5998,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6797,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5205 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z6162,Z1822,Z1822⟩,⟨(R Z2650 u20 20),Z7083,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3451⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3739,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1254,(R (R Z5403 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2068,Z6442,Z2068,Z2068⟩,⟨(R u64 Z2845 64),Z7504,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z491,(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84),Z491,Z491⟩,⟨(R u12 Z1419 12),Z5718,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2285 108),Z6610,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2991,Z7772,Z2991,Z2991⟩⟩,⟨⟨Z715,(R (R Z4898 u8 8) u72 72),Z715,Z715⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6038,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2522,Z6840,Z2522,Z2522⟩,Z3209⟩,⟨⟨Z1119,Z5265,Z1119,Z1119⟩,⟨(R u108 Z1852 108),Z6212,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2680 u84 84),Z7159,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,(R (R Z5325 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1935,Z6262,Z1935,Z1935⟩,⟨Z2757,Z7248,Z2757,Z2757⟩⟩,⟨⟨(R Z270 u8 8),Z3816,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1337,Z5460,Z1337,Z1337⟩,⟨Z2146,Z6494,Z2146,Z2146⟩,⟨Z2873,Z7592,Z2873,Z2873⟩⟩,⟨⟨Z528,(R (R Z4809 u8 8) u72 72),Z528,Z528⟩,⟨(R u29 Z1477 29),Z5812,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6681,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3033⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5105,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1723,Z6088,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6872,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R u64 Z3290 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,(R (R Z5352 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1968,Z6365,Z1968,Z1968⟩,⟨Z2780,Z7285,Z2780,Z2780⟩⟩,⟨⟨(R u39 Z320 39),Z3875,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1360,Z5533,Z1360,Z1360⟩,⟨(R u108 Z2177 108),Z6534,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2928 113),Z7688,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4836 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1498 93),Z5968,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6754,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 Z3059 64)⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z5163,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),Z6134,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2613 113),Z6996,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5377 u20 20) u84 84),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6414,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2820,Z7362,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4766 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5654,Z1400,Z1400⟩,⟨Z2231,Z6578,Z2231,Z2231⟩,⟨Z2972,Z7742,Z2972,Z2972⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4866 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z6010,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6810,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u93 Z1083 93),Z5228,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z6182,Z1830,Z1830⟩,⟨(R Z2654 u20 20),Z7087,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3458⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3759,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),(R (R Z5408 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6454,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u64 Z2849 64),Z7523,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z505,(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84),Z505,Z505⟩,⟨Z1426,Z5736,Z1426,Z1426⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6618,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2996,Z7783,Z2996,Z2996⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5062,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1582 93),Z6052,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z6845,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z1127,Z5273,Z1127,Z1127⟩,⟨Z1856,Z6220,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7180,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1137,Z5307,Z1137,Z1137⟩,⟨(R u108 Z1862 108),Z6238,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2726 113),Z7207,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R (R Z5415 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6464,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2854 64),Z7536,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z510,(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84),Z510,Z510⟩,⟨Z1443,Z5754,Z1443,Z1443⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 Z3005 63),Z7804,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5076 u20 20) u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u64 Z1624 64),Z6062,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2531 49),Z6852,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5334 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1943,Z6276,Z1943,Z1943⟩,⟨Z2764,Z7255,Z2764,Z2764⟩⟩,⟨⟨Z291,Z3847,Z291,Z291⟩,⟨Z1347,Z5476,Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z6504,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2885,Z7618,Z2885,Z2885⟩⟩,⟨⟨Z554,(R (R Z4817 u8 8) u72 72),Z554,Z554⟩,⟨(R u93 Z1487 93),Z5874,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3046 u127 127)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5123,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z6102,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2579 49),Z6901,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,(R (R Z5360 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1974,Z6372,Z1974,Z1974⟩,⟨Z2785,Z7323,Z2785,Z2785⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4751 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1380,Z5547,Z1380,Z1380⟩,⟨Z2205,Z6548,Z2205,Z2205⟩,⟨Z2946,Z7699,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4846 u8 8) u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1505 29),Z5984,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6766,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3070 64)⟩,⟨⟨Z980,(R (R Z5195 u20 20) u84 84),Z980,Z980⟩,⟨(R (R Z1813 u97 97) u103 103),Z6148,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2626,Z7047,Z2626,Z2626⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,(R (R Z5384 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u39 Z2033 39),Z6428,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7383,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z465,(R (R Z4772 u8 8) u72 72),Z465,Z465⟩,⟨Z1410,Z5674,Z1410,Z1410⟩,⟨(R u108 Z2271 108),Z6588,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2983,Z7754,Z2983,Z2983⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4886 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,Z6020,Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6829,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 Z3169 64)⟩,⟨⟨Z1107,Z5249,Z1107,Z1107⟩,⟨Z1845,Z6194,Z1845,Z1845⟩,⟨Z2666,Z7093,Z2666,Z2666⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,(R (R Z5314 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6248,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2742,Z7234,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z5433,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6476,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2858 64),Z7542,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4799 u8 8) u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R Z1462 u76 76),Z5777,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2317 109),Z6664,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 Z3012 63),Z7809,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z5085 u20 20) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1640 80),Z6070,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2551 113),Z6858,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1177,(R (R Z5341 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1956,Z6284,Z1956,Z1956⟩,⟨Z2772,Z7266,Z2772,Z2772⟩⟩,⟨⟨(R Z295 u72 72),Z3855,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1353,Z5506,Z1353,Z1353⟩,⟨(R u108 Z2164 108),Z6516,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2890 u128 128),Z7652,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z558,(R (R Z4824 u8 8) u72 72),Z558,Z558⟩,⟨(R u93 Z1491 93),Z5954,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6714,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3050 u127 127)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5141,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1759 u97 97),Z6118,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2590 49),Z6908,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1201,(R (R Z5368 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u39 Z1981 39),Z6390,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2791,Z7345,Z2791,Z2791⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4755 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,Z5608,Z1390,Z1390⟩,⟨(R u108 Z2217 108),Z6556,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2959,Z7710,Z2959,Z2959⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4855 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5992,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z6773,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u108 Z3086 108)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5201 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1818,Z6156,Z1818,Z1818⟩,⟨Z2642,Z7064,Z2642,Z2642⟩,Z3432⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,⟨(R Z1251 u72 72),(R (R Z5388 u20 20) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2042,Z6436,Z2042,Z2042⟩,⟨(R u64 Z2842 64),Z7493,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4777 u8 8) u72 72),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1414,Z5708,Z1414,Z1414⟩,⟨(R u108 Z2279 108),Z6596,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2988,Z7761,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4894 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),Z6032,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6834,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1114,Z5259,Z1114,Z1114⟩,⟨(R u108 Z1849 108),Z6202,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2677 u84 84),Z7139,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3547,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1147,(R (R Z5320 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1924,Z6256,Z1924,Z1924⟩,⟨Z2754,Z7240,Z2754,Z2754⟩⟩,⟨⟨Z267,Z3806,Z267,Z267⟩,⟨Z1330,Z5440,Z1330,Z1330⟩,⟨Z2136,Z6484,Z2136,Z2136⟩,⟨Z2869,Z7553,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4803 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5783,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3023,Z7840,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5093,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u80 Z1649 80),Z6082,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,(R (R Z5348 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1963,Z6354,Z1963,Z1963⟩,⟨Z2776,Z7279,Z2776,Z2776⟩⟩,⟨⟨(R Z299 u72 72),Z3866,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1357,Z5525,Z1357,Z1357⟩,⟨(R u108 Z2174 108),Z6524,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u49 Z2895 49),Z7663,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4831 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z5962,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6748,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3054⟩,⟨⟨(R Z934 u81 81),Z5153,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1763 u97 97),Z6126,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2604 113),Z6930,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1216,(R (R Z5373 u20 20) u84 84),Z1216,Z1216⟩,⟨(R u39 Z1989 39),Z6408,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2803 39),Z7354,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4759 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z5632,Z1394,Z1394⟩,⟨(R u108 Z2223 108),Z6564,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2968,Z7736,Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4863 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),Z6000,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6798,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3093⟩,⟨⟨(R u93 Z1070 93),(R (R Z5206 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z6164,Z1824,Z1824⟩,⟨(R Z2651 u20 20),Z7084,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3452⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3741,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z5404 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2070,Z6444,Z2070,Z2070⟩,⟨Z2846,Z7513,Z2846,Z2846⟩⟩,⟨⟨Z495,(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84),Z495,Z495⟩,⟨Z1420,Z5722,Z1420,Z1420⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6612,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2993,Z7773,Z2993,Z2993⟩⟩,⟨⟨Z722,(R (R Z4899 u8 8) u72 72),Z722,Z722⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6040,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2523 49),Z6842,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨Z1122,Z5266,Z1122,Z1122⟩,⟨(R u108 Z1853 108),Z6214,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2681,Z7165,Z2681,Z2681⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,(R (R Z5327 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1936,Z6264,Z1936,Z1936⟩,⟨Z2758,Z7249,Z2758,Z2758⟩⟩,⟨⟨(R Z273 u8 8),Z3823,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1341,Z5466,Z1341,Z1341⟩,⟨Z2153,Z6496,Z2153,Z2153⟩,⟨Z2876,Z7597,Z2876,Z2876⟩⟩,⟨⟨Z531,(R (R Z4810 u8 8) u72 72),Z531,Z531⟩,⟨(R (R u29 Z1483 29) u61 61),Z5847,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3034⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5115,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1730,Z6090,Z1730,Z1730⟩,⟨Z2575,Z6874,Z2575,Z2575⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5353 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1969,Z6366,Z1969,Z1969⟩,⟨Z2781,Z7311,Z2781,Z2781⟩⟩,⟨⟨(R Z321 u8 8),Z3880,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1368,Z5535,Z1368,Z1368⟩,⟨(R u108 Z2178 108),Z6536,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2933 113),Z7689,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4838 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1499 93),Z5974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6755,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3061⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5172,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1799,Z6136,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z7022,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5378 u20 20) u84 84),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6416,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7364,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5656,Z1406,Z1406⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨Z2973,Z7743,Z2973,Z2973⟩⟩,⟨⟨Z671,(R (R Z4869 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1534 93),Z6012,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6813,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z1091 u81 81),Z5236,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1831,Z6184,Z1831,Z1831⟩,⟨Z2659,Z7089,Z2659,Z2659⟩,Z3460⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3763,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),(R (R Z5409 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6456,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2850,Z7531,Z2850,Z2850⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1429 12),Z5739,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6620,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2997,Z7784,Z2997,Z2997⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5071,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1590 93),Z6054,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6846,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z1132,Z5275,Z1132,Z1132⟩,⟨(R u108 Z1858 108),Z6222,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2713 113),Z7183,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38619 ok38619)
