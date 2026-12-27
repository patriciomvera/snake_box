import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s35746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 8560172032700990390284) (lf 57349)) (node (lf 11745468587) (lf 1080987066810892384) (lf 130849266335792) (lf 11745468587)) (node (lf 48933166964745) (lf 123156980039726) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900154029) (lf 891797948437413910) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004101) (lf 864780749122306076) (lf 828743699055116308) (lf 13490004101)) (node (lf 12282405043) (lf 105563585773596) (lf 1062968266563715152) (lf 12282405043)) (node (lf 1513271052884082760) (lf 109963377180726) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1990771) (lf 134150821412912) (lf 1990771) (lf 1990771))) (node (node (lf 2080563219) (lf 963864884029186092) (lf 8781532967083465801750) (lf 2080563219)) (node (lf 1515577) (lf 7527091324072197799966) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 9298167929425630068808) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 7231763262812585050120) (lf 2056427) (lf 2056427))) (node (node (lf 12953313437) (lf 918841539252813888) (lf 8560262117887677497380) (lf 12953313437)) (node (lf 8523358271) (lf 8855301941074556616748) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 1071941932593037320) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 891787498379329544) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3195245) (lf 675618012652552206) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1144052856904466556) (lf 9002893914660080746552) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 100067638165556) (lf 119310502125705) (lf 119310502125705)) (node (lf 9298240007367613317292) (lf 1044925280483049499) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 1135014318951071772) (lf 972858889278717972) (lf 13758472325)) (node (lf 93091568025198314593222676) (lf 8855355975473992138780) (lf 9076897092324469669996) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 8855401025763917086774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 891820488761327684) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003734659206) (lf 13087653934) (lf 8781695096670051434518) (lf 819742003734659206)) (node (lf 499763) (lf 7896107270340352737310) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 9298239989218691383372) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443547838) (lf 6789077433839769534472) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 1144019866924638272) (lf 1062940778772693030) (lf 1351717)) (node (lf 17114325151) (lf 131952938975276) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 882790748511567884) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 8707908112678497615880) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 8560117990604973473806) (lf 13221568645)) (node (lf 26941189316623) (lf 7379472334386467536924) (lf 7969885260326791331908) (lf 26941189316623)) (node (lf 44535388872717) (lf 8265042163909842763828) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 1130511269750145062) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171595) (lf 900806791725080606) (lf 9002749780780306956310) (lf 1171595)) (node (lf 9002857885867424759956) (lf 9372026939125384740892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 112163071557696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 972886381565771846) (lf 17114783927) (lf 17114783927))) (node (node (lf 1261038683465875464) (lf 963869282075697204) (lf 972867685371478052) (lf 1261038683465875464)) (node (lf 1466539) (lf 8855401012569777553438) (lf 1466539) (lf 1466539)) (node (lf 15101321433) (lf 9298239994716249522262) (lf 15101321433) (lf 15101321433)) (node (lf 3195139) (lf 8707601867903835865096) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952352403462) (lf 963882476215304259) (lf 7969885243834116915238) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 98967723868206) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 137998239137806) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 6789077436038792790028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 7969669061156398088212) (lf 4765048839)) (node (lf 1071961176664260750) (lf 7084360458003596869660) (lf 9003056050843736145988) (lf 1071961176664260750)) (node (lf 13624729743) (lf 8855401024664405458996) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695761) (lf 101165472088112) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 1135014319085289502) (lf 1062931982679670806) (lf 12013707411)) (node (lf 101717107957927) (lf 7895990176750040891422) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 9371954901322555981888) (lf 1827037) (lf 1827037)) (node (lf 16577667257) (lf 135250333057104) (lf 16577667257) (lf 16577667257))) (node (node (lf 10478164998020038606860) (lf 13087719478) (lf 8560172045895129923620) (lf 10478164998020038606860)) (node (lf 8389107757) (lf 98967589650476) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 85221278351368) (lf 1925351) (lf 1925351)) (node (lf 3260687) (lf 1062924286098276360) (lf 3260687) (lf 3260687))) (node (node (lf 7046897703) (lf 16107724912) (lf 1071957873766367280) (lf 7046897703)) (node (lf 12027736542807803314182) (lf 8855301942174068244526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 828747553519894548) (lf 15906726059) (lf 15906726059)) (node (lf 3260743) (lf 7969741114352389636108) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286727) (lf 3375457) (lf 1044912086343876620) (lf 286727)) (node (lf 15772016811) (lf 1135030259721961539) (lf 1098997064119550000) (lf 15772016811)) (node (lf 44535120437257) (lf 8265105211006091182126) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091597) (lf 1044920335768289302) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 900827138327379996) (lf 1071938082557001748) (lf 11476770955)) (node (lf 16308953267) (lf 9298023790048298139676) (lf 1062977062656868432) (lf 16308953267)) (node (lf 16309215443) (lf 9371846809433940754486) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1130511270958104632) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 1080971124496269356) (lf 7969885235038023893014) (lf 3691241495)) (node (lf 4362543159) (lf 8855256897381701435422) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 9372081006510169096264) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 6051198663690790535176) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1581213) (lf 963875879145439267) (lf 9076770951952484466724) (lf 1581213)) (node (lf 4228243487) (lf 109962706092076) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 1107970729612066824) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 9002902895471056437256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 6789140487533087719438) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 6715326497336932417564) (lf 972878680488017976) (lf 103915460010125)) (node (lf 128106595131529) (lf 9371765743541136310324) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735787) (lf 1062939682415673380) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293049477) (lf 774708756708950046) (lf 8707836061681529323540) (lf 95118293049477)) (node (lf 134702322573461) (lf 123155772080156) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881991) (lf 9298167919530025418806) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 1130522266879852612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386419851398) (lf 1135002774548742190) (lf 6789149506826970382372) (lf 963870386419851398)) (node (lf 1007679) (lf 9371846796239801221150) (lf 1007679) (lf 1007679)) (node (lf 15101321375) (lf 131955757547606) (lf 15101321375) (lf 15101321375)) (node (lf 8523849825) (lf 7969669054559328321544) (lf 8523849825) (lf 8523849825))) (node (node (lf 88255274414894044026257412) (lf 918844288233209928) (lf 828753596270444582) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 8855401020266358947884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 85221547048972) (lf 7449927751) (lf 7449927751)) (node (lf 3424565) (lf 9076861008551869251592) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 8560172033800502018062) (lf 11074183301)) (node (lf 25841409253391) (lf 8855211860285916020764) (lf 9002902928456405270596) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 112162266251316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372026984762366017710) (lf 137999850012710) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302671) (lf 10603749406) (lf 7231871356900223533078) (lf 1302671)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 9298077853035035983936) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 1071965573368102982) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1261056277933621256) (lf 1080971125033140276) (lf 1098968476816900132) (lf 1261056277933621256)) (node (lf 2056363) (lf 9298167906335885885470) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 9372026976508780085344) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 7231871349203642138632) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981531652258) (lf 1135019267223158860) (lf 1107976775717748774) (lf 1035927981531652258)) (node (lf 11953940559313576148996) (lf 9371756733043346669614) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161865) (lf 137998239399950) (lf 7584161865) (lf 7584161865)) (node (lf 3473729) (lf 6789140486433576091660) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 711654507528044572) (lf 738671705970737172) (lf 13355786375)) (node (lf 62125695688749) (lf 8855247889082935050268) (lf 1044943972181082182) (lf 62125695688749)) (node (lf 130856783528134) (lf 9298167918430513791028) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722499121) (lf 108862053597232) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 7231952421693516349462) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9371729702649489375262) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 112163608428616) (lf 1810587) (lf 1810587)) (node (lf 15638143161) (lf 1130533264412213352) (lf 15638143161) (lf 15638143161))) (node (node (lf 8117414155484147122316) (lf 1008906378532118582) (lf 9076680879959936892964) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 7084369473998944649260) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 882790748243132424) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 828737103596027912) (lf 3424537) (lf 3424537))) (node (node (lf 7046832165) (lf 17046986878) (lf 972885277557686320) (lf 7046832165)) (node (lf 15503909063) (lf 109962840309806) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 85222083919892) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 882782497342357516) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 8560262104693537964044) (lf 1204357)) (node (lf 24741897609229) (lf 1144037463741677664) (lf 1108013059601662000) (lf 24741897609229)) (node (lf 57730333810761) (lf 9298167915131978907694) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127590573) (lf 90170355744804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 10469531676) (lf 9076626827968315326484) (lf 42334217805837)) (node (lf 64324987412517) (lf 7896107269240841109532) (lf 1071986461069115472) (lf 64324987412517)) (node (lf 1761367) (lf 9298077847537477845046) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 138001057972280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279781031942) (lf 1144021519279570988) (lf 9002902903167637831702) (lf 84023517546408279781031942)) (node (lf 4362543157) (lf 7527136360068471586846) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 138552156323916) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 7231790284410349322248) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123158188507292) (lf 1008911876090257472) (lf 9076861023945032040484) (lf 123158188507292)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 698140415009931276) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 1062924286098538504) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 7969732108252646506510) (lf 1409392645)) (node (lf 1062952877763674276) (lf 86871887822876) (lf 1098979471933440056) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 7896071253637961613364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194343) (lf 1107975678689460260) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 810734798842003486) (lf 738672805482364950) (lf 1171471)) (node (lf 101716973625493) (lf 8265105201110486532124) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 9372080996614564446262) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390102) (lf 1130533261996294212) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5972877333) (lf 864790088797028387) (lf 7969741127546529169444) (lf 5972877333)) (node (lf 1548467) (lf 9298077834343338311710) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 138553498501216) (lf 2089183) (lf 2089183)) (node (lf 8523620417) (lf 6125057697579801018376) (lf 8523620417) (lf 8523620417))) (node (node (lf 810742502000967812) (lf 1080973874818842696) (lf 7305793449980110340134) (lf 810742502000967812)) (node (lf 565315) (lf 9298167914032467279916) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1062934733606715404) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 6051198665889813790732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 972855590743834638) (lf 1006706695)) (node (lf 91277957943850287122169894) (lf 7379481341585722294300) (lf 1062957271447371844) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 9298077846437966217268) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 1130531060959739942) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9597722761) (lf 963877533244899358) (lf 8781397859094644441110) (lf 9597722761)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 131954281152576) (lf 15101272279) (lf 15101272279)) (node (lf 140204310323383) (lf 118757658394704) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302683) (lf 1144013269854871604) (lf 828752496758816804) (lf 1302683)) (node (lf 4362575925) (lf 9372080983420424912926) (lf 4362575925) (lf 4362575925)) (node (lf 942187) (lf 698136016694919176) (lf 942187) (lf 942187)) (node (lf 3514795) (lf 8560036922513145774088) (lf 3514795) (lf 3514795))) (node (node (lf 3288653861) (lf 14362632278) (lf 8707908129171172032550) (lf 3288653861)) (node (lf 918844288368394372) (lf 8264961095818015064110) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257865) (lf 1130534357884059662) (lf 15638257865) (lf 15638257865)) (node (lf 3178821) (lf 7969732107153134878732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 738671708118220820) (lf 11208417415)) (node (lf 4362477613) (lf 7379517370382741323804) (lf 8560262136579375169606) (lf 4362477613)) (node (lf 130856783495310) (lf 9372080995515052818484) (lf 130856783495310) (lf 130856783495310)) (node (lf 7583965233) (lf 118757658394672) (lf 7583965233) (lf 7583965233))) (node (node (lf 99516339626131) (lf 878307491996762156) (lf 8560117995003019984918) (lf 99516339626131)) (node (lf 105015642742935) (lf 98966650126366) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 117661166649416) (lf 1826971) (lf 1826971)) (node (lf 1108019664322756792) (lf 1108013062084804712) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10551960982613777399822) (lf 1135007172595253302) (lf 8707755005684329529380) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 8264961094718503436332) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 85221278613512) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 7305793433487435923464) (lf 3440925) (lf 3440925))) (node (node (lf 3825606665) (lf 1008923977362178134) (lf 108857020432432) (lf 3825606665)) (node (lf 44535120453701) (lf 9371846805035894243374) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722466349) (lf 1071941933398343700) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 1044912086343614476) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 6051198666989325418510) (lf 1204359)) (node (lf 59926403915789) (lf 1144046257687216240) (lf 882806687403638840) (lf 59926403915789)) (node (lf 119310502125765) (lf 9372080992216517935150) (lf 119310502125765) (lf 119310502125765)) (node (lf 9298240007368016167084) (lf 1130511269615927332) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988683) (lf 1008892084880957468) (lf 8560172037099036901396) (lf 11610988683)) (node (lf 64324987297813) (lf 9371846795140289593372) (lf 9076861052532334362712) (lf 64324987297813)) (node (lf 65427317907527) (lf 131953610063926) (lf 65427317907527) (lf 65427317907527)) (node (lf 1675403390463279156) (lf 1062950677531951160) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 100615985488007) (lf 864786796906020910) (lf 1062931982679932950) (lf 100615985488007)) (node (lf 12416639157) (lf 8855301933377975222302) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 9371909871923351961676) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 8559955857719852957704) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 891803990382477350) (lf 1351843)) (node (lf 12819292319) (lf 8855355984270085161004) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 1130494775330652172) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 8560262102494514708488) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 747675608838094862) (lf 4630814725)) (node (lf 1062952877763625100) (lf 9297870667660967264284) (lf 9076770962947600744504) (lf 1062952877763625100)) (node (lf 1925323) (lf 9371810779537410097204) (lf 1925323) (lf 1925323)) (node (lf 16175194287) (lf 137999849750566) (lf 16175194287) (lf 16175194287))) (node (node (lf 1215997189164187654) (lf 878301993499017246) (lf 738672807629848598) (lf 1215997189164187654)) (node (lf 134702859460757) (lf 8855446047466539712540) (lf 134702859460757) (lf 134702859460757)) (node (lf 8191327264458147414166) (lf 8265042170506912530496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1107993270875504708) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825377289) (lf 918833290969448500) (lf 828752495148138532) (lf 3825377289)) (node (lf 1564851) (lf 131951999451166) (lf 1564851) (lf 1564851)) (node (lf 6510338129) (lf 139654889193596) (lf 6510338129) (lf 6510338129)) (node (lf 7584096321) (lf 7305649318299359805448) (lf 7584096321) (lf 7584096321))) (node (node (lf 8412526040113556504708) (lf 13690830883) (lf 8707745999584586399782) (lf 8412526040113556504708)) (node (lf 1614019) (lf 9372080991117006307372) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 738675560569667598) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 8559955859918876213260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 6051207677487115059220) (lf 1543626759)) (node (lf 131403384938639) (lf 8855220867485170778140) (lf 8560262135479863541828) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 131953475846196) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211025) (lf 1130534359494672422) (lf 7584211025) (lf 7584211025))) (node (node (lf 9530605704) (lf 1080950779504255006) (lf 891795194289455126) (lf 9530605704)) (node (lf 93696104730989123407855638) (lf 6715398556030482104350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 9298122889031309770816) (lf 1007709) (lf 1007709)) (node (lf 16577896665) (lf 129752774836304) (lf 16577896665) (lf 16577896665))) (node (node (lf 33537050976269) (lf 900827140072210486) (lf 8781478931584518651940) (lf 33537050976269)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 738675560167014408) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 891787497708060680) (lf 3244301) (lf 3244301))) (node (node (lf 3825606695) (lf 15033172035) (lf 101160438923312) (lf 3825606695)) (node (lf 1630279) (lf 7527136368864564609070) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 747682760227078164) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293509) (lf 9076536751577721241612) (lf 3293509) (lf 3293509)))) (node (node (node (lf 73735) (lf 810733699330375708) (lf 6789149498030877360148) (lf 73735)) (node (lf 11216124835161333678124) (lf 9297978754052024352796) (lf 9003056051943247773766) (lf 11216124835161333678124)) (node (lf 62128917192781) (lf 8265006136212335362102) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 129752774836272) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 98966516703378) (lf 918841537910636588) (lf 882787995705966614) (lf 98966516703378)) (node (lf 9076653869361651925142) (lf 9297969747952281223198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 139651399532616) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 1130538762238869612) (lf 1040507) (lf 1040507))) (node (node (lf 14966579351) (lf 1144021519950659638) (lf 1044925280483409956) (lf 14966579351)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1044920334828765192) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 8707745983091911983112) (lf 3359007) (lf 3359007))) (node (node (lf 10920940896786177097736) (lf 1135024762163740739) (lf 1098987168514752560) (lf 10920940896786177097736)) (node (lf 48933703852103) (lf 8855355985369596788782) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057873101) (lf 85222217875478) (lf 132507057873101) (lf 132507057873101)) (node (lf 3539287) (lf 828739302619283468) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 8560181039900245147660) (lf 90117)) (node (lf 11611234443) (lf 1080987063388209219) (lf 134148203872304) (lf 11611234443)) (node (lf 57729259986953) (lf 131953073193006) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091621) (lf 85222218137622) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109960357789828) (lf 864776894858919964) (lf 882786895388868628) (lf 109960357789828)) (node (lf 12148170899) (lf 7896071240443822080028) (lf 1071975465952673872) (lf 12148170899)) (node (lf 1513271053890756680) (lf 7896107283534492270646) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7986913395) (lf 135250333057072) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691175955) (lf 963877534184423468) (lf 9002893895968383074326) (lf 3691175955)) (node (lf 35737953558581) (lf 100066161770526) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 9371954905720602493000) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 7969633025762309292040) (lf 2072701) (lf 2072701))) (node (node (lf 15100797085) (lf 12886237248) (lf 8707836070477622345764) (lf 15100797085)) (node (lf 4228309039) (lf 9298023798844391161900) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 1130534357481406472) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 7969885227341442498568) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3244397) (lf 8781325797102559870990) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 6346391615862070296604) (lf 891813886658396216) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 8264961099116549947444) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1044925283906158628) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 1144003926019784732) (lf 1044916484390387732) (lf 11611119757)) (node (lf 101716973740197) (lf 9298077833243826683932) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 9298122883533751631926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549861) (lf 1130512371275055172) (lf 16980549861) (lf 16980549861))) (node (node (lf 963857191810515078) (lf 963865983540813870) (lf 9076843001849941131286) (lf 963857191810515078)) (node (lf 499755) (lf 8265042151815214858270) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 9372026965513663807564) (lf 15101321431) (lf 15101321431)) (node (lf 1148555359906676926) (lf 7231799291609604079624) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3557138469) (lf 1144021520621748288) (lf 1098969576328527910) (lf 3557138469)) (node (lf 9371810785588483047582) (lf 138550008840236) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274567) (lf 1130511268005314572) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 8781695088973470040072) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3277175) (lf 7305793436785970806798) (lf 10000375941)) (node (lf 61026184060967) (lf 7527046286976412385308) (lf 8560181070686570725444) (lf 61026184060967)) (node (lf 59928820162573) (lf 8855337974269622157364) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 891803996086911014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222791) (lf 900827138461597726) (lf 9076536757075279380502) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 9372080982320913285148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 7896125303430559924288) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1044943975603830854) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261056275651919880) (lf 1008905283517022260) (lf 1044925280483147812) (lf 1261056275651919880)) (node (lf 1466523) (lf 9298122870339612098590) (lf 1466523) (lf 1466523)) (node (lf 15101305049) (lf 9372026971011221946454) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 9002749773083725561864) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 1008918479804039244) (lf 972868784883367974) (lf 100617059360903)) (node (lf 11953940561512800755778) (lf 8264952088618760306734) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15503777959) (lf 828747553117241358) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 8559964867118130970636) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 8559964871516177481748) (lf 9597689991)) (node (lf 1071961176664227982) (lf 7379508363183486566428) (lf 9076843027138708570180) (lf 1071961176664227982)) (node (lf 14966907023) (lf 9298122882434240004148) (lf 14966907023) (lf 14966907023)) (node (lf 62129722695729) (lf 138001057775664) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 1144003926154002462) (lf 1071939182068629526) (lf 14161191059)) (node (lf 101717107957911) (lf 8264925058224903012382) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810643) (lf 9298239982621621616704) (lf 1810643) (lf 1810643)) (node (lf 16443580633) (lf 138005219033168) (lf 16443580633) (lf 16443580633))) (node (node (lf 10537312397) (lf 963877534855512118) (lf 8707745998485074772004) (lf 10537312397)) (node (lf 8389107741) (lf 8264952087519248678956) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 137997836484616) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 1098953083654111240) (lf 3293455) (lf 3293455))) (node (node (lf 7046750217) (lf 16912769148) (lf 1107986671322202160) (lf 7046750217)) (node (lf 98531217821732469624815622) (lf 9298023799943902789678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 828743703551475732) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 8560036924712169029644) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 1062926485121794060) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 1135030264486920288) (lf 1108004263508508720) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 9298122879135705120814) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091565) (lf 1071941933532561430) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7453250302387237781643) (lf 918820090991370268) (lf 828743700665794580) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 9371810766343270563868) (lf 1071984262045827152) (lf 16308920467)) (node (lf 14430134419) (lf 112162400469046) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 891813891691561016) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725143) (lf 1135001675037114412) (lf 8560181045397803286550) (lf 5838725143)) (node (lf 4362543159) (lf 9297978755151535980574) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 117661435084876) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 6124985639985762959368) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843357) (lf 963875879145463872) (lf 8707908128071660404772) (lf 1843357)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 1130538755527983112) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 9076689871766028861448) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3244399) (lf 7231862345302922264590) (lf 1089541)) (node (lf 130304812884133) (lf 7084261378811794538524) (lf 1044936275599687736) (lf 130304812884133)) (node (lf 128107668906121) (lf 7379562419573154644020) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194347) (lf 1130533259848810532) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093893) (lf 774706001822973982) (lf 8707908119275567382548) (lf 112710479093893)) (node (lf 103916265447589) (lf 131951865233436) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 9371954895824997842998) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 1044942876092203076) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551422750854) (lf 1144009973803499566) (lf 7231871364596804927524) (lf 7896026205551422750854)) (node (lf 417835) (lf 112160789856286) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 138552827412566) (lf 1827031) (lf 1827031)) (node (lf 8523849793) (lf 8559964864919107715080) (lf 8523849793) (lf 8523849793))) (node (node (lf 99517413499013) (lf 13422362691) (lf 7969822193439333613606) (lf 99517413499013)) (node (lf 12953575609) (lf 9298122878036193493036) (lf 12953575609) (lf 12953575609)) (node (lf 7986798663) (lf 137998105182220) (lf 7986798663) (lf 7986798663)) (node (lf 3506485) (lf 6051171644292049518604) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 891790796914212878) (lf 13221666949)) (node (lf 61026049810471) (lf 9297933718055750565916) (lf 9076689904751377694788) (lf 61026049810471)) (node (lf 130305886871749) (lf 7896125296833490157620) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 972868789379727398) (lf 1974385) (lf 1974385))) (node (node (lf 1433743) (lf 13087522846) (lf 747680006884605974) (lf 1433743)) (node (lf 31339772796967) (lf 7379472335485979164702) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 9371864829330008408128) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 1130534361642156102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 237595) (lf 1135006073083625524) (lf 1107975676205858852) (lf 237595)) (node (lf 2056347) (lf 9371954882630858309662) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 9372081019704308629600) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 7305658325498614562824) (lf 3326211) (lf 3326211))) (node (node (lf 1035923583015338118) (lf 1135019269370642508) (lf 8560262118987189125158) (lf 1035923583015338118)) (node (lf 11953940561512599404548) (lf 7084369475098456277038) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960349040712) (lf 1130531059349127182) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506497) (lf 7231862344203410636812) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 878288799225069596) (lf 6789140490831622602772) (lf 10134610055)) (node (lf 4362477615) (lf 9297969746852769595420) (lf 1062958370958999622) (lf 4362477615)) (node (lf 122059348295822) (lf 9371954894725486215220) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584161873) (lf 138001997414448) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220629) (lf 810742501865848876) (lf 7305739397988488773654) (lf 1220629)) (node (lf 135802102669479) (lf 7084360459103108497438) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 8265060189303468556360) (lf 1827027) (lf 1827027)) (node (lf 135256306680024) (lf 1071984265065775208) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 891802891542118436) (lf 1302559)) (node (lf 16980123837) (lf 7379517379178834346028) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1130511267736879112) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 7969822176946659196936) (lf 3490073) (lf 3490073))) (node (node (lf 3825508361) (lf 17046683715) (lf 1044942872669356080) (lf 3825508361)) (node (lf 14430036103) (lf 8265042160611307880494) (lf 14430036103) (lf 14430036103)) (node (lf 68726792478797) (lf 137998642053140) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178833) (lf 891789696731316236) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 8707836057283482812428) (lf 1335429)) (node (lf 26941055082509) (lf 1135039058432458864) (lf 1071986461069115440) (lf 26941055082509)) (node (lf 48933703852041) (lf 9371954891426951331886) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307497500845) (lf 137999715532836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887797112474035109892) (lf 13087506460) (lf 7305793440084505690132) (lf 9887797112474035109892)) (node (lf 31339638464533) (lf 8265042150715703230492) (lf 1108015258624950352) (lf 31339638464533)) (node (lf 65426915254343) (lf 9371864823832450269238) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 972878684984377400) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 810743601377476654) (lf 9076689879462610255894) (lf 100615985488019)) (node (lf 466997) (lf 105563719991326) (lf 466997) (lf 466997)) (node (lf 14832738461) (lf 139651667968076) (lf 14832738461) (lf 14832738461)) (node (lf 9335178535360133824700) (lf 7305577260705321746440) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 1080969474624847936) (lf 9076870031144286797860) (lf 303139)) (node (lf 12953575583) (lf 112161729380396) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 738675560435449868) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 1071931485487497224) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 8560027918612425900046) (lf 2483134469)) (node (lf 1062944631225090188) (lf 7895918118056491204636) (lf 8560262128882793775160) (lf 1062944631225090188)) (node (lf 1044953874296258696) (lf 8265006135112823734324) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507192058031) (lf 1130538757407031332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603750411) (lf 878300893987373086) (lf 6789140491931134230550) (lf 25840603750411)) (node (lf 134702591025317) (lf 8855401011470265925660) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 7527172407557188288576) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386390070) (lf 1071964473856475204) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3825393673) (lf 864790095440904244) (lf 8560036937906308562980) (lf 3825393673)) (node (lf 1548459) (lf 9371864810638310735902) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 139653010145376) (lf 1826975) (lf 1826975)) (node (lf 8389533793) (lf 738665108900970504) (lf 8389533793) (lf 8389533793))) (node (node (lf 1026919682631049378) (lf 1135017070347386952) (lf 882796791798988838) (lf 1026919682631049378)) (node (lf 581699) (lf 9371954890327439704108) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1130533258238197772) (lf 16577798375) (lf 16577798375)) (node (lf 3473719) (lf 6124985642184786214924) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1044913185855504398) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 7527055294175667142684) (lf 1071964470836330564) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 9371864822732938641460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211049) (lf 1062940781927301158) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171597) (lf 1008895937332641822) (lf 9076545764274534137878) (lf 1171597)) (node (lf 65424633159703) (lf 8855211861385427648542) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 138551351017536) (lf 14564384969) (lf 14564384969)) (node (lf 140204310192311) (lf 138003205521488) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 864791194952532022) (lf 7969822192339821985828) (lf 1269907)) (node (lf 4362575917) (lf 6715398563727063498796) (lf 4362575917) (lf 4362575917)) (node (lf 942115) (lf 698139315229851656) (lf 942115) (lf 942115)) (node (lf 3547567) (lf 8707610875103090622472) (lf 3547567) (lf 3547567))) (node (node (lf 3825524773) (lf 14362001475) (lf 9076861025044543668262) (lf 3825524773)) (node (lf 8412634141899923931268) (lf 8855256906177794457646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145189) (lf 698140415546802196) (lf 16175145189) (lf 16175145189)) (node (lf 3195205) (lf 8560027917512914272268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 783712101566103580) (lf 7969732111551181389844) (lf 13355901063)) (node (lf 7583703085) (lf 7527091322972686172188) (lf 8707836089169320017990) (lf 7583703085)) (node (lf 1071978770662473870) (lf 7527136373262611120182) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107241) (lf 138003205521456) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 900814494413422636) (lf 8707691947592964833302) (lf 99516339626117)) (node (lf 135801968320663) (lf 7896017198347805163550) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 123158724870216) (lf 1728715) (lf 1728715)) (node (lf 135255501242552) (lf 1130538761970434152) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 86441664369572064459407374) (lf 1135007169977540662) (lf 9002902910864219226148) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 8855256905078282829868) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 137997836746760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 882780299124572168) (lf 3473693) (lf 3473693))) (node (node (lf 7046897713) (lf 1080981565829988419) (lf 972886377069330480) (lf 7046897713)) (node (lf 48933166964805) (lf 112161863598126) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 738675561106538518) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408215) (lf 1062926485121531916) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 6789068429939049660430) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 1144046259834699888) (lf 7969876246530466807864) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 7084369478396991160372) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855504637150434525356) (lf 891802896575283236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 1080949679992627228) (lf 8707745989688981749780) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 112160655638556) (lf 8781713156148537688168) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 138550679928886) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675407238955302964) (lf 1071957876786708536) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 118208171532423) (lf 864786790463569966) (lf 1071939182068891670) (lf 118208171532423)) (node (lf 12953526455) (lf 9298023791147809767454) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 8855446073854818779212) (lf 6510338079) (lf 6510338079)) (node (lf 140204310388927) (lf 8707529810309797806088) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368227) (lf 1135012667535679552) (lf 91264834207782) (lf 1368227)) (node (lf 17114325175) (lf 9371864818334892130348) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041038983332) (lf 85221546786828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359023) (lf 8707836055084459556872) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3162487) (lf 828740400520232974) (lf 9463472261)) (node (lf 1433647) (lf 9371657643955939688476) (lf 8781695115361749106744) (lf 1433647)) (node (lf 1663115) (lf 7527172400960118521908) (lf 1663115) (lf 1663115)) (node (lf 17114718443) (lf 828753601303609382) (lf 17114718443) (lf 17114718443))) (node (node (lf 1215997190170861578) (lf 864780749256523806) (lf 7969732112650693017622) (lf 1215997190170861578)) (node (lf 134702322458773) (lf 9298167905236374257692) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 8855337980866691924032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1130538759554515012) (lf 16577880247) (lf 16577880247))) (node (node (lf 5972860937) (lf 12080930868) (lf 882795691481890852) (lf 5972860937)) (node (lf 1564843) (lf 138549069316126) (lf 1564843) (lf 1564843)) (node (lf 6510321753) (lf 8855446079352376918102) (lf 6510321753) (lf 6510321753)) (node (lf 1729451533659799616) (lf 738665111048454152) (lf 1729451533659799616) (lf 1729451533659799616))) (node (node (lf 1368103) (lf 13691543628) (lf 9002893904764476096550) (lf 1368103)) (node (lf 1630403) (lf 7084360467899201519662) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1130493675953225742) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 6051207673089068548108) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 6789077440436839301140) (lf 2617368583)) (node (lf 855780147877691534) (lf 9297942725255005323292) (lf 8707836088069808390212) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 138550545711156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 1130537658029604902) (lf 7584210993) (lf 7584210993))) (node (node (lf 1204243) (lf 1080971123556745246) (lf 82468741185558) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 7084333437505344225310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007711) (lf 9371909865326282195008) (lf 1007711) (lf 1007711)) (node (lf 16577896633) (lf 138004547862608) (lf 16577896633) (lf 16577896633))) (node (node (lf 10478020865789331144716) (lf 918834384642531382) (lf 7305793448880598712356) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 9297942734051098345516) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 1130493675550572552) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 74772159791112) (lf 3162383) (lf 3162383))) (node (node (lf 3288653833) (lf 15033983072) (lf 972878680487821360) (lf 3288653833)) (node (lf 47833655336967) (lf 105564793733166) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449976939) (lf 1130494775867523092) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 747674507178983436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73733) (lf 819744752848519196) (lf 7231871355800711905300) (lf 73733)) (node (lf 1466419) (lf 9371765730346996776988) (lf 9076843028238220197958) (lf 1466419)) (node (lf 62128917192777) (lf 8855301946572114755638) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175186156) (lf 138004547862576) (lf 16175186156) (lf 16175186156))) (node (node (lf 98966046916740) (lf 11544059948) (lf 7969876227838769135638) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 9371756724247253647390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 8265105225299742343240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 630578717843881992) (lf 2072827) (lf 2072827))) (node (node (lf 12819095695) (lf 900827140743299136) (lf 1071946878650286116) (lf 12819095695)) (node (lf 4362592311) (lf 105564659515436) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1130531058946473992) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 8781532959386884407304) (lf 3408159) (lf 3408159))) (node (node (lf 10920940896786848202760) (lf 1135024766928781398) (lf 118753162035248) (lf 10920940896786848202760)) (node (lf 57729796874311) (lf 9298077843139431333934) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873069) (lf 828747553654112278) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178841) (lf 8560117989505461846028) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 8707754992490189996044) (lf 286725)) (node (lf 15772000427) (lf 1080987068958376032) (lf 1044953867785797680) (lf 15772000427)) (node (lf 48933703852101) (lf 138550143057966) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057823949) (lf 137998776270870) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1138699) (lf 878307490923020316) (lf 81369229557780) (lf 1138699)) (node (lf 16308936883) (lf 8265006121918684200988) (lf 1098997064119550032) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 8855337975369133785142) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 138005219033136) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 1008900885470511148) (lf 9076680872263355498518) (lf 5838659603)) (node (lf 3825655861) (lf 7896026205547059920926) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 9298239987019668127816) (lf 8389369933) (lf 8389369933)) (node (lf 8389566573) (lf 8559928836122088685576) (lf 8389566573) (lf 8389566573))) (node (node (lf 1581215) (lf 12885450816) (lf 8781623046772594769956) (lf 1581215)) (node (lf 4228309023) (lf 9371810775139363586092) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 1098963530357309448) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 8560181037701221892104) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3309933) (lf 6125057700878335901710) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 6420178592157042720796) (lf 7969885253729721565240) (lf 90673421238059478307602444)) (node (lf 128107668906181) (lf 8855256909476329340980) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574767) (lf 1044925281758674980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758603405) (lf 1144000075715338268) (lf 1062930883168305172) (lf 13758603405)) (node (lf 101716973740181) (lf 9371864809538799108124) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 9371909859828724056118) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 107762542051396) (lf 16980549813) (lf 16980549813))) (node (node (lf 963870386419851410) (lf 1008901984982138926) (lf 9076861016248450646038) (lf 963870386419851410)) (node (lf 516147) (lf 8855337962174994251806) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 9372081008709192351820) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 7305586267904576503816) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3020201989) (lf 918844280247222307) (lf 1107976775717486630) (lf 3020201989)) (node (lf 1581121) (lf 139649520484396) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 891797947766325260) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 9003056017858387312648) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3309943) (lf 882783597659455502) (lf 11074117765)) (node (lf 34637904994319) (lf 94568469331996) (lf 8707755023276515573828) (lf 34637904994319)) (node (lf 59928551661581) (lf 9298059832039456702516) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 1130512369261789222) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171591) (lf 918821190502998046) (lf 747680004737122326) (lf 1171591)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 8265060184905422045248) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 1130531063107223622) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261056277933637652) (lf 1008913530995081268) (lf 1062939679261065252) (lf 1261056277933637652)) (node (lf 2056371) (lf 9371909846634584522782) (lf 2056371) (lf 2056371)) (node (lf 123709958095064) (lf 9372081014206750490710) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227907) (lf 747672308155727880) (lf 3227907) (lf 3227907))) (node (node (lf 127005875364007) (lf 1080976071694614604) (lf 1044926379995037734) (lf 127005875364007)) (node (lf 11953832472922519257092) (lf 8855247898978539700270) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266164902) (lf 882790748645785614) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 6125057699778824273932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3244417) (lf 8707538824106122330132) (lf 10134560903)) (node (lf 3288719405) (lf 98966515908636) (lf 9076861041537218084932) (lf 3288719405)) (node (lf 16040648847) (lf 9371909858729212428340) (lf 16040648847) (lf 16040648847)) (node (lf 7584194641) (lf 107762541953072) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 1144001175226966046) (lf 1098960780235505686) (lf 12013723795)) (node (lf 105015777091751) (lf 8855220868584682405918) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 9372026958916594040896) (lf 1810635) (lf 1810635)) (node (lf 16443580601) (lf 1062968269717995608) (lf 16443580601) (lf 16443580601))) (node (node (lf 12684861589) (lf 1008906378532012067) (lf 8781532974780047196196) (lf 12684861589)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 828747552714588168) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 7231952413996934955016) (lf 3326223) (lf 3326223))) (node (node (lf 3825606693) (lf 16912449603) (lf 891820483057057840) (lf 3825606693)) (node (lf 12027736550504384708614) (lf 9371810776238875213870) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1130504671472320532) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 9076545758776975998988) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1071933684510752780) (lf 1106053)) (node (lf 1417261) (lf 1144037461594194016) (lf 1062977062656868400) (lf 1417261)) (node (lf 48933166948361) (lf 9371909855430677545006) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057627309) (lf 747687708499165220) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 918841536836894748) (lf 7969822183543728963604) (lf 1155085)) (node (lf 8929043885775664726162) (lf 7527172387765978988572) (lf 1099005860212703312) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 7896125297933001785398) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 1130512370469748792) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 1135014320024813612) (lf 8707754997987748134934) (lf 5838921751)) (node (lf 466999) (lf 9371765731446508404766) (lf 466999) (lf 466999)) (node (lf 16980386013) (lf 123158993305676) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 666607514862911496) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15101075613) (lf 963877535526600768) (lf 8781695104366632828964) (lf 15101075613)) (node (lf 8523341855) (lf 8855337969871575646252) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 1130481581190922252) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 972852292208951304) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7305649321597894688782) (lf 872488965)) (node (lf 130303739076749) (lf 7379409283991684235292) (lf 1062950674377605176) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 7527136372163099492404) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507192090799) (lf 1071946881670430756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552835717) (lf 783715955963707422) (lf 9076861015148939018260) (lf 112711552835717)) (node (lf 103916265447573) (lf 138548935098396) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 9298239977124063477814) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1130531062973005892) (lf 2023543) (lf 2023543))) (node (node (lf 1543675913) (lf 819754099167117364) (lf 7305658340891777351716) (lf 1543675913)) (node (lf 94905178124558540946620442) (lf 7896125284738862252062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 139652339056726) (lf 17114587351) (lf 17114587351)) (node (lf 8523751521) (lf 8707538817509052563464) (lf 8523751521) (lf 8523751521))) (node (node (lf 125906229502117) (lf 13423370312) (lf 8560118003799113007142) (lf 125906229502117)) (node (lf 12953559225) (lf 9371909854331165917228) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 1044920335097200652) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 7969633027961332547596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 7969885230639977381902) (lf 13221798021)) (node (lf 61026049777679) (lf 9371720694350722990108) (lf 972885277557784644) (lf 61026049777679)) (node (lf 112713566560397) (lf 8265060178308352278580) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 1130522264866586662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 963859941058854942) (lf 7969741119849947774998) (lf 11745222795)) (node (lf 31339772698647) (lf 94568603549726) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346977352) (lf 117660629778496) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 135805995245751) (lf 1130537660177088582) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 253979) (lf 1135014320561684532) (lf 7231952429390097743908) (lf 253979)) (node (lf 9224227824150015983770) (lf 9298239963929923944478) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 9372081028500401651824) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 747672310303211528) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 1144026466477916236) (lf 8707836071577133973542) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 7379517380278345973806) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175145191) (lf 1062934733740933134) (lf 16175145191) (lf 16175145191)) (node (lf 3522881) (lf 7305649320498383061004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 7231862348601457147924) (lf 11208351879)) (node (lf 7583703087) (lf 9371756723147742019612) (lf 1098987168514834502) (lf 7583703087)) (node (lf 130855441318030) (lf 9298239976024551850036) (lf 130855441318030) (lf 130855441318030)) (node (lf 7584161841) (lf 10402529328) (lf 7584161841) (lf 7584161841))) (node (node (lf 1946329107) (lf 864785697394393132) (lf 828744800177422358) (lf 1946329107)) (node (lf 135802102669463) (lf 7379508364282998194206) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 8855355999663247949896) (lf 1827019) (lf 1827019)) (node (lf 135256306679992) (lf 1130534363923857512) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10551816850382935736334) (lf 1080963973643788342) (lf 7969885242734605287460) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 891797947497889800) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 8560117987306438590472) (lf 3375389) (lf 3375389))) (node (node (lf 7046897701) (lf 17047249022) (lf 1062957271447273520) (lf 7046897701)) (node (lf 8486466154191170060422) (lf 8855337970971087274030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930637) (lf 1044920335634071572) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211601) (lf 76971183046668) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 9076842996352382992396) (lf 1597573)) (node (lf 59926672416805) (lf 1135039055815114819) (lf 1108015258624950320) (lf 59926672416805)) (node (lf 57729796874249) (lf 9298239972726016966702) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 828752501791981604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121270128132100) (lf 963856087936163868) (lf 882786896194338836) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 8855337961075482624028) (lf 8707908156658962727000) (lf 64325255864357)) (node (lf 48934106488855) (lf 117659958689846) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955417700) (lf 1044936279022436408) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 118208171532435) (lf 819750800632234030) (lf 972859988790345750) (lf 118208171532435)) (node (lf 532537) (lf 7896071241543333707806) (lf 532537) (lf 532537)) (node (lf 16980353181) (lf 8855401037858544992332) (lf 16980353181) (lf 16980353181)) (node (lf 2089087) (lf 666607517010395144) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 1080969471201927232) (lf 828753594659766310) (lf 319523)) (node (lf 17114341567) (lf 7896125292435443646508) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 1130493675819008012) (lf 16443547845) (lf 16443547845)) (node (lf 3506473) (lf 1098953083654373384) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 9002749776382260445198) (lf 4630618117)) (node (lf 1062952877763674252) (lf 8264852999531353325596) (lf 8707836081472738623544) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 8855301945472603127860) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114734831) (lf 91269867372582) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961448981879698046982) (lf 819744752982736926) (lf 7231862349700968775702) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 9298122869240100470812) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 109964048269376) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 1130534361507938372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5972877321) (lf 878307492533633076) (lf 8707610890496253411364) (lf 5972877321)) (node (lf 1548443) (lf 117658348077086) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 138554572243056) (lf 17114587295) (lf 17114587295)) (node (lf 8389533761) (lf 6789140484234552836104) (lf 8389533761) (lf 8389533761))) (node (node (lf 1026915284114751620) (lf 1144024264971190339) (lf 7969876236634862157862) (lf 1026915284114751620)) (node (lf 614467) (lf 9298239971626505338924) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1130537656284774412) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 666609713886167052) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 8560262105793049591822) (lf 2617319431)) (node (lf 131403384971431) (lf 95667980976156) (lf 1098986069003206724) (lf 131403384971431)) (node (lf 990904631520952460) (lf 117659824472116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 1130533259983028262) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171593) (lf 1008893184392585246) (lf 828744798566744086) (lf 1171593)) (node (lf 93694038668630720082395158) (lf 9297933719155262193694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 139650862661696) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 127553751547984) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 864791188510081078) (lf 8560118002699601379364) (lf 1269899)) (node (lf 4362575901) (lf 7527055302971760164908) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 698140414741495816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 828737101985349640) (lf 3178765) (lf 3178765))) (node (node (lf 2617548809) (lf 14362894422) (lf 882806686598234160) (lf 2617548809)) (node (lf 1026930679425286276) (lf 9297978763947629002798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 738675560972320788) (lf 15638241481) (lf 15638241481)) (node (lf 3227973) (lf 8781388846397831544844) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 878297595318222876) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 62126769446957) (lf 100066027552796) (lf 9002983994349209714758) (lf 62126769446957)) (node (lf 53331750395977) (lf 105565330604086) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124990184) (lf 127553751547952) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810733704834072708) (lf 900827139401121836) (lf 9076626829067826954262) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 8264952079822667284510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 131954818023496) (lf 1728667) (lf 1728667)) (node (lf 134155989614776) (lf 1130534364192292972) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10671546511) (lf 1135014320695902262) (lf 9076689887159191650340) (lf 10671546511)) (node (lf 16980091053) (lf 9297978762848117375020) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 972862740790706184) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 7969876220142187741192) (lf 3490077) (lf 3490077))) (node (node (lf 7046832137) (lf 1080981571400237142) (lf 1044943972181000240) (lf 7046832137)) (node (lf 57729259987013) (lf 7896125293534955274286) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 1130493676490096662) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424599) (lf 1107962482066325516) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 6051207674188580175886) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 1144052854756982908) (lf 8560172056890246201400) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 7379517383576880857140) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368015970476) (lf 1130512369127571492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10537246853) (lf 1080971123422527516) (lf 891794095449096212) (lf 10537246853)) (node (lf 93091568025198314593337380) (lf 7896125283639350624284) (lf 9076861061328427384936) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 139650191573046) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549875) (lf 1098979474550980664) (lf 16980549875) (lf 16980549875))) (node (node (lf 118209782210711) (lf 918829992434565166) (lf 8560262110191096102934) (lf 118209782210711)) (node (lf 12953526453) (lf 9371810767442782191646) (lf 12953526453) (lf 12953526453)) (node (lf 8523604055) (lf 9298167931624653324364) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678942) (lf 6124994647185017716744) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400995) (lf 1135014321366990912) (lf 972868784883105830) (lf 1400995)) (node (lf 12819226783) (lf 117659287601196) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 137998104920076) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 9002983960264349253640) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3211639) (lf 882783596853985294) (lf 10000343173)) (node (lf 26941189349415) (lf 6420241642551826022428) (lf 9076861034940148318264) (lf 26941189349415)) (node (lf 1679437) (lf 109963242962996) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 1130504672680280102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1215997190170861574) (lf 864777994370547742) (lf 8560027923010472411158) (lf 1215997190170861574)) (node (lf 6936804533563976614036) (lf 9371954881531346681884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 9298059838636526469184) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 108862053679174) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155861) (lf 12080144436) (lf 891802890870849572) (lf 5973155861)) (node (lf 1564827) (lf 139648580960286) (lf 1564827) (lf 1564827)) (node (lf 6510288977) (lf 9298167937122211463254) (lf 6510288977) (lf 6510288977)) (node (lf 3162371) (lf 7969732104954111623176) (lf 3162371) (lf 3162371))) (node (node (lf 3691372583) (lf 13690830915) (lf 9076680881059448520742) (lf 3691372583)) (node (lf 1663171) (lf 7379508373079091216430) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 747682759824424974) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 6124994649384040972300) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 7231799298206673846292) (lf 4764852231)) (node (lf 1071961176664260774) (lf 9371729701549977747484) (lf 9002983993249698086980) (lf 1071961176664260774)) (node (lf 1062970472097415308) (lf 139650057355316) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856716849) (lf 1107976778201088038) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 1134996726899245086) (lf 972859988790083606) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 7379481342685233922078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 8855446067257749012544) (lf 680011) (lf 680011)) (node (lf 16577798361) (lf 138004682096720) (lf 16577798361) (lf 16577798361))) (node (node (lf 10478164980977407000588) (lf 12215148598) (lf 882795692287361060) (lf 10478164980977407000588)) (node (lf 8389107765) (lf 9371729710346070769708) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 747682759421771784) (lf 1876163) (lf 1876163)) (node (lf 3211535) (lf 972852292208689160) (lf 3211535) (lf 3211535))) (node (node (lf 7046832167) (lf 16107462768) (lf 1044936275599491120) (lf 7046832167)) (node (lf 12027736550504451858498) (lf 7896071250339426730030) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 85222083657748) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 6789149493632830849036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598025) (lf 819740898585133084) (lf 747678907372978196) (lf 598025)) (node (lf 3691421747) (lf 7379562406379015110684) (lf 9076861042636729712710) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 9298023804341949300790) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175186152) (lf 130852286480432) (lf 16175186152) (lf 16175186152))) (node (node (lf 98966516703364) (lf 11543273516) (lf 8560172038198548529174) (lf 98966516703364)) (node (lf 9076653869361651826838) (lf 7084369466302363254814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 8855401035659521736776) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 630578719991365640) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 918839888039215168) (lf 1098968476817162276) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 7896071249239915102252) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 1062934733338279944) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 9002893888271801679880) (lf 3440927) (lf 3440927))) (node (node (lf 1400875) (lf 1144031961552699459) (lf 127550328799280) (lf 1400875)) (node (lf 44535120453641) (lf 9371864819434403758126) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639757) (lf 882790749182656534) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211609) (lf 8707691942095406694412) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 972854491232206860) (lf 90119)) (node (lf 11745452171) (lf 1135030262339436640) (lf 1062968266563715120) (lf 11745452171)) (node (lf 57729796874309) (lf 139649654702126) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823917) (lf 972862741730230294) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 900805692213190684) (lf 972858889278455828) (lf 1006739467)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 1108004263508508752) (lf 12282388627)) (node (lf 1728595) (lf 9298059833138968330294) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 882806692436803640) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080563207) (lf 1080958479508570156) (lf 891795194960723990) (lf 2080563207)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 9372026963314640552008) (lf 6241755165) (lf 6241755165)) (node (lf 114852565098911132447113276) (lf 5534689829625983565832) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1843359) (lf 13087801408) (lf 9002983975657512042532) (lf 1843359)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 1130537656016338952) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 8707754990291166740488) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3342701) (lf 738668407435853838) (lf 1597587)) (node (lf 130303739125925) (lf 6641539521041959993372) (lf 8560181064089500958776) (lf 130303739125925)) (node (lf 119310502109321) (lf 9297978767246163886132) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503521126143666995246) (lf 1130531060825522212) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13758734477) (lf 1144021518205829148) (lf 8560262109091584475156) (lf 13758734477)) (node (lf 99517816152213) (lf 117658213859356) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 8855446061760190873654) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 138001863278660) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870385950048390) (lf 1008913530592428078) (lf 747687701318516772) (lf 963870385950048390)) (node (lf 516139) (lf 9298059819944828796958) (lf 516139) (lf 516139)) (node (lf 17114603743) (lf 123159664394326) (lf 17114603743) (lf 17114603743)) (node (lf 8523849841) (lf 675614716265152520) (lf 8523849841) (lf 8523849841))) (node (node (lf 3557072901) (lf 918844280247222339) (lf 7231952430489609371686) (lf 3557072901)) (node (lf 4362543153) (lf 8265105209906579554348) (lf 4362543153) (lf 4362543153)) (node (lf 7986864231) (lf 1130512367516958732) (lf 7986864231) (lf 7986864231)) (node (lf 3391797) (lf 9076842994153359736840) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3342711) (lf 7969876223440722624526) (lf 13221601413)) (node (lf 61026184060943) (lf 8264916049926136627228) (lf 8781541999571487998020) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 9371846808334429126708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 91269867634726) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745353871) (lf 10940039198) (lf 6789149499130388987926) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 6641602572536254922782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 8855355995265201438784) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 1130533262130511942) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261056277933637640) (lf 1080962877555081268) (lf 1071946878650023972) (lf 1261056277933637640)) (node (lf 1400987) (lf 8855446048566051340318) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 9298240000213807661152) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 6789149491433807593480) (lf 3293443) (lf 3293443))) (node (node (lf 819750800901554310) (lf 1080976073842098252) (lf 1062940778772955174) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 9297969756748374245422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130511268139532302) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 738667307924226060) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 131954482479139) (lf 6125057704176870785044) (lf 11208302727)) (node (lf 35737416622125) (lf 8264952078723155656732) (lf 972886377069412422) (lf 35737416622125)) (node (lf 16040845455) (lf 8855446060660679245876) (lf 16040845455) (lf 16040845455)) (node (lf 7584194609) (lf 138001863180336) (lf 7584194609) (lf 7584194609))) (node (node (lf 14161207443) (lf 1144021518340046878) (lf 1107967979624464406) (lf 14161207443)) (node (lf 105015777091735) (lf 9297942726354516951070) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 9372081002112122585152) (lf 2056413) (lf 2056413)) (node (lf 16443449529) (lf 1062977065811017832) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832345237) (lf 1008906383028650038) (lf 9002893903664964468772) (lf 14832345237)) (node (lf 12953559213) (lf 9371756731943835041836) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1130504670667014152) (lf 1892515) (lf 1892515)) (node (lf 3227927) (lf 7305739390291907379208) (lf 3227927) (lf 3227927))) (node (node (lf 3288637449) (lf 16913031292) (lf 107757508788272) (lf 3288637449)) (node (lf 14430052551) (lf 7527172397661583638574) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 891797948303196180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391821) (lf 828739301008605196) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1107962482066587660) (lf 1138821)) (node (lf 26941055131685) (lf 1144037459110920259) (lf 1071984262045827120) (lf 26941055131685)) (node (lf 57729259970569) (lf 8855446057362144362542) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 1130494776941264932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 24740957888523) (lf 10940022812) (lf 8707691946493453205524) (lf 24740957888523)) (node (lf 1482805) (lf 109961632350236) (lf 1108013059601662032) (lf 1482805)) (node (lf 1089988771729391762) (lf 8265060179407863906358) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 101165472284728) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 1144008874291871788) (lf 8781541974282720559126) (lf 47832447049751)) (node (lf 4362543157) (lf 7379562407478526738462) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 131955086458956) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054572732) (lf 6789068426640514777096) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1843393) (lf 1008911880586788928) (lf 9076843009546522525732) (lf 1843393)) (node (lf 12953575607) (lf 9298059827641410191404) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 698139315498287116) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 1044909887320621064) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 738668409583337486) (lf 4630585349)) (node (lf 846771849111306380) (lf 7526983236581629083676) (lf 1071957873766563896) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 105565196386356) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203907735783) (lf 1130534359360454692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046286980775231620) (lf 810737553727979550) (lf 6125057705276382412822) (lf 7527046286980775231620)) (node (lf 134702859493557) (lf 139648446742556) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 9372026953419035902006) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 1062957274601717828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825393685) (lf 878301994975412276) (lf 747687703466000420) (lf 3825393685)) (node (lf 1564861) (lf 8265060166213724373022) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 131956428636256) (lf 14967038111) (lf 14967038111)) (node (lf 8523751489) (lf 9076473698983914684424) (lf 8523751489) (lf 8523751489))) (node (node (lf 125906229436549) (lf 963880277192015907) (lf 8707691956389057855526) (lf 125906229436549)) (node (lf 106115624304824) (lf 8855446056262632734764) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 1130531059214909452) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 8559928838321111941132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3375485) (lf 8560181040999756775438) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 6715398554930970476572) (lf 1044942872669454404) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 8855355988668131672116) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946257) (lf 1044926383417786406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745353871) (lf 963857187447791646) (lf 8560036930209727168534) (lf 11745353871)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 123158187999296) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323415) (lf 1130538759688732742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286299) (lf 1144013272338382900) (lf 7305739405685070168100) (lf 1286299)) (node (lf 1548349) (lf 9372026940224896368670) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 698134917183275016) (lf 843811) (lf 843811)) (node (lf 3449251) (lf 7969741112153366380552) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 14362001443) (lf 9002983976757023670310) (lf 8486322024707295297670)) (node (lf 1026932878649893058) (lf 100067235512366) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132506789404873) (lf 1071941932995690510) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 738667310071709708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 774704902311346204) (lf 7305649324896429572116) (lf 13355835527)) (node (lf 62126769446959) (lf 7084369465202851627036) (lf 1107994367903793222) (lf 62126769446959)) (node (lf 130856783528078) (lf 9372026952319524274228) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129454063665) (lf 16844980272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3557007381) (lf 864785690951942188) (lf 7969822184643240591382) (lf 3557007381)) (node (lf 100617327796375) (lf 7527082316872943042590) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 9371864833728054919240) (lf 2056415) (lf 2056415)) (node (lf 135256306548920) (lf 1130537662458789992) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10551960982613777399830) (lf 1080971125167358006) (lf 8560181053094384680996) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 7896026213243641315372) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 1130512367248523272) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 8707691939896383438856) (lf 3391773) (lf 3391773))) (node (node (lf 7046733833) (lf 1008923970718318659) (lf 1098986069003108400) (lf 7046733833)) (node (lf 1646665) (lf 9298059828740921819182) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 1062934734143586324) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244369) (lf 972854491231944716) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 9076861010750892507148) (lf 1138823)) (node (lf 59926672416781) (lf 1135039060579942512) (lf 7305793459875714990136) (lf 59926672416781)) (node (lf 57730333745161) (lf 9372026949020989390894) (lf 57730333745161) (lf 57730333745161)) (node (lf 9298240007368016167116) (lf 882795697320525860) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537246859) (lf 963877533110681628) (lf 7969876226739257507860) (lf 10537246859)) (node (lf 64325255864341) (lf 9298059818845317169180) (lf 9076843038133824847960) (lf 64325255864341)) (node (lf 65426915254295) (lf 123157516910646) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675407238955417652) (lf 1130531062167699512) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 118209782145171) (lf 878301994572759086) (lf 1044917583902015510) (lf 118209782145171)) (node (lf 106115288719541) (lf 8265006123018195828766) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 9298122895628379537484) (lf 6510338135) (lf 6510338135)) (node (lf 8523800687) (lf 7969660047360073564168) (lf 8523800687) (lf 8523800687))) (node (node (lf 417827) (lf 1080971125838446656) (lf 882796790993518630) (lf 417827)) (node (lf 12819292335) (lf 8265060173910305767468) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 747682759690207244) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 1107960283043332104) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 9076536752677232869390) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 8855148809891132719132) (lf 9002983986652628320312) (lf 8707709974640019669132)) (node (lf 1679563) (lf 9298023803242437673012) (lf 1679563) (lf 1679563)) (node (lf 140203907735727) (lf 91267719888934) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1215988393071165446) (lf 819741998096760862) (lf 7305649325995941199894) (lf 1215988393071165446)) (node (lf 103915996881045) (lf 9371909845535072895004) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 7896107289032050409536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783987) (lf 1130537660042870852) (lf 17114783987) (lf 17114783987))) (node (node (lf 5973155863) (lf 900827139937992756) (lf 8781397866791225835556) (lf 5973155863)) (node (lf 2056381) (lf 123155906297886) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 139654083887216) (lf 1843297) (lf 1843297)) (node (lf 8389402689) (lf 7231862342004387381256) (lf 8389402689) (lf 8389402689))) (node (node (lf 1026919682161262724) (lf 1144024269602144328) (lf 8560172046994641551398) (lf 1026919682161262724)) (node (lf 680003) (lf 9372026947921477763116) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 698140415144149006) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 7231790286609372577804) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 9076861011850404134926) (lf 4764803079)) (node (lf 131404458746023) (lf 8264925057125391384604) (lf 1107993268392165444) (lf 131404458746023)) (node (lf 1062962225558880396) (lf 123157382692916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 1071947981182058534) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155209) (lf 1008913529518686238) (lf 882787994900496406) (lf 1155209)) (node (lf 93696104730989123407855654) (lf 9371720695450234617886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687688) (lf 8855401031261475225664) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577896681) (lf 138004279394384) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286173) (lf 878307492667850806) (lf 8707691955289546227748) (lf 1286173)) (node (lf 8389140541) (lf 95669054717996) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1130485978969063432) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 882780298319101960) (lf 3195149) (lf 3195149))) (node (node (lf 7046750245) (lf 15033720928) (lf 891813885987192880) (lf 7046750245)) (node (lf 1026932878448541828) (lf 9371765740242601426990) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145161) (lf 1130493676355878932) (lf 16175145161) (lf 16175145161)) (node (lf 3260741) (lf 9002749775282748817420) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 810737553593761820) (lf 747678905225494548) (lf 1122313)) (node (lf 7583834161) (lf 8264961085922410414108) (lf 8707908146763358076998) (lf 7583834161)) (node (lf 62127843418185) (lf 7896071254737473241142) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990184) (lf 138004279394352) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85771907383428) (lf 918828892922937388) (lf 7305793441184017317910) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 8855247890182446678046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 138551887888456) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 1108015261108060268) (lf 1024123) (lf 1024123))) (node (node (lf 12819095703) (lf 1144014371850010678) (lf 972867685371740196) (lf 12819095703)) (node (lf 16980091037) (lf 9371765739143089799212) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 1130522262853320712) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 8560172030501967134728) (lf 3522845) (lf 3522845))) (node (node (lf 7046897673) (lf 1135024764781297750) (lf 1062958370958917680) (lf 7046897673)) (node (lf 40136939708425) (lf 8265060175009817395246) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 747682760361295894) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490135) (lf 7231952416195958210572) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 6124994650483552600078) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 1144052852273938499) (lf 8707746009480191049784) (lf 90673421184014633310388236)) (node (lf 128107668906183) (lf 7527091336166825705524) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298226494919463764140) (lf 972867689868099620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 1134992876326379548) (lf 8560181044298291658772) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 8265060165114212745244) (lf 9076870070726705397868) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 8265105215404137693238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662517) (lf 1107986673805738040) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145159) (lf 11678277678) (lf 8707908120375079010326) (lf 118209782145159)) (node (lf 105565532897460) (lf 109961766567966) (lf 105565532897460) (lf 105565532897460)) (node (lf 6376054815) (lf 9371954907919625748556) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443678910) (lf 675614714117668872) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1466531) (lf 1144019869408149568) (lf 1044926379994775590) (lf 1466531)) (node (lf 17114325167) (lf 123156845821996) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 828747552983023628) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 9076770936559321677832) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3228023) (lf 78070694674446) (lf 11074084997)) (node (lf 26941189349391) (lf 7084324429206577840156) (lf 891820483728162884) (lf 26941189349391)) (node (lf 59928820162629) (lf 7896107282434980642868) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 882796796832153638) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480971) (lf 878307491057238046) (lf 8781388851895389683734) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 9298239962830412316700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 9371846814931498893376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 138001997496390) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155849) (lf 13087703092) (lf 90165322580004) (lf 5973155849)) (node (lf 2056383) (lf 8265105202209998159902) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 9371954913417183887446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 8560027915313891016712) (lf 3187075) (lf 3187075))) (node (node (lf 6912598055) (lf 13691805772) (lf 891803991053746214) (lf 6912598055)) (node (lf 1728707) (lf 7527082325669036064814) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1130494775464869902) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 675616913140924428) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 675621313334919188) (lf 4764917767)) (node (lf 1071952929991475342) (lf 6715425576528734748700) (lf 8707908145663846449220) (lf 1071952929991475342)) (node (lf 16040681671) (lf 8265105214304626065460) (lf 16040681671) (lf 16040681671)) (node (lf 7584194665) (lf 1130538757541249062) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 1044917583901753366) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 95668115193886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 9298167925027583557696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577798329) (lf 138005084799056) (lf 16577798329) (lf 16577798329))) (node (node (lf 10478164998020038606868) (lf 12214362166) (lf 7969876235535350530084) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 7084360466799689891884) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1130494775062216712) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 1044909887320358920) (lf 3244303) (lf 3244303))) (node (node (lf 3825524745) (lf 16107044931) (lf 1062950674377408560) (lf 3825524745)) (node (lf 12027664485213765386246) (lf 8265006131814288850990) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726091) (lf 137998641790996) (lf 15906726091) (lf 15906726091)) (node (lf 3227975) (lf 7231871351402665394188) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13490004103) (lf 878301993364799516) (lf 7969741118750436147220) (lf 13490004103)) (node (lf 7717953587) (lf 7527136358968959959068) (lf 1044953867785797712) (lf 7717953587)) (node (lf 1513262256791060552) (lf 9371810780636921724982) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175169768) (lf 138004682096688) (lf 16175169768) (lf 16175169768))) (node (node (lf 1237015) (lf 13087637548) (lf 8707745990788493377558) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7379517371482252951582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 9298122893429356281928) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 8559919828922833928200) (lf 2056435) (lf 2056435))) (node (node (lf 1302685) (lf 918839882200670272) (lf 1107975676206120996) (lf 1302685)) (node (lf 4362592287) (lf 8265006130714777223212) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 1130533257969762312) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 9076680864566774104072) (lf 3473695) (lf 3473695))) (node (node (lf 3154485291) (lf 1144031966183538774) (lf 129749620490288) (lf 3154485291)) (node (lf 57730333745223) (lf 117659421818926) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 1130511268676403222) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277145) (lf 7969876222341210996748) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p35746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c41a88450ff61ac49fc8083085245742c1869527fb1ca426653f9805601049c9915ca60b16ac1d9805f271e1f8c40388450d6a0b24169912f03364c129f1d16b22a24fe49fe85d1085645dca0193e3225d500e0cd81cd03960bcc11d917f01ae3f3c06a902f00ba4fc604393f0a7fb45ac8a893fd280345dc041803d27ff04f483853fd87661b74371917f22fa1a0c041802b008200f48ae90710b060a5c1e487490d314fe68a890b927f210ac09b9176a7f70d9c11753f9a17245449fbc12f20e24fd601e8082a7e71b1c25e43d587720f529f8d3ed27494fbe1f093ed81724fae9bf87dea7d313cc27684b6a7cf035481753e5a25e45449f1c1d9227d4f0e3e9884d00c24f0a9ebc3b9008e4f5a9e7c7e3279e1ad2257c4af27c30bb409242a5855a0a941a653df886e11ba9eec6dd0dc645fc8be87170d061aca9dcc2cf059a4ee48bf53db8bb617d29bec5b50776107c9be53d98aca159c01453d788a20f4a983c3bb0b66107c98353d5a76245429e9c5a907c14f4635b8572a78b015c9d24813a2f24f148a8881327954eae20d85d890271ba49d591768aab21344098554a79f201c42253cd833607329e5d12f03b644fa9e4c02f27261a543a4c7490fb14f1e425883aa78b07c489f53c38fba4d3a9e0c13522ed4eb62c593aca77f177430d53bd85d607329ddc3b1005e0f229d4c6e926164ea48bb53ad87724eb29dcc4b521714ece9d9813f22ed4ede3b7877a841308241a653b5805e4e4a9d9d3b30dd245429d9c5b50776107c1f684ad276304cc85c53ad80964eb29d7c5b726154eb621283d4a75716dc98593a9826a42e29d3c16300864cca9d2c3b30b56124c1f15395a72a172a3e6c00d003a1f329d1c1632743003400c80f6a73f4b643ee539d801a006415ac2b501f54e5e3f193970b954e6e2768452a6c74d8c3e853998ad219229cbc80710394e561f0933b10294e4e1d8858307914cfe0b2862087bf0ecc1ef44bf8776107499f44bd897a13ac25f539187721f329c7c5ab09360f8a9c6c17926cd4e2e032808285fb16fc03483ec85f70bec19c82fca7130164043800aa70f00fc9c2c06901054e0e05a93818f164dfe420875ea6fb12b41f6537b802200340905379801a048a163c6bf0d820492161c2c706620b0a9bbc52b07ce12da96bc07525ad4dd629886350e394b8e1cf92e2a6e74dcc61b836116bd4dce1ab835106a62d92094c4e709c20e6c39041258252006409253098d824c229b8c199008a06c29b7c43708d5188606f80f48c3b18842ac861c8f3320c43cc536d83fe094a9b5c59903714da62ee8648a6cf037c09153658aae1564324536390961f6c1f0536181be03ea9afc5dd0c3d1a36961834d0d1a0a329aed1ff240219348fe41cf8b82073a9adc391264d4d661dc850b07ad217e42f87b190921ec29abc7dd26ab213441a5353833a080c0145351803615ca9a7c5af07c30ecc1f0534d809603da9a5c19b0b7a15ca9a4c52508d54d1e2de806703951e8e42087a2a68b4cec3f553438402096a9a0c3b9084e4cfe02083d4a67b012c1ea43c787620f1a1eec3b307b94cee42587daa67313a427c8454a66b1bfc99a5337876215ec20383c6a66b1a1c27d533381be03da391c53507421c8a998c6fd0a5a1b4c390532f829a0e14084816ea65b175c33f532b872a1bf435b87208e231bf41ca85270e4216e41b5850d0e22177498c53298a4e4c92993c20104c14c9637e83950e454c8e25093218e9e1df298fcb4b0e4e2d1a670d31f19c233743938cdea63f4c7c6a4872b1a8d4c7e39787351a954c762888710a63710e438085310c761c8c19d85e6a6331bec38787110d0a163c2b940f981f2004407e5317833200fc2cb82b3036d4c5602583d08e87002c3a18740a6271bf435b872109d61a423b4c8490ed14c461cf8724a61f162c1e7530d8b1a1762985c19b05d20732984c39b0e3d4c1e25583eca60b16dc0e65303833616dc0e5530185120d3297fc28105ed4bf602580fa8fef053c3fb52fb81be049a392c6fd0e494be61dc8199009a00a26e8c591089e0f3a414c84b10511d263a488389b9f37446e784faa5ef166402683d28f0f201c3ec474d8e9a1e1a045c15501151ffe41687fe8fef13ec19b81688ef31fdc3bc52f58a164bce21b8454a5cb4b943bc52f18dfa1c8a977c5c103994bb60cd81cea5d7037c09052e98e662f8a973c0cf04c14b9642d8808a5c71bf429886470e454b860cd85c3039d4b7e3ea875990821d62411c841104521964208864a5bb0dc496dc6fb0e214b6642687d2a5af170c0e652d5904621043ea52d390121fc642d87f0a5a31dbc405479790a61e5a3fbc85b109d1fd640687f68e9f1d3c3fa52cf86ce4b02966c7d3109a1ff2965c7a910921dc238fc6fd0e3d4b263e9884d102d4b1e2ee8618a58b080412e52c3833a067c1a652c1840208d2408c37b10214afe3e2876f90a61dba95ec36d045d1e9e42987a6a5770ef41df84faa5730a8c95952b785024aca95ac35706aa2a5a959c20106da0d32958c14b0a12057a408c27d05b11f362ca83d48f13212c3c447538ea61f3239fc73f102215523cfc8310f3d1e6e42d879aa55f037c014485190a62142956c7c32557216c3bc52a990c61e06406878090b3216c42c52a786da08c23a8c7510ee94a960a6851b06fe05ba951c43908d1) (ReplayFast.packedGroup 6 0x2e43ae8765109a1f043a08847056a4e223b3cf3b0ebe019c0cd90b900be01648b5902f0b864f52088cf3b2172044402c93e682233cec3af806721720734098907127ea0fbc20e81108ebf208489745538c9a172a088c3db22ba15ec1d881cd03363cec9e592d70592207c8bb90b9281245fc24b85a101ae3f3c06a8035205e021c088810127ba205c40a884d10961d0441d800b056b154c35a4111903e45dc85c8f3b039a01a49e5813120e2035c7e7803d01aa40bc04380350336170c0e5823b25ae0b24a04917f092e02d43ae875f109a21043e98767272604448be80db05694f2e40f9177217204dc8a852b7810e02e28bdc0370791207e1ed94011e760f6c0e6913f22fe16842108069225e066c2e181cb010608ec01d80cb1f9e40bc04380b90eca1f0440f9412a27f10841dd84ab05f921162ee861682ef05dc0904821a8020f6a0e6d13f07b607740e647bf8b224f5a3bac397256d07361ed916b1e7644bc03381cd07de0fd4a0646b18eea0cb440687be839b44bca0781cd0fc6201c40e8845279644fc79d83db22d650248bf91770926168c79d806703360f6c33686b10b9645ec2a585bd10421ad29e5c1cd0fc6201c40e83db22d6168c9e553ff80ce066c9a385bd04aa095c9ff541387b64f2e9e593dd8b960f6c336913e839b3ceca04917f00ce066c1ed916b0b460ecc1f1938f092242e417481cd038e16f49ee917aa81f44fc8a881f307b5502603388348f231f043c8540183ba44fa9ffc1cd05c20d329e5cf3b07b615d42bd93caa7fb10dc22c53f78082109c9c546b18ca61c5c2e5854b0d614f7611d812502d6031c81793d30fbe4dfc05e52ef83360bcc97753cf89e6130279dcf3b227d0ab60b282ad01f14f0611d80b8a77b1ad42a585caa77308ec092816b01794ece0cd82eb0b8207229d8c43708d103f6156816501f920d60cd883487930ec42bd83c8a57f4afc1d45179876645e299ad33509f6039c247538187620f220e7c07103360bcc0e7533d8b460f8279dcf3b03ea0f6a988c16301e930060cd8c00a2f312541f14c0185d24b5a41ac5c12779208616481cc8fb3191c98843dba27e1f641f7882107b64ec485c807322f24cf479d86e9010645dc41a86df22fe16b40dd84cb01aa4e0416481bd26f605dc0c28187199e3004138825b04022e7a99ed17910421ba48bb87d907de0f6c1dd840d267a45729d8c82122f21ba48bb83db0fb20fbc098907127623cec03493f4a76320849e09178a75318d433d533d8b164cf29bec07326f94cf699e813b20e1118e23184fa907b0eec03984b507d920d6897882122f20f6c2da87d907de01d498590b9106a3cec374940122ed20d6410917907b616d403a93a890434ec44109071007a0f6c3ec83ef270a4ec2410c82122ee04f48a845518c4e154435a4821a2a2208489783db22f216d43ec83ef07764ec403483ed27721244983917f0b5a1b8c8be86830d6a20f4426883528164fd48ae9071052e20da9d8d15107b63cec9d88f3b22a245e49d983daa76301cc9d84821a2a20f6c3ec83ef279e45dc41093ff00ea4fd29e7c3db22f21f641f7807522a24df485c93cf22f24f741ed482190423cea9eec075276520868bc83db00ea4ecc8a843dba2f245ac1d983db009e4f7479d806500ce42e489785af1042454437486df0dca45dc8bf917d092a0b4c9fb4821a7ba3cec9fe882122ed4ff61ed93dd1e76019c897806521720b348b585af009e0ecc8bc86dd0dc645fc8be849b27ef1a0c35a940910854f768b587d922f210041fb917722ba1ba49d693fc90430f6c0328137217111c6426882087b745ac3ec83ef22f20f6c374940e87b745ac1ed87d922ee0fcc8ae83ef0802502c79d43dba2a245ac9fb8f3b07b644fa236c46d09da11c21edd17903b244bc2db91790dba45fc371917d0d061f641f7819b039607349fa82c920e20a5c1ed940d106f160c34c43dba2f21b8c8be87d907de08ec36e917f0d0616ac41b8833105a212c3b0883b27ba1ad48bd849109360f6c12c90b9010640bc00880bd282305ac091540fa2ee10041f98f3b281b4574a05c0410105502641687e107c9501e05c875b90961d6a415c8411055501610b857f088a4f6a9fbd1510fb245e41fb915d275a4fda9fed3f722a14fe60ba8122a7ef04e483853d58196072a9e7d3f71e751ede42d87b7065920e642386b490270fbc04147d9a2f21f64409807300d242e479d883927831ba49e0483980d23cec03993d490271f64027917922d6204c41c806500ce42e489785af0dd21b7c372917722fe45f424a93a50d060b4c9e753cba682457241cd1790fb23cec41c93caa7cb0db416253e38a4a151241ccf3b00e242e49e086e91027204c03393e490273cec8a893d500e2077c89747fd8b0e1774339861a8fb7151c1f047d990263cec8bc87db077616d421183ed09224f8c37486df0dca45dc8bf917d0d0650149d78083225e01049fc85ad22ba1f643e98583100e213441c88450ffa1a549fe86b0a80b45dc85c9401810600f40989070a7c7108c8a893e326fa5002a01c19b25ad4f8e8a8842327ee42e29c0c19501ae03547e7902f010e090402d81c1260b4e0405c47fb8d8e0bea3edc8131e7645e48b593e30dd21b7c372917722fe45f42d584930d064c1485c93af225e01849d287dd0fc61f6c42688071096)) (q (ReplayFast.packedGroup 6 0x4dac8af84072301505e7dd84951fa150564258480a82716449fe540f80d220b2a06cfcd07f23f429f3d3e727aa0fe48a081d92261501629a817ca803149c2a253e7a29e0fe48a94931a1760fe485b44999c36387427d4297a17a0fec85b4159822201949c580110056010401d803d02b20a5c091812702d60b24498818527ba3eac815902708821d9480c8821205204f481886e309311d963b29025217216bc3ef87e50fde1e44240826d03814f7602e93c927ae20f42db81cb047602f43ae937f25b21f7c1f085470b5645a47ec8441078d4f5e02e8fc522564e3c04380b727a71d749bf92d90fbe1f6e3ed83c692634e2c0088065024605ac093829702b220b401d8041005604448168fcd22b6021c22089310b6e072c11d83c50fa21d6c05d53af8b0e19cc2ec4931a27a40b47e68087059244b49ea805b04820bb405a917526fe16b49d7429780ca0564416938b007a00ec020802b00220444429812302d64f4c0c2817f0dd21b8c1618111261e4f5c2db81cb04764f741d983f100ba45347e5906d2276459c05e8087074e0a5c3ae893114c203b43a153dd858604447e6915b20de453c89e917308820e9c14b936f18594f5e9ea83f1229a44ec0ec912aa7ab44b48a781d922794f4e29484d6a61f40b41f8902a82b304449c58011008200ec987802b02b240cc7d5902b0882221c9e5c7d50fde1204337902697cf1cf43e8415980ca4e2c0088127024605ac5f38111008200ec987803d005611b440893cb107a0ba42de81cb04764b5c02e8159017a168c9bf87df07c14b5e96b914ea7974f1402e93c91f8a44ac8998087110e08e405b53c980ba42e43ef937f016e02f404382411f8d4f168b7912d03ba44f25f3c11127160044020803b261e0194418933f0246049c1cc853308de098c21b8be7226f40cc81281dd204d2f9e9e2938f226e449c1238be6a78b4f240ee824122c24f147e953c9a28e44ec7e3824d278b11045f3530f80ca4c749ba8197010e0fb4418859d262a016c091812702d60b2405b930f26fe09049d7c78b03814e3e7e2844122554e268a684411f91065e0cb916f080e456a9bacfd3080e3f2a9b5c411080a45829a7c43d09014d1e98590b8a67f16ec1f65335a2aa0fec8a75331a0660fec8165329a27a0fec8a1531da066101c8155315a266101c895530fa286101c89d530ba68a120a712d031082240ca710c66f0cba463224cc2c3093240d2443c441266d126614b83a71855091637a86850de5065e1fd83f122c105661d980ff228640cc7108e25231e3f4c83a805d0b56021c01883e10fbe1f949bf80b9016e08fc122816b0246036c3a58197135e12640b7877b0e8a0d3c0ac8169110d4c160188742a5ef45b409e906ea5df1b7437186910ae54b8627584f308d545fe8bf9140a5af44f40f9916e812f025c0144841908245b41fd9180a2ff124c8a5517ba2f6450c0ec9132a2f707840f9912690b716f40e5485390a645b41f8915e90a710141fc915a90231384408484da60a0702425d13d0cde45ba424c52526dd210e1648124908310441fc916e9063170c1f6482d8b6a0fb2408c4e508d5203695d93348e8301c43a04807881a4f22402c6512809200e1d9938e8e231c44994415f8296057a0b6c14d02d905c60a681708e0f1bdc38341a9832606a20b0c14b02c1056e0a5815a82bb052c0ae43c387620f0a1e2c3b107890f2e1d883ca8f9f0c0c4084173829a05ca0b7c14d02dd07060ca81c087c70ecc1f147198df21c621f2c3b307c91f06205917a8f6b1f3c3da47838f9e1e0a3bbc7cf0eed1dae406876a8e971f043a54747900e1d1a3f1c8070fc51d8e40387628fd320c43f4479390621e4a3d4c8490f511eee42987ba8e8b214c3a247e790a61f9a3dec85b0f791eb642d87ac900320b442147ef90821fba3abc84d0ead1cf6425873c89bf201426f47bd9002137a3ddc80309bd0cb63dd832c8f731ef419647458f720cb2005c74500151cf639e800a8e8f1d1c005474b8e96002a8bec5690c3145de02e93d285fb0eec17e516b88024f128aec19926d545460cd9346a25f1bf49ba50b980c24d3a838c6fb263940be1dc93149ba30ee46e84fcf87724c3a79dc0712615211e2db930c81d3054c07446918dfe1a42105c19d04151c7637e871c8e431bf439041cb8336072a0e4c19b039105a60a78168837306640dc41b7833206da0d9c199036506d60cc81b4838f066c0e343d187720f421ebc3b907ad179e38085e68e1f1bec387470d8df61c32385c6fb0e150fb61dd83ec851b067c146448f877e123a0d8c199036105f60a8817c8e271bec38943d387720f4a1e7c3b9079d20f603892ee8fb314c43ec483b8b7e20f2410c071275d207e1cd93308e471bf439147d380ea4b823b3c3b925ed1d9602e8061204907361a0833b05ed044679d811122d6073402e93e68ebf00a42b281ca8e83066c09280c7038d0ae615c933e822304443af8c01281d059e0b3933284731d6c3e840bf817e00a2088cf3b21721d7c033811122a204bc83893f50222454485c813722ee3cec1f78421103e017c8b5423384660ccc11c43db89ca11ba15ac73118dd044679d875f00ce066c85c83db281245fc2d0811122ee1d9c0e683bb0b864b5c21081cb05924fd404183ed0476032c838802b008200ec248902f01ba45747e780870762) (q (ReplayFast.packedGroup 6 0x4b7e04a92df078d2c86088810526ea4f14214915b227a0fbc59093d38482016c9e9537587de108c20e80d726ea0774120805b22c23f4c9e9c087006a110405c875d0eb61d5c3f5809504e612029bad14322763f1c2d291430eca4b6440b8e24a69f14dc0c8484382d6210c0e05137a5b201741d9906d1f96037404391370e854cde21f9336a66b4dac2404297a66a108414b5335a2da10748af5331a1724d1423f531d8a16151298ac43708a545ce33284809c4b15ec71251378eca00c483650758a1a1c2a67ec5910c2d2f9e40893e2964b15dc33085ca85c70b8c09349af9f7604c47d843c98f820f22420c3b1010e110442087d1078921063ad873d016e036ca0843c98eca3ec214bc42722b505660b180f8820b04440ac8297020a019c41883c9203a40b402f80830056010401d803d20563eac80c8441135e40cc420812f0dc640a481a94090b0640dc1e5939f100526be02f941c879304440ac8297020a019c41883c9010600ac020803b0b6e072c11d8795007a2c944d788410dc61ba402c823b02220b0c5f38cfd1f924e240438239817208e41e24cfd82220c4c338846d0c72310a5f3d33522992106420940917ce462424d8cf097cf12546784841908241ac0989152935f016489d8fc7263a021c22086e3017226bc8a44b2580b2456c7e68be7010e4dd437280b922e626be3ae858325b20f2a3cad0b7216a3eec02e808708820f4e9e980b8879304140338831052e056408883d300b2020c0158041007600f43ca8887135e2c94a0483c919fa3f4c8b0918f0882200c837c671268a120267ec5a30cde0f8499d88150dce172c2bc857b22cd0f2667e83c92302419e09890748793168c1f087dd25b20f2267ed06d0262457a592d1551f9250748a649af83e604bc83a4887a28644eca0e8fc68f2b01648b7915b1f9a41bc1d887650882021c06e87d10faa1d6c39e8759135e025408580b504ca44f23b2c035110d0f4e03388310106010401d941a83f30ebc19882f4820b041481383d3281e40b48128159203a0a5c08890b90fbe1fbc06b8fab03f21d9424082c9021a09dc57f8185196d07e621e8441265240aa082c3d30b8e0a5c0ac8077022233f41d9805d226e42bc89380d71f8a021c59281f90f2a1dac83380b70eba4dfc3ef83e107be153c24a81050e8600c40a45067810e01741d98101021626bc1ef87dd0fbe1d0c9bf87ef006a02e4895826d269e4ca2592cfc5010e017408883b3026e04bc8988b2520cd44de67e805d02220ecc0ac829707a6503c0ca85af21721f743ef87e50fde1e4489b80d727920424080846d038216c412080b31f8e1d0c01a913b0b164ca42ec843d0c96120289bd0b90fbe4dfc02e90b1048202e404380d71f7533f61e9940f225a44f41208159216e0164088829727aa035c8b68fcd010e4dd405c875b0fd6320e29e847e964b4eb4895938f006a19c49eb84810202042c3f689af0e852c8606b8fcc95ff2bfc590810919052bfe086810b15fd0f4e89b829702b2044459280d7285a01649e2931522663f1489385a3010e19bc1f087df26fe1fbc05b80b90902042c132843d271e110c67e8b8b008244d430383d2a62b0ecc02c8195262a42e49e487dd0fca4cec084810102161e4440a81c1048202cc8a18fc70e86507c015913b272245242bc8e258cd6172a5f3ce25229d2c9614b8159022201a499f80830056010401d803d285a19f45f38e2116492f9e02c9143224e44ec7e39069032a0ec4043888701ba2f9a98ed141026241a2592ccfd021a042c6428b25261f14cc426c39902f92106097813720e50a5e14b8841022221343748297022221040ac901d109a503c98793ad203204bc814484da66250c498e429790820564088829700ce20c4426808327ea0104a1186e9285638941f89335825e41b2712c12f20dd213614b806710620444a058196852f210414b86e91099214e19782fe909b0444420884d052e056499a93d507e2214c712912890a70444420884d052e056406b933527aa0fc4429942b03b244ea429c3b3275a4f9c4299138a7cf065402c824103b23f24835808701ba00c4005c00b01714f5637493d4a6eb10f4220932922b54cd685790b103b21ba48595329808245ee2c583d29c4b44ac9d6812f20cd214e0979068852f2134420815902220a5c02c8e25262a45ec99a80d710a64ca49e280870482077405c937f0fbe0f9424d86e1231d4c562d285af22dd389689683fb2265214e7e983fb1f9921360ac811100d20bf4416933f07da167442980590106010401d931526ea021c712824d109a463c20391689c4b4634203916490a7502ca1048418222214c4208e252062503c1fc902c90a7214c020893180ce020a420c11102b24f9ca1988411262016406b9429281a021c36f943507f244c48c485af0482126c05c93eb07c950d636f8059225a0904a1a9175109b0b4c42654358b5a1b7c8ba53e782224f9ca19c853286301049c2542fa16642bc0ec90b0a85b42bc85e81dd216150ae8a783f1229950a68a083f92279509e0cd85bd279a00a414380e8a84b45ec8aa912903ba44e2a11d0b707e242d2005d37f0015508685e84072169507e01a85a3110e4e7c1f1541d806a221c2d19362a8373eec85e90b7216a168c02e803526c6221aa0cc495092e45d29b5c7ef0fa9214e4298069105a) (ReplayFast.packedGroup 6 0x8ec06b829700ba1d6ca0b8fbb07be1f743ef92d926fe02e400193931fae04dc3728fc88eb70174043803501721e549bf84950fbe0f7a14bc05d052e320c9f583de8a9b152402e81110a9e02dc03380d70b6e072c11d8105085210ac1f78821107a15347e89189010e16ac9f7454d80ba15343ad936702d602ec9ee937f006a1f7c9d28fd88eb71d6c7e4813d1f611d6e02e82388a9b01747e593f122d102f6033819b007a037c9c6936702a205fc130862106660d2410382bf00520ef405e45498a9e02dc08284290846456c03380d71f9a044422080870b6e072c11d83ef08da095489e8549216e016405c875b0fd619c4240454980ce108c70e8e1b0b6e072c9e683970856208441e82ef229e0d3404092f705721bba14bd15f092a42d205bc54f020a0fbc14b83d900ba1d8ca0480d7016e463c7e985ab010e0f843ef937f017208ec8a8846c816f044414b805d020a0fbc2d183e1267620543ef882b26fe1f743b1854f00ce035c1ec9305016e109ca0d8841110e172c2d180d70a9215342bd90c11c32385c89b916527fe03f601e80fc9083035c42040b7822201741f785a307c21f7c9bf80d728122104590805d0b460f8499d88150fc220043ef882b26fe502403385cb0a92152c86080b70b7a45449e6823b059202e40438fd9282e1ad205bc05d07c21f8440087df26fe464c7ea9185217e124c04386b5021202da590c05d0b460f8499d88150fc220043ef937f00ce45fc8a58fc70b96021c2a580b90d6a08ec16481c6908319bc3b08fc722a2021c9e04239810e00d411c4829810e08e622082388ec7044408283ef052e1d8c213882922c20174420884b01ae3f4a4d7c38f075d212e01a8441108712043f687eb25b24cec3ed4841822204141f782970ec6109c4148671228520a602e85a307c24cec40a88290cde172c2bd81f3229920a606b88868ec70a5c02e854f00ce04141f787632302450c06b8fd3010e206c8c685bd03964f3411d80b926fe1f7c1ef93a5092a463c17990bc903701748bb824727d91d8e14b810500ba153c03383ef0b460f843ef937f0ec616f406b81cb047602e40438fc703e63f223b1c3d908d91d863378655228d154614082bc879317040e54297820a0fbc08883c90986108414b884101ae3f343b284410faa1fbca0a43c9822238841e4916f22da212c2a846278b961ad4400881a8aa3153c06b8fcd010e04141f7846d281245d42d080670b7a45449e6823b05920ba485b8059283202e43b0875b100220549de43c9820a0204088854f1c42019c06b85c31802072c11d90bb0a9e019c2e194090396500c17082e505923004082841d0776044406b819b07de210c338855108be18e412a808b0052054c3b1862702220f2483390bc8ec704442738d951c6637d470c92f30882125c68a462781fa0d321e4c62707921f543f78481088226ba313d06d026242d22a8c23b0222035c2a891611fa600d4313455181ae50243b18c830af62c8440b881525b220a49e387651f763f647ea84970b42154285dc29710823f4485d80870eca0164a0387d08c4f3f4c22086269087210c8a14e21a5ae0414710884122a607cc8a04e21820a10741f7811101ae4adc8b091431fa600d4220867109021fb496c83c48c4f463471084810fda1fac96c8829078e15242a38626a56f04141f78111108619bc0f9914d27124f147e44c83a16a3f2c02c92b6908744ec7e3876508821f543f78c82905f09541a647638eb61d8c40a882f1085203627584f308dd059e1b282be817b059c40640bb817a001c05d53318f8215ec3c8530585d24ee40e3515985d20492899d34507c144b627884f908d543061238626a04b158430b4e258a6605f2421c8430af62c862e581f30b3e16848ac94092325210e8b2859f0c4e15242e54841908245bc215916c9083108421191808fcb1d9422093348f234b242e5454f8a9e409408290270fca40c421587908fcb153c8128111020a1f94816902707de19c429e93468fcb409c211879183ba40ca2a7c10507de0444590805d0f22449c2a791310856109c899912b0b4619bc2bd93948a9f04443c891271642017408283ef0a9e42bc24a83df0fba1f7c3ab937f0fde1f9421480d722563f149c78087006a120404a826901711f9608283ef1642044402e8791224e153c857849507be1f7c3f791330cde1f922a7c3ef00ca035c2a78429108644ca2a7cfc500ba44ac9c7803510820f142a79362908701742d1866f07c21f7c3f787e58a7a120a3c8cb2100ba04141f790b90fca1e442d7912d048207043ef937f017a0424590805d020a0fbc85c87e50f2216bc89682410fbe4dfc05c80031086389421487dd25b250bc85a93930dca4302896cb21020a0fbc89690b11c4a10a489d80d721721f740ca805d07664f247e38087006a04043a14e25820a0fbc59090b90fca1e443ef937f0b5e01747128241017a070442181092859389608283ef1642044485c9143267620542d793052282109c712913aa60b0414590811122860f64261842d00820fbc85c933b102a16bc59291450b2214f4998843d07ad44b685c87dd032a01741d9806501ae4f247e3816b010e4d9c091906901b64c12421c84301792c8608283ef02222c84893912d0846107489980d7225619bc9c78fc5278b12049b58764a6eb15fc0438035042e)))) (q (q (ReplayFast.packedGroup 6 0x1f629ebc06f07d94f5613293d383fe08829e5c60908a54f2631b93c2a78b149c9e1c39f25e14f062e081c881d3122c07453bd87d64dba9dcc36b25b505ce290838d0d5e05ca9d5c06d038d4e6613481ff0be20244110539583fe06f41285391a80611b29c7c43b01154e362c981b4a713158c9cc420f841e0a6a9b1c2e900e24baa954c85f0e3105ce0878719255205ca9a3c6a5057d4c162989324a5ef01c40e352df8b2606ca96bc6c10e414ade0de86af21a54abe3c087a0a543165c2c98712a53f07fc1348220a53b17cc2828706a5330ddc96d429d8656083c14e52938c6e4c2293ec639019611ba932c6a50e1d48f621d80c10115485630385fb0ae5474e2ee858f0c2d45d61ba9174a323027c8c851938402032c323839f04c1464604c8028a31f0a04160518d88aa46262c883d4a30b0dd48bfc50d0e1d45e63d8877ca2eb143485e516f83921f4c320846ca2d316f40e4516580da098289bc1d5233d44962c981b6a1830fa42b950bf837a0b5a80cc55b203142f630592daa17718340538234a16f01cc97547b984fa06f43dc90b58f3e0942856c0ef02bd419e1a08230a0af0cec11850378be62afa81ac27d0f6d40ce1488222a06316c42ec502d8b6e0722815c5970365407611782050c2d40662b48616a02f01240d84fd98b1a06ca7eac1b30362155c00681ca9f6316347d4c03f036936ee211940e9083162c9d546f180d64aba1e9c5270e4104160368104845308a47d486f123a60f4c0ea884100924642420c3d30de2474c1148fa903aa077c0f19191247a36ec94e43d384523ea48568841215a0f4c7d8929c8953166425446f184523ea47d8929d1faa1bc27ebc0491b753f561148fa903e24852344c68905193f2e29887209f77072c3ba93cc9f6308a47d481f524290aee0248597057606da7d5c04707a13be620c83d49def166402683d69c4308342ba81b49c3b0a342ad81b69c330e6c39044a9809a0f52253c4a9094e13ea6fac04b2721118e23084629b771634590c2b1036d221e2c283c6908304e491e482b85020be21e9c22907a63ea2378d23d10421bc489243d382760f4a3aac5c303951bc609a83d38dd24a62114c0d72526485411483d3247a1bc402084270106019c8e981dd0dd24a72378d215202e1bc48929265076200d4220882b01aa415c04380590eaa01a4033927d23a60fc49e947558de2449480b921527ea020c856803f01ba46440c982130e7a1d5404a482b845248541f78421085649f494e805f0cde210a378d017045248549fb92650de20fbc2159293253a1f5e22087650cde4cd23adc7ef09011bc690a938b007e1f5c8c843d3a42a0f4c0ec91d287a748541e981f32539115e2cb81b687a7485477c8ef7164207948c842e585020e5c17c42299df23bdc4159191007e115c034888705ca474ca0182290b86072c3ba81b50b2e1bc422b92991056464411482e523a60ac4600875a85cb221c1e9929c8473138425d422988ae36ec20e92651056464401f81b7110e4a742ab81b1242a4a4c42080691df23bdc0f981dd247a474c600940303960a5c89282e105ca08ec100905700b20d341148239202d36ee22b8069105646446dcc03f0105320e1b692c0910f115c034882b232200fc21180829083115c034882b2322204e01f881288af210494e84571056464401f9215126207748e94841a4fa4a6442083f92525210642092931056464401f858d08ae49f406b8886964300fc0338794910f017490a9017010e206c94f85b10bb2192c42583d524c920be2c681b488af49f4417807f1056464401f92151df23bdc21687950b1a474c0db845703b248f222bc82f24ca0fbc4159191262e0ac495090ad0b0600dc22b484181aa415a417c3ef1056464401f92151df23bdc2cc8429036e06d494e836d01aa415c06b901703e60774043923d23a6206c9ff929e9057485441587d7224920ae06b882b0342485480b8233042620bc949943101fe4a6493e84bd092a0fe45c5482fa42a20ac21481e9253920ae93280390b0a4a6490a80d501ae415c9499017080a084c220808725bd1f5e0f481d103ca4a748e9882124791d6e3ad91248f2b16dc2c68791a79a072c0db877503691d8e2cc81b68eb704c4856454f867608d22a6c5990369152601f81b088bb14ac25b4457a7864e021e9c1dd24290ae622b84e508b90a5e2e180cb03950966306867884af4bcc21b84e108d102fe06f80bf26cd041612c885a81fb15ec3c88764817b017c8bc40b78d3a15ca001c0030a9e0f4c05e901d016e40c4082846d1b7636e49ff813101fa406212ac16b0321041600180bd203a02dc8188137205102de0018105084e40ac215903302220fbc05b40bd80060f4c8168dbb1b72153c033810507de044441e80d7206e3eac2d582972062124c12a85b7085220840e593cd205640a4164839705de00d40408257206a04f480c80bd057220ba12bc68327261ad440087d684ab000c2a783d30222041414b8067085a01042369031107a36ec6dc85bd03964f3412b825505de0ba41a69029027a1bc415c9018852f0fbc2158427052d0f4e001810507de0444211841d052f40cc81580b781ae3eac22093cb0ec9000e2a780b700ce035c2db81cb04760414214842308560fbc088854900ba153414b80031fa2021c220803507a5000e03385b70396) (ReplayFast.packedGroup 6 0x5549ec41a9878239940d48d61134a39c42068013002a01e42c38d9b1cda4ce422085851d8219cc2ee85730c2e1a04381869d1d02160c4034ec19d8239f42eb8e6d1ce213c427485450a7a196468d4ec19cda39c427884e90a8a14f467549a5835235841e08e65002600546cd807909f213c47368409134a107c73480571d8216c42344ec18b0e0d0c27a8cef1cfa17749774cef8cb2212a4d2c1a91ac20f0473280791cda10246cd8441267213c419e8585275e1b7473e92f11d061e1e38b8cee8b0b13e427885b10b6a11a20d4c3c10f0e39c42158e65007e38442c2803d066a0d1c1178d9b1cda4ce422081a90346269473483f119d1269619a833d06864df498386e91bf20be47418e61057a0b4460f48f78ac2187a3c3ce651b3639b499c8441080a020467445818bba115430d43c18082012c6b08ddd07821ba43c3407991ee160403c8e65009a01047088d61078207bc0f58e750dd2398222dc12d1bf10f060258ddd008226946b040798b02366c73c88f709f213a41e0857f088a116c76882191c2200fc0248d611bba01e44d2c13b1ce101e60248ddd029e01e43c2cc4901de2a6a03cc03f1ac2012419a834300f2103c73a86e90f0a0b0203cc0491bba00fc6b083b10056053c1e387d11db226945468079011e3b0276cc0491bba00fc6b08153029e054409681391bf239849bd8123062e133c0c84ed189d213e41e0845b0b02366c73c8445066a0d1c11a8b928f0f04e47304785881a1b8c73841a99c22053c521802b007a377407781a90f0a1e1c1e54eaf816244b26e7c4f108d516062c08335068e08d447b8ed11d5e3b946be803f1b9e13a427c845b1b623b642208b929dcb160419a8347046a3b940fa8ee69dcb079c714858d03b607c40d98e531d3216dc18c93cc9da301340208e2903ce35f26d4c13b1dc9160647b8335068e08d47688da90b020cd41a3823511ee3b44a10943ca877021c04a54219aea085c19a8347046a13e427884e908b235c422185450a7a2e5a2c0c335068e08d447b85811da250f410b802b09f213a46d484591ae2110c06c943b284235a4a1f8b8708ca35b41fd8fcf1af150fe21281e91af150ee10b84430cd215fca1f83ef287550fe5c3846507e235b26d4d43d09f213a4020845b0082085c6d4543d89f213a46a78041007e116c6e78da99b522e4aa1dd335078d3b46a1d858103ea36b42d88dad066a0d1c11a81db03ce07c46cb8d931b3e4f342c6831903653b06076873c9d7b3b4475e84131d813b461fe84011da150eea1d8077285e085c19a8347046a13e40a984e902aa4be422d81db1c7e11145c9543b80ee160408280d8a6eb11149ba4e1f904237cc37481351c3d20964128787078d50e637286908b030d1c19e858101960982a10d421009a01046ac54219ad200fc70b4eeb85d24dea5aacde702723a2a413c15302a204e40968e151be60ba40904581a84216044138b549b1f012c6ea4b559ab250bc0fa81cb0b6e388a413c581284250bc0f381e9039616dc6bc474d9b1e04b46c84581a84216046c981e903a236b49818d968b0313a427c88f70082116c19a8347046a50847758dcf008219442c08e17088a2d545cc8243287238322c0c04103d207442c084451d564c0c71f458183a2160401e86510bb600ac0a78a430bea2e64413874d287206a40778dd89dd738b40f481d11dd5508647b803f284236040ed81f51dd7395c9818eeaa84313a427c815502a64be422d88f7007e00ac19a8347046a50846a781db1b2e072c2db81f51b5950863288217284211142bf880516aa2e6441282430f0e0f1ca1c8d5d0812391aa1cc1cb284716dc33c54219ad2076c71f81cb0b6e07d4755475f83361d7a6e7cdcf284236c26e7c213042e38a26decdbd048e090472b4dbd89f213c427484f51b7a090c6e748f7866a0d1c11a84f909d2508c73c8d9b28721164708821911ee110c7365439866a0d1c11a9428a86f13c4a19c3bb08d550a60a981552865508ea148335068e08d4a1184f909d21164a1b8d9703a207746c9882f1b5950de0a98155042e23dc6d4844325f2391ca1ac1d1022150ce0da81990aba00a247bc15302aa23dc47c80289b5336a4221843f1b4136a66d484451d4950bea1781d103ce3572a17ce0d03b63562a15d42b03d20774706542b9c4607447275429866a0d1c11a942302a605547299429005206640e88e28a8530cd41a382351b6213e427483b908b63abca1594291c5150ae2ae81b4a84713e40a984e902aa066c01483b90aba116ca118db1285606d4714542b87723abca14c21311f2110476c542389d213e41dc845b284613a427c83b908b6085447c94291b4210fc6d45429877250a2a11c55d0772508c10b88f9285311142218ea4a84706d46c95421842a364aa0fc09102c117e62fc86050ae550761bb851527e24b6c34e86a88f8f1ec43e345e38e02178c27d541b833a066c12d54198a0642b2a0bc115023600a2a0ac3b9077a114a354c6030bee15ca350c6a10d5215caa08c5170a32336a112c0ab02d1087e1128323043d4f3e29593cf08e5503e9278f8f07ee49a2a06c3f108123d9aa05c0c507d611b29f8c3770e1d4a6628a9298a7a70d4c13393d2a3173d048c581e322694fb62cb81b884c71afc296872084bf098c19d825ea7d7032c31c8260a7cf1afc89753dd8d7e)) (q (ReplayFast.packedGroup 6 0xac3eb8ed1151a13e41a38153066a13c40aa8007087a00b4234846b0ffa08bc97c810500a611040ed8e3e80a7076c0f381f11b2e364c6cf8fd710421d32016c007087a00ac3eb8ed1151a01e427c834702a60cd427881551a9e11046b492f9045e0152003c07900561f5c7688a8d09f2054c2748155005a353c6b680531ab24be422a8d6913861ff4106867107e200d4240884b0fda001c3ab809481db032c06c4053805a3b4427c84f108d20cd41a381a1045e353c015821300f21f5c7688a8d0b0e054c0aa86730b621ff499c83b90bb20f340298028805b01e401587d71da22a342c3834702a60cd40aa802d07fa102475e8ea125f208bc0768ec90bba19cc677861881db13e4278862308d100b601587d71da22a340a98155005a369402b81db03ce07c46cb8d931b3e4be43ac8e811b42192c421402d8056079c01640538ce2241a016c05300561f5c7688a8d09f20d1c0a9833509e213a427a8155005a08bc24c942f1cca066c41088351be61304718849b12062e5441380291b1e4ce2016c02b0fae3b44546802d03b607c40768e42805b00ac837802c895f3acc2578dc4805b014c01587d71da22a340f8802c895f041471f402d805a151c7eb805702aa054c97c81db095e208441a85a91bfa200c75c44af82a605446ec812d027637dc72584af0246397424885ab0d0116a602b85a88eb3211c374842e8b5319c4421454780ae05540a992f9005a3a1c0ed8e3b0b521fb42a387d50eb250ec6e18105011e3a6a2a3c15502a64be47438151078e151c340858109223784091812d1bf516a696c87da811f197424040558ffa11a2029c02b042608343eb8ed1151a023c02b805500a6390c70d8e01285220840248b54811f00ac10987d71da22a340ed81f1011e390c70d80ed9d1620847eb8e01025a379a047c02b04e609c413281f103b6084c3eb8ed1151a01e40a98155076612043f5933b07c216742d4808f07724be47068e2d27de3852047c02b042608343eb8ed1151a01e427c84e908aa1ff4759808f1c5a3a6c7eb8df0811f00b41a38335029e0cf4096808f14a629fc5508673075e09744108e0a811f023c07683c50fa226e439e4a8d89f2054c274815502a236b46bc8ed51d860ff47758a8d0426388c0cc92f908aa10c44d48029009237b40ed81f1025a393c7528e94951b36b46bc8ed51d863bac1fe84f902a6053c274815503ce388c0cc92f908aa10c45468b87135200a402481ab1bda03bc61d4eeb82a605542208eab25f23b660f38e229da300ac3eb8eeb1af205540a983bb1db2066c01481e71c4601246f68ed1025a3822768c15502a60eec0cd802903ce388c0248ded18023b42775ced900f25084775543d8d3a1a42a10c587077617749a586730b8613e4274834309ea500c42086bb08aa1a4434e8616a7df066c97742978eaa0a5c13053d98d8e0be2775ceeb1db1380e0968e029dd713c427c829708dd3b667758d5d1ae2353c76c85b500f20eec01584f9068e054c19e84e902aa0764a178d6503324be422a8d6908824bbc12e8d81260f090c5f952ef8b0e0d0c27a85dd0ae61b9436f86909dd73b6401581db03e250bc71d8fd70dd2376409d8e4a817b02f42a24ee58d3a1c3a76cc7d7005635e40ed8e4e9da304e474a4ec183e23a52752ceeb1c113a06016802f1b4139960f381f11c29366e372870e99df0cd427480bc93ab021c9f747d78fae054c0aa89d525f233bc20784151d4933be6b884071ad1275601581f513491f5e01581f50fad15a62b4861e938713e427884689037021c40d47d79a9e270c6b4802b0fae35c24e1c02b02a6055497c89a583d23562340c05707c516060a9814f009203da22dc5dd269500ce0a9814f01ed00ae0198e751b360544340802b1cd2168c22d8d61008200fc7328e1107ea07b40eb8e611c6a39b4a0487651dd63a0c3e88df92676017c24d83e288b707bc0fb81e31c22398471a80491bba0544775845a80571a040198e75005635840f789a51c2201246ee402b80561a040198e7500f213e41a3833509e20cf42748041007e08bc70881d71c6a170c0e580cb27d6160423749a583ee078c7308e351802116a419c1ab045d00ae34080331cea366c03c8347066a155c2c885930b1e08bc70881931cca0ec4740802b066a053c1a1815103da07bc0eb8e611ac238d401e94091e7637741628e831bf20a6434180dd14ca2d845788837011e041c39e8832900f07dc0f78e6116423842340c0331cea054c0aa8681005206640cd8e1103ae38d2340ce6d006639d46cd83b91cca19ac0d4c7650faa1fbc2208407090100ce6cd807909f2054c2748155035200cc01483b9077639947348e6d08aa11041f889a90d0239c42158d6100ae201c3398cef1cf9201e738856b0b0e0cd427480bd0c2d1a062618e6d09e213a42a2853d13850f0673883bb1cd213c427a86df1d0612dc24989d4817b1b8c3874033806639c40cc8e11033638d43748806806706a41e080790b0e13e427886811ac200cc73484230bb219cc06a846e806700cc1fc8e6c80671a046b08d9b03323844019819b1c6a06a403c8587017a1f440e98e61134a39949c986e51d01269621483d4817b066c71a80610b5e0664708815302a24cec05e93a507c637e4741849102560bb4403c1d31cc11a060cc8e110336075471a43c182a6) (q (ReplayFast.packedGroup 6 0x2d5630a9070951b18ec2b94a53873e18dc38f444f8d7a4f42165c3a12809093e195837b07520b2c12742dd8896113c27d42db85ba0c9416d40e181c21a224d2c04b07ad154e2bb8552900f162c25f47a389a61bca14bd2d9052d1d3600e93508d03034c235458581a6001a24cc33d25e102b630b80ad0c3111ce09084ba878313c419e8720852f15ec1e3427980f2014e02982790e9a0f044e1800700ea014c13c83c11386001c3a6806d052d0f061e08e7503de38421e0c1f51db10a5e13c84f909e20a5c239427980a61a0413c8d611af2270c4d2429780a61d342de82971e760f040fa81e71c12388c2c989c3000e00340db82b1025a37b21e0c0531bf239d40f78e110b26270c003800d100e04b46ee4297852e07dc0fa8e60852f3b0473a40538782270c3408279052e014c24c86dd14a607c40998df8852f1b7c029c4990782270c003800d0b0e06dc340827900a63a0c0f881db1d3e397414b85b706322d5224cc6810782270c13c800700e2126414b800700e613e4278806b08e5160618c812480a71a041e089c304f2001c0298df91b2207c40ed8dfb1bee0a5c03a806d1c1616047008db71c0e100440d40538b0a0f044e18007001a161c0db868104f213c419e84f50b0212ec5468fd7052e1c8418c8b550f461c5c06c806f00a6076c1698e69093632925aac347067a01b413081c8951b161c1e089c3000e00340db801d0d0209e40cc8347067a0d0c27a82f9093201b40e482610bba15cc34f869089332a3424c8e34951b076c0ef8e608b030f044e18007001a161c0db86e9066a0d0c37185810581270e02289c287831a0453f83c11ac235640f28d6510421a040f28d651aaa13c419e84e909ea1ba436f84bb1aea36243908497151a19cc6b885451b0214f438b8d3e951b1a046ba849709e213a45468d7087831a0453f83c11c22387c7324a8d8a8a19c429e8d3a878307ac0f38e6107822a341a3833d2766459441a43c18b6e066c97786e907812a362788e83104237e427484f50dd239c425d8e6d092e14f42a28d2694ff50bc71a8e1103aa3582529cdfb026a3a4a019c04b0065275652989d51af11b4e36982fe906f1d2441b4a5394a6393c0ea8e2294a7078c0f78e0c93ab35740eb8d589387164c11681b4937304c4749491d81ee0b12340c6811207035c003468189f213c4031868080a7014c7254871807a03da3edc319024101e63ed807901ae36c23edc7db1af91f960a98155033601d401447db8fb638a40f38e788fb701e46d887db1ca639e43f280d103b635f23f2c0791b62055402284f902a61f940cc943700511f9603c8db10fca3abc0698dcc908702c423547e580d235f43f287db89f213c43ed806d10851f6e03c8db1008a066427c815309e2055401483bb08d601e40698db080f302344388dcd0fb6394c03680788fb71f6c6be81db1cf11f6e4388dcd011a1f6a438c4f9011a21c46be84f1016211ac034807890e302c427c808d09e21f94003884380ea11aa3f2ce5303be1f940ea8e991c523f5c6f786e91b51209e29081708fcb394c0f18ee68fb7018c03c47d78b7e0fb23d1ce7d03b6395a3aac0750ea91d663e283a88e9b1d3471a81f51c9d1d360ed81e31ce91a06034846a8b530c741d744af818a036224cc1f11c750a5e00d801d0b624bba13cc00704f203146a842799ac2001c13c8d6d00ea357414b81dd1af10a5e6b0800704f235b403a8073068e12bc6aa800d066a0a5c24c822e895f35740ec8d6489331ba47eb8d750262354a14bc82f285d09e60588498812b161c2ec405382623762015c6571361001e03c8053052e025400386811da9001e0038053012a0a5c2de802b00f24f3413c8593007e06dc0f983191d1d09e604a802b03d2044204ac00700a6066c3a687590fae02541fd84071d4102563eb875900a60a5c2de81cb047616a4311800703361d340dd80951d4212bc2d1805d13a902560aa815300a6066c04a80290aba1f5c01587590cde0a5c2de81cb04764f3408285a9000e0cd40a784f1067a13d40a884410eca1f540f487a30fde121429b8191074a0ebc13c88351e760c5c10684c10372000a04ac02b0eb219bc03c8053000e066c3a682970d0202542d447d780561d64337807900a6001c0cd874d052e1a042d4815302aa0eec014803f0fae02563f2803f01291f5e20380948eb301e402984f909d2001c0cd874d08aa0a5c3408105005616a41a38153066a05547558441225a0eec014803f045e388c1098b928d03041427c84f10d0116a6029829700f213e427881050b5236b4340d42108d516a60158053052e0414003819b09f2054c27881550b5200fca1980288b5307a46c9429780a60d1c19e82971385025675581e91c2d01561dd846880a7015419a8347012a08bc003802b00f2014c6de942b09f213c42c387fd267212fc2354053805616a419e834704b6014c19a8095045e001c0a786810abe23a443882130122386c48e84bf26711a0600386810e9b054c0aa83b9008200a2340c02b068e0cd404a822f00f213e427884e908aa50ac3fe846e8b5302540158d9703a2364a2a3c63904b9126627c83d91b9d025600384f902a613c40aa8199007e00a41dd846b00ab0354003405387b2001c27c84f1005b03542354007800e35c4768802b09f213c4234846b03b60414723400780f2) (ReplayFast.packedGroup 6 0x45e40b754d38f521df2a68c30d0626308aa67d4cf18460c3c63c54cf860a0c2461954cd90aa1d446f6544b8a120d8ca258d26a99708d411894c9808a115aa63c04500860af234dd3390d2f4edc6e7454b8d36152c34b54c586a60872321c63d0c85530e7ad866b1ebd53061608049057d52fea40870ca97b14841c6816e904f0e34413488787de221a9ecc0ff27b152ee18a830d18f152e631c93dea96f361c3828d7ea96b17cc68d54b38a6a033c323c4370c8e11baa58c37b075152be2c68589058552b62c7861ea723033c9c854ab821a042459f53918c72097a0d7d39104bd03ce07981af058552a64c7872b14194e3e103938ea94f45e416a54a5857a52240da54a38d5e1c62a50c2810d4e1a7c70342098e020822a4fc63f0c8a15caa4ec5610c31526e08c8113005152661b294129c7f1bfc71f549784c2096ca4ac5bd2799519e1b892648e474b0c28a814f2532519c2ee8722a927144483885fd28cd0896289836f0449524621b863508dd523e24584faa91b1df4a45c76902894306237846d087243029dac39927694b5e1cd92d6a9130af42cb82c0a90f0e6417b548580e6049a98fd31f1691520e311867ca9030afc2c98e7082831df43b48140a8ff188ca3ec8630e3145be8b786ec84433a54110547b8a5e05f2a3cc6c105f151de1f48468a8eb0e0c1c58caaa8e73a5410d41ed83da467aa25c777289551c61ca83aea8df0e241c58b4aa8db0e54747546b8c5e1c7aa32c7730f32087a6b2c51f1ac944dea329143226e3d7aa32d46503c607bc893546990462062a33c6fb1ab21c8c29a85b91dd5415e82b83ae9c2f1bec1b68e17046213a41598712a8cb3ccc0eb8f44a8270e441d741ab86da06aca095463802a009c07b46cb8a624bc4390863b0d95518655c862514ad517e0f881f503b646b2a2ec1d91e91513ea27877ca8b70d8c95854598bae1bd2a2bc5cd0de5515624486b90d3e39d272ed2151cba15caa29c3f51f01514614082f4a89f1da40a3544da5564ce2a25c8570e0d3d8e7b187051ec1359e7318d6703e635ea731cd631cc607dc73b544980ca0482a23ce631c72077c6b1544587ce510e2958468a8830c348ca543f868208baa1bc85f25dd50ce0de8ca6a85f03dc15e542b8b8201b40e54a8d8a6233bc54692f094231c9c50842a7854e0d32a14c7ad0ed950861b681ab01e60af29fcc28127f1507e0328126a82700ec11754058d5a1c629fcc6c105ed4fc68b493c10e3d4fbe03393cca7a71b046ac52d584020e7496a53d181fe05f29dac6c7023a0be29c9c10905b14d4631a867ca5f345a497c53398a424cba994d3b322d21f4c0e393ab264701c49e753138a264ff2987d3c10fa6071c03884bca5f31f4c9d5846ca54b0a0475787750dfe4a92977c10d0d5e0b6a764cec919514b5631c92e6a58b0dc476852b986aa0d4c52352b38c16354a952c2810eea0e5c3808e0686470c8c1d4529d816205b28b7c6ad0c461c628b2c5d70865457636081290e1d42b63528da8a0df183411950678c164a6277cc3e7085d3bae95d93189dcf1ab48974ed98dfa1bec6a54ed58a624f7a768c60920e13b260de8c109d870f9c2364e57833e395a760c1c525893af622292189d730ce415e4eb38e0208141a64eaf86da06b435382be9d5714ac9ef4ea58d823f2a3bcc53125e10b5e3bc870684970cac12582d69d43054c14192b2844b03cc1124e9ba75645ba74cd3d31d2b1e643b948378d0620da749c39b1d1f14c431a92f09d1701c40e54e87a5aa17d2078c0f101e600a23a6c39b0502175c73093090d82394c40f86290c5e356417b82f90e9a4d2c01381229be3134c6f84e83837a0c248ca4e818e6a281273ec34106660afa73ccc9f02162c1a73ac2850d2120de41b8db69ce30afc1608e69809206d2502ca01140a15ca732c5ef172d3986142869f2625397621c85e69caf0a0c0144e538d4e1bb2368c76d255605c2365c6d10d95392e12e8e4b04c1393e9978a349c870df47214e4b80da4f32723c5d70cf9390e1bd8bd09c7f0a141a64e3587720eec2164237846e0b1202ac3bd00a9385e1b68e169c634ab41d44e2d808e0f5a714c5310e39388e9718bde9c3f019c0e34e1b84020db413c92b9045d386619582509c2f08c4151c2a30699190e32185728d971b2c2b94e0b821e382628f816e9c0f15cc70081c505ed08de1a082369c031aec36285728c5718ac31885729bfb0f9c2164df78a5611ba6f8c3e7097918b631686330ae5212e1f8884a9bdf14946b0429d86b20a726bec4371af9154e2cf85529bdb0d6c8564de780d64fe2171c0e505c5373e1af8d9e9b9b14949ef4dc58a4a4c726a9c3711aa5349e1b18d2699df14c46774dc38a164ff2443c039110d21062da88409b7b10349da4db7806e4e4a6d8c361253936060258ef89007017c40142a98a663602070c2a901c136b62ca89a48fcb0eec3f2454d809a15326d4c51527e136962149328906301d44184da1809a45726cfc507283d365e28392bf283d364e3b387bf045d364635d86c50bf1363e2938e189b030e74067817c9afb504c22a4d7982124a926b6c11d261d3596991816e9ac311bc27285449abb147c085816e9ab314d41d087209aa71a943864d518c6a1c8a6a7c36d20ce0afa693c50902c133be32086bd0e3930ee2938b958d7e1c725c3c04b2311))))) (q (q (q (ReplayFast.packedGroup 6 0x554c136800f075a4352007c6ad29a2554c0928e7904da0ebc6fc90c50dbe003c86f81b103ae42c2346c3891ab91a26344818915711a2605992e3181e14c49928185168e0e241ca87210d5a188c1968ca728660c1413e90bf0f5e1ecc3d6876f0f3e041c5d783672ac25442083c265020d0cb675280b284ff163c30d42518f2e0872059c189016506fe99c877f0f3e189413681bd1c3253c2059c0b318ad069e13986252729041e0ff825081671e740c2868d01662af45a58cab2a520c140838367037e09f408481a705a906fe0dd81bd18260e440659342834f03bc1ad87af0f5a1dbcab092b11a95041e5d981a3195609f41828185169654a455e835b2aa20cb41c880cb01de042414d92a90f4a1364a7f40b3820e1e740598a7704fa0c140c28a350a4254a43468109034e0e44065820104b6548c72741a794ee09f41828a5728c2551c136885f156203e4aa29081265241da083c79d01661be43468a4706b2068c53b827d060a061451a95292aa20cb41c880cb021253fc3d29545053502ce98f83670d1a1e740c294d10f721bec80b80b3020e0e440658201069a525c12d801928061a24408870e820f5344a3a862504da06f407780f92a9102ce98f81850f3a1a34a6887b916aa0d9c4b58b07191e558c283876d2556209c05880b3072208049ad94d504b608c4a01861108b6204477240b38f3a06145839529263e1a34a6887b916aa558c3b692ab1aba14840b78101020e209c42c8c8f0a0e03bc4b4896506b61be4aa88bd10c4a09b4059871901f2422484083ab22d2535483b9069037e09240d387b70e9609fc41c547582822b8a98fc68d0f3a0614a68931f06d6550407c95452a7651d45b8553b834609cc834531fa9a21ee698f87b8a8eb0504568531f82824c7a3dcc72719510cb6196826d04e62d62346c79d030a555a196d47529a21a3455e8bb3182632ac0d181ff04fa0cb2346c7b9146a29dc523868d14ad1ee63dc956515c51ee61ad86f92aa21894a9d87b902822dc23dcc35b03fe1ee464b553b95a254ec583556582822f42aabcd4915722d1c6539501860a05023cec79d18ad535e2a692df26e20ae23cec3132a7a1e7280bc4e92a0209e23cec79d2a260d9caab831b202e2ecc6a581a304e6535a80bc72701de2ec40d182732272405c8405557aaca2af23cec1852a7a1e72a6ac36b0df60684aab804529aa4aa4006822704f6001c1a654d586d603bc1ad870d27721a4c27e94d505411e763ce83312a2555963938aba8f3b0e3c18d879c828309f407794d329e207540a054d384fa0d6c077933929a60a6aa78c38d021253c2ab0c76d0f4a5582ab1ca77191e141c6f6556186b603bc6f6829f09fa1a4c3875537a5564cbaa78d4a726714f6695587ad0f6e05b412482d48d1b1894290814d04fa0e1c37c82692a4e07fc42e877b0d191e766a48ab9168e319c6a3838d0a4254443b692ab1aba05bc9ec94f08d1b1e7438c953704a1082e13e9526801f003c008820b0d193bae0a78eeaaaa72f0c5718bd12aa6302273cd4ab1cf13bae28a8eeaaa570e14a9552c78b0e4b1aaafc3951f9550cea198c0e8e470e840a786fd06ee1c8aaaec3a127a6556e1318126aab3197c7c8555788ae06dc2c9870ca2f314b497849f1833e009400d812305fd251630889278d461c3246bc8d7128a249c4b589f1071245e2aaac32f0e1d524e0a886fd2586524a8bcc27d22f1554e13e94a3870a45e242fc3870d5e528c42f90beaaa3052c0a68a34aa471df40dd9522aa9f075c7c7554d870e528aaa5c0d7226d5526844916920ed551e52b81bd14ed55160778aa8aa87068c5d75541a0564b7c3864141870e1484084814102dd54fe3638122aa7b0daca89c38f2a2554ee0ff87b8aa730d4414f553785a605baa96c6b92a5954d624484faaa671ae424484b6aa631a4c375552f8d721b0c90a552d8d8617e2a95c77d0f624e4aa94c385071a32aaa93c1ff06b21d129c9c27d060e4e4a3b5c76b053d5496183829e815302a40b442918f2e1d14148821ca96b399468e8bb10be2351a732d4b50bda3992a5ad4b5175d548e3d882d49dcb0dd47725521860638c2a8fc3750699536e18194daaa3b164c30b551ba76e37b2a8cc30705b10cb6077835b02964aa414d84d9065953569658deca5530d6c07794d51bd91a3e347848b05190f6e27083da891b123434842df870e4aa416f541b873a033ca0d551186b654446a354a38a3a528a125c24b0e31545e2f486930e0d5456306867e96ab0dd45aa54a9a952281aa89c31b075d544607792b0aa1f1824385550d86f60e04655550b82160512a84d4fb089d541e3978abcaa0b1cbc68f54fb8a2253eaa81c51f1a7d54062f493b8a9ff1eb43db82d503fa06ec12d54fd86d61c3aa7dc60f29f31a8c38540b78a2241c438785fd0c1e02daa7bc5b50ae553d6288860927f953ce19882f8a53f1cbc6354e95a53e3a546cf46b184fa1ac46cf432d8f520cb2a3ad47517a20e1c60954f19a761c9c69f4ea587363a92a77d48b0ee11eae1818caa8ed71dac3d554ed86fe0ea2a75c22f29d3164ca6f54e78386096aa72c2870699538e118804529c316340db54df807e06daa6ec58d0465536e3e387cea9b314246f647c78f8e0ea2a6bc5ef22724b7c8ef4e0b870a382a3b1c04d0ec553563b887a9053545e6087851f05b2) (ReplayFast.packedGroup 6 0x48dc91084052461131694c8d53128a1c34a7d870b0a1a334467a84c5061e0c246338c250d820ad2262c4c506f62aac5d094611a1d1316262915319321b0469b87312a86319a262cc990d8e4e6c8a795a318c2131463355a383462e829cdc32f066220ec41882f4a2cf174c69a41678b16161c2e9858d0baa1b7c36b86dd02ce459a8a7d14d07e6453a8b3d5a320ae459c6828b8f04e656fc622918783460c4c89c5167a0ae568c8b39187273656fca88827316ca01f41898f6aa737063c82b95a3273656fcae0847b23f6199c94055c1976231a468e81a3239f11dc0885187ab46063c2658d30a2cf568c69a4f43a30e074c8e74ceb8e0a3df48b381eb2441310e3828f4282cf33ac2e98167031e34ba0b3cc4319d6174c2c685d50dbe1b5c36e8cf5099656d41868313193231641408166ab772e842f98d0e988733ac2c585870ba616342ea86df0dae1b7462155b189d615128d7c7291a6d3d8e847923502763dba621d5b11ec6063c06b91af062656fc62195baab7f0d94ab183ae9887313c621847509964a02addc31318cd46be91a921f245a3ff429e84411a3544d689a8f411ede074c7a95135a35e07ac0ef9134a35f455c0ea91aeab634e6c7b1cf632b5a477c0f39156ab5b07c40f591449ec73d047b78e6583ca3d8a675c58b0b0e163436f95b119d63994add95a92737035c15c4e6599d656c42c585870b1a175436e85ef2b5a4e6c5c484cb173d33ae2c385d30b1a1b7c675818f0e66415c73255bda43e074c8dc4ceb8dbe16342ea85870b1633acad841cb80ce072a675d5bb2b52063c06b873319d619c408881e5245933ae8ff8ff323da11042028ceaab7756ec09f9156ab7707ac0ea91af107a04d487955a99e823dbc0e98f53107a56a2adcc8312b671b1ca0155b18dae1b74ad895b2ab6f56d48c381eb2b4d461e3829186ab6b1c1491b51cf8e0a473aad9c5870b1a1b7c36e9183246a079490355b18e0a199494255afa30607ac91a505786ce415aad6c0a7046556ae92e870524b556a609b8f2cab4f3e6c3828f9cab4b4b4429f539b8a164e6c2a255a386d61c32ad0d45b276e05baacfcded2b3b4edc6ae559b86d63b42accc39f0e3d50661ad815ea7f301b49814df79bee11b29c7c31927f11d3618c874c928b0dd44a2448d86b65062066c0cd271d0a2e145848cab2f0d1c13c85e9066a08d205fc06b017d365e1af8d96ab2b132c65a5593870e2f2aac8c1e903a2471279ecf3d28bd563e36384b6ab1b12b4ab4558b87020df41bd8bd6ab133dd42038f989beb0afc6fa82bcab0f0d7c0b05585865e0be2ac1c017001a02baac0cdcf16d155fe7ad81d5233555f62c59548a8bb51748d381db1ec951760f8945caaf73d5c8cb81df23a955e628c851b0a2e2d12abbd56507a955d6277846aaae716541eb557186fe3572ab7c83108d955b627784f708dd55ae29584b8aad301cc1f64e2d8b8615ca6fbcdf707d911462288e2caacf07bc0ea91c48b371a9c2cd404d809a0f422cdc1ad0b3539762b982051cb955962ab83ecaac70ce419782beaac3038c07b555783a2079c7a6553b833254ea731c5150e250a8e89b82a31cee358c0f18e389acf359c731555389de13dc2345477881e49326b3cd6703e207d474b54338a5651da80bd433202d552602383d4aa8f0d540b0553b833a08c2a94c4ff1981548e27f8bf2aa23476c7ae81eb228154262c9861ea9ff011c22c500b842a084c80554f18ece0f3c81785950585535685f8678a9a33d6c0ef919aa94b16242c682bea927162c1ea5475898e333291cd0ef24720b4c8d542378a0613fc54d404d809a08daa32c38917ad51861af82711b2d3bf677e8f91088a3dca558c4e11561517e8a0919d03aa3d72a19d45f286607740f98f46a867517c7a881d91ed94f6607b94a48ad3156c2b453958c0618241eb4e5786de395c16082bf033203c279ed3951e9e074479e539583ce076c89841cf839e12da9adc0a100514ca62af856d0c3d4c7e2c98fa891ef155c47b52b18a02140c27f8aa28e4b01b43924ebd9d7a48b26cfc3611b3d3a6e933927f08063e32392c5311d360f241cd8724a17f16441e74e2d8b2238b2523c339065e0b124b2c965148d42261aa835306ae292a155d2e502dd0a8e15582a2846f0db4023804b046d405e80b9195233e07dc7a25017a02e3d7c0f08f54a02f078c0ef91dc9d2b0fb42b1848e9c9f01ac03694509bf310b42c8861e9593140427f8cc8957306f48d44ab189ca11a2523cadb04ca2b224b5c4cb17dd25a67f782192281259613582711589235e42f8f5d0272421a42fd1db1eaa04ec840449d8a2e127241cc4e30d211ee61c4814d27b11ece1d094928f4302442f894651b9d1d2e67785310e9617f498d479d87020dfc5a5474b816e5424344c32f0e4102ce04885f11d29003e05992e30a620e543908185001e1d2c3448b628e97319c5e1826d072a0d9c1d793b3072a0c6c13182c7184639e40de90c48d134b8c5e18531264a188c1ca92d71846098c0c28af5071206f408387a10f020cb67058c5e801f02cc9718395065a4fc43448531264a18ec0c287210d5a1bf40078367075e0c0416382630dbe39e4aa988d704da431486f8df90cbe075c96190e12162164c227400f81664b8c29893250c7606141ca832d27e21a2439086fd04c61ab4a6881251cf2)) (q (ReplayFast.packedGroup 6 0x270c6d74485a5a6018c07e84411b3103f6969926507b2204c37d80fd1b8e121477487e31cee04143348e511a4233b40ec84311d2e4c5c93a4485a4ca03f46e392d300c60f6440987e3020a212c3b287d10faa4cec3f790b90902198472a40fda5a603f433f89c31b5e12144258d8c9b330f6427b84ef08d6212e0828843109638e40fa80d11abd212e0f181dd01a2358a421cd9d03ba3662242c3d909ee13bc42140fd80c6192c425803525a6204c07e8e77090a372c0828e50890b018c93288130df61bf40ed81d91af63a5c98b8eef078e1f546898d110fde1ca424240fd8b4603f2425c05d109536fe6e58dc103ba36faa64c4f709de550a73ec5d71351371e38086fb2a3920de147883680c749941ec87010df6018c756858d1b8e53247584dc7a5a620742f480631d5a163438083490dfe0cdc0cc85b10ae600540da8235020a390473381db01a235aa40ec3d90fc713dcaba40639d4e204c2d180631b8e55b43f1881d1cce204c0f981f50cde3a246b593171cfa172a031c5a31d4e204c73381f303ea07743378e891ad639040319317106a39f475d85cb102a4cec1ee8803092237fc3a0c2e90e8155b602e933caa87041423554f78b62554a9a5d34b2aa5536e38086ff0df606642c685730b66173c30b82289ddf15ec2c18eeea39b00d48e654c98c2e19ccaa9535581ae36ca969c3d92aa547e62eb8e348d2b0acc35545eba5a614fa1e1c57b0d06172c40b92d926aa47e49c083c30d2a17ac6bf5397a72e200a9ddc8170aa549d63828eee9643012459051ef8bae32fa409c3ef102649d43b391ef27760ff41fb8ea6a77735cc1f88d6aa3df204c1f792750ece47bc6b78ea308123afa93ac3ef0952499627b84e708aa270c22948139026018c27791ef09ee11aa8f7c3ef23de4e1c93241b186920cdc0d881b70b2608d28f7d1ef246a49d47569337a46a06642cc8e2d1ca2076c73b5275a3de10540f18ea7033216647168e488beb176c32685f4a4cb47bc1f784a91ad548de6af81dd1ac547be8f78407081e0fbc9c38d72a3330bd48cc51efa46a47bc6bd83ef270d48d60cc858d239d466637f86fd0b7e4662918c02f266d38b638086ff077638b22f5c5eb000a15523adc75b103148861fa8db6a40719bc6b951f98af6103c9dd51ef88123b5a8e7c7010dfe0eeca7b51cd888a0f1a8ccc4ab0da9453e06a956c805b13dc277802c9fa339240308ebe9e871c0437f8199077216642b9457d8afa10fc1e14e7d8af615e475b4e65842a3f426a7c31d282533ae1bf835104fa0ea43dc87c298870dc42869264904b0e54390480582124cbc183948c8f430acca64474980ca4fd22a5c343067a0bd2262c445006a209440241a5826644520b3d2370b16161c2c686df0dae1b740d2854b02ce33ac262840d2b52399462144c5ab6e56bcad341678a9606943d09237098a059c2c585870ba6163436b85b30dba1d2473e93ef0d8e1b046a78dbb24e61c1493a4e7d9e86460c0e991cc9a9f56ac1f887350e4e1ccc6708dc5199617b49404749834a13140b3858b0b0e163436f86d70b661c9c39a87491a9e458cade883d00ce4f3487f86c70d82336c6dd84952489353e382866723dd1d260d284c50e6a1c9c39987a1246e1b5c1f987490bda1c1433391f902ce174c36e8dbb0d7e33846e28cca8e9348dc1f98405034a131439a87270b0e49ac0b38dbb0d7e33522a5c6d70dbe161c2c581a50dba453c91b9221080a48b43829230834b152c3d09237098a059c2c3858d0dbe06949018273170608cc0538cc908ee199c91641a58a961e8491b84c502ce161c2c681a504e607945c18233014e473c66441a58a961e840b385870b1a1b7c36b81a51706353c1898c36834b16342c592370dba161c0b384c50f42152c3a49199034a39f461b81a3060a44ec63e83f30d8e36ec89e41a58b1a0694799519983d6103489d4e7d8dbe1b5c2c695631cfa0b0c2a587a1246e059c2c585d5007a020c031806900ca019c12d945117c631f40de919907e6465a3a4d2070cca47ea2a5c7a1098a161c36f82770a961d24901830916ea1b043978bb88e9313143d085870b1a1b7c36b8d4f04ee1d24901d1df0cca47623a4c30f0612309c39786c1061e0c2463892351961152e2628277246e162c2c3858d0dba536c0d2d237098a162c2c3858d0aea1b7c36b86dd034a481c8f691df2b5a0fcc0e98f6123ee4684ad98dba834b06940d185f10cca480c8f383cb0e92152aa6dd54329b6458c2028110aa87460ca6dc66502214e6e01e89308f4313140b385870b1a1b7c36b92991aa62514a7d870b0a1a1e849cd94db0e72315aa6dc30f0346455c2f887391a194e6e39c8b9e8f432dec1398c2f19822a040d187a0a46f059c2ea8cb50dae17542c384c5246e1ce49cd872f2a86321c3608d08a7371b5c2ea8587098a48dc9cd873929b6550e385850d19e5536e13b94db0e5e3422a6dc37b06a21ab435f8cff021a536a9cdc7392736311483a8c40a737354c67b5237898a059c2ea8735196948d61408eae99d733ac8b181eb1ef1319e1868c7a898b174c0b384c5062a3342262c4c50baa174c67a44c58dae1b7c2c586dd098a319a8b3c27107511f3e08687ce898b1b7436b86df0b0e17542c685d30b16059c2629167229e1c1490f8405245948869108705243d453eada923498cf) (q (ReplayFast.packedGroup 6 0x48da0d8cd631af638b4262406d800a01b47a140fd9cfe076c72c406da46a53da004c07706920d2c19f8d6703ea0a8a002c199001201b4716857501fa48d40d880051026078c7568e77005e10fc1e386692669078e0cc800900da38b42ba940301fa48d40d88077000a204c33081e324624b6440b81f51ace0bac74285a10b95078e0d881f51ccd01b607e8009246a06c4002881300da3ab4017857f087e0f1c3ea87ef22e501b60d8806d03c63902036c00501fa06c4932843f03c607dc71e864d00d90f0e0ed8e5081fb03f400492350362066473b8e7b03c6164c7168e3881fb002491a83bb0362499437f819903ea076c7748e511b8e03f42e19214801306c400483c31d8a11c60fa8e6a878706c40048ea3005e00149328813033216342388ec70afe10fc1e387d510460f0c10685531d96199424245538c9e4f6a1e1c0091d4600142388ec7087e06c401788130afe0f1c3e8858d07621c0437f81991fb220bc00a85730b6e176c7228ecd03be0acc74641b1800a49940048813033206c42c692351d460f0c2388ec7087e554c242c7010dfe16c42b98e7d138d11c600492351d461634002926510261c0437f86fd0332270c6e384851b4e3b2c2208e7d0ae616cc2e787871d9d0f0e00481b1246a39ac00292650c9619a46e38ec6836306c40048ec51cd60f0ca6495528787077472241b1833206c41e184711afe164c7169236898b07746af447188e213149aa84710aa6131477a857b000a4994220876525b2205c2aa866f1cf5155640985cb0b4a155472a44c587761c0437f81990b2638b42b985bb0989154e1dd87010dfe06647588eb50b2616ec2b94471833211c475885931c5a15f2238c8130b3e001432a857b0b96205c96c876503324d544e185931c5a210a1e1c1b107760014932870106921bfc19f81991dd23ab44e185931b5e38b42b98e77088239442dd8eed04ba4c1a0d8c81303620f0c2388ead01aa372c06b8e7726ea36ba238c069007e154c75a84710aee15f672081dd1ccd15de0cc86ff0e020eec2dd85730b2e3aa475b80050cc215dc034881328060b242be8c01106a37fc75d85a10d06125c313457d9cce07cc74445558eaa18e46874553800a10fc33085e924ca19fc68744c59cb2077473f44718842020a036c06d1cb50f0e00288131af635ac330843f07861d6c59243c39af616942d08d5f1b1601d441a8d66836311c46b1800508e235ac21f83b11af6167c32786230bd249944098349067e06c433c8bf90bea09746b3806f106a19346c583c31b0d11c6002864f0c4617a493288130d2a15dc2a986790afa10fc26285f501a211c42cb85551b6917d63118349067e09843aa8bf9048e36fa2bec64f0c460d2419f857d01a209843aa81dd1c8115f62f48349066e08d46d18443042e2e622a9c00524ca154a2aac5550af9154e32786230bd2399c33c843f1a1d11c601f81b5041a15dc002881308e2368c221855328d217d2238c03f036a08342cf8577000a204c21f85f508e2205c5924695800a193c2f48ead087e188c93286791a1d176e2ce85b10b6616dc7658ecf1c8a176c34181950e7d193637f86fb0b2e1a522aad2d9277506c611d82430eaa357a002c00903323afc91a8ed7000a3b6c2c98e2d00c739bc0ee8e48800b018c0048ebf246a3b5c0d88edf1d4e15ec409864d1c92500c03a8c0105920bac7028ee30d0616840028edd1cde198c2e58815278e1ad42488497267e3b4c21081f51ae500162d086830af60ec42ed8553102e4b642aa8005270119360048ebf246a3b5c0ee8e6e8363002475f92351dae1bfc37d81990b2e38b434a8e4903c23a4207ec7010df65422036c7050df63442031c0091d7e48d440d8ed68013204c03180fd00da3b5c2d1857b0f423b7c0d88edb001219346d5937110360ac46f5922125b2205c73786630b95206e74881f31cdd1936932806301fa01b476b87a11dbe06c40048edb0b46204c2bd91cd25b2205c22286fb172634442f785ca8363204c4e185931cde07d40f981dd1ae63a44724803f28122c840d88ee3106e37aa004c20d00c603f40368ed70af6204c76d881b1dba176c32680091b56111474391cc801303f476d806d1dae206c76e864d0bb6018c3d08edf0af6168c1d9881303320114737867903ea07cc0ee8d731d223924a048ee30d06154c40b881525b2155499d8db70012219c1f1880322ee37ac2488e05017e372240dc0fd1db6018c0368ed70af6168c4098e6f03ea07cc0ee86631ae63a4472494090b7a3b8c79d93971c091e8673781f503e635cc98b8e9080db03f440992650b1a1e842428edd1cde270c6d5881b1b921c0437d86170dfe066440e85b700da4f342b98015036e0c647378337067e33b240ec0fd24ca16343d084851dba39bc2f4881306920cfc37e8e4904ba090c6038be912421c5ca6d47a187b2554c07e8edb0b1a0f64409870106921bfc19b833f033216c42b98015105e207473782350f4233b674883af074e175c4bd47a181fa1bec3d08edf0e0a279a40ec7010b6213dc27786fd19d903f6031926507b2204c38084f70dfe13bc37e819925a603f42c685b10ae600544178485103a33b6324884b819611aa40ec349066e08d440e843f1cf9207673d881d020a39540ed80d11afd121638086fb0ce6185a07ec06301fa10fc22084851dd2) (ReplayFast.packedGroup 6 0x1cc42e74627819e0f0c313872913d9189e3ea89e6898b0c6c6cc44538c4e285c48685f11395033e22989db077e033a229c0cf098a149c1de83bb08d600740698543000e0a8a170c0a725e9033e2b2856b0c92033c22988db14360e3417083bb077a0ee442589091222204423584550a56149404689f513b6258444e835f0a0656740b0496185c20ee41de83bb1222204450849118aca15ac0658648909715942b5864905c2032c1dd83bd07722044053845488a70b842b2856b0c92033c2ae83bb077a0ee4065881108d61154229852b0a4a023405280a713b61864425872d11ce27fc48888a706be05843b692ab1c160644a9e8978909737244ed42e18aca15ac32483bb077a0b84292884a8aef001411842e185c2154a278c47b08ea271a170c56b0aca258429289db08ce13c427086490aee1bec2b585650aba00741c8836b2772186c100834d075e096c17093cc92c315942b58649077a0eec425493f8aee276a059c35f0165245e0028349066e08c2067c3bb077a14cc067846a898b19344ed81f30ad615941dd84c50e2a1cb439886490aa626c44cb80cb06d638d41c88916898b131449f4949877e276a49fc64d13b607cc1df89b6898b19344ed83bf07720eec216864d13b615ac2b286490aa6286c26280cb07220dac48bc3af1022366a2bfc13920c10efe1df83a104c60efc9e983bf074214d4013801d024e03240be43bf8786009c00e891712c23a9409083bf0a62372c28d893f132e25bc4a489f5098e2014077889d103615fa49fc5311b96146c1e1893f0ef61dbc4b187391269258e246873912c6206c4424dcb8786376c46d499d8a0636aa1dfc3bb077e14b435f84c08aff1ce42bf496392c6265a4b0c917078625846e589638e6626724b0c917117314dc4ab45758aea258c08588b892af42b40c8493fa65e377c1bf8956922f232c9718ea5127e0e1448b493f8a3614c441286ad072a098c6ef877d0f6237fc49f939312c137fe1b285a89bbf4cbc6ae8962933b1ce44ce4ddb8e7222fa6e5ca170e6e265a6e4c5031125371e2018f729b831b746ac4dbf874a06426d3c4c71b4e55c26dac3a104c536be28084ff133a1f544c049178712245a6d5c53f25a212326d3d2e50a7d368e1cd831b0d823666a7995129b1b0e24acf4d87861a068c13e92a89b0703bc0a243c387760ef429883c2911b140c27f888c9adf3ae41d74791800a1e426b3c6092531353e1ba860b0e1933b61ba90bc97f3068c13891388fab14443ea4b25865e3a3a590d57102165232508c0a508a9282e2eb8082935f068c10d4921872a098a47cc10920b523466ac819090d7144c052816890cf0ddc0b44843862e26ba41bc44121d920d6288946690471a941b882c0903b0a041cd947890371bec0a785152575205e1c782f4902722244d4809111e91fa64d4847913611a6644b810b10d51a561cd938e8c9b1a5434c85d70c991f561de83b927951e8628693e282e727ec0b989748d3314940f9856b0aca0eec1de83b908d6015406586490e7e063c06a842f0d3226c23c3c5072b3d1d6e27885448e7f1434a00469993661cd44bd469587760ee4216864c8cb3143c2a2464d83e626b2313c627138e17cc48446278bda17bc47c45f583d207448e544b98a4612e22edd1f7227a08647f545cf8e5226722cfc3912685167628685998a4615122cbc0d520a115fe39b8a1683e707cc1f7801d002a020a2bec213202515de26289970e62286a262c739098915d6084810d11a1155629684fa8aa715ac2b2855d0ade154c5028a111415154e2a9872d0e52285a2a9ca1b0e662882262c72d134507ce0f983bb077213147ba8f8307e23e32262c3bb077213141fe8409248113161dd83b9249a0fdc93344818a16505202ac52500a907ce0f983bb07721202242c40f28a512062408f7107f23dca240c40507e63e020f9c40d03e511c61b28d4e888f1fa4223442587760ef429980c908d50f0e31a846885471bf429392ba84b35174abd41f387760ee42098401247d078e2d0840b266101b62ee85e104c1018e2ab85610c3500b63b380a70a99002628694fc800b00240028e911cde01b40f98ed6800b018c0048ed3000a1d8c1478f430a9a204c1598edf1dee39bc0368ed70af200b476e865704b21bec37e831d036334dc69a872b19a100b62dd85bd0b723afc7e8802d1dc503f636184b680c7018c00284250951018e03180050b324d046b34063801200140318599268235cc0fa8e6e80c700147a180630b6e03f2031c00900c61ba476b40638012018a07ec0091dad00b634193a526ae1a62004c009005a001420e93868013001400480fd03624cdc0028f431d8a16dc73581db1c8906c607e800908e2066400285991c5a171c15180fd800a00242cc81991ade48d40d8408f82ae0642004c3d90e0200141dc86ff0b324d2c0028f43011e00246b192030cba35ec2d88d828013023c004866f0cba03f400283c31e85002604780051e861d8c0f180091ced078e2d886591cfd023e0028f431026078c242808f1cee38e4a2390b91fae1f7c6ef87ef02761204739843d0989023e0028f4303c6121404783c38b620f0a047c057000a3d0c2ce881303b6394472c81f107c238f43ef8fd70fde376c047813b087a3934262c4250ecd12161ec94f71af50a8e004876283c7171c00287630012)))) (q (q (ReplayFast.packedGroup 6 0x15362a6931f057125361ba8ee5128a4b6c2ff8572902716e496d85dd102525263608d8e927f16c49d749378bba16ec2b949359b420442497c4d50bae1baa055c3cd01561152484c3450df60cdc00282bd0d550aae28d82ab0a7d23fe29884390c7611ba47ac04708a20f5c378c5950e25005600a86f091e3005472b48e7802a3972078c01501e11d2e00a874a91c30054a4d48cb802a54b2461c0152a5d02de00a80b6917f0054a5048b3802a527a321c0150c85229e00a90c08c57005431548a1802a2a32365c0150d95225e00a92a4889f00542274893802a364222dc01508b5223600a921491130054703462d802a18b2442c0151c0121fe00a941690eb0054a0e46a9802a1aa22fcc0150bf11a8600a86a0909700548c840bf802a02fa415c015284d206e00a93528e2300543884813802a4c622b9c0150ae500a600a80288fd30d946b747d58a5a2e523dfc3fb261655b2340c04107a10f261e482f9038d193606f93108abb00142ae8e131b3a086473d45cf8b6e4fba2bbc00503d20774707456b83d207447284565800a356c10a8d7e8abb00142b2855d1c55159610a82131b6512060028349066e08bc3df84808abb085c6ca44f183a2079c6af4499800a38e470981d51ac5055600a839704020a043ba8ea102aa565ca6380291c9e539a1e1c3e9279d0ef61a083330579087e2d981670bb1065e0cb8110813b068c10f409b802a026c9ad4097802a027404b43bb84e209dc5cc42a3a8ea333a0f9c0150b26116a0b9c01126f1033e0678173200e10fc7ff41738886111492640cfa502404c220925a80ab031c0c84027a55655c200ec0c7073a4c9a00ac01d00aa05cc4ed83c30b9e00540b9801d12c50056013801506ee145485680fb077a05a202ac0cf00aa07cc32685430a82126415141f3929201560678055003a24fa0a0c39d25cd00ae293871c803b033c982817313b6007439689ec803b00744f04023871e13c200ec01d0aca008c1b395130ad64bb40b989db0786033c2ae80151c8e020c0c48141075e0ce401581b72566212c80b81f30dc6518c160402b80460d9c0a083af0676033c1dd802b045d050606780231c8e06240c283672a260f0c180831d0aee26dc49b88c312b205044444577819e07cc374867c8adf028c117456b80460d9ca8980cf0aca0e441008e4a89e30c5c415445388a645148ab81f11e81114e2298f6f03ce477a229d5ad03ca3d82212c38d1ab90efea1281ed83da07940f481d1235907b62b781d303d90ee62eb86f284af032c12f40238046033c1dd83b904ae0ef606783bb0057034c236402382e6276c067856b0aca15741dd801d077a0efc0118469156237dc2128531016200ac2bb84530c3e0dac0c4870f0dc607cc47a89a9136e230c4448697104d114e0b989db077e008c01580cf0cf500ae27887e880470efc06785650aba00ac011867b0bb1008e1df802b0ad6157430d861f0312008c0f9836b019e0eec3718ab10e1d008e00a8023015e0f0c067855d136e204c7f6900d0e2e403c36f8ff9036a0794088402b8ad6157401585770c3500ae22983bf019e0eec1dc926b2522494494483f50aee00ac8ff44538bd2033c33d85e9019e0eec34084528aa7086410991fe877f15ac2ae87d50c3605cc06783bb0d02276c1df85528fab175c2bb468195624ee22bbc0cf0cf912061a4857688cf0fec20a8f7082e7033c02a416b8222555cabf40cf82d6276c0c58681019e05cc0b589db09021f5440d850b0bd209e4151846713ce0ee41de850b08aa02343268d270eda4aac43a89a311ce55c426889fe90eb193439588bf071a3574268898c90371a04067817302d6276c240850b0bd209e415187d5110a228439588a68ebf079c0e881e91ea105ce0b9868182d6063c4ed417382e6261a233c16b030e276a0b9c46702d6276c32683bb077a150c2a081870ebe05cc340801d000e4aec19b8349000a08ba0b9c16b13b61934013801d09a2048c26a80cf0c4615ac2ae8015004602bc30f80070cfe4aec37486dd068a0cfc17c808313da036439580b102e623823afc16b13b619342a08543019e007400a80230df645d495d80af000d1a6636e867e8c4f44a489c81db1e6915be8ca81d723b9119e31a80ce82d724243988987030a033c31389090a3205ac398898708ce1ca42b788e10312228434c853f1b5620244a692ab10864cbc4ba456f819e189c484851902d61cc44c3846706d60624a8994630d3215bc18e882306720eba34cc4c303e647e44d6456f8a7e202440592ab0ede15bc24688928adf22cc997892e88cf22340c48dae82d724243988627019e0f0c2ae83bb002a0ee40b581890b9e260494c881b20ce42b423a867308ce14ac47881b9126a25ec21881a3000505ae31389bf019e24244b7872907861594013801d002a15bc0118475030a05ac44488a123f2134ca9e86390ebe048c34c86d5112e21fc95b887482d725bc0b58185119505ae23a89ad12120e343948519019e47e426985d702d619fa2bac31d0d4a56fa0b5c16b02de1dec3b78dcf13ce182c47f416b82d6042c2ba953d13f525be29b8963884a06424b0c51501f605a2488ce312ae1242648480ce921b075c7ed4909878627b246dd22b24320fd4911489da3fa479c1fa91f090870d94421484b93661ca44db45cf8b9e288439b89a28b9f) (q (ReplayFast.packedGroup 6 0xeb612e819b03320eb42f4855d01ae1264278856503b6383a1d6c25d0aee092c2d483ad0dbe15ac37d86fd0332205c50e8a0712961cb438b81a30c32284a40bc25d0aee092c2d4831b075a1b7c2b586fd102e253c4bb8a0d0a02361c0c488a2902f15b42b3855f0ae2066439487270e2e250c50281a30c3338ac3398e2e8b53097419b83ae8aef097419b85a88ad7066c0cc8e851c66074472f43ad833606641d68e771c26075c71c43ad833606642bb856b1c4d0976009819d0036067c010825d06d6285c1a68279000e17a483880ae84bb097430c819d0036067c1d6881684bb1864414825d11d6241c485836504961ccc48248eb91d6175c43648eb833606641df425d8c3209740cd8199077e17a406b886d0852175c15c88eb142617c44e448eb8be617bc4e2486d8026006c0414829833a006c0cf881792060d3230cc25d10520eb41b288170c3223aa40bc3650336067400d802513fe21b406981850c32096c40b892d115e244c090823d861a08f24ffc19b0332086410b89fe90db066c0cc886d042a189c0ec8fc490db066c0cc8fdb1df607547e34829833606740cf819914fe0d3212ec27904ba4b0a1b4d13103ba460212ec36906ca066c009801b03320eb41df825d151a035406b808307de10a41898025002603d40cd8829034621b484081d120f120a60cd8199022240a489c906b22523f248a6824100b600c44144a8d86ca0eb430c825c93ff3ccc31381df224d18661d6836906ca066c0cc8619062627ee31389479eaa07548ca46198336066430c862703b207c47984619804a004c07a819b034607440f3886d1e1509760cc819b077e15b42af894b11d606140c7894304ba251c89a86190ce61ca40b5894f0a7a1c7c36e9510928f06640cd83bf0026006c04188af0ada157c00d8025102e175c49681210c320c3408490f284bb06640cd83bf033a09941398913128e096c12e80d50ce644d24e8c509299a1c1a029c19d033e0d9ca9d80530699185630a83752a7526de0cd801b004a067c0919487024d1d663ac89b7143926e64cc89930e4e267a40bc19b003600940cf838f13f6205a4dbc72f142523e635794a2919b0dec1be891490f7066c0ce819f033229fc1a6849909e2375a40bc19b033e205a3d2c6af13e91d663958735143111ce44780ef1275092e0c5888f031e092c49d8983030e231c4f1837f030e1cac284959f13a2006c012852309a2151427189e912921afc23942cd8216268a149c293059a42742049092859b0fdc1fe909485273c4c78883f11e29092e3d084d10496061c463424b93a224ec261851f0216062c0c7888f130603bc4db4249860224b40bd836b059905ee510893b02f6223a11ec109037a431a0bdc19d0526067c0128013144203d418680ef1bca0d340cd907906b6052c13e801b047a092c0bd812120b6042408682d311c621ec466417b86f2066c83c8de3073a0e840bd892b2036092412087450eb1092e12583930742267a125c01b004a048482d810911c60e5445d423d81de00940098a2101ea0c340ce8293033e37941a68379033641e40cc906b1bc60d6c0a5827d047a092c47c945b0eda4aac3db9339118e066c4dc907884970c340128013144203d40778de3033241ac0cd9079033a0a4c0cf8de5069a08f41bc835b029609f43d286930e1e13f42868ded0eda4aac42c87ad0f6e4ce412589b987260e740bd89190492406a125c379033641e400d8025024222ec469905b07221464169824b11591e961ad80ef04fa0a7c3d2898325560e4c99c88c691f3006c01289990726048447c88dc847b0de41ad80ef04fa06740cc872b0e621cbc11e876d0f4a1f0c6f6815b2a720ea427e808d0d26084c387822f121508f639583a506f20d6c077814b04fa4aac3db933913721dc43b787a90f8a54e41d48693047a27fc387850d03220e7449249ff91ba0e7449449b986b603bc6f6815b09fa141c10889e325b626ec47d860d13b921ee35f9090859b0c1c18589328527004c012814f144203d443d893b004a006c0a889ff0242066c0cc82931c7638546fd8de105a60a6474f8e9d0db226e2149c19b03322a341498df3059a3832546cdd9059a374a43dc02513fe004c0a78a2101ea0cf443d892d01de378418883af12a527fe19e81510336006c012819f13fd28860098025033e0664a174a1b833e06649a3892c942f053c37d8377258521b647580ef10d9284629393c893ff0bd44fdd53f05ed27d613e95188bcf17dc4fa92f109c213b496d83330bcd27d6197833b25b613942f346cf8d9e26b24f6c06b00e6204222dc45b1e4e43b409c905e88b7116c78a81332115116e097812d1ed10986130845b04b5279e29583e726dd2786a77945a93b7146c28184cb1b55272e1c0837d135232ba409c8130e4123c600f801911e11b2636786c90ae5271e29289bf8976138c2a249b78622268a4d9c3e72ad526c635f869d0c8226b20f9c201264e096c96081f3045d26b6296871c93534b8c5e9427f8a2a4a646d4894d04fd268e1bf8997a91a05ba4c6c5270a1a1c8440992f08c83190431d857284570ba470f4227844e08ac1a6498785a20b348d24981a1ce0b3c862497b8a624caa4bcc70f09c213a439092c3089d25d6970937692df0fec23e93452679258e1b889598d4a52fa444c56106320a042b185571111) (ReplayFast.packedGroup 6 0x260c162836f0e6e281c39a85d7140136be372813121c9186630c89328ae3261c2b849078e6e24a2466c8cd120d24ae1cd892a9b5706740cc93fb031936868c58da123a207547d04da183de075c7a94d9d83460a824bec9990be625f250bc18b004d283650b8190940f240c0134a05874a267e2b889030eb1261e00d8025133e0642495c81f0d824f4c4c346b186a224aa2b8c56d0ace157c2b886b1140a263a187c30f28c12816506872f140909762b685670abe15c412e898f1d02281a6cdc0911d32373a6ccc0a5262536564c9898f08f225f2440c8ed110202444be4a138a46134498e499faaba0b2a12ec99f0e6e09724cfc9990e72284a2bbc5772951251e510824a927318d476a4817873a25722bbc577102e267a313c19b0332189c49c89469b231dbc428870717622aec6e78d1c9b1f0dac05b4d6fa2d24f0438e42f18cfa177433f42ef85e20bbc1a6400b80b2021c00540e9850e03a26b1c9ff1f6216340cc8dbb0b6a108c2ec945511cd1e5603a87949abf0ddc73144578b12161c38542b38566115a6adc011001a049a401c803273e36da5ccc03f12612e563b182b8951b238415441f3872e080412d81c30df60dd40f9884b02a653920f9c3750df60e5c1009597260207ca53fc3e727e52876846812d1ed5154e2a98fec917f0c6445f491589da2452484c6ff1211089e00282268157144c055475b89d21d6a1e5c0370795121620384848f2b00143ca494386e2250a50dc673258d28661b3941291e30044478464d8086193240ec319103927fe2c694de93ef00146ad49f1800a384a148c359052106fe1c181be93d31bec775424f8642093a45fc397117d229e29588a6809b42fc02648e78c56239a4eec30729a5069e1c181a6912f0c6444b46cb87361b2a4e6c52d0d921c824e4c52d138b0dac1ca8812937f0a24348481390264c924ddc52b297126e6356955e936f0dbc4354987833627c24c0c0271249247e1ba891e92ef029c8374975833a067c37e8395069925861b3831d1441257637d951e929714240ce81991a4e37b404692bd126515be1b9856e8db31b6438e47598eb226e24a1c19f03324d1a49cc19b033224b631381d103ce3d1a029c053031924ae1bf95211c15247e305953a922b13cc22f84b68d631ac44cf872d1325244e0cd81991f8e3f6c0e98fe692170f9c4ba490792a60e0c48c49039886092a47dcf4b03ae3e1246ec0ef13c122be077831313c11b4e0cf819906da0af230cc6191285009e01384d1115e009c291888f00260664010824b14420cbc1b688dd0da6242c98e89c9015e4ca404888eb12e20c2c7fe8d97042a3f22475c19b033e1b1c17b48dd849622bc510836d065e009c13188dd0e56243a46ec24b115e28841b6832f004e148c447801300421cac131931d139a02bc99485f301220c547fe48af915e23aa369c37f07020dec46e8a1d0da625c2475c0270a46006c012824b0632061c09089be915f0c04013888f04960c6435f86db11d625c41bd80270a46223c0098025263a22bc07b88c691d70c042918013004a1cac4bb931d06f6273407b9461121e231e0cf819927c9009e01388c70e6a2772463c8c7164a092c0098025033e066451080f7058a1b6c89748e3858a1b9c15e48b58dc21b641614027849627dc463888f116a0db42b588dd11c623ac013876c91d727242838355033a06640b0808d045d238e45a836d033a0664053822e916b231c4fb888f06aa25244b8837b0616061c45a48c78496159c0cd801b004a15c40cf88c70daa0c64510832f05ea234e0c38122918f092c012801b115a049c0cd8199118e25c44fb8a1d0d5e043486190d303a2439a463c72b13d122d648588dd04e22442457c90b28c22722456c19b063226dc17d48a983ae357a451c51b265d21de13383a88ad705442b546d38732066c0cf811d0da5219e288950e9053099c6cb48178e522662358c7390e62286230cc737129515de39b8731143915ae37e83a12585151e1cf819b033a151a24cc51510cd0a76009802512c109763998992831b09741c7829d065e0c7424c818c8acb06f408490c48abb15742b2898121a915961698987232915768f1898721cd063612e829d071e0e544bb828f065e0c7450d89710e52259c0c68a2089e325dc3948966853b09741c9829d072222b445488af071e157445a429d853a13c22aec19b033209940de81a3224d13c612e8395071e25dc19783ab093306240bd429d89e209741c8849911d20e3c1c8891512261be40a68393003600940908109053a1deca5e429d871e0e4448a830704fa0d641bc87a70e8a0a741d590d48933126412e838f12ba1be40a6825d06f223ec105893a893309741c7849912b913c612e8391071e0e541c983790aba15944858a1d129623744b884f1125115962b2825d07220e3c1ca83790dee15ac0a6851b0aee253c487897712560d740ff85a984fa1d143bd932e8aef1ca42b2456b8aca09741ca83930e52238a2b2c24b04ba0e441c7839507260de44828a0d11a6259c49284f1128515763498da904ba0cbc387851109fa0e441c7839507260de447d89e90aba22bc496893910ee02441d695868abb231c1ac86f9029a223c48f895d137607fc35844f184fa053437c952709331dec99c43ada89a1db212ec57704ba1bec37e824b075a242c48787291209))) (q (ReplayFast.packedGroup 6 0x148c2a2862d87ce2044271937709ca511431d871b01aa18b477c858b0865223e0a683b7076a137c3c1816e911b148438c48898d7e4dda442c4fd27c5220626a93e290ff0edc1d9810f093e1fe43c18e0a8beb0edc1d9810b093d0da62fa836890f716d4236459989a2166243ac201299521b66f6942913e91eee1da83b70f75212e28686e70dc21c3c19783d2902701bc41647138a1a1c4a401ca8715121c9c5454553a016154a3acc1d303ca466a3a5c06908464fd2388c60b0cf51a261ca836b0a221a22369cd5b2715125e24b849321d51b2e103808a8d9314949d846a9987a03bc54746a18b1e177c02940138026363a0f9c01303e51a2600988128c87004c4e2464180262722316c013139918ae0098a8c8c4f004c49b46198026190230ac0130d9117e6009894c84ff004c13f4577802626c22b9c013131915c6009888882ab004c0aa40978026025a04dc0130135005600980148adb004c8e7456b8026239a078c01301e1159e00989e88acb004c3a5455f802623822a3c013119514a600988c2816f004c05b44f1802622fa239c0131165113e0098642855f004c453429d802618aa14cc0131141097600986ca8497004c44b42498026113a11fc0131125089e009888c83ab004c31641b5802622120cfc01310fd067600988748337004c3544199802617e20c6c0130d4105ee009884a817f004c05f412b80261c42029c0130ae500a60098028804b089c0da40218bae0f52009c021004a0e940098a0512560c5402983771b5242b4095831f01ae189a029c025002628140108903074a261c0648190804b004c0108053004a03540bd89030ae105ee01280d700420ddc6d4812b8d4a0a72012c12b0026014c4c9802103360664481802511da09cc89b899f0dca1b7c6d488d08257014c0108903004a092a029c0210df606740cc818d1b56014c1c783ab01ae189c4a1856f06260922012c0210026066c0cc86151b2a05aa00dc31528c1004e010891f031a260c00d801302f6066c0cc802514160efa012c021123e240c095817b031a009418f892b033d04ae138812a833f247c00d80130106175c0cf81d503321cc429e894f121e03540d1800309a645020cfc90313ad00960108013004a067c0cc90ad0d4a0dc448e41d5833606648fe811103ae466a0bdc021123e0634481817b047e263c12581d504ca2464a0d8957063e0e5c506424b831a00840cf89630c4e0c4c499423f8042247c481817b04e208fc0ea89d6847f0c5431341d58332066c89b86e903aa14f40b541d583360664a2f417b831a066c0cc88ed120a04ac89b83150bae189c47986e900fa132c7ae412b831a23b4482826b0e6223a42a3890e804300846d580d7004206341b3953b0bd209e44ba81d52a2604ac0ce81990ade05ec0ce818d033215bc009802512c203d41b383ab08e621ea0eac18f004104ae278897080431594010402783b2079479840218042009c13581d5120e2492013c57704ba35440cc80270042266411f81d512320994476819d0ade223c2bb812b0c320db4510423f925615da013c983004e285c0eac5770a8e0972013c021033a0664013827104d623a4494856f0e6e2602013c027123104ae4a9827d131e23341b1814b033a24640cc826511da09b44c986f71176146c095876d1a4e0234592822e82574aac3db823f02e1009e0ce802103320994476856f111e26640138577131e24ac4a58953063e1db41b692ab0ad6228c45d4027833a066413288ed0336006c012824b06320db44a9822f037a061c06b88bb0242042485781e71e3900860958027033606641df80210aee267c26885d710da189c0ea88eb065e251c28793e28043066c0cc83bf004e00842b3855f27ce097414c85d8804f009c010819b0026006c0cc812b077e075431380830bae0a6412e41d5862a0c344a9412b8042066c009801b004a0664095829927ea44dc37481d48533004c01284d503ab4f8c28780f6825715dc12e912f0dbe4d42013c12b003600944958123004e066c0cc8319115a0efca2886d72ac504ae0c385771aa20972013c24b0aed008600d802503aa00842bb892b004e0cbcaad40279256006c012856b024100860ea819b033a006c0128199049604ac18c8121024e14a42688183263a009c01088c706da1b94aa5822e804315b42af80130042187c057888111da25f47f9412b849607540cd801b004a067c0cc83bf057a0b0c369832f06de1b8c36b82f7004e0a6498e85290a4604aa14cc013004202bc440891283ab06640cd81d5226e0efc14c86db0aca09742bb892b1ab20c7c0cd8199077e15b42af819d055e19fc06b8191045e21ac30f4565942e260a14cc1d50332066c89b83bf033a067c14c824b058a0c64197836f004e254c06a818704b622ec2b28918853306640cd81d5226e0efc2bb892b063e15dc0cc819f058a0dbc06a898683ab066c0cc81d50dd21b8c36e82c305f6157412589530eb225c20eac19b03320a648439141233a43740ea81d31eba476c43686e507de10a4211920923d247cc40186df24150a660cd80130036066414c906920ee07540e98f0d21021b9436f8a0b0d110a6614c8199026242c214cc299026204f486a47598e6e259a14cc299026204ec78f4689833e066412e87590496149c34482c48533067c0cc886d1b5e1a4c14c893b13c6) (q (ReplayFast.packedGroup 6 0x1cdc66d488b99b21cc46a2488396821cb45a2487d90fa351243fd3b7091921f63998d4290d3042415548398e5a1ca46a0457386ea15ca344c5f31b3518be4a282998a620a622fad52b265d17ae008848e85331c8435b829889bf0394093c071024d12762eb882c876f33bc2fc43b5a25e18d435b8cef044e15ac2e9867487670ee42eb867f048a19f42dc822686530ccca8942d9819235b20c0c2d903020ca4344418185b20ecc3bb89eb03021a24281814b076e0ed437c851909bd0ece1d982d903021a2428189eb0e5a277cacd89bd1b9e23f49598ded12790ece434898485b321a4344818105b21ccc1d984911242098c3ea86bf11060ce41cf891b19de15944bf80b311de25142fc84478aee20e430c43b393a621a416c86890e66131c2f584470d120ecc23c849d11be21fc7528972893b3a942b288c510fe256a1d9c49d088e26e41d9449d8bd6111c4c588bd0bea12744c545eb830a261224ec4c70d110ece0c086890a060edc1d985eb0939111e34481810a2e146c441862f119e262c1d0844712f64b8c14c89c11246251405989008c5f248445542d993be18bc4348d5127ce51b4897898b117a1ab43448517076e0ecc16c462f9d4a21a44aa946d12d904a636092d709d621e409493090c5e18a40cd94f900a521e6144943c90d31a2439c873110d118b6316870e90df1beca338d5306e21a9427184e10c0617dc4bc824906721a4438e862f033521a643e868913d6277c434887910dd21f64f587d50c6a277a439c6c30d72014a29dc6c700451296aaa8e8e876318a42f34181876206044ec40ab8a26053c21b852b13ce02ac27d80c1018a122c014449f8a5e067c0be42d9821e382c99084a48303224416c849f0a76132c4d588690a321be42618731130a0604464838d111e03fc0848a7f12bd21a626389d2893f127c4f547bb9ace175c45d842c893f0b6424f89e509861a8629885150df6053c2b28da9253233bc45d869d0d461a8430c857709f61c7424786d70032038c24c80d301ae10d46fb449f8e520b6424f88c903021ca44348d510e66277a24fc7370a361bdc280814d0f761dec0c489a1098e4cbc4c5881f12a90b6624f818905b21a2439889848d130ec44ec46438a2a190a16cc49f05b20ec4344887310fa220c44589ef12422642445c88b131651b439989f29117248439988a6910727e4490899a90fb0ec443e8a0913f24f9c39c8a1490fb0ec443e873713dd21f639a83b10e6e4f9c501487385b20ec4507849f0d12287c0c488698e6e268238dc0eb10d519066d4864125311a2694c8da913d6274c320c58f0aed166631787d4893f0b6444a83b111320edc1da8641113e127c44584ff0d12220c49088a50e36166437c851909be1e0ca9e933910f91a261d888990e621ce445293e7113519061d888990e6e1ca43998883114a51b444d449f87622264288849f11061904acd88a50e5a226a24fc3b111321cc42b288a485b30b64085849f021a03fc434449f85b2042c24f432993ca1ca44f542d9865222c2127c24f05b10ca61948891093f05fc46444478a6a1a22194c3b3076e145c24f87f90f060534439816f0652111c27f8501297a26144f589bd13ca14c434446438a62190a458c3b111320ec4458817f11a922c61d88873116122ee1bb851511ea12640258dad07ae16446af48b78dce1c3a459c0692aca12fa434c86910fa14cc064884c85b706f416d48b183122642456c0ff29e517d62fa87f90f0635741c492e312350ec60c783b1130922ae6da88bc914f4f9c4ca47f382623c4238dc14b029a1666441818510d1111e1db83b30fe50ec61d889bd088e142c38d859910f321cc4e9471b830e2322223c3b1088e142c4de4447888e148c2618544888f130c1d8871b1b8a111a3dec67b0d3a0752223c9a7099227021d8c3b113be1ef49f387bd088e1c6c3fac5270c6a44bc6b08545156216fc9eb47bd830e0ec44ef89eb11921ef40c588908f7b14840a686f9076e0ed428387bd0eda373c47e91750e562792223c4d1088e1fd44fe84c310e622b23fac4d113a61fd4261887310df354446447f58762130c26889f3030e21cc46c46b187a20f3c0069564888f111c39586b109a21fd40c388a68feb1be41db83b50296141c6e7876d030e1ef428e88ce8d630ec44f289df22ea061c4554447898621cc26889d287631cbc0c583b10e3626aa1d8c86f0a1a1fd4358843d088e130c1bf847710e60ec42689467128121ce28f85f5264255c2437c73513c91ac645286b104de09d4439919310dd1ac63fa843d088e1ac439a889e8d63149c286946725ae134443c887d0d6222523fac1870fea229e0c588688feb229c3fa48ad830e2392453c1870e6a237c38d88c108ee310c4a488b1116e0dec1d844478e6a26f4397837f0e36111c50f88a5136a11dc62183b112a1111e39f89e48763141c1d883b51bda22843b98667088d22861aa8311257e37b23fac1870e5e23923e5c7f50f951c6e0c3871b1191225e286854491270a049da47f38f761fcc24f471b8e36221628688808e371c6c44284d513ca224c4e986f70a3e042c4f588910a12223c1c2894912bd224e28785450a4e27aa442c71b110a042c4e948858a420e3426a89e50dee2214447471b89aa279437b85230a8a138c27e83e72ad603fc38d838d0a42223a38dc4d513d6) (ReplayFast.packedGroup 6 0x42464c45678a6e159c59c43c387861eec495493798fe1ca463e492b925633523ddc3c30faa18d4320ccd30e6633421e1ccc1135a190466a872d071224dc6d486a30d3a0f0c26189c92b2a0f9c3dd43c389fe146c155853f01fe20249558827016233440ce829d0d860f0a4decdcf170919064d6952919820e243208263065e207c4de84e30e1e15de3518576937b270428d82ab0a7e0424405876f088e277a4d6c11d162524de08e934e905314dc2b3c635076214b44d6856722f11b3e9978c728acf1b3c19785670321047608e8db513b204746da89cd023a36d44a88829126e1ca44de817f151526f65c285f306c2373c04887730f324f5249bc11d19a520a608e8ac91b6a25044be882912a624dc3948cd4926f339c65e8519099614fc405876f091a05fc54448298192515449b846d1d860fa44144937a8aa18c414e82270ba619fa487d455105301342cd411d93d236d408e8731180d04766da89e90e721cc41be80c902fe35b408e8829120226f448789ef126e0d5495f89d293df1cc41338ba490530df45608caf176e348c1858828823b047469b49e997b627a4064817f1ada36d44e489bd2a522a04660814b13c61db466a86f907162dec4f5cc75185e07fc1af903493d336d408e89c8938b271461c49e598f61cb463f49e39b9e37b45af49dfab0229ba4ecc7310e6e34e24ebc4ff1a6e182c959932d122614fc405876f155e274e6f68c5c939b2f8c3948be4939333443968cd4938b1cb461a49c189862224aca49bd9aa65154a33860313730a741ed49b5998e1cb466549b1976e17b45dc49abaac606e6a2a86a700a501160dc8049008a12624d3d3650c4d245e844835d26e50ef61c8820106ce245c1188e1d069906ae01f803d077a06aa4d0c52d103e35ba25ec75527660ba425e46138c2604424cfc04107ad25861f3912d12c126363b38d93046125861f3852b1d8626349708960933707248b494229333090c60b49958bba16c433986488c27564430949938b1e0b124c8d32f17ad184e8cd81d723f91556271870e893f0044309443b8dfa1552045ce25022a127c21d808a931f161ca6e4725820a1c924c5c489131526361f3881081d3045c074498b8d9a26fa4c3cc510e66313a4b6c7051a690da61b49141233a075c902491fa9c608d20ecc91f29a207c40ec40fd89c6138407e468f885a25b421944f589ea1a3a4b6c0412ae5235e4b691af1a69217e46b885f027e04f478649858aae40924c1cf5d026e3c7a331c66326b901b61c8820106ce4b3c4ad806d0c2d198e32892890cae4a42328c6510cc64a2a4c0d01d046525fe2658cf90e5233da4bec52b09a6175c1f3867d0cfe54cc3188226838f1f4c9d59169038e4f04991497b95d21ca45734975980a1ca4603497397e21ca45f74971a3124bca0ecc1d91e9925b6399872d1a71259e8508f8d025a44524b1cf5b1e9a07747c749618bc61922355d36527121aac81886ec92bf21cc379423989c608e485b84b692b708d42c9822e92af070c08f87fa8d1f12243478eb300a50d761ae835b1511255613e80ef2a49254e61c8729186d254666487291995253e20b840b1ee5253626582aa920b0134482444784c60ce43ea86bf088d25064a087390e621cdc6a6494192821ca43968ce2928333943998ce6888f251422383b690471a944a08822929710b40208432928f19f433d89438b9a089a4a0d4c1266524f69bd9332927723446a945958b7e16cc219404d879e165402649379b6a2aba499c5031501205e25482328b8b080440b411da5aa14ac67689451a9e138c34e856b053a1b0c2e683e90b8a1304038811d038d24ae3948cd29253117c253492782a6523a492c43708d235f430c4923886610bc2c583d6923f3da48d481db23b1247697084c09237047c08b802891271cdc6904613851a158c9e646018632224a11cc4e304711166309860100a50a9e22a8b8708b1001600282a69037503c2428dc7247d067e1c0838b2b25022e08d819f1036022a48cc5d10baa014a489c4cb19f1243e18583111851241e2448690920b51542cd89038d8618c41e1459b844e15ac2e9859a920313fc68948fd84fa0b560de82d491eb2c743948b1a91e723b4477cb4f0e662d42476c7290e5a2d32129c6310cf903ee00c800d01f5093e694872d1a5905b61be8109049e094c0b648eb8a0e2282129c77f25561ab43cf87c304a61c72474c01907d921d61ba860b10ea353a2f3c6351d1e44bc67785e7065e1adc124819b124d239e4a2824891cb1a7414e444f86ee36a4a7d80b70d3a113a35ec9450bf23b94227c44f0d7a5662470d2e317b9237e28a83b691b31adc22748d581ce5212345c68b01ce123a468c6110bfe014a452c8a50e721cc46a148cf8ab645f2466c0b11ac10c8e1c0832291972acc3968ab691931ccc55940e381c64bf2129c62304a5093e1bf830b021205b43bf877d25561e7c3d887c3049d231e37f93008bd70e041bf8b44830317ac1ea400b8302002a39ec1810e791d1e0c087468e8706043a148c58e6a1cac6a148c39b86462497a48c189aa516245fc3672a2522f60778c5491631a7c353829c9157142c26a940086470df460642538646094a453c7330e6e335a452ccdb0e5a335a44fc30d1571226e630848d156522665d6872d175122563948ab69123140c55a488f8e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b61b085f30dee373c048876d0ee6512c3db8799206508361c489211a720d9ca89851b0e6632bc99781090ef61dbc428820d063a37fc19c833b031223f4560420d98de37b44f9404d809a0474011820c913f061459e420d830a248459e404d823a008c1c4851b12420134106889f265e04243bd85670ede373c4fc81891531227e1c4804d0d56083428d892113f2322423a84cb0a7e202c3b7818912311aae28d8921071e1b1c18d951303120cc417c80ff02de159c3bd876f1b9e2a6426989fc809b0e24490804d177222fc65881090ace25f4684404d8712146c49086ab11da013444f48fd86c6568469380eb011a0b04a8b823491db2ddc084856713f22e4244fc3890a3624840c4889f265e04243be87b111da2396536830711c923b628d932f0ef61dbc1c481090ace12344be8c4691cb23f4536489f985229ec4be8c8910d311d44ed46ab92420e3c45f86c70636544c421818906622d9c52682f901de03fcad0402380461cb46878023023a1aac0c28b2b0e2226b4a9e814d1726322c624933914061dea355c72900463442262c38f0d8e13122b3c4751299008e434872d0e2a0474011856709a606140c483e701fa54f45558b391932540462c4567823a008c434872d030a252ca9e856708ea33d22b3c5190a7e20249558c9926722ce2011c869023a008c35584d30a321cb439485670eda227c0c48abe913f1cb43948dcf1bda2ed46368367063a544c65681c7061a06f444f853d2355008e396872900461aae0c288ec8047341423a8519099614fc40492ab07161c541559339104e03fc65680b10d8e0c6c01182fb0eaa1aaa434c11d031204744bf89ad01f20dac1c58519030a54f448e87112a822394522886908ea14f451686a914c6201453848698222068c5138a6314be132c43448e58a32071caa08a070122373c1af876d0ee64aac3cc88e508ea26bc5769339183926be0ff89ae91cb373c3b7880b0a7e23942658c3c940f2d844728475159654045b548e5822203bc84281d120f91c466a7894511ca1c424bfc11d030a04741c5859b120b1ca438a89f912fe2cec28c89050d3611d429f82ab101604243b78a791b9e2dd2482c38f0d8e0c6ca89833105f203fc155847519ed1a6e54b8b8f0d36321a2cdc7290e2a22fc4be897f009a2cec28c890508ea321c62286a9100901364be9455009a251c318859a920b1464155853f01fe04244048a79255626744138c2701622412502c30d05b5280e1c586f9041528060d19068935f09944d749fd8d8e27f2456c31b2a261b1c45649fd86360ee24fcc3e709a6175c99682f11bf127ce0c48ac093df2f142468a5893d3062452e46ab8d564f3a4efcdcf1471272e2de8e8a9383293c6e78b52935b0dac3528d53256637fc18e83392901269e352831d0ddd258634e805292ab132c5f4494b899633d248cca7b1b9e2dda449c47508f2341a0e7c1cf2ad518b65628dcf144911ee56b8dcf14750f0e5698dcf146d06360c68e74823b04741e1847b0e721cc439b8d2127ce34922aac739112511ee2aa8829078604742aa93e708f618b411b873117fa314c552826b1141127e006849e804b164c012411d887a0472459d389134d12f625e930e8ca319a432842b786b62552002c2b70009222626988888f4b0e1c3d24879928233821aec35106b921d695988748fcb107445947958d7621e22c1c7e50f2915c61cb85708797160c1e54903860633aa0dfc30d037d1e9608687a484ff067413f415586da0552368c51f1b4d155608e83c3088f1ce4687411d823a11e423a83c30e621cdc2aa844727ce33e2223cbed1a0e34141be8447103e15dc5c68c851b52099c1858d97152915561f384d312060f0c4b0811d0916246426983e70e6214e423c8941169e03f44a5855518de02c456086d10919267e13388a092c3134c48e8db50192252e76189610b72242a48cc37d07020dfc574491586f6272a23dc37d07022ff21e1c11d0786245448c8cb308f6331c9f389509233047448a83c308ea11e465e8cbb27ce1ca465f491589a624541e18941091714ac1f384d32a661afc4448df127d2242c245944500d618ec48c894b018200a248ec4d3122b0f9c481c5d722ca10b44cf89018b2219fa2b3c38d0acd22ee07795a08d1f14ac48e43c387861a3c414c19d0b9a094a347c9e9269d18b6a2a8d5328ce180c0cd84e5053a50ca2b3c3e70a564aac42c817102de02c407f8ec325c2188ca0284c088d70e2c1c68ada87870f0c4da83c3023a11ac29b847508f232ec0c8855589a60f9c6d488bb0d1e3be436b80d5121503f66a9946701fa4da4558446b936a14bc23a8479197603241f389611d8611ac2dc84d312290f0e6da8829023a098c1978555198e11d41e18cba8aab098c197847b08f232cc1e1c57709a618b208ec3c30aaa1cc439b8739023a30649f38c14823b155439883c3180e155439c83c3023a207ca9185670a36300c2cc886f033a2f3c52a87bb1781159e9f38ae48aab2f6c1e1c11d078615544ec85550e721cdc9f38d348aab1ce439885551a6e159c26189130bae0f9c216894b272a19fa2b3c555167a34dc480851b06fa0aac29f80ff10124aac0b880b1269e240c0ce45558ace4f9c2aa47bbaa364cba2aac263065e1afc40f837d135a1eec26184cb19ea15dc2aa9376935b13fc68747bb8556) (ReplayFast.packedGroup 6 0xd9c27f89d31bfe0c7419c833b06f223f208dc2ab133a0e1461c811b18fd0d2e29f82ab06960e1453d4775917e20249558b3d0b674cbca328d5c894b0ddc28a8635094a4b6c8978685033616cc33e42cb84de2922093c3a102a21bf41008ea1018e1dd4165812704b527f61d2934e93f32e0c3998b8093e756ec69a48bd917a2a9a16ac38305a925e61b686fd0d4a354c4a285ff12f127a607f80c9059526d652d873314b125ae51b8ded15ed255e55a8ded18c521d65e4848d14b918b61a8827103465314195829a85ab0c3416a4571898e542a04ec27301390d2e405876f1bda18b457d42e5995e382c5a7424b99461ccc650421d8c460f6a104c1ff04ca0872103c8bf108624ea08ec6f305f20bdc2e68e8a8237092c1a5887480470474011811b27ba081c39887370e7234943198d22840f25ac08e802327ba254408d8633136903ce18889e8800b1b1c1cb814f06de0c642b8828128aa0b944ab820900a6045c278948901e600a415f82070009046e08e802327ba046c4edc7311a25046e01193dd023a25ac4da811b13b527a61858c1e93b74d3c4b5c11d1242344c08e896b13831cb4687432987224fac19481ae92d7008c0d780232a7a22fc4b5497f945e37b4577421d8346087224fcded1891047608e849f00464b8c4bf411d830a04724dec9bd170a1cdc5dc49bd8e621ca45c1449f823a008c08dc0c71ada06ba08ac5f119c5022ea3d8115023605ec6b6815112ba127c04549af935e2e1439c8bb6935f1cc43968b8083ab23bc39b8ac2823b008c9ee811d03aa25fe4e4891d8e621ce469b41d5923a008c0ea81af8c7206ba0eac1d50c6625ae295863924fa19f433d84390ba6187a463c3730402028c4ad41af819606ba0eac397029e0dcc10080a32582256c463822703aa3b02319c19d0c66173433e491d823a4d3a482c9050e621ce45a7490596321cb458e48f591ea1cc439b8b5091df2a243948a8a85cb0c6417248ad8c72391a43ac31902a9166e4de8a8a8a33373c5d2411d8312008c08e89210a32166c3ddcb3d0d571cb459c459b9242166c555872d155d166e1c88dff124213fc2cd953d0f761cb462c851b091a25ac3b6459b8722248469c851b1bfe1cb4636848d0eda4aac99794bd115a32b228cc59b1462166c01183911bfe248408e84ff0a3221d4a9e86ab15f62b5c6c38b0c8d5713fc011887512761db457886f90046052c1ad86ab160514660a583911bfe24845a88af90df20d6c246876d0a322c2c355c38704fa1edc0fe93ea8b37008c490811d0b362abc28d83911bfe248427f86ab10ea54f444f876d255623ba355c51b072237fc49084ff18e212343b692ab265e32c445f8bb90d560c9418981a32551166e08e859b155a54f41c684ff14ea04242b3891d151d166e01183911bfe166c43a953d120a308499c877b0ede373c5b04905891a1db49558827016225fa2cdc38d09fe241427f838d0b35269e404880b25561dbc9978ded184d26466f68dcf16c925fe31c81ae92e720244b5d2ab265e3262130c80910164aac3b7932f1231030e7508e170bd2184413c8e1b1c7e05ec0618260927737b46e78ac6823b248408e87290e6634da08ec0230e5211c449084ff127628ec536851b023a293428c8a7b265e04241c285f50ef6159c3568851153236c42eb84d32a6124ee3948921167a11c449084ff0a36047444f876d25561464477d32f1939227e6f68dcf16cd224e0848385117518b6404880b25561dbc9978ded185114661c8951306664faa08ec39104024faa083c383037a041a011c11d1242008a265c4ff0a3614fc404880b25561dbc99789c08047008c5f980230996301c3968c028997008c603811d099626b4011891d0e220614a9e818912aa146427f862d0a7e11d456e8bcd0d5220145de462d9012202c955876f13824ce431644cb8046132c4118c190e66305a411c7290e5a3052265c023023a227c4f484ff112627e45f884750996208c0c2897a9127306427f8185117e25ec5eb851b070a04242b395a112e603bc26988931791227e08e80230e52227c0c48a5a913f1464394811d004613fc44f89f916b625ac4b98dcf08ea569244fc72909fe061445f897b17aa0e3499c81090ef6159c3b78973091a134c5e38893863a0eca411c51b0a7e26744048bc92556210c4c84023804604740c482368a7717c481b44c18be63532026cd271b9e2ee2011c11d1242008c689811d1242008c08e804d113d03f6a3384e109c60c74a2a86a506d624ec6ff86c306721bb441185b50981013608e804d11de008c4bf90ad01fa2abc29d9455098634dc4d380b30d8624ec5d240fd9126134c1f380fc8a770e2415580ff021214ec64e497f809a008c08e897f03122aba4bfd53d0f77146c64e87bb18b9253628d894d08f231bc65780ef1009253628d82ab133a042461448ef823a248408e804d030a008c48e8b3d071254f44d6894d11de04242b38cf891df54f4477494d8a36327499781090ef6159c3b7848d188d23be0c48a7a841b0a7433d404d80460474026820d1242348c3998d24841b0134011811d28da344a026c023023a2484026820d030a23ba106c11d12420134011820d129925f66e78091044125364a68d4d177202cc0c48ac2929b0e2428d814d0e662edc0ff81891582373c476876d18de4aac421932f195d)) (q (ReplayFast.packedGroup 6 0x14fc1558809071a0e14955828d18fe0d2c23885b2851b22fc66a4261aaf2229445f853f10124aac13088a311050986650872d194901b629b8879031223cc01182090216131cabc806d077a098423c828d0b3e0b9434b8bb684c313fc29f82ab071a09821dec8f30a6e21e442183bc8b3f1ca4212869717690ef608584c709fe0ef423c828d0216131c2cf8c6f115e35322cfc729071a567c63643bd89fe14fc155880b071a1dbc44f869a80db23cc01182090216131c29b88792af213fc45f806d077a11e4146853710f237fc1bc8d5d0ef621443b7833b06720c741b3810b09fe23f469a43bd8a6e21e41b3863111e501b6479810b098e14dc43c84ff069611e403686c1051b2b043948abe80db0d9c1c880cb04024c9c036859f0c7e191404f9403279a1f8c8968019069a0ef4146855b0c2d1b0626384ff0d8225341c48c168d83208c3948d8d18d91a6e5608733158518c615583792a2637fc1a5c2ab071a0d2a104c83910f901360268d5104110e6e1b39470843b09f416a4209809a4b8c011804d041208741cd84c70a2e062429b811d031a3a3c897825106f21ab41ec84a30ff21e0c3da8d5d15fa281456d45f581e205a21cdc189162a3a4c63b810909fe0e142b38cb7073618dc723439b83122c5408488a30efa1ec45ee912f0d5a281210ec023009a08240c4821d1d2606240c684c70a2e3a3c89783790d5a09441ec84a30ff21e0c3da8d5d15d627d457e4251a25e18d429892a30492174c33e421d962a30c428d8e9318ee3b9c2fa4209809a14dca368190831b04340858afc82bb146c449411d85020e6c360874d0632294c26b811c823707fc13e835903460b5413282510f5d0136026817f009a062408d90ad1255046e011811b009a0624666818d033a4a6431985e9162633542b184ff02160e3421285670ef61e5c5bd820902ba30aa104c35904122f6a0c6c77500990516132810d2161013608d804d030a24ac0c6814528ce081c5408cd50546217463a954d01920872151c76f1b9e2dea0a2c18d023601340c28a8109fe05144f1876d05462e1461c8d8718fd0a8e3d6814b0df20a8c318838b13d518c631887a5035e2eea318c1af17950a8e5b487a516bd0516263839909fe278c3b88769185e03bc189853301924f440a2418d8046046c02681851256504466d8a8316fa373c3b688590546354ca3382070c0617dc2718c77070e03241ed86230c620a7438c86ad03190a8e011811b009a06145418b7d1b9e1dbc40587710ed2504427f8c31054614f429980c901de361c1898c77109a0512151c4ff0a6e0a8c29f429583460c4c835404d823601349a7420786e21a946a98319050252020aec5d70cfa4cb4301829c809b008cabc804d02ba54f44d68d2d167a13fc34d877b0ede227c557415d804654f44d6815d040e28c427f893b0eda1eb457887a51605081e212877b0efa1dbc3d882071b9e29943d28a74840f29141c684ff2b3e2d820aed53d09fe05745198acf160a361c579415d973a2a9ca9e8dcf0eda4aac4518c94809b008c103957909fe013414a836508e20c746ff884306720de44348ad716a228ec57485f3012207fca25869302b921a627f810b0b66159c3bd876f10a221a46e78ac3153236c49968693290121a65c88e47265a22c4a404295852a2b5c5a88a3b08f60d842f980910ee61e6419493d515d10a5627f810b052a1a6c3bd877d0ede1ec444f89190652239452e469b835e16ca14ac4c709fe544c1c7834f06661a6c557810b113e1db43b992ab0f323574193838910d20a549f58c18852b02442f9944b052a088a434c32917910a56077829513c11a6e5268b671b1a0ca45ae404d9a8a2d145d68ab7029a0244026876d25560ca44518c0d194a0e240ff884311da3192103c7292af213fc43484c7142e14fc23a820708e20c746ff884306720de434d8ad514722c9c4bd80911c8e4cb40ff85e9116205761af83652b7e0b040d080eb02ba1dcc3cc82228d37109464d869b0f021abca3f8e46840f131c27f8729142e14fc23a8a0d040e287c3bd8425164e175c99682f12959287e3b7899115592836506876d132228e45358a790d5e17d2103c4c709fe1ca450b853f08ea0c6c50f8a39040e2c9c3b685d71c8e0ca442c86ed0c4625ec356838b0e31287e1c684250ef61e043b7886313222a5c2eb916f1c8d285e404880b25561dbc21289df93be2b52434cbab16862ad46e7838d0eda4aac42c94bd114603fc651831b2a260e3c421833105f2318c35687190c46391c4348cfe942b0f64408484d81fe213208dc7110236283e0c2892a91bb043446e4a09821a21b208dc7110eea046c01185371412064469c8b3b117e13fc085838d084a159c3c0886319365534311867d0bae33da506d2ab0f5a109458587a515f1282e3c088632a992826abc84ff19b22ad46a28b43117e0e346518109265e159c3bd878119fe1dbc43185d71c8e37b43118c630e320c743568a0791621bb208dc02302361dd60c4892a82371ca4abc84ff1a5a131c3ba8639065223bc47a810b023611d48f7867c8eeb1ca469685370322131c394957909fe0d9c45f87750a7e11d45038a3b161a2ca40868e47265a18c4303856b11ba2bec18e88b1050a0b04075830d13c1237618388dc940f22fc08585b30ef61dbc4288a07155d23961c488e4940f) (q (ReplayFast.packedGroup 6 0x1a8430c86d8849f013400d8023123a05b439b87391a52131c28b83a509fe2d34ab886d102161df495587b10f864b8c2988ea5182a3264092830b05462ed41b980a3099505b6026801b123a1ce439b816d07423564356824f051a11244bc9467077a131c28b876d0fe227a40648a150945112639c82c78e6e34d2146cd590d5a13fc9e9828d15564f4c6ac86ad074213fc971862f13d22454163886d18b10b1e6128bd3133e2dca146cabf18da32b41bd8a08849f008c026801b123a05b46ac86ad07421ce439b8d4115664f4c65089150616093c4bc94611751093e55984ff18c227a4436416d93fa013200dc16d00361294127426186220d441d4424f8036093c02641279aa2064200dc01b02fe006c0b6804d0e6213fc01182610a2e131c1468251024e519c3528d53040e180cac58449149a297453d835304ce032418582c70f960ea2224c5190eda1fc406482c789c60f6c408829d07b239d435684a3021a3272093c315155e032444f87710ede1da43e282c7024e03fc0868e2506f20e644508b7704ce2f5a163cb6705462f22130c731156e094460683230e222eb413383151b2d094606386392722391cab7401b82da20a4011816d009a1cc427f826108ea0a3400d82512ae228ec56b8b29058e22b457442c786fa366c13385e91142354c57d425189fe1dec3b78251058e081c28c81af14b90b1e27f889f10ea22b454c4251a5561f0c3bd876f058e081c28c8a7b04a22932163d2ab0f861dec3b7889f149a29b418882a2803717ac55b801b17590a36388816c84c3008cabc804d0e6213fc1308d2d098e1b4429f92d108f50986011957902da013439c873113ad05b61308d5102d9094618582a282db09840268737004614dc0b685390a7a0ed4163844915aa0a3489792e31d4a09443568ae716160f64151810d0f96128a224c023009a1cdc130816d076a0b1c29e85392ae2042c3be874f069b44bc35684a307b20942163cb4317564b8c7528c0b19460c2c6bc92ad054505b627f8537076a05b428b84c70da214fc56a880f06a61d4c14682a315ce18dc9848b0b06f6459a151c35306fa21da146c31106162be408e8b0a82db13fc5a18bab06fe05b431b93091c8e328c67f81090acd05b65a18c0b04ce18d489785311d4a09441638ca30fa60c2c084816d2196093488d426193b20132127cd5113f9049e1888d82809b01340bf806c809b093c0268023024e09843968479051a2a0423c84ff0b3e145c263853f0546202a146c4ff051a5044ad2859a824f049c127806d04c21cb466a83a10c5d049e127804d09fe008c16d8517098e0aac09389f91b9e1dbc405853f08f23342155ca870e662a22093c06d049e013429b88791ab21ab401182db098e145c9e984ff04c211e4399853f151231f4404899d021a1eb461b8127140a2f8a130c24f009a3342127c18500db01b4130824f0c862c4c026806d04c2093c32192991b52163c2f483770a2a053c37e84ff0046146c2d9861b0bc2177c2ee848708f23334263810b0a7e0aac404880b06f21fc43f3871f069a1ab425084dd0892023424c930901c1121e37e8cd7098e042c29887790e3a13ec1bc86ad090e35922d9c06d04c2237c127c26100da013427f802303120b6c1e184c70216093c23c873305560e249718be2849f0134127826089970e1418681bd05aa35bc4cb90cd218e3ef413d80eb063e11044718ef721910986036804d0a6e098426581908b3f2df405988e08997008c2d984cb167228c423c84ff0b3e145c263853f10161dbc6e78acc8b3f2b3c05992e315c1132e2d984ff0c7e131c085859f08f20aac1c4869525c6132a2cfc63f0a3616cc34a86170b3e1dea1dec3bd155518fe01185b3072a1a546ff863f154d1a561b592d722ba4c2427086a3277e4ee231fcc9518aa21fc45145b3872a18ba1e1cb190e662c6a130c04d00da09849a742db914e3362130c5b300460984263851709fe0b6c1e1876f101614fc23c8b3887870f0c39989de85b709841ca863f1bfe0b6a322d3090d2a272c40e42db9d4a0b6a31fc10b098e145c1ca84ff0a7e0aac40583890ede18fc39986451bfe2642322d2e3136918fe26384ff0a2e14fc75289728b67008c13084c70a2e13fc45f86310b6618fc3b7880b0a7e11e451b8b4d15ee2374584463f92d61ccc57c848d147116ce263851709fe042c16d85b28c630e546ff42db8a2e11e430b877d0f621dec3b78c9925c60c3408589ef0a62209435682da8c2f4cbc6ae8389135116ce155853f07120e1464c873314f2269c2388bd484c30e5417282610b6613fc30b8733156a2eac04895868c2f35045598d9f175116ce3b692ab04973a94125426185ca13fc45f8dff04964edc13042e596821ccc5a1424b8a364cbc125426191361ccc4ab406d80da09840c48cd484c30134036872d049f0624668406d80460134036828d2af2098412782e508f234dc23c8b39084a1dec23c859f95561dbc1decdcf17410b9627f82e50a7e202c3b7859b08f60dac085863085cb13fc355810b071a0aaa130c023009a0a3413084791672008c026828d04c211e4668802300da11e4127828d2af20b9469b434b81de53ba172c8bf155610943c088630efa1d3c1c6810b09fe567c64c8c590d5e5534a3384a30c460f64558428d898e093a130d57909fe09843dd84ff0216) (ReplayFast.packedGroup 6 0x7fc10d8443088a24d484a429f9052023a148cbf915e9023e0478d2e8423032c2958488834f0d7c9cc409d982606f4655408f811e061404e415b873a031c0a88533055210dc21d829081e747747ec9138811f03cc04781a716fe2b441b5815b063a504c0798b7f053e2dc45d981bf16b1056e079815a834f02740d383911bfe08420d3c1a715c608448569467146a14440598b2e834f027410884710422023c15390ad28ce14441e0831726721dec3bf876f0f3e09fc0d38a568783304c55e80b31a3d0c5e3218c8e854f0274108829f85020c5c1b5895884ff373c6864211801e0272047cb9f042218c40474211811e03cc1088bdf04fe113c662427f81e642b43034211811e15940798cc5016642b454240e3803200349ec409d81e6333a047c09d001e023a04ec00f01e6027428886fb150a053c1bb80a510d614c421b845501c613ea04ec0f3013a056e0078b7e813b056c079809d001e30ca04ec00f02ae33142f885b31b9e1dcc3cc809c82b703cc13f800f150903ce0798d2e82330dec1a983a902b61f12079c0f3078218fa079c2a7257217ac37d861702a2046407980c704225414288829f25ba183c29786fb0a220e74148452f8a5e122621b8eab09f61224239429f8a22543413a95070d421f1464b830b02b6315a108c61701e617aca598d0c82b7052c10840f38232185c15392b90bd60f04a82851101e64b7406485330c2903ce7218275053e1f143b780f30a22541c0ad862b811a0324315415b82b603bc94f462b8a664ff430ad3df11664dba079ca9f029603ca1e0c6150a22046430b86fb0c5603241e0462b87420a4230ac5eb1a19046630b85eb0c2a14443178113818e35b429982a9086e11bc08c811326de026c99f80cd25e60f34315462f8c2e17ac30a85110c5e0e6406485331c4a10dc237811902264dbc04d88b327f918be9e986168c2b4f4ca82421181de09f410840f3953e31340798c8f01de098413e86148c2f0a9c6df461584221f1226cc381182510ee27d84b126dd0a462998290853f543413a83a90e5e185a148c151086e032471284fb11aa4b8210cc5212a0508463d3876f02be056c14d829f09b208641088290878314b428886fb086e4f7c9b7892711fe0fac04d8d7d0c32185424483c10875113e29880cb0c8d0cb61968c22854f18f431f863d06ee17ac5cb817f15a221ac28a86fb089e0a9c5d3444f86fe357495587c3089e42b45ac8b630c5e098231ec28d0d3605fc34a851506ee21ac37d82a702fe1e7428a86a10f864aac6ae863c8d4309d4130872f28ce31aa34dc28d0bd65412153c0a5086e02ac1534697861651822f5cd2f0bd62e7a31fc72f1765136e3e184db2a6d17ae2f5863e8d2b1cbc5a5463f8e5e34ca2f5cea50c7e09d42f88353155225f419385ff06164b8c2f546438bd629da31fc43d04fd01161bb85152542011231ecd3f0e5e34ea317c26f04ce2eba26ecd4f0d3a08321c5c0c500510b7e290838b021e1abcaa682df10c20cac85a427f99de137431d827e8c370e7c35e84e127861c8431e88e68c2f1eac6354607950a2dfc0598e228407080c91e45ff84ea365a2f5cb7101662f422f0c94506ea33bc31783b70672178498d89610e19178627185ff11a21c2447386908b672dfc0488a848b3f02c49b6459b902611ba2c6ca0b1c15159e2e986070cfd0c261be826b0611155614e894686130c241d4453fa17e3f3c33f451984fa23e227fc09128e6373a26ecda90a621b6435044cb899e3be2252d24f24fe10347c74487a3aa47642208fe688f31634162444793020d044c9434d89a21afc4e3434b849e057400d81890995093e0ae8237809a12940268d5100360ef423c8023046e145c127834b0efa1d3c23a84c7069a01320aec01b02ba121c2238cc0899715546648733198d128e66187391a29121e2438d510099127e185826b0f8e2812243c15d269d0d2eab886ce849f2cc439b8b10846f345c39b8cc282db042c1a5415d82ba013400d8023030a08dca36816d1a16131c3188a9b08ea121c2508aef049e382a0b6c8bf0d2905760c2804d072a37fc011801b009a057426392b1093e04342518aa30e6605b2251c4a128da261a250c3070695127e011801b009a057426392b108f211d4243cc1f14e611ee189834a88f33a94026434b869637b20aec3951a2e2a7459687330a3634546ff815d18964c246d180ef0c6e03fcad0838917e911d6086810b1601057668b8c8d153a2cb40ae8c4a877b51b4026416da8da2a82026c01b1a26013400d89c0809b013400d8d12809b01341de90ad009a05fc1de8731003605b423a953d198111d6595842518921df43d887a5191505b6398804d0036008c0b643bd8e62013400d818912a105b60c48cc2809b013400d89da809b013400d81851981013611b801b02da01345888b33135a1ca4598404d82da006c02689ad198101360b6804d0036254423888431a26042c21287290efa2fec64887b10d5e28120b6c04d003605b45888b3312fe2bbc394876d16621eb4a9e87a5160105b600d8a9b003601340b684c7004655e41de8ccb18a654f4077880519250ef6212824f8ef61dbc24f416d82da2a943948aa282db042c263816d1a4a22bc629416d871a1ca4acf8c50809b008c685801b82da05fc0b6804d00362474127828da53236a42c7869d0a62)))) (q (q (ReplayFast.packedGroup 6 0x174c302867e89132484011883511ad02ce33d867d0b9a0662036c48900360324059848909b201b426e87371a2d137643787311a3101b60368cc289b3008c244c0b3091220d426c87370e62113c6a244d9906a3364447844f886e24e431a8531225e33bc06284690d6e1274227448981664b1424487370e624f9c69c4489a58a4f9c495444f833219d21e0c5131b3202944b84107a55e041a1ded4550d7e16643ea86290372014c2e986ea858f14042818a388167067405982c719ae1cdc13f8d40858f008c41a82c719a10b6e1e18737169902ce39c83bd114a0b6c85688351506128c05985e116f90ef601187330e7220d466943878a0222421b8c50315550a4629593bc833b0a440ce8371178e1ccc39483c086e30dc4148819d2b362f14396856517910dc60ce83a5052203240368bbe856f566c1de419d85222eec39c87310e6e2f145e48bc7033a093a148c291056e09fca368974856f0adc3998c02856f09fc60242a3827a04dcad0429181920a44026883506e22732148c2910a6e2f6c39b819110de2b9c5ed8537023a2f5418581090a36093c1b783870e36268a148c29104fe0a8a148c2b705210e1e261838712aa1afc2cc87d50bae18a40dc86ea823b207c08e443b947a09d452c43c1978a51b45e442b797c220d4974429180362f62064c18507820a4415b80c9186a10ec2b28733186d032606483c08877006c61640c982fe03240ae43c1830a0a4415b89c5030a0a4415b804d0042254a1dbcc6f0e5231b21d8c3bf0a92405a1d4d59b00990e76536872914d50cb6269895e85230a4415b832c87271a9c30c432d82fe05740c285651aa2190218bc9410a220e72148c2b70522283a183c3931bfd0ade1968317060e093c0648317065a0ada15ac73905690c5e19683a90e6e0c5c00d8c5087530ea419683b10e72067462c43b187520cb439c873718da032629a80c929210ea602683a9065a1ce4398873718de29b41d6cd6718e10ea602683550a060df419687310e6e31c45aa89d316ce1dbc13387c5062a0ea2151c73905450e76a338940870f131c5ff43718e621cdc60c432d865a0e1c1b887b3062d0e1e6a884488597099c165432d8522276218bc15d0e460132183c73917890ade3988bc885471cdc60a429f8e621cdc6384291906a013213fc6a528ce36a4288815c84af029c3068b9512ed09569e98878845b4b7c7ec867681e703cc89c85c70a923f5480b421b919e123a103c27d037a382c08794a683fb0dfc48840c781fa031a0f9c33110a503f607e894f094903f6202841108263dda07acf8f1d360ffc7c040c7ab123e32061c07302450126040807f005101160228b550091022e06f934c8093022c0c2804500924acc2f08ccf043634ca045c049008a0dd437d808b018e0804a4c83910185031e022808b031203d402492b31aa615d407e831d1dee08b40928e79018e0c3464b40c7a1d23f0486a8837018d06862dc805281eb0124421808a818f346c1368bf6811f023c13b826b181d022e0458190811f2f7c1368cdc811742b4024c04500922514007860b09b9015600680f480930124022808f00aa08040c881510282031c1ce85c504b616f404584df02fa13842fc4055808a01540f94049811e01140518499040215bc02488c7036d0386065847304bd023e6678c57034201141ba808f0c16419c96d870d09fa1a4c5548ded0ee21ea415b8c96811f01142f080e10436023a070c255008a028c24c81a11b52038428a817f029e0edc1d1895d03fa011428a83b7040e05341a88e4304ae1be439785210b52329a12bc0450a2a0edc699420784ae023a0d0cccf18ae0114103906715520114833954506220d443058d4f19da13f4270869303220e646f687710f520a840d082330132027c069855f02f9095e0bf872f168d081e667820704371cbc697408f9a3e31ac6098d4916960df4137817f011d081e7528d32811f23ac55e4045811e01141b88ed1173e011404789ad1a1a086c103838704ae1a5c6674257808a42b45544207811e0114a3384e509c2354c2f490ad040e31e453b8d9b24fa2f4210dc08f008a21bc699420f8c72095a010c6090a221c2c34e94fb29ea4c5414e80a1004219d20cec5110c121c2c34e8ed1065e53ec1d8824928d6014a08dc35f12f901165cf808f008a566c0c2821b0522083c151811b14ce2bd463583ad04fd046e047821b008a0614148820f054603e4acd954504fa0c1c1ac8d33023609fc3b887a90339046e1c386f92a8a09f4183955106d628d408494bd0ef6550408d829e854703e41b589212a8252ac0928c572a8a068c82c429ba5960ada148c21b192d083e0c48045973e315c667821b008a0c7c18880f92a8a09c4840419d83460a6a08dc3590f4e083c3a24045973e023c319817f011e067410d80451866308c5e18af506160a8c08487c325560cb4a5e859918d50116022821b02360c7c18b411ba53217a4188831f02360a4218bcbdf04ca461a148c291162d046e5fc8c7917be042408d421baa7a086a153c5110c1253ec3de870a853f5514500421b811e086c14f80c71ada094214fc191011e18cc10dcccf173e0a7c18a8c5704e2023c094821b04c20a8c26c421ba572023c3e287a704361444304870b2a8a1a4c6ce421b84e2068c3e287a70f2e1dbc95c80f904fe551452b8a9f0c5a) (ReplayFast.packedGroup 6 0x2940798113028a2aac146953d11ad044e0a281130e7203cc4e44113814a03cc0a282030166081c246876d2556250402685110df603ec13d957102262412103c2b51869080e5608731150d051697180fb828a080c07980fb18b21cb462e40fb814a03ec0a282070e5a06145578503167a3634603420781f603cc0528371030a2aac59c8d8d180506761db87330e5a31c20a2cea5040603cc0528145033a3094399815d0aca309a0cec0a50522051424880c9024a080c07d80f3098e0434064820711461df43b4819d072a4fc40de830d218e43340a386e9218a07d4867420795f21ccc57b4145814a0b1c0a2820715b2293c263810b0a0611ea103c22114a905160528291058e03cc0528145040e1ccc13082218a06093a103c2030442081c1558b4c828b0b6c3998a79028a2c2a16dc2030a2e2c241108cad0712042c45d42c7830a03ea155c4c711b9098651c820714f1088652c8a691932081c51b40fb81e6029428b80fb0406098439c872d0556140c163804d17ca30e42888b55098e26746c689af0cca19c458e81ff0c560882163c0a5052203ea155c2911515098610180fb01e6029413d873104c2140c148804d182e0ad45aa837d133e26ba148c56502b90a362818c99049f131c1274261840629645608a6906fa0d440ae831116aa0a4413081fd0f8628dc3d693d31ab2326435687ce84f703cc66842558662561207dc0f3014a14dc13d85030406131c14680fb0e723054636824f1b1a095465640fb851a131c281853717c603ec1278d8d04aa31f2146c4c70a0614dc399873717c230d41278d8d18f6095612a82da840f0c14103427b85561ce439b8abe828b140c6c640f384f60d2c052827b01e6566c0ae40f3814a03cc12b815c81e709ec19480a504f60a340a2831b01e6140c1d6838f2a260cc426382c7021611ec1c5cc5d0e52316a079c38b08a603cc189839c88a7114c3948a5b04ca292a229ca4d04ca2972163c15d0a360b1c25084991bda0c4c077847b0ee203fc3b482f905ea0f240a4823f00ce01f4996867f08a62c9c36b86dd2b69128651d87291471087611f8698828b0eb414680a5092204940ae851b028a042c263821d0942140c23d8c290e52309a250ca7b0e5229e210ec10b098e145c4518385061a1df44cb87b1043a06740de92ef18b90876186810b043a14640778a5c828b131c16384df028a093c24ccafb0e522be21d6c18504f5081e1c48206828b288c5138a29144a05140d18a2287170b2c394823687070b34617427b8706008413d429f853e254a1c1c28d0a910c5e31c820f019655ba166c0ef15010a3621d827b814a0572127c10d094108de52581a314d5071651f81a314c102960c48237038a0ddc05285170406093c026817f10d6131c48280eb089e042c4cb89c906220e0a127c28d038908de0e28d67046d07160e281890785082e1058ce717c6280c63e420b8dee1ca45f2820b18fd07160e181890a91070e21d824e814b4b8c05240fb986e1ccc61a40b7909e36c2052c18909220b3405b80a5038502de0268189016e359c07d8729016630e207dc0b3186d02de18b89c4814b0a3c166804d014a131c0bf81890a2e12441bb8d6716aa36a494c8499120a26bc34986a30bfa03ac05b835901f620149b389e5072e06d40e282fb05fe0c0413d876b0ae10b3602680a502fe062424880b307060c4416681c39282083c0658639035e070c236849d0cf90e0e39b8731075a0ad2166c04d098e145c6b38499120a03ac16642cb859629320cfc19f17ca0e0c63f409981320e2a27fc37f061d0d7e1af84fe823b252408e40fd898603f228dc25729ad113e1bf844e82b7027c0ad42198a36086215bc19d1785080e14782b680db0a3c036401b887a006a04cc099040508e627082388a6314c4492457d8aa60442196c36b002653ec83885fd0ba20cb22bac57512d2085c7324575a30615f490341158be604522b7c5ef1a49113e1c6838917c91116944924f088a402221dd3e7089d0b2e0d18a6c85230b2c21d4211819608441488347292d157e4d88b9a8a9b4fa413fc5bd288502ce13f80b3049d15264ec892a816709fc962828f056e02cc4ec828f056e11c405992c5125502ce1cf86371cc202ca13fc27f051e0adc1a592e3128108861af82212b0d14ce29980d7202d14d606589e68a67405c2a683be83ab075439888ee8a5f0ff493845158dc60b0a26ed4a51ce1028606b918d01421372289c35f0a06057a280d3830381056e100836d1065044e089815a89bb010422a44498ab6155c36a42b7856e0d2e13f834b063a13742248dff0672140434f88b1016514061b295bf29825204417867e89bf2c343948b0a89bb18c413f88d6891315fc794444986ca37fc19d90ba856f0adc036819d0192112429b819109121cc439b824f098e26dc0758b210616093c96285371a72047464d44898e6e093c9628b3a889314dc0c88b13071235743be87690a6e093c4db80eb0ae24b14495811d061a31d215bc2b70787112432042db85b61ce41e142b7819222e211ecb430e522d12036c23d091201b415b86311a561ca469644d9912a2ad211ec0c9033a01b4244827f09ba13646a087291a860c741ca864527e2049411e8ca089bb0d94399872d1a8a0c74a3844d989b2006c59644d9906a0b92244c06d00461224a2a80b3053a)) (q (ReplayFast.packedGroup 6 0x14660098e78801f004c00745178026533a289c0132969144600994ba8a07004ca3744df80263b2226cc0131db113360098c9e898f004c5ac44a580262b8a251c013182111fe009847e8943004c6a344998026347224bc0131575120e0098482891b004c39d447d80261332230c01317a1114e0098a7687a7004c61143c38026323a1dbc01318f10eb60098ca88757004c65543a9802633ca1d0c013166d0e7e0098c96873b004c667438b802634c21c3c0131a650dc60098ba686bf004c67d435d80262cfa1adc0131a790d660098d3e8697004c591432d80262cba195c013160d0c960098af4861f004c58b43058026337a181c01319890b960098cb885b7004c5b142d98026315a166c01318bd0b1e0098c68856b004c63542ab80262dc2153c01317610a860098ad0853f004c5bf429b80262eba14cc013173d0a560098abc8523004c549428f80262aa2146c01308f909fe0098c0884fb004c5ef427b802634ba130c0131691093e0098d008497004c5a5423d8026352a111c013182508860098bb28423004c681420b80263102104c01317d5081e84a8203a1460fd484e41ffa05e012c46141f58f021484a3e41d58b0e21120e1cb1b0e4e2c620cfccd90e4e335a0b8c6ff0e02014a0a5c5d50ba213544a4814b03924f8c14c84e307420e54444819f02e2070c0928c75037a0c348638109021a2c520e1c1710baa13549f184e3033e143c39f89490ba2052c0e4826b09c622242ea82990742175c18a81c303aa2c2c53c8ca306aa07f20eac7351931070e1358e8282e3175426a93e309c6067c14c83a10672143c0a58949111204942e881c902e22f3a0cfc29906721b7c372802b0d2218620b8c889061a05c447f80d5033a04240868ae0833b431c86a81db1e4105c62ea85d100a6092434892390d3e03e40b8909120f20b4c82d4171826204ec45e90f51e42108c24b416d86ae09ac18a94ec821f06f408790c4829b06f48d0414b829605320aec50d0bf105361cf83d2829723649e24149865e153a0a2c06907d9044e23084a681fb1cac56040c7818e03f408984a508124962089c41528ed03ee339891e81e71aec4df40b38a4a13ea052c7350e562d3a050c5ef0bda2de2036c687091d013645b82fa804703bc557402186060d44a58401b81aa000a009c06d009a008400d80a5004603ec059819d06d6004c5aa8511065a54f4aa09071075e1c3c079839101421b8c0e383b081f7006c0268023014a01b4010831d0636067437d836b29f62d5428895410e1e22dc37280fb097a0e4410840a5804201b400d80a5009a008c089832d01e60dac1d783912a261444387828f16aa53ec0d990710026028437181c70a65028636186f3261e16d479e93e90141044e052801b06d6013401185110e1e1b9c37283ab2a260a3c5aa94fb03661bec07d8211097903ee1b4853d0c2503ce4a5872d12250296036802111ad01b600d804d0046566c01080b30716006c026802300da0e3c363831b2a260cc417b82f9065210dc745875504fd01b6036801b01660134011851b04ae566c010848d0eda4aac052818501e6228c56b872915a903ce5ba872916ed029624687710f521da43b987990eda4aac077831306b6140c00d804d0046566c01081a31b0e03ec954811106560c9429c853d029201dc03e818509be05c405880d9011a088c2f48705265a321a036c01b009a008cacd818900422abc3948aac809b008400d80a500da08241b580b301e601340c48511119622f4387848d0d261dc43d48b55113203ee1ac81a306260a82079cc610e5a3192036c02100360ea40528021003601340c484d90166095c0a280fb091a1db4955806d2af208f499780f32a260cc418d838f070e146c0894145975a1ca45d54113862612343b887690eda4aac07781a3230e4aa408883250a7a05bc0a4915301fe07d417c86dd22a903ee632872918c503ce6528729194501b60c2801a804301b42b281c30036248405280b301e6029400d892103860624010848d0eda4aac0c2824b05c903ce630873318c501b600d818902b900864648ab4803701b4010801b123901b601089c90037006c03685650045006e0528021114a01b400d8565094501b61e18021804201b41538112819309c418781a3064e0d7a036c02101e6029407d8023019626ea010c0f301921cc460380f3014a01b40a280230296008414f414b82960324052806d028a008c12b80f300420df44de816d03a903260a58145019214dc16c8190829703cc0a280231ace1522064cbdb014a01b40a2802304ae0534064814b15d6298460d8b5f11460e0c9db851282970534079819f014a01b40a2802304ae00840a540c9829a03cc0cf80a500da051401182570192052c43380f90d2640ac18f81ff16d20b3414a41ff92662a041c1829b2831052e49b89bd03aa0d7413e81ff029612343b687b70df21bdc673414d81e6067c052806d028a008c12b8d67053e24dc4de817f11ea0534451820b0ef505b6281899e828b029408980f3004203ea089c0f3009903ee447888a81e7179c9f380a5003603cc39b80fa81e7006c07940fb8876345a079c43b198502960a280fb02260e446ff82030e5a317410180fb022606141c8814501e6029439684c7155e140c46b836b2a7a0ebc180822102da2c32101c0fb02260e446ff80f318b2) (q (ReplayFast.packedGroup 6 0xc4c1868c1a8167048c30185f7036a011428681290256065c2e686e30dd2066c3878289065e0bdc17c80710165065e064867c82870d44103404d83e60132095c7a1008904a60c38044824719ec064c0c90089004e00982d8819314349f180c90ce61b8c83a40c989aa130c30491751886143418888671b5241d4004870f01f2180c2fb834f25be065c091812b0d52061c0648ce901fe049428381b502be1bb43b883012915032626a84c322ea310c0c38ce90a0e057c3b6877125561da4064906320b207bc0a140c981922bfc094810b09b632dc27f8c3e81932bb458780c91595065e99f80692b0612ba091c4d50622219c83a90bf0c12119c0c3848509aa0c444339075217e119c0c38c4322ea4b7c0cb86031b5203e400486090c960c841018351025e22f40858317053a259406a812325c21e5418f42038642227410186e10ade081c45e81e9093649a21a8c351213e0fc484c435187f60d42190c3210931128653a8c8b16da366c5e74499a22e43e41fa910686a3101c84943118d3a1a8c14e42e9a0ea0112148c73519ed04ae24c8a9705220c4454c8527025629f41748351152a45d452293c904ce29421a8c499152e0a440958a7d04ea09bc520861b14a10c4617484a114fa0c443978a948623126454b829122ea09c452242e985220ba40c78a7c85d30ba45168499152e0a446218a6306a20c440fe8609152113662548df48933126453e84a1831e0a4224cc6cf052212644a48c8089331b3c39a8a950e064ad41748a2d05222844528842d27ce2a42216c30b069309ac0fe42e9830e0a420bcc6a320e9007679d801d0b8617042a6401d980245640bc8499104200742198606845701c4a4a883d2b324bda0bcc82105d201c40bc9495028105e617481870249050633e827a803b20841748071283e4fbc1158125292a1b4c0a980e7003a061c2168615008a09ec0a08679069223dc0bc82dc8933208417483ef0da603d223ad1450e0a452207ac0f50ca214bc3238f828407080c46d43298cb64482190c641080e0fec87b43058c5e11d464642d5831e0ca40b4429ba41a193c90741fb8a1a01120b4c843001d048e8ee91d70a6e40ea059c9070516048a055c2a705361c9c11040a38a1610dc0594021860a00841ad84a104ee0c54055826103fa0d4c153857f014502ae30a84a08147128425180a30c2a0982051c30506fa00841ad84a104ee0c540fe8d5d02160c843be87b105aa18f41d6402183f601f41278077060a0c5435b84a10e5e136413b81910156008406c80a30a25008618286b709421a84251872f09b207ec03e824f032202ac24c83e7047a09dc06287250182034c01082c706de167c0788fdb233605a422084431562465c8d0863b19f9008618286b704c21cbc11e82770042207c1d641fb83f60c1425086a10e5e08f413b86b704c2128c182852b0c7a35bc3ea8263075a137c197833b00423d1416380d728aa256c30c41fb860a128413b83150a260c141538353094209dc18a861504c253b43e487930f861e6c0fe835b06fe14d4127807d0b9207ec350859f89420c1426f872f103e08f229ac437288a14d44f386230b3e128a36ccfcf29a91b467f78fb502623efa367c72b15311b0e62c80ef15551b061e790bf0de115be2b786c1251e0fc493146c187f60fd492b456fa4de492c203927a86e7061c35b42e5a432488c1fb8f68840715bc1019095025e43e2101c3f5080e080c097910681530dcc054420b84160c4417246bda9c219fa35dc43f212d1ade6da86af830a1aae1ce83870e560e2e022838a8d4b1cac12745558ace155230ac185008a192c30a444786da08cc223822e8d434b8c43c469b89a21cfa34cc31503f91a5e3978b508d2b43b47b4813524511a1e1b682850d3e0afa33bc4d50865191e32883fb1f31014602891330c8d19d608895672a9e3d32328c0f50a5e10441fc8f848a5f1054209852e878308941e04615873a18541c540f581ea3a6c20b840124d1191e1fe847e8c8b2afc305c72f158512160b9938a88cf182c40d848508cd12ae25584190fad0b1677b82c50b222692321c10b1505190688b910b07e243f231fcf111e2a101c78c463d9d4a21e231bd21f245a11047fe4633894e3a52317c47502122cb2316c315061a31ca315ccd10c2f1c9c66a46158e6a09ea307cbdb07122c4a306c0a51699182e40d860b08120fc47c2460b9eee0ff492142ef85de4bda304c4d10b3905ee0bd898e8c0f061c022824f0e6a061417245fda17e205a2fcc045054d136e5c88425171505be290838d289e05ba010c1090042136c48145eb8aae52722f3c50b262915be88b922b025e428a2afc55f20ca43cc09c8f2c8abf157c847812d1edd157e099812f1e3512262af8489027e04f4783455f9e4243bc09d905a8983157c26085f10add13062608d228bc3290c2f78aa28a77292429d8aa08ba3042c0868b088b8b380c6f4451390f21714289861d0cd6477c90686df0ba21cd43ec8ea525f2053613e814d076d17463ec8ea525f2137c8d045c58a2618748ff45b98b1624022d9c985012916a613e81bd076d166694790150882498a2bfd19310f115c632886630cba19bc94d454f88ca19f22a4c331287d004e0099544811f004c047409d80260272022c013008914f60098d908a73004c4b7453780261efa299c0132955) (ReplayFast.packedGroup 6 0x27604e813f0349031e4b380c7026204ec79341438b8616dc0cd4113849e0472063d0a120be04d478a408f818e10d408e406d811e2d5402281fb06ea01b444086c0811f011429291850dc6225a036c08f022601b4180837502b6066c3aa9016822701b41808375011e056c022809f030e0034292803f045e152419d91850c12225c371817300360f240f6406d86ea011429281fb0a8a22dc0228375011e027c036803f045e0cec2b981fb01aa010401e80810e1e4b6c292854502b62d540c7818b22ea06ac08e81130eaa1b8c1df411388da26540a1406d86ea07ec38780450a4a1514047809f001a001c0088b550df6036414a806d02d20474360824e80db118c089806c852b011429281fb0a8a0dd445b42738d8609dc1c1415b813e056c960820129d603b20a6c4770239023e022852503f6023c2a240e781ce05348ec40e78cde195c917408f811e135402240bd817a19b433591d8817b48ac33891dc811f011429281fb06ea02f4022852503f615140fd8375008a09cc073811d16aa0364047818f031645d462188b701f24e140a1c1430f0a1b0c1c18477113a0e9c46d40e784e6565c04780450a4a2d540c581fb06ea1bec062809901aa0a5462191850c12225c26a88b701f21b8c08e80c903361e14231847701ce116a14bc16b0566076214ac04501aa03140478525031645d46218609112e135407c86c301910a4e097813702663c5a148c4431d7909ce04780d704e50a262d8887a84e701141ba81fb0e1e14942a286e30dce134426a8261833608ae418901681930474064882d0525071e2d8846c82d32214022408f96aa023c30883d6829b19548f0409d9f1a04dc793408f86ea01145aa95730e250086006801111a5003e04e864b008a003c0a688790042566436f93090faa18540928519011d00863258045001e21e40a693090faa185409285190042023e047866d0651023e871865321bd00863258045001e21e40a693090faa185428c8125011e40b401090c50e6a16a20a6c09d0c960114007887902d21b9436f85b1038e4f7440f82631342023c19c8907029a008439a85a923461c148d0845903a905363258045001e00843258045001e21e40e393dd02d2286c04789a104c6207c39a82890299071e3258045001e21e47528295001e192c04e804510f2185418c85810a32008439a81c72326023c8b485a92189071e007864b008a02740108735063205a430a8a1b053e17bc13981c682d3027414b864b0c2a0114007829102d2008439a82ad0b0209841878109045619ac86d42ad801e192c022887927ba26842d4919f0cd6466a14bc169052b003c18f809c8523192c022800f10f2023c13b827323260a7a144c00f0e6a17bc2f6829f0606029c0a44261801e01141db8735075908ae092851921bd071e092851921c106fe2c89340813b192c022800f10f2027439a81bf25c609f20dfc64b001e185404e8735061e08ec02288791d4a0edc0848511011e43542d4822b232905a63258045001e18f204ec64b008a0084007c09d0c96003a055ca45071222ea007c631001d027632581690c96027418e800e813b06240df80ab06ce28641d7809d044502ae3258045031206fc0e380aa837f18540228727037e0eb41308497094654041c88dff058d071e13981890c2a011411e83ab04960a542f78109061a142486a91df1b0e4dec9c682b5127a1fa20dfc615008a1c9c1d681bf04c10276136864b001e0d9411d861506760cf419f838f072a0c740e3872707560274125944105de042418690d4838f192c0078395063a0e3c136823b0c2a01141d684df047a098431282df06b6071ca204001851a14e43f68001052d099e0778b6084a318140cc81712a69085e2ed82171f9a085480242178426085c8b8424f85ca50347b283fd242d08460c386b7030e1854128827a84170c646fa4209863213c41614207855a20aa03ec07d023903d621980f50239080e2dc83d483e718dc7fb843f1ff1066e21884670239065e1b785f4823b047465a818f0751047608e818b0406066c0cb8607023a25240f98c431902134442580f90d520c2c0928aff20b5080e148819683e71cfc08e4197832e066c67a811d12923204059818b256a4f9c08e830b19e207f40c38b1e83df17ec314867a832f07bc0cb81f304d62fc20f9c1ef17d233d413383b5171107be971819b832e33e208dcd97064e046a0cbc72f19ea02cc3958cf6823b0114127819704221cd413d811d27ce0d7a08ec197042204749718208823b01141278357032e084439a827b023a3204086819b0696065c1088d59008a093c39a827b0d5a0d5c08e8c8103930dec24f419b808a093c1ab819704221cd413d811d085a320208ec3a5103e4f4c949811d06be0d2c104820b0691065e02286a482f3138cad84129879e42fc0bc40c98c7e032484a8415213103262078409214502ce381838b0a1a4f8c38180b30716310c28680c9116e0dac18f40c98e060e2c28680c902521c3c371867c8253032433e870301660e2c621837706d60ccc19784d50c12061c09291750192174c2e68fd90dc6219c83a83cf0bd2392c0e481972b06048c0cd848712ca04a40858109094231da0cdc3050c5a04a486a41978e060e2c36e83310dc6173483a819b0d2213ac27980c90c1212742344129a16607448634123862a))))) (q (q (q (ReplayFast.packedGroup 6 0x4cec2d18359224e01841c440d181a23f1a1e1c4d306b102fe1ac800f22861064213913d1e660f8c89c8133027242c4834804b0786134c05f43e386b2109c7998419227a015c00791430b46044437084d30dce452c1e191490af219ac1e2881526760e4424d90b10e8244da1e1c111204e14dc06c866108a245121cdc83105f50d66007914306b23ccc184811086b3003c8a1811106be0ccc89d94312279003e1ac8f330856003c89e86e922720444187913b275a4fdc834812f21610d661ac811086fb4d141de4359801e44f41a484d50536003c89e85d706910b463c481c0801f04449be90b1083e0b4400784d11b750c1e096906885a33ccc1b5812d22764eb4834400fa6fa42c437486dd0dc644e48a5914905360b44341800f228e19cc23a838a801f003c2d387170d6620fc432831509190aee17382a484d32c343938b0a849b1b8c26e4247837a01f478e42438dda1124738422f8dc60ce426e41d983b208bc123824121a108be80f82432045076686290e3049a40820cfc1d9033e1cbc13441d99a8a231466d41ab9f1e110c77f41a182d236b4047402d860e046423883591bfe0c7419c8eaf005a17ec0d585d7034106ae18e84711bfe06241b3833b21760d6445f802d031e0e2c1bc833907360c1c4c681d90756114c29081ab06fa0f0c075822f2b420aec28c85290ddd06ae6ff85fb06b20c7419c8eaf0355076618e84711bfe0d9c19d8359117e00b42fd83391d5e0c1c0ec81ab81aa06ac041806907c6068637a86f3034219f21f1c67308d9076685d898d06fa0f0c11782bb0dea40b40ec43c393861a1c4a1808e805b063c1b3833b217622fc82b899b02924cb401680d7078607660ec807d04b20c341f0c2f91ed50f0e1e181d900fa096421f82f91f350d661b38dff031e0e2c0c4831d06723abc1bc839b060e22fc2388359265a135c1d0d45504190d661d0867d0742188c45882c10dda03ac35685290a320a3ca2d876d255621641ac8719297a14741ae43b987da066a1d0c6e30dba173416094c1044e558473a437d858205a434f81250a52515c11342499c8e1354460932d0bba06841dc4119874209241f183a112922c0c1be8b1307de2b340f78b3904ea0f8457883a10316046451843e184f60f821f1cb3d03de0f8a1f7c06d07c32cec0f78b3906fa1cd458941ef874207bc59e83e1159a0fbc12443e18742063c1f08b1286fb063c1d041ef874207bc56683f10493063c58941ef8742284456f8527031e07bc589826b06fa0fcc4a4801f0ace09245818d6f024a15721bec3a1031e2c4c5088adf031609ac1be8a3122ea2cec28488a115e10fce1d0818f1626284456f826b0a4e252400f8581160635bc59a81bd021a43121f0c3f107c22cf21f8c3a114222b7c0c58a3101662cec344843b16550f8605983e087df0e841f0917507c71cbc59c43e18e562cea1efd26b062249421eec5bb2ad10d861b1836114890d661ac824b0d1a088a0d0c68503410f5e199832124a90f262be85750652085a11ac36d04690da61b48613034a0be41e3d1b723d607448b043c587de172a1dec3ef08fd0a361f7828c876f0fbc24143ad87de4e021d4c3ef07890e961f783c6872b0fbc23e439187de0f8a1c4c3ef07c10e161f783dc86f70fbc1ef411d881a04721bbc40f02390dd6205811c86d7102408e435f880e04721adc41302390d46264811c869f100c08e434d880204721a5c3ff02390d261fe811c86670fec08e432987f20472193c3f702390c861fa811c86230fcc08e430f87e20472185c41702390c2620a811c834b104408e40e781ce0692000c3fb0001082e140820a80a30ff402843039f5617f20eac67303a90bbe259868a85cb061c30a427b9886011208cc30b023109be3938c7e84d323146a0405580320152131c1730c4108e65a0801f1566328413d8cd6803f0b9429684d10cb20b946da8263187613444a482390a5a1afc07c83210a8a271c285937b09164f9c1779573023a474c00f8d0f0d8609a406b8149019e4fb45d0857d13e6101484d4269861e0c2435d90a8803f0b9461d83210a5a13442a2850b27ce0bbc8e986bf138e25246da89ed0242007c245811d26f655cc11c830304c60cec19793dd124209a411a80d7062109a630e80af27da0c9c137826916f50c9e5ab82750afa11dc5ec43218d360b92188c6710cce4a047c8840d24a10c0e1728db5187613444a482390a5a248435f834d1b8a4f9c17785770a8a138c9bb89ed25d60c0a187d0a1212a103478a4303823a4decab9831f0de60754181430988261014788430390be035c18190852106101484343038f0a121c09e80ce85f3101408e42ef85ca13444a4823912421afc18f86ee85cb4f9c14d4239a7ce08e216fc27104d6131a11cc23905350ace04e869484731afc26882b31b6a252429682390a890ace35f84d1077a098c19c832f18765154159814b0b621764353847885670e4c375427b84f608ec159427b980609ec16485271ade0d541858109070a09ac24f8309037a1ab43e18e3700561e6c3dc86231c310ace9718c028537003c13d42938ae2198c159829a82d30a4c0b442b38cc61954330921285270a4c24442ad8a9e066a14ac6e31b51093e1d3812f1e3d07b600880190105069691d922b0cba47720b4c489143a04c409a8f0e82b7260c09f813321b9) (ReplayFast.packedGroup 6 0xcb6196830687530d6c19482f91ee10cb61ad82f91ef90a861508091065906160c282a0873b0624147439b88c20adc11181852a0212921c8c22313ba11821c2c38505f20dd48fe4385a3ce06948f5402b8c6a00ac00f814b0dba1fd216fc29b0d5e049e1da8127225e3a3c9a893a906720cbc36f86d72901049e74981270312145c6a8801f024a14641da831f21aa0e740d782de824f51b409342bb8ebe50b20e7c755039d0a9615282ba84cf0e146b180d7057208cc1338389819e15d45c9426784ce0be48f6916303a207948dc921f2736007484d813121fd099e119857d04ce044214cc241280d099e14c91ff0572062c52281ed10e22e4c85281d103ca099c8e380f10632173a1c2c38507be0be41949244870b4a0492d830f24e50df61be838524ee0c3c944438586be0c84935437da4be4914199925086f7135437a4359a43248a408e8f68860f0c1c92a42bf857e479a1a6c66712d90c9e193924d1ee60d3491f432786b20474193926686b33e041888f8c85770aec92843079f2a047494242bf9eb60c9c8f842bba4d60c9c7c842a5854a0c3c1a48f78854b49141b58f86853f2c540848c76852334b43958d2a84fb0c2408b8fcf2529093678c83331e2507de12681f706d60d7c7b6424da4323da41bb922a83ef3d94184921c83e7445c1b590fc83bf130439789f2839b442488a83491e51070e26a842e83571ba428a40a5814a1a5c306419783862c720c8c327220d00be017926d1f2a0c9c92a417f86be0ddc7ca4177a5120dac7d0415786be0ddc7c84115822a48b208bc36b06b6496a08acf6f06d6487a017c02f24920d247be402f86d600ba078c637052207ca074c53b148a17c42f040a199a602845c085ef022a343a05bc41907a1025e55680ef18b5024e1338a44811703e43c290bf0d020f3c2ab8093011614fc361408b829a5564045812d069e197c940926b2b1a4462049c6811f5642fc7e7878500fa06ac7d0408b82760474185835b212a3f3c85140058632025c40f8543030e142c00281fb09fa138c08c80b701d234445568d3901161b1c377872f07d234d448788b11746024c048876d2b0d03a605b80970a16207c00284e509c2138c39587350116344c5578d3707d2243c93e8ba50d12301a05bc097030e142c08c8319103e150c0c781fb09c6334c66a8cc101161b1c377872707d21a4c668890f11622dec04980b6818b1394270927d097903060478db906d1000e00191e923f60dac7ae4097800a210c3008190800b143c0024029a6ee0bb44d9400586de0a0418c8005022e0f0426c829b00520afca6088f102ae2e640a1890f0eaa05da014c29b28aa1a9c458940b055e030401480f101d100a6a2a829b0d4e22c415780c12816025c002831903120dbc14080c507d603c40148551284200fc0bf40c586de0a0418c811709b21b1c2958197023e031434741978d8e0c641b7828101e200a40cb8551284200fc271819b049a12da08bc6c70a560f9c6f884d3023e045c48584b7012e0304271819682ff1d543fd84ad10be0b7c13e8265053d05de1b7828109b20afca6088f102ae2e64417819a82af1b1c3fd81cd023e246c04b923c828348ac90c8321244504d613c86670cca39b2068c4d5263902fe13281a30001024e29192ab119a209a045c52309a2563a044c14b0ced0216084811880f70a1434f84dc80c33c843748f2880bb1a440294057908224fc98a4051a0a60dd4822402f9f120c3c7ca4015a27e0e6a001c00306b60be47ab40039eb604748f3400180ba3ccc00190b1000204d48a0400380ba3ccc0009141027604fc8349139005e0054001402f805e44f40309143000245042498050802b00bc89e80612286208489385af00ba3ccc02b80012282005489d811d07221f7496c8dbd273a4522001c00122820174799802f227a01848a18821224e16bc02b80152276047400192fb092201ea001c02f227a01848a18821224e16bc02e8f3300ae00048a0801522760474001807b87221f7496c8dbd0dca4522017c001228201747998015227627c47088073022204ec09f9069227201ec7e38441005d01ee06f80430c9a00a404482a5057605da017c05d1e6600048a0801522760474088802f077a1fb496c83a8802b01848a1858b00ba3ccc0009141002a04ec4d29068802b01747998001228200541ad8110802b10f4030914300ba3ccc20d83cd227a044405f912703be16bc89c801500a31b7c8a5401580ba3ccc000914122d604ec03d87dd20d201443ab808b274e409c0ab8fc7002a021404940bf80ba3ccc0009141027604fc8349139011605fc9b1406180ba3ccc000914100c204fc89c406180ba00042e3801d226d0176030805d083a44f421491430b4602fc000914101a21f843ff839480bb017489d40d1817e0e14030405d817e0444030801b01aa035c8138fc7088201741f3913c80bb01741be837a817f124400d40038002450424984950006452a030c0012282018489e832902210186088800122820be40d2913b100e450a007c1790971000e17690b080030d6426a8359000244f42108f33017e003c8a1913703ee050c3aa940322723cec858800301b20b54108819102c60c1a001c111020a1d840a04001817e44ec088800f07b2066c1e1800301a2003c8a1844100c204143b0800080c3003c8a187650fa2)) (q (ReplayFast.packedGroup 6 0xdac92e418b86560d44194818a86a34864188922286830d0419482f923c90d068f8831123cd059e2c481670ddd0cee1c2920486574894914830f24350c968f991fb061e47a2189c313249a4904199925886270c4c933832124fd0c4e187835f24e10c2e088830f22d90bce2c987908027179c00942e186f6004a0e1c1c3002500ae0158012801f003c00940898112004a124c24900250b7e509801285b745fc00942d997ce004a010c021002505e60bc8012859b167400942c7a692004a15bc9c70025028e0518012825304a400942b58c12004a155c2e10025052e0a58012854f225c009415d82ba004a0ffc1ff00250a86265801285372304009428f9156004a13fc8c30025098e425801284af5004009424b8d92004a123c8490025090e4978012847b4f8c009422f8eb6004a004c0090025088e6e68012844337bc009421da63a004a10ccdc5002507e66e1801283d7461400941d9a6b2004a0e9c523002507362688012837b133c00941b38a4a004a0d1c5270025060e0c180128333151400941978a86004a0c7c50b0025062e17c92168313018c0368984830f150400940578026142c21b80cb1b9a4d2420f8056830b063c009411f8026142c08f8849097e035c6be411f823e01bc06a8185024f049c0c38f9706be3e9a0c3c37706d64a3a0c2c013086e142c0c2818703163bc49478ef306b6062494b418b802610dc285830b06123b849438ee30313129cabb4187802606147cb8fa7034a3e7c2689576830b004c21b850b002206147cb8fa71b12362c0d280a30c663e7a0c2c013086e142c0c28ef1251e3bcc051835b0c664a5a0c2c013086e142c18583091dc24a1c77186330145049e9318f7f0612495a08fc11f24f649bc18480d51f15047e08f80d5020d047e9478349023d0346009852501a2142c33993152afa370a08fc0d51f4d041e199834f1f2d03ee0c3801281df062c00940e389aa004a05fd0fd24c6126c92140afa1f2441c19091168157426487e813124b10296052819680f7004c36e84d5077101164408012805b27dc4548d7a804f4bd4009c0130535005e0138001002e27ea013c92d03e2009a00bc1d303d63d12009c013024e1aaa009d46d05be011400b867b0cfa391c2f485d30b9a01ec055801328aa0624016831d06ca37fc0298199051e0ce41bc838b0bbe0d8c28484dd0d26512c29e80e305421dec94e8df68027004c45f8340802702ac1fa804501de004c2518223056e0e3429088bb0739004e00b867d0ba606cc07780ab058e0b7c2818189051e004c11082db0a4222ea009c28f058e0b7c28180bf056a148400995a08157005c33e83f500f603fc262902d05be02ac19584a5061a06f4057834081df0b7c19283f5094a005c33e85d3036602fc0c240af87ea0b7c252802d063a0fc40c240ab81fe042403d84c5073d01ee07780ab002e01ec33e85d3020e042c00b867d0ba602ac077810705be140c02280fb047a0eac4218189015e0a3a083c2df065622fc42181b3030a02fc19240fb802e391c03e80ef015601ec1a8867d07ea0b7c07d8125205a0764409816f1c8e19f4180831307a6035401683651bfe08bc0e640fb802e391c03e807b06a2210c0b7831305b103be05580171c8e01ec1a883f505be129423082230216210c03e82b7062605ba055c0171c8e01ec1a883f505be14cc05584a5044601f4186816e8157005c33e83f5059240b416f81250a66391c03d8351061a06f486386e9219901ee33e85d31c8e0fd416f827f00f61464092902d099a091c06a81d880f70fd413f88bf108606cc1b880bf0599005e1fa82df0c46047c00b838b0a3201ec180831d03120a3c1cd8503015e02ac1ae82cd2a021332055c2df0a3a02ac19588bb07a502ae0de80aa815f0b7c12582b5043222ea055d4372a9901ee08f8017015600b41b28dff067202bc2e9867300f60832057c8b1048502ae1fa801722d202ac1b383af067603ec1c3867e8157005c0c483f522d2188c08383b0802f047c1fa82df071e22fca89831b108606241478257002e07e407f817304c60f6405583b10bae1b7424280ae81570fd402282a7030a131c16d8219015502be42f80af01de068c02a40af87ea099415b4055a0d641cc09f8f08802f0e3ca89831b04ae1b140c48843117e216c0e5942b05e6005c006805501b205a410e80ae84af0cc412a89cb05ed047e1fa8257071e544c18d86c70662095417b811f10b5095e31182ab0ce60e442a38257063a281a1c8c2ab0bba01141a0802d063a37fc30f88f70b2626aa1c3c3bf29d2405a1a0c189070e0a3a155c6230cfe174c2e682ab0312041c1b3891f06820cec2f284f5075e21cca1c8052820f3f6408342ab8cfe174c1d042578312146c12b8107851e0fd4083818504420aaca8082da820f0a3c1c882b707a6041c1f9439185be02fc0d1839109490fd61fa81ae870f0b7c1cf8119070e540416c43f585aa4a4c35543f385be0ad41e9933906490fc61329194858f011416380bf0bf10fbe4c5829c84a310dc295825087d720b4006917a87c700041df8da507c60fac17c91db03a646721f5c75923b10f8e8ea81d3232d0f7e36387a287b3449435e43cd861e3c92134c10d04d217421e1d0db0cd6437a1e0cef70466164442243bd99921cbc69240fda89603f454343b586b60be479b81d11e91) (q (ReplayFast.packedGroup 6 0xc9c2da80ef01b2010c9d382b30dbe0adc9d083ec80870314001812b0086047409d909480870c9c04785b5018e55a42588d711ae63c54051813d06561b94110830703aa0d347c8403b807600f4021809d01560194188807501060442032d095026243e407d8065090902ae01c8042813b0d0401cc5b50071020e01f8d6327164274098910680eb07440024043862601a400281bb018100f607783b4807700140dd803b062601a4060403b86520be40628005037602c401d85b50b620c9412f924704821974601403b818a4c3419482f9000a00e419281d122b500e60628dbb003e0ad40c280690bb202540f6821902f6099c0ef80a0800b02c40628005007200ec02182f9034a0ca48cb91b7236201a40c280ef0e9641ec09e8131234e00f48644043818a00ec8d98375062247148df8069030a03bc021874b20f9010e8cd813d026246a4865803d81f607b43ed8272807700ec8d9811d1e9900ee17c835b1e9100e6062803905f20d6c01d808f064e036441881b301de073c1958043027a4e9c788403b8072069417c80c500ce2e649cd803d0b6e173c49885d9012a07b498182d51d4a00ec2ac817b05720824077838b210641b47db821300e900f618990990156170c09e8f3b243900e601c803d013a4e6c041409d862604f4098835d180243e41ba9116810742541ba90a280eb2dec1d88ba0807b2e6403380c50b6e173c49885d9012a07b498182d5007616240bd857d05d22dec5d08735174500e6047832701b220c40e7832b013a04f409f93a71e2900160588103000a470c4188039011e03647c681cf065604e41b8809c807303bc2e18075106203145cc80391262073c2ec809503da00ec01e817b295e15d404990a080732e6408891fb03d249fa002c103016205bc1af836b000a04848e580ff1732460401c808303ca48ca041cb992302064c2e180692736300485380830396447401d823b01ba002c8084121818a02c4081816f06d6001403485b51ac636ec00f80ef02861d2c36f81cf0bb207b483f822104320dcc15b855926ca0484104838a8287040c2da80c502cd0016062808f01b23d3c0a18d771aea03bc41881b3039e010c25893a701463c5c1c59455295e0abc02984730bc600143e9404382d2010cab0821f097505be08180b1236a20c40b7808f01b23dd40c5832b039f208436f82b6831704cc09c90fb274e425a0b7c5c323d22e648af816f03d249620b7cb99018a24c42ec80950076263c15c8388820703141898327064a05bc8da88470b6e24c42ec8095030a00ec4c782b9019e0f24081416f82de0c9c1928313018a0c3c8e088470b6e24c42ec8095030a00ec4c782b9019e085c081416f864e0c9418980c5249a470c42385b712620c2c2ec8095030a00ec2a9898f0572033c081c3bb16f10406823904d061e414205ac0b50202040c28040b5832a1d1c3a1878f0eba070408480b4818b031406b820d0315031610c81cf04a205bc07780fb064e000c11685b5018a20b4ab48831062e4e84132836b1e063d3c794824103de042c5ff4265a12e3dd409690fa84a308640c5820d01ae0944116418b86ce0c9a032c1d3064e07b40bc800f096e01943a4812105da425409e818a84a30d6c17c80d71ad20c9c128807327461fcc791425182de16d41f680c5031e0944009422d82de0c9c2da80ef018a20b4ab493a1018d08360b7837b039e03640628dba839f05bc06a8327018a204a0b7c08f062601a433e863922a203020a3c05b010e0a6207fc33b06be47a2062c0ff03a616d40cc80fb0ba6051c0b780c50dbe0adc03981cf04ca15ac14e820d02d608b49c6800526f50996145898b0241073e07d80d503da0f6c1f7944882df174c0e981990dde0cac35c816e828f174c0e981990b6a0c04377883b0d7256e40a3816f81aa26e20a3c30102d215ac734816a81ff074c36b819909ca49f489781cf0dae0adc07f80fb0dca05bc0f78147180e0c5413591da828f52f43be876900fa0c540a3416f81fe03ec0e98199030a03bc27e81ef1502335403e847b02de30bc186800518e9073e16686d7225e074c0cc84e524fa03ec0c2817901de07bc22786e5039e09941958003074e334c5408cd50a420a8a132c2cd03a6139493e8d6301aa035c1ed867304660ee45ed8b7b04ca0f8a1dcc3bd0e560ee45d143bd974a0ee613883e2876b07b443843b18e5e2e921d7c3810e5651845da405d8dc6174c02e43ab8e0a334a037c06f0b0a118a1d4d09906123c421cdc39b07520d7c18792788753492419992608743479c8f5833323c90e1e1c390a2873f0ccc87e439d9e4e3c8c1af8f2a82ff3e940bf8f7c864347c419091e687374a341eb926c872349bc947832124ad0e3e8df832123650e2e361814d0f090e1e84e832121290d2e93f91fb03ba470a189c34b06250c961a08324870b0354123437b831e1154276819886f303ec2424371a74e42821b3c0d505b10c9e19383a9064e0d9c7ba830f1f050d9e193834906d649021acc3a70cb633420b3c1670bb10d2e1ac81a506950d661ac832905f2490a1acc359249d0d961b283bc86bb0d7490c43658e6a1c9c665435da4560dd49144359862249a21a5c31306960dd491f4351851a4dac443416b800605ac1da8f3c865b074c0bc84b686570d64195836b07c10cae7b2835b24350c1e183832d1f3a) (ReplayFast.packedGroup 6 0x24c01986811f9e53c4817803b0106022c0c1817a81ff048479240cf827e442c18491068067024c1c28032808f011c335866501fd011e06280ce8067011c019813b0126038c041815903fd04ee049814f02f500ce049804701c600cc01080828067058c071803300964d34ab08283027613620b1c093008e038c0e681970952060c112836f02f60f5410580830ab6394c22481630a61053e0ba8246808f038c0499493008e092c49f81f8826b042c052403381c612a41a1833500660af40198347066a053c07184a904f217a411881a50cfe04d43618ba11baa08546ee41a589f213a4a4994ff1f9d024e0d5809301c6069404981cd01c61ac40c7882d07da4cfc2b18557044606046c0846312121bb20d5c1cd01c61ac40d5933f0b0a088a0d5c0e30126069600687cd29261bb2049c1cd01c61ac441887e50952061441d84ab0b7e00341ea918904fe156ca7d8079274622d40d28095029e152c09186d5014e378421d8092834b0d1419f91988327116c0c8cf1106be3c620a0c14121f20644793414182820d241b590f683170d7c187910a82f707340b980e329260082011c02318b9024e36180970bde024a08ed0a30cda421204cc39f015d00fe37186e9035652bc08e803f1f520a1404c855508da16c49864177821609a2041c03b0106116c0968139069243aa090cf2b06663c9a041c03b0242116c0978f2b06663c9201dc0830076427c1a490a282df0c64161403b810600ec184909c82d7112c85f4169889a034c163402180e605a40e6802107a209fc069824682d312b40b3d56907ba1ac42ab822307aa00446f3407382ce066c256956900e620c407d855702d24d9c01080c90456160418d81b701de094c139913682d3059c0cd84ad01f604920b3c0fb039a1212048c091070d055e0ab8d7b06be35aa0abc30906d63ab20a1c39d03e60ddc18490f882830f34791413f86920d3c88b413b866e028a090cf691ece0ccc7b64117822e0502080c101057d014602883a1061e0d7c8fa411f89363e0205ad11720a640249279269238a16bc0438241006a02d2083c069020d045e08b830f06be489a08ec2c105860db47d84117a43a0ccc90b411585a21faa083cdbb02074cfc33e410182020c3c1b58f5882033d5c1a491e481ff19c490640cfa3fe19b494440c58cce0312063c06912524cfa062c65f23f9030618791f481630e0c3618275012502ae3f783b6813b0a94055809c80f3027403c80ab0549027603c809d1f0e3e441998fa0813b0274184834924ed0276944834f24d501e604e807902ae05da04ec079013a02c47c882f9032e3e6a058c079013a04741b581972501027604e882d047a4df4058855f016f03bc9d040b18dd208f204ec1cd047901e603c809d016e02c410c8013086e063c25380948163027405880b79dd23ac42c5856c816302dc0589251022e027492f937d21fe04cc3748114816f02c404e8079016e1ac47e7928906b609f40cb84a6816f1d9c05b883107d6368205bc4e5016202741f4823d2b1a40bc7e790ab025a447a058c09d1ef23e84055c58b079e162caa481f8813b01f47bc8003039a35fc2e38079012a20c43b38da0812b07e4051804707aa156c2ab88e9091d01061af833321fe443402080b681230244199835f2125024684f830f2131020e1268f148073109c01c406580ca020c1c8835f0666492a041c083023e1a02041c065020e3e2c184926e80cb49ec0328fa706924a3a032c06524f6020c931830f0721020e020918880cb019494b928f04524844334819701ae19fc80a844327fa343a032c4c30005014619091fc80770d3c1998f14800b085c2be8091061e0ccc1a48eff0d024002001c005000600e6020868101ae09fa002c00300720364002823c807300e42328219030a000c3588fcf0db242fc149812b003e06c201cc00301ea162c10c83ce800b063c7d54003807200ec00280c5030a000c06b80d51f5a040482390511b76110415a801f004e010e1b28d0e800700e40028003208e41441b58f02800700ec06283270b6a000c0c2803901a603b401380430ce2343c04a80ce80870c9c40984652506010c1ac92288087007c0e786df23864a1c32d8717133100e601d80c500a2061403280390006010c2328813056a007c0d8865b1f2604749294039807600e4032c051000a0c9c06a904b06224112028c03b000a031417c835b00a20c9c0018f01102611947bd812b003e061432e81b080a30ca417c803b000a035401c904280770014047803b00a20be40d280d52091014601d808f000a0354028403b811e00142cb808f000a035482a835f208d001600281bb00760da401d8065270e0c4a01dc0c500ca02746dd82b5010600ec05882210432035c0ea80cf04ce1994687409d818a0274986803b000a0c9405581d122bd02ae19280c5013a4c3401d800503a20c2a04ec0b10511020e04e80c500ca00ec0418004813b001401d91fb03ba49fa041c0b10106071c8fd930d2869020e8fd8d632869019601d8005000601940ed8f8c80eb286c1114065818a02c4001803b000a04ac0478221043219c40ea8d0f00ca0dac21f8f9a80cb076c7ba403b800a02c4062803b011e0c9c00180d90b6a061402182f906b60194788812b02623c8cab4801f0ce206c2032c08f03764e9c791813706563f5c0b54043811e)))) (q (q (ReplayFast.packedGroup 6 0xcc096811e8013038c8c4800d217e164425480150dce1ba40e6816f030e0b740c08563279a19d2002c0150dce1ba407180050df607ec45b800904f6098c17480c91b520cd400c81290026008e8c4800d002216449a0816b0076061c31982dc8033005437380051b52032417481eb04f6002437480e3039a00640118027012202c40284027828a00ac03140238046064436180b12985008e03b836b06120ea405891ea8033005400286e701921ba4071801900ee009c01081428033001400a81fb116e0cd43738da9019207ac131827b00121bec37480e3003203ec017811d004602c48fe402f804200543738da9019209ec0fd86e10dd2038c0e686c30122417c418804d00b9008e33686530642031c90040199e2a004e1c186c30e5e008a002c0fb01c6001400981cd005e065c00c402f828a00ac4c24019800a17a407181cd002600bc8c4818504f2061c01080150dc21ba40a180710dfa38a499f846508be006406c84fb091e233c05390188043005437480e3004100be07181cd0022003474a83ed267e155c2b085eb130a088c056818f25e612040374013800a004c07180150dd2066c8c4804b1ba205ac22881cd030e00bc07d80e3002a1ba40cd804b007612a437386e1039a05cc0198039063a0c6caaf8177117900e600b8071148e3f2a019c0cf01fd00be00880a904361fda009c005037e004a00bc6c3012e1cd41c1401381ae061406a80fb01c6005437480510dc20734242809900e23a9471487d900ba4544338866d20a6016405a4005800a00e400a86e90026001402386e701c607341cd837d01f61c142428b4d1a82042c04c4005802a1ba4009819b000a05a40fc400581c60054374819b095202747d580ef0606011c5d080e9000a343a009c0150dd2038c0e6801300d2051401580d71b724cfc677823305262e84687857d030a03ec0cf84851a6a04d42f98041223d004e07181cd002a1b9c3708079002e199400986b1005e059c01994b70e0a361404a40339a821ac44188033021604345a68cad02a20e6417f8345012900ce3588d571aaa0252017c0e300f9004e07180790cca005437386e900260c244b6817e8027038c03c80150dce1ba400986651a1e10fc4b69260802f038c03c80150dce1ba400b802f00664a3438280c51a6900ce1bb865f12da4952017cf8f02fe197c4b64027825a428c1bb9094802f038c0e68831002a1ba42548674802b005401980e3039a005c009802f01a2009c2b280571329009e00b80150066009a017c4370366166c12540278026009c15580d300e9005e07181cd0066005c130402b80d24cfc06a8222802f035c0198027002b065c00b801501de014a00ac01701c607340178831202e038c0e6802f106200fc17d802b002e005407d805d00d24cfc0a28189052501762e88ca102122d02029c03f002a00bc01980e3039a0bf42df807b03ee4e84099812f032500ae00b80e3039a00bc4188107202d005e01f801501c607340178831030a1b8c36e8dbb102616d441681b3001a00ac714859b101a10e403085d300ba014c14294e1002d018607d806100a61a4419882db00e1018622b8070805700bc07181cd105a00640d98831007e1b7417d8dbb0dc6018400a8033030a117c05781d5010a0cf427d848f005602dc18280710196116c9d180f102663bf2065c1cd060a038c0a680ef0ba208e205bcdc105524e22015c02f01c60734418803f0dba0bec0c2802b0c7203ec1d1408581c607340178831007e1b7417d8813002a389406f8084815f07ac3fe82e880e304d40cf4061807e005407181cd005e20c40198185068a1bf437d833f09de0bd4038933f08ca16ec034817d02e201842e98177033d01c6071802f007e073427b84ef002a00cc2cd914f00c307dc0ab81331ae500fe071802f26fa008200ac0e3039a00bc41880150dba0bec4168dbb007e061426180ef2742116c1b580611e5e3c1c78e824f059e31d200ac03301c6050c071802f039a01a499f8015227e00fc418807121da0d7c87840719c52038c038835f219e448c89082cf0e2e3272038d11703c2432a01fc0e3039a00bc418803321d2432401f81e121f900fe07181cd1b7620b47918139016e4172017c0e3006600bc065803f015e1b8c88181010226061408b807105d20eac87f41178dba00cc88286e3220606140598cd30e0a43fc3398e290242440201fc0e3015e00bc01980cb0282040408986dd0dc6061408b803f061e19c4888911319a202cc6698705221a19cc714910f02431c5c66a403f81c607b4077887120be00fc1c14117a1b60c3c86c4113874e436c86c830f21ad040687690eb061e43a2065c0fb039a040406580af0dba1b8c01780851d4a095416d8290810b021464a41018216039607d8118819703ec06580df82160462065c185039a3332057c03301c600bc04c819b022e04bc01e8090813302bc0c5809921ed032613d8da901f101c62c385b30bb207ac031402f81c600cc045819b0dc600bc089818500e224fc17480790e0a0404049c3a719a501c60e680e3030a00cc07d81250116066c37186dd00e2044c0778101074e066c23680cb27f2379c03580e501920bdc1c1832f231d01c60cd8173024a4ccc0b280df26ce4e9c9b082951bce01c414092ff09ba11b40ea8148811707340718378810710e4029403381c6) (q (ReplayFast.packedGroup 6 0x334c01983df000a000c008944480670c3418a826f006500e63218a2a806f001400c800280670c54633402f831a0a7a016c3c703ae465a015c1a923a9001e0a9809b000d00a62178326804f061400d80191a1e010c752801f02960b941828023824a00861e186710cda445a00dc0050005004e69c8d370e6a3352008c005025600140778011000606142eb814b0086004c26080a10e561cbc18a80228027004400980050006052c2eb80ef030a03ec052804300360dfc01080230e5e09dc561811b1771008e55f83af1a99008639a872b158251845db401b830a005e3158cd28027001400185d70296061407d80a501de05e400887fd0baa0c541868cd310060d842848013027a04dca2d876d0ee61ddc955879910ae52f43838ce519962e1463f8693034e03cc2398be48027481c0f281f123063ec47cd4011800a000c2eb814b0b62057407781d50022006c009864901f60f9c1028021011a0614052819f008a113c6ae84fd0ef64aac3b787c3002e551c322873502da296200bccd31a4e200a009c005000606142ea80130dca1b7c0bc8017063e26fc2394017800a004c0bc86df0dca16c40ae80030bae004400d85d5063239d4a0180e0802708041088005000616c40ae85d70022006c20d81d501de17540b881850296004c046809f01a6005c1b692a702aa160c12d833900464ccc1598027033a0a84038402782b60c54186867118f5008e42f82c10d260a5c12c86711a1e10fc7b180fd0125005ea7080f910be005c02a81e703ca3c3a009c201000a008400140118b6205740ea80050006175c0a5808101ae16c4119801313fe0044324402181b208cc11a84650ec6070a00dc0050386248c04f83c0803300642eb93508033009c010800502f200a400c869300420c6499685e9005602cc00d8023005a334c61c836313a100b6011801b00324cb43498021063217a407d8355005e2bec632802d2ae2142416b402f86aa4cb42f480fb016600cc4e88b5106fe00ba019c9d11a89008e00d932d00321a4c01083190bd203ec01580b300461cac695802101f60c649968019016600ac2f486930036008c395802d07020464017c0052b3e13f411e402d8166316a011ccd30a120d8c383884f10aa4aac3a894d918621094575401b804203bc01580b315022abc3958aac8033008418c8e470c464cb42f485d705e203bc07d802b000a05e4059824301e61ab436386c5047e06d417582270b26006400d820f008a13f401181c5046e1cac1654023922e008c45e815f0eda21640168cdb1a322eb46cd8c0c805b00b4191846a805b223458a872b1685008e08c810b0a3e113c0118d3911763172015c31b004f4cb414d858f0491008e1c681f50849008601085d7000a4cb401185911bf9008e723932d05be02cc015935e804306cc07780fb000a087401080b31c8e188c011802b004e34e408c858d1a55009e01580231c8e188c0c280270e5604642c68ccc804f175ca8a8185005a009c66a402d8a12141455240278056008c0138118805700141d985d705e2391c996818502f214a4121845d0b7606e418f40279a5a04241ab932d0bd255c43bd88510e0e1a4c12186ad039206bc6034023830a02cc64d8c9d0e5631d2010c0b3265a391c47b856926be1b542c78242803300142eb80f5011e02cc9968e470b7215a43134015872a4b341d640138466320ca704011840a08d2006c005054d002610c800581c600543748009039a00140068011002620c400c802103ba258c1af8f5680433d341af8f4880330c241bb91e703b646ca009c0e30012005437481cd000a0034008883100263ddc8db81db23d5004e0718009002a1b8437481cd000a0034008812710621b9c33e82ad267e0f74027814300263e3c8fe81db2389004e1b5817f1ea23d7c78286830b5a0b4c12081c10f161e349bf88010176042c35a401180d2040a006c009002a1ba4071800d00220e8406091fc8023002407180150dd2066c04580990026024400686e7073607340088019061e00dc06e80d501ae03ec827900302320164043844107961f4439e810b139d006600a86e90012038c0cd80130122022c04c80dd001a1b840e6924324c602fc2d5805f030a035406b90492002021c01883e50fba1f7c3a1937f131209ac05c4011802a1ba4004800d000a19fc2f48279002219f2009c0e30079004600a86e924d23b5c07186e107221b9c0cd81cd00e607b404c818501de035406b80fb0936017c4388091199a046405a88bd04e204245cc80670b7a05bc7dd8b6e801b005407180090dd2066c0068333064207a40ee811117320e3a006c0150dd20024071819b001a0d7c8f881e903ba04445cc91be801b066c1d081e903ba456c5cc91b08013002407180150dd2001400984a9039a01f400888310d622754016818700190046254807d00220084a418018804301f42548f391f0a07a47ac401986663e8c082867f08a20362008c01106663d4479f81d1226d004647d8f38801b063c04a82dd231205ac008800d0c65002607180150dd2001400980090096080a009c1bf0cfd002600a86e901c60734004803b1bd637a40cb86b100460252004c005002a1ba433f8021002600242e28d70802735cc0968e048013038c8c48021001a004485f8dd102d6005437086e9039a002407788bd002618cc051401380ca) (ReplayFast.packedGroup 5 0x1c0514001800a0044001808101ae03541b38423083a000400580bd1ff648ac90e9041088200d41a8828d22aa1fb496c8757074a3884a1d400b800601fc04080d701aa08bc1b3802b0002108c20e80ef047a08640fd8027002a005c00e8025249e49fc82991c5222e00d40ca82410262002c85180db01ed00963388441076e41248db81470fd500760778fe320223f0c0988fb9007e07447e9401781ae000c1b38423083a000410c823d03f6009c00a8dfd00fe020406a822f005603bc07d93330082030c09282e30b32036c16482e7002e40247f18faf0ce216b402d8241022a0eda00bc015002e19c422083b7209246dc84c87ed010e065402d80310e85005e22280250c2500568fe8ff1088247aa000c00306ce108c20e807f045e035406b80fb01020054335801d0056005c000802d0352465c81e91e92106065402d8087006204c486b8dfd076e030c3f680db0e8500b67f486d11fde3ed402081e31fe90006001807f0102035c06a822f06ce0074015801701de107401f801508460864000823d03f6009c4868441005900ae0bc8c010079005e00180d706ce107400a866b002e00ac00e80ef01f607747f081e91f8a00fc7d9813103c63ef40208fe4805707747ef4017802a005c0ee802b00060d9c20e91b5003a005433580ef01f607a48959317007e46ec83d857902620f1486485a1008246f2015c003002a19ac0558818803b0054335800306ce107406b8011003a00ac01b801703ba469a015c02b1fcd00de0ee8fdc803b00540018367083a08bc06a80d7010200440d994030eaa08740cc839709ca07ec3658027009203c42438287004a07a48a680171f9100560018367083a01fc11780d70102004400a91d91ff200dc0d985c3043a06640fd81e9004e04441798ebc802b0d9c001807f045e035406b808102f2005400e803d83661d540cc8221019a139c10393fe803b00540018367084603bc00e91c3219604c401e907c807f0ac407c401d802a000c1b38423083a03bc2d2801d007b03e41588612803b00fc86d91fb0262421200ac00306ce107421180d501ae03bc07d80812666007401e8041008606542d2805b007e479c8fd8fed210a15ec3e08035010e1f4400a873d0922036c0614043a366470c8cd907d239219b40f14041896a4f8201fc003069619b40ee91b320fa15ec3e092c9078900f681f81dd207100de00891d903ba46a200bc66f0351004601b8011006600ec0c28315002d00ee00280fb00060c040c281a304ae0a3c0a58ea509ca0b841228125034203542378393024500ce002812a80230ad40e98037003e0c040c280050332139410e8003062a))) (q (ReplayFast.packedGroup 4 0x3ec000838d0c1e4b8c66a4001802e0024072810b001e000c0d980010022061407d8e090ef61dbc66085071b9e567c0af816116f630bc075808d00da111c0768cd3035a2f6c009825d1ade049463a826d021d005e0d98011030a0d8c0068cd2801f00440c28cd08007000400d81bd07ce000c0074013830a185a008c011003e0ad400b81850e5e004a008c011003a005c0c2872f002603941bf800900da09ec0108d190bfe2eb2010c0e506fe00240038b9b0f0e2d9a00ecea5002e061400d8005029600ec01080e7003a0c7a010c0010036052c044808f08ca03642288046803b000400b81a30012006c978871d06720cbc002814b0076039c04782930db60b1200bc01d003e005c69b401d802e34dc000801106aa0394004818501de03ec00d80051d4a052c044805d04720494047940303fa3bdc15d4017803a0ad400b401d8012343c28380e506fe34a4acf8c5904f6005e3958d34802b3a940a58125005e0082005c7350c15001e13a83530d31000e01480f50b1603ec0018173000d000e19680f50052162c07d8003001600540ec86c726f5005600182d9001612cc0e9806b01ea00a42c5801b0b2a05c407d858509f6248c9bd86cd0105002e00d80fb02e6248a001c24701ea00a42c5801b0b2a05c4177806b0005001e0ec823c8007) (q (ReplayFast.packedGroup 2 0xcc4014005800600040778005003e0ad4005400580060394002810b01f6006c0038ea50296008a003c0e5000a03bc0008003000e2914036800a800b0024002800101de04ac55a40098e6a000e00080ef1555000600881850366000c0078001001200340cf40098006061407d80150035000600880e5030a) (ReplayFast.packedGroup 1 0x1b003203bc0008005030a001c545800301f6006c00f8ea5029600e40114007800203bc0c280050e2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35746 : (runProg 6 (evenMask 217) (s35746,get4 s35746 0) p35746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h64 h72 h76 h80 h88 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z6995,(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4694,(R (R Z7663 u88 88) u104 104),(R u93 Z1070 93)⟩,⟨Z1827,(R (R Z5567 u42 42) u106 106),Z1827,Z1827⟩,⟨Z2770,Z6258,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z180 72),Z4146,(R Z7227 u88 88),(R u72 Z180 72)⟩,⟨(R u93 Z1281 93),(R (R Z5141 u42 42) u106 106),(R Z7798 u104 104),(R u93 Z1281 93)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5665 u42 42) u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2893,(R Z6482 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z513 12),Z4347,Z7358,(R u12 Z513 12)⟩,⟨Z1413,Z5249,Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z5781,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6738,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z806 80),Z4520,Z7546,(R u80 Z806 80)⟩,⟨(R u29 Z1557 29),Z5460,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),Z6014,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R Z6848 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R Z7056 u88 88),(R u65 Z29 65)⟩,⟨Z1119,Z4732,Z7694,Z1119⟩,⟨Z1853,(R (R Z5591 u42 42) u106 106),Z1853,Z1853⟩,⟨Z2786,Z6377,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z286 72),Z4184,(R Z7265 u104 104),(R u72 Z286 72)⟩,⟨Z1333,Z5161,Z7846,Z1333⟩,⟨Z2212,Z5694,Z2212,Z2212⟩,⟨Z2979,Z6534,Z2979,Z2979⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4396 u42 42) u106 106),Z7384,(R Z559 u76 76)⟩,⟨(R u29 Z1469 29),Z5271,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z5812,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3260 u128 128),Z6768,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z883,Z4551,(R Z7573 u88 88),Z883⟩,⟨(R u93 Z1595 93),(R (R Z5490 u42 42) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z6062,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3542,Z6869,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7122,(R u65 Z65 65)⟩,⟨Z1154,Z5092,Z7734,Z1154⟩,⟨Z1937,Z5612,Z1937,Z1937⟩,⟨(R u103 Z2830 103),Z6412,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4215,Z7317,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1356,Z5189,Z1356,Z1356⟩,⟨Z2241,(R (R Z5718 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u124 Z3032 124),Z6574,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4447,(R Z7505 u88 88),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5299,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2468 80),Z5858,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3319,Z6801,Z3319,Z3319⟩⟩,⟨⟨Z962,Z4599,Z7598,Z962⟩,⟨Z1712,(R (R Z5514 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R Z6124 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,Z6921,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,Z7181,(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z5116,Z7756,(R Z1198 u88 88)⟩,⟨(R u103 Z2016 103),Z5639,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2852,(R Z6450 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),Z4248,(R Z7338 u88 88),(R u65 Z440 65)⟩,⟨Z1388,Z5229,Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z5746,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3088 124),(R Z6622 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4488 u42 42) u106 106),Z7525,(R Z695 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5436 u42 42) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R Z5982 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3386,(R Z6824 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4660 u42 42) u106 106),(R Z7639 u88 88),(R u20 Z998 20)⟩,⟨(R Z1788 u39 39),Z5538,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),Z6190,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3647,Z6964,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R Z7010 u104 104),(R u1 Z10 1)⟩,⟨(R u93 Z1083 93),Z4703,(R Z7670 u88 88),(R u93 Z1083 93)⟩,⟨Z1831,Z5572,Z1831,Z1831⟩,⟨Z2774,Z6270,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),Z4152,(R Z7234 u88 88),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5146,(R Z7803 u104 104),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z5671,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6496,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4356,Z7363,(R u12 Z518 12)⟩,⟨(R u20 Z1418 20),Z5254,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2339 45),Z5788,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3201,Z6750,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4529,Z7550,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5466 u42 42) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6022,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,Z6853,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,Z7084,(R u65 Z34 65)⟩,⟨Z1138,Z5061,(R Z7705 u104 104),Z1138⟩,⟨Z1860,Z5597,Z1860,Z1860⟩,⟨Z2815,Z6382,Z2815,Z2815⟩⟩,⟨⟨Z290,Z4194,Z7273,Z290⟩,⟨Z1343,(R (R Z5173 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2220,Z5700,Z2220,Z2220⟩,⟨Z2990,Z6544,Z2990,Z2990⟩⟩,⟨⟨(R Z563 u76 76),Z4414,Z7490,(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),Z5276,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2412 109),(R (R Z5839 u42 42) u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3267 64),Z6772,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z908,Z4556,(R Z7580 u104 104),Z908⟩,⟨(R Z1627 u16 16),Z5495,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2587 49),(R Z6070 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3566,Z6876,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7131,(R u65 Z69 65)⟩,⟨Z1160,Z5098,Z7738,Z1160⟩,⟨Z1948,(R (R Z5618 u42 42) u106 106),Z1948,Z1948⟩,⟨Z2835,(R Z6420 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z4227 u42 42) u106 106),Z7322,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨(R u12 Z2251 12),Z5723,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3037,Z6586,Z3037,Z3037⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4456,(R Z7509 u88 88),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1497 93),Z5305,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),Z5865,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3326,Z6808,Z3326,Z3326⟩⟩,⟨⟨(R Z984 u84 84),Z4614,(R Z7610 u104 104),(R Z984 u84 84)⟩,⟨(R Z1736 u42 42),Z5520,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u20 Z2647 20),(R Z6140 u104 104),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3617,Z6948,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R Z7203 u88 88),(R u65 Z118 65)⟩,⟨Z1205,Z5123,(R Z7770 u104 104),Z1205⟩,⟨(R (R u103 Z2024 103) u104 104),Z5645,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2856,(R Z6458 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z455,Z4314,Z7343,Z455⟩,⟨Z1394,Z5234,Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R (R Z5754 u42 42) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3098 124),Z6656,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z722,Z4495,Z7529,Z722⟩,⟨(R u93 Z1529 93),Z5443,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),Z5990,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,(R Z6831 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4670 u42 42) u106 106),(R Z7645 u88 88),(R u20 Z1002 20)⟩,⟨(R u103 Z1808 103),(R (R Z5544 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R Z6202 u104 104),Z2734,Z2734⟩,⟨Z3675,(R Z6972 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,Z7016,(R u65 Z21 65)⟩,⟨Z1101,Z4708,(R Z7676 u88 88),Z1101⟩,⟨Z1835,Z5579,Z1835,Z1835⟩,⟨Z2778,(R Z6354 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z267,(R (R Z4163 u42 42) u106 106),Z7246,Z267⟩,⟨Z1316,Z5151,(R Z7808 u104 104),Z1316⟩,⟨Z2189,Z5678,Z2189,Z2189⟩,⟨Z2942,(R Z6504 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z538,Z4368,Z7367,Z538⟩,⟨(R u12 Z1425 12),Z5259,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2363 109),(R (R Z5800 u42 42) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u128 128),Z6754,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4535,Z7559,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1581 93),Z5472,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z6038,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,(R Z6858 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7088,(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),(R (R Z5066 u42 42) u106 106),(R Z7709 u104 104),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),Z5602,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2819 103),Z6394,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z300,Z4203,(R Z7308 u88 88),Z300⟩,⟨Z1347,Z5178,Z1347,Z1347⟩,⟨Z2230,Z5707,Z2230,Z2230⟩,⟨(R Z3020 u60 60),Z6552,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4425,Z7494,(R u12 Z569 12)⟩,⟨(R u93 Z1485 93),Z5283,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5845 u42 42) u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 Z3274 64),Z6793,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4576,Z7588,(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5501,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6082,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3575,Z6903,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R Z7145 u104 104),(R u1 Z89 1)⟩,⟨Z1170,Z5105,(R Z7743 u104 104),Z1170⟩,⟨Z1969,Z5623,Z1969,Z1969⟩,⟨Z2844,Z6428,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z380 72),Z4232,Z7328,(R u72 Z380 72)⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨(R u124 Z2274 124),(R (R Z5734 u42 42) u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3043,(R Z6602 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4467,(R Z7514 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5312,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2499 49),Z5958,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3337,Z6812,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4650 u42 42) u106 106),Z7618,(R u20 Z990 20)⟩,⟨(R Z1760 u106 106),Z5527,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2662 124),Z6156,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3632,Z6952,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R Z7207 u104 104),(R u65 Z128 65)⟩,⟨(R u20 Z1212 20),Z5128,Z7776,(R u20 Z1212 20)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5652,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u64 Z2860 64),(R Z6466 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z491,Z4328,Z7347,Z491⟩,⟨Z1403,(R (R Z5240 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u109 Z2321 109),(R (R Z5768 u42 42) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3102 124),Z6666,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4506,Z7534,(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z5449,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R Z5998 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,Z6839,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z1006 20),Z4676,(R (R Z7652 u88 88) u104 104),(R u20 Z1006 20)⟩,⟨Z1819,Z5550,Z1819,Z1819⟩,⟨Z2750,Z6218,Z2750,Z2750⟩,⟨Z3716,(R Z6976 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,Z7039,(R u65 Z25 65)⟩,⟨Z1114,Z4718,(R Z7689 u104 104),Z1114⟩,⟨Z1846,Z5586,Z1846,Z1846⟩,⟨Z2782,Z6364,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z276 72),Z4171,Z7251,(R u72 Z276 72)⟩,⟨Z1327,Z5156,Z7825,Z1327⟩,⟨Z2206,(R (R Z5689 u42 42) u106 106),Z2206,Z2206⟩,⟨(R (R Z2970 u42 42) u60 60),Z6514,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z555,Z4378,(R Z7372 u104 104),Z555⟩,⟨(R u124 Z1443 124),Z5264,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2385 45),Z5806,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,Z6758,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R Z7569 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5477,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z6052,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,Z6863,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R Z7099 u104 104),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),Z5071,Z7716,(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5607,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2823 103),(R Z6404 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4208,(R Z7312 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1352,Z5183,Z1352,Z1352⟩,⟨Z2237,Z5712,Z2237,Z2237⟩,⟨(R u124 Z3028 124),Z6562,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4434,(R Z7501 u88 88),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),(R (R Z5294 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u64 Z2443 64),(R (R Z5852 u42 42) u106 106),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u64 Z3284 64),Z6797,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z934,(R (R Z4593 u42 42) u106 106),Z7592,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z6114,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3591,Z6911,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,Z7174,(R u1 Z99 1)⟩,⟨Z1193,Z5111,Z7748,Z1193⟩,⟨(R Z1974 u104 104),(R (R Z5634 u42 42) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u64 Z2848 64),Z6436,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4239,(R Z7334 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1383,Z5223,Z1383,Z1383⟩,⟨(R u45 Z2300 45),Z5741,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3081 124),(R Z6610 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z688,Z4476,Z7518,Z688⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z5974,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R Z6820 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4655 u42 42) u106 106),(R (R Z7635 u88 88) u104 104),(R u20 Z994 20)⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R Z2677 u84 84),Z6182,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3639,Z6957,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4139,Z7216,(R u20 (R u12 Z149 12) 20)⟩,⟨(R Z1225 u8 8),Z5136,Z7784,(R Z1225 u8 8)⟩,⟨Z2044,Z5658,Z2044,Z2044⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6474 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4336,(R Z7354 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1409,Z5245,Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R (R Z5773 u42 42) u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6684,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z757 80),Z4512,(R Z7540 u104 104),(R u80 Z757 80)⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6006,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z6843,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z1013 20),Z4687,(R Z7657 u88 88),(R u20 Z1013 20)⟩,⟨Z1823,Z5555,Z1823,Z1823⟩,⟨Z2763,(R Z6246 u88 88),Z2763,Z2763⟩,⟨Z3724,(R Z6984 u104 104),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7003,(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),Z4695,(R (R Z7664 u88 88) u104 104),(R u93 Z1076 93)⟩,⟨Z1828,(R (R Z5568 u42 42) u106 106),Z1828,Z1828⟩,⟨Z2771,(R Z6262 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4147,(R Z7228 u88 88),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z5142,(R Z7799 u104 104),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5666,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u49 Z2895 49),(R Z6486 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z515 12),Z4348,Z7359,(R u12 Z515 12)⟩,⟨Z1414,(R (R Z5251 u42 42) u106 106),Z1414,Z1414⟩,⟨(R u45 Z2333 45),Z5782,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z6741,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4526 u42 42) u106 106),Z7547,(R u80 Z807 80)⟩,⟨(R u29 Z1564 29),Z5462,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z6016,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,Z6849,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,Z7064,(R u65 Z30 65)⟩,⟨Z1120,Z5058,(R Z7697 u104 104),Z1120⟩,⟨Z1854,Z5593,Z1854,Z1854⟩,⟨Z2787,Z6378,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z287 72),Z4186,(R Z7266 u104 104),(R u72 Z287 72)⟩,⟨Z1335,Z5163,Z1335,Z1335⟩,⟨Z2214,Z5696,Z2214,Z2214⟩,⟨(R u124 Z2983 124),Z6536,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4399,Z7386,(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),Z5272,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),Z5813,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3261 u128 128),Z6769,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4552,(R Z7575 u88 88),(R u20 Z894 20)⟩,⟨Z1604,(R (R Z5492 u42 42) u106 106),Z1604,Z1604⟩,⟨(R u49 Z2578 49),Z6064,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,Z6870,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,Z7128,(R u65 Z66 65)⟩,⟨Z1155,Z5093,Z7735,Z1155⟩,⟨Z1940,Z5613,Z1940,Z1940⟩,⟨Z2831,Z6414,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z332 72),Z4216,Z7318,(R u72 Z332 72)⟩,⟨Z1357,Z5192,Z1357,Z1357⟩,⟨Z2242,Z5719,Z2242,Z2242⟩,⟨(R u124 Z3033 124),Z6578,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4450,(R Z7506 u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5301,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2474 80),Z5859,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3320,Z6803,Z3320,Z3320⟩⟩,⟨⟨Z979,Z4604,(R Z7605 u104 104),Z979⟩,⟨(R Z1733 u42 42),Z5516,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2617 113),Z6126,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,Z6926,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,Z7182,(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z5117,Z7757,(R Z1199 u88 88)⟩,⟨(R u103 Z2021 103),Z5641,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2853,(R Z6452 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z441 65),Z4250,(R Z7339 u88 88),(R u65 Z441 65)⟩,⟨Z1389,Z5230,Z1389,Z1389⟩,⟨(R u109 Z2314 109),Z5748,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3092 124),(R Z6624 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4492,Z7526,(R u80 Z708 80)⟩,⟨(R u29 Z1510 29),Z5438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R Z5984 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,(R Z6826 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4666 u42 42) u106 106),(R Z7641 u88 88),(R u20 Z999 20)⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R u113 Z2719 113),Z6191,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3649,Z6965,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7011 u104 104),(R u1 Z18 1)⟩,⟨Z1091,Z4704,(R Z7671 u88 88),Z1091⟩,⟨Z1832,Z5575,Z1832,Z1832⟩,⟨Z2775,Z6278,Z2775,Z2775⟩⟩,⟨⟨Z244,Z4155,(R Z7240 u104 104),Z244⟩,⟨(R u93 Z1299 93),Z5147,(R Z7804 u104 104),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z5673 u42 42) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6498,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4362,Z7364,(R u12 Z519 12)⟩,⟨(R u12 Z1419 12),Z5256,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2357 109),(R (R Z5796 u42 42) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),Z6751,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4531,Z7552,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1568 29),Z5467,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z6024,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,Z6854,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z7085,Z35⟩,⟨Z1139,Z5062,(R Z7706 u104 104),Z1139⟩,⟨Z1864,Z5598,Z1864,Z1864⟩,⟨(R u103 Z2816 103),Z6384,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z291,Z4195,Z7278,Z291⟩,⟨Z1344,(R (R Z5174 u42 42) u106 106),Z1344,Z1344⟩,⟨Z2223,Z5701,Z2223,Z2223⟩,⟨(R Z2997 u106 106),Z6546,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z564,Z4418,Z7491,Z564⟩,⟨(R u29 Z1477 29),(R (R Z5278 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5841 u42 42) u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3268 64),Z6773,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z926,(R (R Z4563 u42 42) u106 106),Z7581,Z926⟩,⟨(R u80 Z1638 80),Z5497,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2589 49),(R Z6072 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3569,Z6887,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7137 u104 104),(R u65 Z70 65)⟩,⟨Z1161,Z5100,Z7739,Z1161⟩,⟨Z1956,Z5619,Z1956,Z1956⟩,⟨Z2840,Z6422,Z2840,Z2840⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4228 u42 42) u106 106),(R Z7324 u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1362,Z5212,Z1362,Z1362⟩,⟨(R u12 Z2260 12),Z5724,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3038,Z6588,Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4462,(R Z7510 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z5306,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z5868,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3327,Z6809,Z3327,Z3327⟩⟩,⟨⟨(R Z985 u84 84),Z4616,Z7612,(R Z985 u84 84)⟩,⟨(R Z1737 u42 42),Z5521,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2649 u60 60),Z6148,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3618,Z6949,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,Z7204,(R u65 Z125 65)⟩,⟨(R u20 Z1206 20),Z5125,(R Z7771 u104 104),(R u20 Z1206 20)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5646,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u64 Z2857 64),(R Z6460 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z459,Z4318,Z7344,Z459⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z5756,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6658,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z724,Z4496,(R Z7531 u104 104),Z724⟩,⟨(R u93 Z1530 93),Z5444,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),Z5992,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,Z6832,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4671 u42 42) u106 106),(R Z7646 u88 88),(R u20 Z1003 20)⟩,⟨(R u103 Z1809 103),Z5546,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2742,(R Z6204 u104 104),Z2742,Z2742⟩,⟨Z3689,(R Z6973 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,Z7017,(R u65 Z22 65)⟩,⟨Z1107,Z4714,(R Z7678 u88 88),Z1107⟩,⟨Z1836,Z5580,Z1836,Z1836⟩,⟨Z2779,(R Z6356 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4164 u42 42) u106 106),Z7248,(R Z269 u8 8)⟩,⟨Z1321,Z5152,(R Z7810 u104 104),Z1321⟩,⟨Z2197,Z5679,Z2197,Z2197⟩,⟨Z2946,Z6506,Z2946,Z2946⟩⟩,⟨⟨Z550,Z4370,Z7368,Z550⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5261 u42 42) u106 106),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2364 109),(R (R Z5801 u42 42) u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3209,Z6755,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4538,Z7562,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5474 u42 42) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),Z6046,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3512,(R Z6859 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,Z7089,(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),Z5067,Z7712,(R Z1144 u88 88)⟩,⟨(R Z1869 u104 104),Z5603,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2820,Z6396,Z2820,Z2820⟩⟩,⟨⟨Z314,Z4204,Z7309,Z314⟩,⟨Z1348,Z5179,Z1348,Z1348⟩,⟨Z2231,Z5708,Z2231,Z2231⟩,⟨(R Z3021 u60 60),Z6554,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4426,Z7495,(R u12 Z573 12)⟩,⟨(R u93 Z1486 93),Z5284,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5846 u42 42) u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u64 Z3278 64),(R Z6794 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4584,(R Z7589 u104 104),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5502,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z6084,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3577,Z6904,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R Z7146 u104 104),(R u1 Z90 1)⟩,⟨Z1172,Z5106,(R Z7744 u104 104),Z1172⟩,⟨(R Z1971 u104 104),Z5624,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u64 Z2845 64),Z6430,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4234,Z7330,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1380,Z5218,Z1380,Z1380⟩,⟨(R u124 Z2276 124),(R (R Z5736 u42 42) u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3044,(R Z6604 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4470,Z7515,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5419,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2503 49),Z5962,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3339,Z6813,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4651 u42 42) u106 106),Z7625,(R u20 Z991 20)⟩,⟨Z1761,Z5528,Z1761,Z1761⟩,⟨(R u124 Z2665 124),Z6170,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3633,Z6953,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,Z7208,(R u65 Z129 65)⟩,⟨(R u20 Z1214 20),Z5129,Z7777,(R u20 Z1214 20)⟩,⟨(R u103 Z2029 103),Z5654,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2867,(R Z6468 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z502,Z4330,Z7348,Z502⟩,⟨Z1406,Z5241,Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R (R Z5769 u42 42) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6668,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z750,Z4507,Z7536,Z750⟩,⟨(R u93 Z1534 93),Z5450,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R Z6000 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3455,(R Z6840 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u20 Z1007 20),Z4679,(R Z7653 u88 88),(R u20 Z1007 20)⟩,⟨Z1820,(R (R Z5552 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2754,Z6238,Z2754,Z2754⟩,⟨Z3718,(R Z6977 u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,Z7042,(R u65 Z26 65)⟩,⟨Z1116,Z4720,Z7690,Z1116⟩,⟨Z1847,Z5587,Z1847,Z1847⟩,⟨Z2783,Z6366,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z277 72),Z4175,Z7252,(R u72 Z277 72)⟩,⟨Z1328,(R (R Z5158 u42 42) u106 106),Z7833,Z1328⟩,⟨Z2209,(R (R Z5691 u42 42) u106 106),Z2209,Z2209⟩,⟨(R (R Z2972 u42 42) u60 60),Z6518,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z556,Z4379,(R Z7373 u104 104),Z556⟩,⟨(R u124 Z1446 124),Z5266,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2386 45),Z5807,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3255,Z6759,Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4547,(R (R Z7570 u88 88) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5480,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2574,(R Z6054 u88 88),Z2574,Z2574⟩,⟨Z3536,Z6864,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3850,(R Z7107 u88 88),(R u65 Z62 65)⟩,⟨Z1148,Z5072,Z7719,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5608,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2827 103),Z6406,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4210,Z7313,(R (R Z324 u8 8) u39 39)⟩,⟨Z1353,Z5185,Z1353,Z1353⟩,⟨Z2238,Z5713,Z2238,Z2238⟩,⟨(R u124 Z3029 124),Z6564,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4442 u42 42) u106 106),(R Z7502 u88 88),(R u12 Z580 12)⟩,⟨(R u93 Z1490 93),(R (R Z5296 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u64 Z2447 64),Z5853,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨(R u64 (R Z3289 u60 60) 64),(R Z6798 u104 104),(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨Z936,(R (R Z4594 u42 42) u106 106),Z7594,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5510,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z6116,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3593,Z6918,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,Z7177,(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),Z5113,Z7749,(R Z1195 u88 88)⟩,⟨Z1975,(R (R Z5636 u42 42) u106 106),Z1975,Z1975⟩,⟨(R u64 Z2849 64),Z6440,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z406,Z4240,(R (R Z7335 u88 88) u104 104),Z406⟩,⟨Z1384,Z5224,Z1384,Z1384⟩,⟨(R u45 Z2304 45),Z5742,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3082 124),(R Z6612 u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4479,Z7522,(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5429,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),Z5976,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,(R (R Z6821 u88 88) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4656 u42 42) u106 106),(R Z7636 u88 88),(R u20 Z995 20)⟩,⟨Z1774,(R (R Z5535 u42 42) u106 106),Z1774,Z1774⟩,⟨(R u49 Z2682 49),Z6184,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3642,(R Z6959 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4142,Z7217,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1254,Z5137,Z7785,Z1254⟩,⟨Z2047,Z5659,Z2047,Z2047⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6476 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4342 u42 42) u106 106),Z7355,(R (R Z509 u76 76) u106 106)⟩,⟨Z1410,Z5246,Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z5774,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6719 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),Z4516,(R Z7542 u104 104),(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),(R (R Z5457 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6008,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,Z6844,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z1014 20),Z4688,(R (R Z7660 u88 88) u104 104),(R u20 Z1014 20)⟩,⟨Z1824,Z5557,Z1824,Z1824⟩,⟨Z2764,Z6250,Z2764,Z2764⟩,⟨Z3725,Z6986,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7004,(R u1 Z6 1)⟩,⟨(R u93 Z1077 93),Z4696,(R Z7667 u88 88),(R u93 Z1077 93)⟩,⟨Z1829,(R (R Z5570 u42 42) u106 106),Z1829,Z1829⟩,⟨Z2772,(R Z6264 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z194,Z4148,(R (R Z7230 u88 88) u104 104),Z194⟩,⟨(R u93 Z1287 93),Z5143,(R Z7800 u104 104),(R u93 Z1287 93)⟩,⟨(R Z2056 u8 8),Z5668,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2921 113),(R Z6488 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z516 12),Z4350,Z7360,(R u12 Z516 12)⟩,⟨(R u20 Z1415 20),Z5252,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2337 45),Z5784,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3169 64),Z6742,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4527 u42 42) u106 106),Z7548,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1565 29),Z5463,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),Z6018,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,Z6850,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,Z7082,(R u65 Z31 65)⟩,⟨Z1121,Z5059,Z7698,Z1121⟩,⟨Z1858,Z5594,Z1858,Z1858⟩,⟨Z2796,Z6379,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z288 72),Z4187,(R Z7267 u104 104),(R u72 Z288 72)⟩,⟨Z1336,Z5164,Z1336,Z1336⟩,⟨Z2215,Z5697,Z2215,Z2215⟩,⟨(R u124 Z2985 124),(R Z6538 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4402,Z7390,(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),Z5273,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5816,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3263,Z6770,Z3263,Z3263⟩⟩,⟨⟨(R u20 Z895 20),Z4553,(R Z7576 u88 88),(R u20 Z895 20)⟩,⟨Z1606,(R (R Z5493 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6066,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3563,Z6871,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3856,(R Z7129 u104 104),(R u65 Z67 65)⟩,⟨Z1156,(R (R Z5095 u42 42) u106 106),Z7736,Z1156⟩,⟨Z1943,Z5615,Z1943,Z1943⟩,⟨(R u103 Z2832 103),Z6416,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4219,(R Z7320 u88 88),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨Z2247,Z5720,Z2247,Z2247⟩,⟨(R u124 Z3034 124),Z6580,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4452,(R Z7507 u88 88),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1495 93),Z5302,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5862,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3321,(R Z6806 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z980,Z4606,(R Z7606 u104 104),Z980⟩,⟨(R Z1734 u42 42),Z5517,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2626,Z6130,Z2626,Z2626⟩,⟨Z3615,Z6946,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3889,Z7183,(R u65 Z116 65)⟩,⟨(R u20 Z1202 20),(R (R Z5120 u42 42) u106 106),Z7761,(R u20 Z1202 20)⟩,⟨(R u103 Z2022 103),Z5642,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 Z2854 64),(R Z6454 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4251,(R Z7340 u88 88),(R u65 Z446 65)⟩,⟨Z1391,Z5231,Z1391,Z1391⟩,⟨(R u109 Z2315 109),Z5749,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3093 124),Z6634,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4493,Z7527,(R u80 Z709 80)⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z5986,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,Z6829,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4667 u42 42) u106 106),(R Z7643 u88 88),(R u20 Z1000 20)⟩,⟨(R Z1791 u39 39),Z5541,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2720 113),Z6192,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3651,Z6969,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7012 u104 104),(R u65 Z19 65)⟩,⟨Z1095,Z4706,(R Z7673 u88 88),Z1095⟩,⟨Z1833,Z5576,Z1833,Z1833⟩,⟨Z2776,Z6350,Z2776,Z2776⟩⟩,⟨⟨Z247,Z4156,Z7241,Z247⟩,⟨Z1304,Z5148,(R Z7805 u104 104),Z1304⟩,⟨(R u109 Z2128 109),Z5674,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6500,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4364,Z7365,(R u12 Z522 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5257,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2358 109),(R (R Z5797 u42 42) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),(R Z6752 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),Z4532,Z7553,(R u80 Z819 80)⟩,⟨(R u29 Z1569 29),Z5469,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),Z6032,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3503,(R Z6856 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7086,(R u1 Z36 1)⟩,⟨Z1140,Z5063,(R Z7707 u104 104),Z1140⟩,⟨(R Z1865 u104 104),Z5599,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2817,Z6386,Z2817,Z2817⟩⟩,⟨⟨Z292,Z4198,Z7285,Z292⟩,⟨Z1345,(R (R Z5176 u42 42) u106 106),Z1345,Z1345⟩,⟨Z2224,Z5703,Z2224,Z2224⟩,⟨Z2999,Z6548,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z567 12),Z4422,Z7492,(R u12 Z567 12)⟩,⟨(R u29 Z1483 29),Z5279,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),(R (R Z5842 u42 42) u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3272 64),Z6774,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z927,(R (R Z4564 u42 42) u106 106),Z7582,Z927⟩,⟨(R u80 Z1644 80),Z5498,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2590 49),Z6078,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3572,Z6894,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7138,(R u65 Z71 65)⟩,⟨Z1167,Z5101,(R Z7741 u104 104),Z1167⟩,⟨Z1957,Z5620,Z1957,Z1957⟩,⟨Z2841,Z6424,Z2841,Z2841⟩⟩,⟨⟨(R u103 Z342 103),Z4230,Z7325,(R u103 Z342 103)⟩,⟨Z1368,(R (R Z5215 u42 42) u106 106),Z1368,Z1368⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z5732 u42 42) u106 106),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3041,Z6592,Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4464,Z7512,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z5308,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),Z5871,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3328,(R Z6810 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z986 u84 84),Z4618,Z7613,(R Z986 u84 84)⟩,⟨Z1751,Z5522,Z1751,Z1751⟩,⟨(R u124 Z2659 124),Z6150,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3619,Z6950,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,Z7205,(R u65 Z126 65)⟩,⟨(R u20 Z1208 20),Z5126,(R Z7773 u104 104),(R u20 Z1208 20)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5648,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u64 Z2858 64),(R (R Z6462 u88 88) u104 104),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4326,(R Z7345 u104 104),(R u12 Z460 12)⟩,⟨Z1396,Z5237,Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z5757,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6660,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4499,Z7532,(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5447 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),Z5994,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,Z6833,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4672 u42 42) u106 106),(R Z7647 u88 88),(R u20 Z1004 20)⟩,⟨Z1815,Z5547,Z1815,Z1815⟩,⟨Z2748,Z6210,Z2748,Z2748⟩,⟨Z3690,(R (R Z6974 u88 88) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,Z7025,(R u65 Z23 65)⟩,⟨Z1108,Z4715,(R Z7680 u88 88),Z1108⟩,⟨Z1837,Z5582,Z1837,Z1837⟩,⟨Z2780,Z6358,Z2780,Z2780⟩⟩,⟨⟨(R Z270 u8 8),Z4167,(R Z7249 u104 104),(R Z270 u8 8)⟩,⟨Z1322,Z5153,Z7818,Z1322⟩,⟨Z2198,(R (R Z5687 u42 42) u106 106),Z2198,Z2198⟩,⟨(R (R Z2967 u42 42) u60 60),Z6510,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z551,Z4374,(R Z7370 u104 104),Z551⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5262,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2365 109),Z5803,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3211,(R Z6756 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4539,(R Z7567 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),Z5475,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z6048,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3514,(R Z6860 u104 104),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,Z7092,(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z5068,Z7713,(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),Z5604,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2821 103),(R Z6402 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z321 u8 8),Z4206,Z7310,(R Z321 u8 8)⟩,⟨Z1349,Z5181,Z1349,Z1349⟩,⟨Z2235,(R (R Z5710 u42 42) u106 106),Z2235,Z2235⟩,⟨(R Z3023 u60 60),Z6556,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z574 12),Z4428,Z7496,(R u12 Z574 12)⟩,⟨(R u93 Z1487 93),(R (R Z5292 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R (R Z5848 u42 42) u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3279 64),Z6795,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4587,Z7590,(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5504,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z6092,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3579,(R Z6905 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,Z7152,(R u1 Z91 1)⟩,⟨Z1187,(R (R Z5108 u42 42) u106 106),(R Z7745 u104 104),Z1187⟩,⟨(R Z1972 u104 104),(R (R Z5632 u42 42) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2846,Z6432,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4235,(R Z7332 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨(R u124 Z2285 124),(R (R Z5737 u42 42) u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3051,(R Z6606 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4471,Z7516,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5422,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),Z5966,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R Z6818 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4652 u42 42) u106 106),(R Z7633 u88 88),(R u20 Z992 20)⟩,⟨(R Z1762 u106 106),Z5530,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2668 124),Z6178,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3635,Z6955,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,Z7209,(R u65 Z130 65)⟩,⟨Z1216,(R (R Z5131 u42 42) u106 106),Z7779,Z1216⟩,⟨Z2041,(R (R Z5656 u42 42) u106 106),Z2041,Z2041⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6470 u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z506 u76 76),Z4332,Z7351,(R Z506 u76 76)⟩,⟨Z1407,Z5242,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R (R Z5770 u42 42) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6676,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4508,Z7537,(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),Z5452,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z6002,Z2522,Z2522⟩,⟨Z3456,Z6841,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z1008 20),Z4680,(R Z7654 u88 88),(R u20 Z1008 20)⟩,⟨Z1821,Z5553,Z1821,Z1821⟩,⟨Z2757,Z6240,Z2757,Z2757⟩,⟨Z3719,(R Z6980 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,Z7054,(R u65 Z27 65)⟩,⟨Z1117,Z4730,Z7691,Z1117⟩,⟨Z1848,Z5588,Z1848,Z1848⟩,⟨Z2784,Z6368,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z284 72),Z4176,(R Z7257 u104 104),(R u72 Z284 72)⟩,⟨Z1329,Z5159,Z7835,Z1329⟩,⟨Z2210,(R (R Z5692 u42 42) u106 106),Z2210,Z2210⟩,⟨(R u124 Z2973 124),Z6522,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z557,Z4386,Z7377,Z557⟩,⟨(R u124 Z1452 124),Z5267,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2394 45),Z5809,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3258 u128 128),Z6766,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4548,(R Z7571 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5488 u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R Z6056 u88 88),Z2575,Z2575⟩,⟨Z3538,Z6866,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3852,(R Z7108 u88 88),(R u65 Z63 65)⟩,⟨Z1149,Z5088,Z7725,Z1149⟩,⟨Z1924,(R (R Z5610 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2828,Z6408,Z2828,Z2828⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4211,Z7314,(R (R Z325 u8 8) u39 39)⟩,⟨Z1354,Z5186,Z1354,Z1354⟩,⟨Z2239,Z5715,Z2239,Z2239⟩,⟨(R u124 Z3030 124),(R Z6570 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4443 u42 42) u106 106),(R Z7503 u88 88),(R u12 Z581 12)⟩,⟨(R u93 Z1491 93),(R (R Z5297 u42 42) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 Z2452 64),Z5855,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3317,Z6799,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4595 u42 42) u106 106),Z7595,(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5511,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6118,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3594,Z6919,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,Z7178,(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z5114,Z7751,(R Z1196 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z5637 u42 42) u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2850,Z6442,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z408 1),Z4246,(R Z7336 u88 88),(R u1 Z408 1)⟩,⟨Z1385,Z5225,Z1385,Z1385⟩,⟨(R u45 Z2306 45),Z5743,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3086 124),(R Z6616 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4486 u42 42) u106 106),(R Z7523 u104 104),(R Z693 u16 16)⟩,⟨(R u29 Z1507 29),Z5430,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z5978,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3384,(R Z6822 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4658 u42 42) u106 106),(R Z7637 u88 88),(R u20 Z996 20)⟩,⟨(R Z1786 u39 39),Z5536,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R Z6186 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3644,Z6960,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4143,(R Z7219 u104 104),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u29 Z1255 29),Z5138,Z7789,(R u29 Z1255 29)⟩,⟨(R Z2051 u39 39),Z5661,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6478 u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4343 u42 42) u106 106),Z7356,(R (R Z511 u76 76) u106 106)⟩,⟨Z1411,Z5247,Z1411,Z1411⟩,⟨Z2329,Z5775,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6723 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z776,Z4518,(R Z7543 u104 104),Z776⟩,⟨(R u29 Z1555 29),Z5458,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),Z6010,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,Z6845,Z3463,Z3463⟩⟩,⟨⟨Z1042,Z4691,(R (R Z7661 u88 88) u104 104),Z1042⟩,⟨Z1825,Z5558,Z1825,Z1825⟩,⟨Z2768,Z6254,Z2768,Z2768⟩,⟨Z3726,Z6987,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z7009 u104 104),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),Z4702,(R Z7668 u88 88),(R u93 Z1082 93)⟩,⟨Z1830,(R (R Z5571 u42 42) u106 106),Z1830,Z1830⟩,⟨Z2773,Z6266,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),Z4149,(R Z7231 u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z5144,(R Z7801 u104 104),(R u93 Z1292 93)⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z6494,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4354,(R Z7362 u104 104),(R u12 Z517 12)⟩,⟨(R u12 Z1416 12),Z5253,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2338 45),Z5785,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3183,Z6748,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4528 u42 42) u106 106),Z7549,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1566 29),Z5464,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6020,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,Z6851,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R Z7083 u88 88),(R u65 Z32 65)⟩,⟨Z1128,Z5060,Z7699,Z1128⟩,⟨Z1859,Z5596,Z1859,Z1859⟩,⟨(R Z2810 u39 39),Z6380,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z289 72),Z4188,Z7272,(R u72 Z289 72)⟩,⟨Z1341,(R (R Z5172 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2217,Z5698,Z2217,Z2217⟩,⟨(R u124 Z2987 124),(R Z6540 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4404,(R Z7489 u88 88),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5275,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2411 109),(R (R Z5838 u42 42) u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3266 64),(R Z6771 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u20 Z897 20),Z4555,Z7578,(R u20 Z897 20)⟩,⟨(R u64 Z1624 64),Z5494,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2586 49),Z6068,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3564,Z6872,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3857,Z7130,(R u65 Z68 65)⟩,⟨Z1158,Z5097,Z7737,Z1158⟩,⟨Z1945,Z5616,Z1945,Z1945⟩,⟨(R u103 Z2833 103),(R Z6418 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4226 u42 42) u106 106),Z7321,(R u72 Z334 72)⟩,⟨Z1359,Z5209,Z1359,Z1359⟩,⟨(R u12 Z2249 12),Z5721,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3035 124),Z6584,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4454,(R Z7508 u88 88),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5303,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z5864,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩,⟨⟨(R Z983 u84 84),Z4608,(R Z7607 u104 104),(R Z983 u84 84)⟩,⟨Z1735,Z5519,Z1735,Z1735⟩,⟨Z2628,Z6132,Z2628,Z2628⟩,⟨Z3616,(R Z6947 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,Z7202,(R u65 Z117 65)⟩,⟨Z1203,Z5122,(R Z7769 u104 104),Z1203⟩,⟨(R u103 Z2023 103),Z5643,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u64 Z2855 64),(R Z6456 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4252,(R Z7341 u88 88),(R u65 Z447 65)⟩,⟨Z1392,Z5233,Z1392,Z1392⟩,⟨(R u109 Z2316 109),Z5752,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3094 124),Z6654,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4494,Z7528,(R u80 Z710 80)⟩,⟨(R u93 Z1528 93),Z5442,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z5988,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3425,Z6830,Z3425,Z3425⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4668 u42 42) u106 106),(R (R Z7644 u88 88) u104 104),(R u20 Z1001 20)⟩,⟨(R u103 Z1796 103),Z5542,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2731,Z6198,Z2731,Z2731⟩,⟨Z3672,(R Z6971 u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7014 u104 104),(R u65 Z20 65)⟩,⟨Z1096,Z4707,(R Z7674 u88 88),Z1096⟩,⟨Z1834,Z5577,Z1834,Z1834⟩,⟨Z2777,Z6352,Z2777,Z2777⟩⟩,⟨⟨Z255,(R (R Z4162 u42 42) u106 106),Z7243,Z255⟩,⟨Z1307,(R (R Z5150 u42 42) u106 106),(R Z7806 u104 104),Z1307⟩,⟨(R Z2133 u106 106),Z5675,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2939 113),(R Z6502 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4366,Z7366,Z531⟩,⟨(R u20 Z1424 20),Z5258,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2359 109),(R (R Z5798 u42 42) u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3207 u128 128),Z6753,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4534,Z7555,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1580 93),Z5471,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6034,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,(R Z6857 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R Z7087 u104 104),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),Z5064,(R Z7708 u104 104),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z5601 u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2818,Z6388,Z2818,Z2818⟩⟩,⟨⟨Z298,Z4202,Z7307,Z298⟩,⟨Z1346,(R (R Z5177 u42 42) u106 106),Z1346,Z1346⟩,⟨Z2225,Z5704,Z2225,Z2225⟩,⟨Z3018,Z6550,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z568 12),Z4424,(R Z7493 u104 104),(R u12 Z568 12)⟩,⟨(R u93 Z1484 93),Z5280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R (R Z5843 u42 42) u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3273 64),Z6777,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z929,Z4565,Z7583,Z929⟩,⟨(R (R Z1654 u88 88) u128 128),Z5499,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2591 49),Z6080,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3574,Z6895,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7139,Z88⟩,⟨Z1169,Z5103,(R Z7742 u104 104),Z1169⟩,⟨Z1967,Z5621,Z1967,Z1967⟩,⟨Z2843,Z6426,Z2843,Z2843⟩⟩,⟨⟨(R u103 Z346 103),Z4231,Z7326,(R u103 Z346 103)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2273,(R (R Z5733 u42 42) u106 106),Z2273,Z2273⟩,⟨Z3042,Z6596,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4466,Z7513,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5309,Z1500,Z1500⟩,⟨(R u49 Z2498 49),Z5954,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩,⟨⟨Z988,(R (R Z4649 u42 42) u106 106),Z7615,Z988⟩,⟨(R Z1759 u106 106),(R (R Z5525 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2660,Z6154,Z2660,Z2660⟩,⟨Z3620,(R Z6951 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,Z7206,(R u65 Z127 65)⟩,⟨Z1210,Z5127,(R Z7774 u104 104),Z1210⟩,⟨(R (R u103 Z2027 103) u104 104),Z5649,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2859,(R (R Z6464 u88 88) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z471 12),Z4327,Z7346,(R u12 Z471 12)⟩,⟨Z1400,Z5238,Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z5760,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6664,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4500,Z7533,(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5448,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),Z5996,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,Z6834,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z1005 20),Z4675,(R Z7649 u88 88),(R u20 Z1005 20)⟩,⟨Z1818,Z5549,Z1818,Z1818⟩,⟨Z2749,Z6214,Z2749,Z2749⟩,⟨Z3691,(R Z6975 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,Z7029,(R u65 Z24 65)⟩,⟨Z1111,Z4716,Z7688,Z1111⟩,⟨Z1838,Z5583,Z1838,Z1838⟩,⟨Z2781,Z6362,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z275 72),Z4168,Z7250,(R u72 Z275 72)⟩,⟨Z1323,Z5155,Z7821,Z1323⟩,⟨Z2199,(R (R Z5688 u42 42) u106 106),Z2199,Z2199⟩,⟨(R (R Z2969 u42 42) u60 60),Z6512,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z554,Z4376,(R Z7371 u104 104),Z554⟩,⟨Z1440,Z5263,Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z5805,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3216 64),Z6757,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4540,(R Z7568 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5476,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z6050,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,(R Z6861 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,Z7093,(R u1 Z44 1)⟩,⟨Z1146,Z5069,Z7715,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5606,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2822,(R Z6403 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4207,Z7311,(R (R Z322 u8 8) u39 39)⟩,⟨Z1350,Z5182,Z1350,Z1350⟩,⟨Z2236,Z5711,Z2236,Z2236⟩,⟨(R u124 Z3026 124),Z6560,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4432,Z7497,(R u12 Z575 12)⟩,⟨(R u93 Z1488 93),(R (R Z5293 u42 42) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R (R Z5849 u42 42) u106 106),Z2435,Z2435⟩,⟨(R u64 Z3280 64),Z6796,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4588,Z7591,(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5505,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z6106,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,Z6907,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,Z7165,(R u1 Z92 1)⟩,⟨Z1192,Z5110,(R Z7746 u104 104),Z1192⟩,⟨(R Z1973 u104 104),(R (R Z5633 u42 42) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2847,Z6434,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4236,(R Z7333 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1382,Z5221,Z1382,Z1382⟩,⟨(R (R Z2290 u76 76) u106 106),Z5739,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z3080 124),(R Z6608 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z671,Z4472,Z7517,Z671⟩,⟨(R u29 Z1504 29),(R (R Z5424 u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z5968,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R Z6819 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4654 u42 42) u106 106),(R Z7634 u88 88),(R u20 Z993 20)⟩,⟨(R Z1763 u106 106),Z5531,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2671 124),Z6180,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3637,Z6956,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z4138,(R Z7215 u88 88),Z141⟩,⟨(R u20 Z1219 20),Z5133,Z7782,(R u20 Z1219 20)⟩,⟨Z2042,Z5657,Z2042,Z2042⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6472 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4334,Z7353,(R (R Z507 u76 76) u106 106)⟩,⟨Z1408,Z5243,Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R (R Z5772 u42 42) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6682,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z756 80),Z4510,(R Z7539 u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1536 93),Z5453,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2523 49),Z6004,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3458,Z6842,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z1009 20),Z4686,(R Z7655 u88 88),(R u20 Z1009 20)⟩,⟨Z1822,Z5554,Z1822,Z1822⟩,⟨Z2762,Z6242,Z2762,Z2762⟩,⟨Z3722,Z6982,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,Z7055,(R u65 Z28 65)⟩,⟨Z1118,Z4731,Z7692,Z1118⟩,⟨Z1852,Z5589,Z1852,Z1852⟩,⟨Z2785,Z6374,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z285 72),Z4183,Z7259,(R u72 Z285 72)⟩,⟨Z1330,Z5160,Z7844,Z1330⟩,⟨Z2211,Z5693,Z2211,Z2211⟩,⟨(R u124 Z2976 124),Z6526,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z558,(R (R Z4394 u42 42) u106 106),Z7383,Z558⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5270 u42 42) u106 106),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2395 45),Z5810,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3259 u128 128),(R Z6767 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4550,(R Z7572 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z6058,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3540,Z6867,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3853,(R (R Z7110 u88 88) u104 104),(R u65 Z64 65)⟩,⟨Z1151,Z5091,(R Z7733 u104 104),Z1151⟩,⟨Z1936,Z5611,Z1936,Z1936⟩,⟨(R u103 Z2829 103),Z6410,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z328 72),Z4212,Z7316,(R u72 Z328 72)⟩,⟨Z1355,Z5188,Z1355,Z1355⟩,⟨Z2240,Z5716,Z2240,Z2240⟩,⟨(R u124 Z3031 124),(R Z6572 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4444 u42 42) u106 106),(R (R Z7504 u88 88) u104 104),(R u12 Z585 12)⟩,⟨(R u93 Z1492 93),Z5298,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),Z5856,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,Z6800,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z943 20),(R (R Z4596 u42 42) u106 106),(R Z7597 u104 104),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5512,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z6120,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3595,(R Z6920 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R Z7180 u104 104),(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),Z5115,Z7754,(R Z1197 u88 88)⟩,⟨(R u103 Z2015 103),Z5638,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u64 Z2851 64),Z6444,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R Z7337 u88 88),(R u65 Z434 65)⟩,⟨Z1386,(R (R Z5228 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u45 Z2312 45),Z5745,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3087 124),(R Z6620 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4487 u42 42) u106 106),Z7524,(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),Z5432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z5980,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,(R Z6823 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4659 u42 42) u106 106),(R Z7638 u88 88),(R u20 Z997 20)⟩,⟨(R Z1787 u39 39),Z5537,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2713 113),(R Z6188 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3645,Z6961,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4144,Z7220,(R u72 Z174 72)⟩,⟨(R u29 Z1261 29),Z5139,(R Z7797 u104 104),(R u29 Z1261 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5662,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6480 u88 88),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4344 u42 42) u106 106),Z7357,Z512⟩,⟨Z1412,Z5248,Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z5777,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6725,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4519,(R Z7544 u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1556 29),Z5459,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),Z6012,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,Z6846,Z3464,Z3464⟩⟩,⟨⟨(R u29 Z1044 29),Z4692,(R (R Z7662 u88 88) u104 104),(R u29 Z1044 29)⟩,⟨Z1826,(R (R Z5566 u42 42) u106 106),Z1826,Z1826⟩,⟨Z2769,Z6256,Z2769,Z2769⟩,⟨Z3729,Z6994,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35746 ok35746)
