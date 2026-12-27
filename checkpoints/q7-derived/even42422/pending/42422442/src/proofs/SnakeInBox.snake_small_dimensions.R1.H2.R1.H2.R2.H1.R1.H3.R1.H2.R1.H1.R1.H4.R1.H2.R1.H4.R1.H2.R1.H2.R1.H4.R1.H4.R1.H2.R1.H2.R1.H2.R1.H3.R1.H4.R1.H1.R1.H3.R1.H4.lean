import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 84122774184073) (lf 7895891089861657165840) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 1130484879860072462) (lf 516147) (lf 516147)) (node (lf 9076798002144061472918) (lf 7674728314962298044424) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 6641611576436974796824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 1130511268676403222) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709958095064) (lf 114359276273686) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9961448974183116652550) (lf 810737552788455440) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 137999850209318) (lf 13758980235) (lf 13758980235)) (node (lf 197919140266056) (lf 7674728331454972461094) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 86321931657349) (lf 878297596391964716) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325524299813) (lf 7896161338824648720460) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712273) (lf 108862053875782) (lf 1712273) (lf 1712273)) (lf 16577650871))) (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 237595) (lf 7527046280379342618640) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 1130517865209397262) (lf 2056363) (lf 2056363)) (node (lf 15101272277) (lf 101164465455116) (lf 15101272277) (lf 15101272277))) (node (node (lf 10268844169) (lf 3228009) (lf 10268844169) (lf 10268844169)) (node (lf 12416508069) (lf 900825488791502872) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 11141341222) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 107763145932836) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 810731500307120152) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 7527082325669036064814) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124497688531337228) (lf 972874286937866288) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906480301) (lf 891820485338775620) (lf 15906480301) (lf 15906480301))) (node (node (lf 17044108140563) (lf 123156979802158) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 1130504670667014152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1130537660848177232) (lf 1744981) (lf 1744981)) (lf 1720439936224313406))) (node (node (node (lf 9463472261) (lf 3440955) (lf 9463472261) (lf 9463472261)) (node (lf 990895282651873420) (lf 7896125277042280857616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 738675560972320788) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 6789077437138304417806) (lf 1810587) (lf 1810587))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 15838961772) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 11812012080) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015053) (lf 774704902311346204) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460911) (lf 900825490670551092) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 1130517868027969592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15973843152)) (node (node (lf 118207768879239) (lf 109964250579016) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418967) (lf 1130537656016338952) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771093) (lf 1071986464089030764) (lf 134704738771093) (lf 134704738771093)) (lf 3195149))) (node (node (node (lf 1543626759) (lf 3375433) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 6420178589958019465240) (lf 1368227) (lf 1368227)) (node (lf 869299194305118384) (lf 1062934734143586324) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832738461) (lf 90169885884436) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651620) (lf 7822338307344378200092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 1071946881670430756) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 114362497499206) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 774708756708950046) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 7896107283534492270646) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 972885282054144068) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 7852679221)) (node (node (lf 13745439023113) (lf 963880277192015939) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 891797947766325260) (lf 106115288719513) (lf 106115288719513)) (node (lf 103366625961301253300994070) (lf 675614717875765256) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3391773)))) (node (node (node (node (lf 286727) (lf 3260711) (lf 286727) (lf 286727)) (node (lf 119307280507017) (lf 6641530507245635469328) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 16845488142) (lf 1548467) (lf 1548467)) (node (lf 48934106603545) (lf 7969885227341442498568) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 7527055291976643887128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 1130517865746268182) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 6789194535126662774806) (lf 843877) (lf 843877))) (node (node (lf 9731956871) (lf 918841536031588368) (lf 9731956871) (lf 9731956871)) (node (lf 61026184060967) (lf 1008905284120641580) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 1130534359494672422) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 7674728336952530599984) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 900827139401121836) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 698136016694919176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 1071965573368102982) (lf 14027432081) (lf 14027432081)) (lf 16577667257))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269907) (lf 7527055287578597376016) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 137998239596558) (lf 4094074909) (lf 4094074909)) (node (lf 15101272265) (lf 118756651761676) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379382255801213173892) (lf 3506539) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508041) (lf 123158188458008) (lf 12416508041) (lf 12416508041)) (node (lf 13490512007) (lf 12349300792) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 11006705700) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398543) (lf 105563317362712) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715651726) (lf 1008906383766503470) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 1062946279485440048) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 7969930297422576746566) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650327059) (lf 900818892459933748) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 1130512367248523272) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1071975468972752984) (lf 64327135043605) (lf 64327135043605)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 5829873772398985314328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 828747553519894548) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 96766553096206) (lf 1826971) (lf 1826971))) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772016811) (lf 7527082315773431414812) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 16509747227) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 108863999754296) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316510998665) (lf 810737553593761820) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450157) (lf 1008916279773954100) (lf 1450157) (lf 1450157)) (node (lf 14027415751) (lf 138001058168888) (lf 14027415751) (lf 14027415751)) (lf 15839396016)) (node (node (lf 118209782145171) (lf 116561118134339) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 698139315498287116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 1130537662861443182) (lf 134704470204565) (lf 134704470204565)) (lf 3293455))) (node (node (node (lf 4764917767) (lf 3440973) (lf 4764917767) (lf 4764917767)) (node (lf 10773348927599370608674) (lf 7379409281792660979736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115624272048) (lf 1130537656821645332) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376054815) (lf 118757188632596) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 1008922875233206300) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013061) (lf 1130500274633703462) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 135253218738246) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944596496403) (lf 105564056305694) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308953267) (lf 918844288031883336) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065127054) (lf 1062957274601717828) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16443662517)) (node (node (lf 48929945346057) (lf 123159530078275) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 972862741059141644) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 107761266884616) (lf 119311441748119) (lf 119311441748119)) (lf 3522845)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 119309428007049) (lf 1008892088101863440) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564851) (lf 792718756098211854) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 8707800026287440527368) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 9731907719) (lf 3490139) (lf 9731907719) (lf 9731907719)) (node (lf 15503581351) (lf 6715425574329711493144) (lf 15503581351) (lf 15503581351)) (node (lf 125908377247941) (lf 137998776467478) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 7674737329858134196246) (lf 942183) (lf 942183))) (node (node (lf 10671480971) (lf 123154966536208) (lf 10671480971) (lf 10671480971)) (node (lf 61026049810447) (lf 963875884916981804) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710733) (lf 1130538757541249062) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 891809490222497840) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136348821) (lf 963864884029186092) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 1130485978969063432) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1130538759688732742) (lf 5839167571) (lf 5839167571)) (lf 135256306548920))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 1279038238836817932) (lf 7379517363785671557136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 499741) (lf 1130534357884059662) (lf 499741) (lf 499741)) (node (lf 680011) (lf 134149814779916) (lf 680011) (lf 680011))) (node (node (lf 13624254603) (lf 3309933) (lf 13624254603) (lf 13624254603)) (node (lf 12416589961) (lf 1008918476918194200) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 13288824902) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 114360350015526) (lf 1990819) (lf 1990819))) (node (node (lf 44533509398537) (lf 918817891968114712) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369121227842879504) (lf 7896107279136445759534) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510062301325) (lf 1130537658700693552) (lf 121510062301325) (lf 121510062301325)) (lf 1958119)) (node (node (lf 84023517546404981246148614) (lf 963869282075697204) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 1130522262853320712) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308434414017740820) (lf 129752774836328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 999886538786652302) (lf 6715317487938654404632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 891797948303196180) (lf 12953575599) (lf 12953575599)) (node (lf 2056395) (lf 114358739402766) (lf 2056395) (lf 2056395))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 7896026204447548293148) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 792723704772952100) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 135252279214136) (lf 16443547845) (lf 16443547845))) (node (node (lf 792713258540826760) (lf 107215269888028) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 7896161325630509187124) (lf 12953460881) (lf 12953460881)) (node (lf 16040730823) (lf 1098979474550980664) (lf 16040730823) (lf 16040730823)) (lf 16443662547)) (node (node (lf 118209782145159) (lf 15033958435) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 16845471756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 78074452492296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3293521) (lf 11208302727) (lf 11208302727)) (node (lf 11611185285) (lf 1008893188150378520) (lf 11611185285) (lf 11611185285)) (node (lf 614467) (lf 738675561106538518) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 134150351650836) (lf 15101321375) (lf 15101321375))) (node (node (lf 7526974222789667537028) (lf 734172510832263184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 7379517371482252951582) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819716) (lf 1130511269750145062) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911015) (lf 135253889826896) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 900806791725080606) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 963882483328925772) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513254010118275088) (lf 1098986071620747332) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1103514964915290292)) (node (node (lf 48932092846101) (lf 6346364587667236257808) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416622745) (lf 1062934733606715404) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 9127657480) (lf 135804250415255) (lf 135804250415255)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 1138823) (lf 1138823)) (node (lf 7969822186296669536392) (lf 7895918111459421437968) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466539) (lf 1130511268139532302) (lf 1466539) (lf 1466539)) (node (lf 15101272279) (lf 81373255860236) (lf 15101272279) (lf 15101272279))) (node (node (lf 9731907717) (lf 3162467) (lf 9731907717) (lf 9731907717)) (node (lf 100617059360903) (lf 1008905282778464280) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 1098963531296833558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 8781587010278994346006) (lf 1925349) (lf 1925349))) (node (node (lf 11745222791) (lf 711652308504789016) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 7822338316140471222316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 891809493645049904) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 7969930289725995352120) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230218758660702340) (lf 918829986595848227) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 747682759421771784) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 138002668781648) (lf 16309215443) (lf 16309215443)) (lf 2056427))) (node (node (node (lf 4630618117) (lf 3211577) (lf 4630618117) (lf 4630618117)) (node (lf 121506572181645) (lf 123158188392464) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 1130538755930636302) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 7231916387398939181068) (lf 1827037) (lf 1827037))) (node (node (lf 42332338626571) (lf 3309935) (lf 42332338626571) (lf 42332338626571)) (node (lf 101166882275464) (lf 7895918118056491204636) (lf 101166882275464) (lf 101166882275464)) (node (lf 40136939708425) (lf 14496784472) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 107763951239216) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389090457605750796) (lf 963853888912908312) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751783085) (lf 7896161322331974303790) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 1130511270958104632) (lf 130305886822541) (lf 130305886822541)) (lf 16040960209)) (node (node (lf 87421443301511) (lf 900819985864613942) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730988573316399126) (lf 1130533257969762312) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 134150821412968) (lf 117112149942421) (lf 117112149942421)) (lf 3211529))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (node (lf 303139) (lf 7822122132363240767512) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 972862741596012564) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 135249460641806) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416781) (lf 123158188490780) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 1130512369127571492) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 13154189380) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248239752) (lf 954852741669879836) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 954868686333313078) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 891820488761327684) (lf 13624729743) (lf 13624729743)) (lf 16309182643)) (node (node (lf 7896026202252887867526) (lf 918844280247222339) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 792718755963994124) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 6124994647185017716744) (lf 48934106488855) (lf 48934106488855)) (lf 3408153))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 15369281669) (lf 7527046284777389129752) (lf 15369281669) (lf 15369281669)) (node (lf 1663171) (lf 1130500273559961622) (lf 1663171) (lf 1663171)) (node (lf 123710025179345) (lf 7969930269934786052116) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046286980976582788) (lf 774708755769425936) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707655931444491223180) (lf 7896107270340352737310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1130517866820010022) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 16509747304) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516071190675) (lf 123155906060318) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412501) (lf 123159665180758) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 936857584546742342) (lf 14027432081) (lf 14027432081)) (lf 16577880279)) (node (node (lf 10330573028832560988180) (lf 864774701002719248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581241) (lf 1130537656284774412) (lf 1581241) (lf 1581241)) (node (lf 9076798002144061571270) (lf 7231952413996934955016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195173))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 101715094462613) (lf 1008889889078575120) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 698140415144149006) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 7969876220142187741192) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40133315338247) (lf 3424599) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368103) (lf 6715398552731947221016) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 891797948437413910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 118757322850326) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 87420906365067) (lf 105564056190992) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189349415) (lf 7895990184446622285868) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 1062940781927301158) (lf 1925323) (lf 1925323)) (node (lf 197919140249672) (lf 7674674293757002055728) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 99516339658901) (lf 810742501865848876) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 1008922878454431820) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 138001997692998) (lf 14027432137) (lf 14027432137)) (lf 1112522164304265398))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 253979) (lf 7895981161854204739600) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 972862741193359374) (lf 2056347) (lf 2056347)) (node (lf 123709622493337) (lf 107761535320076) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 110511187435657) (lf 3260777) (lf 110511187435657) (lf 110511187435657)) (node (lf 11208532105) (lf 918839887301017624) (lf 11208532105) (lf 11208532105)) (node (lf 12027736542807803314182) (lf 16845684774) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 108862657576996) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854093) (lf 819744752580083736) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010555477762724118670) (lf 1008905284254859310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 1130522265537675312) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 7969930296323065118788) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650343447) (lf 819754099167117364) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 882790748243132424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 118757658525784) (lf 64327403610181) (lf 64327403610181)) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3473723) (lf 10000343173) (lf 10000343173)) (node (lf 8117414155484147122316) (lf 1008918476381323280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 747682760227078164) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 7674521152677973508110) (lf 1827027) (lf 1827027))) (node (node (lf 42333143965709) (lf 3309941) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 15973179502) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 130853695766576) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059469) (lf 878296495806578716) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702673) (lf 963875885453852724) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132620) (lf 972878684984377400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15973843120)) (node (node (lf 118209782161559) (lf 112163071557699) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 1107970729612066824) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 1130534364192292972) (lf 134705007206597) (lf 134705007206597)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3408201) (lf 2617368583) (lf 2617368583)) (node (lf 1400995) (lf 6641539518842936737816) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 1130533258775068692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008927826794610844) (lf 101165002326036) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307651596) (lf 7896125283639350624284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311039013063) (lf 1098968479434702884) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 118760544075846) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1008916279908171830) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 1130522266879852612) (lf 999913480043151502) (lf 999913480043151502)) (lf 7852433461)) (node (node (lf 31337759301653) (lf 954875282128011340) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 1130512367516958732) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151126) (lf 90169080578056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440925)))) (node (node (node (node (lf 548871) (lf 3309863) (lf 548871) (lf 548871)) (node (lf 101715094446217) (lf 7379400270195359711248) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 738675560569667598) (lf 1548459) (lf 1548459)) (node (lf 48934106505241) (lf 891787499989942280) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 9740205143286557491204) (lf 3391835) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 7822203197156533583896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 972862741730230294) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 7674674279463350894614) (lf 876645) (lf 876645))) (node (node (lf 10671497359) (lf 954852740864573456) (lf 10671497359) (lf 10671497359)) (node (lf 61026184060943) (lf 7379517379178834346028) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162635) (lf 1098969578946330662) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726059) (lf 7969876242132420296752) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136316053) (lf 918828892922937388) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 1130481580922486792) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 1130534361642156102) (lf 15101206729) (lf 15101206729)) (lf 16443449529))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 1269899) (lf 7895990169053459496976) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 1062934733740933134) (lf 499765) (lf 499765)) (node (lf 15101272217) (lf 9396092940) (lf 15101272217) (lf 15101272217))) (node (node (lf 1138699) (lf 3178861) (lf 1138699) (lf 1138699)) (node (lf 12416589989) (lf 1008916277894905880) (lf 12416589989) (lf 12416589989)) (node (lf 15503909063) (lf 16845832248) (lf 15503909063) (lf 15503909063)) (node (lf 1925315) (lf 135250937036836) (lf 1925315) (lf 1925315))) (node (node (lf 26939175837705) (lf 107215269855256) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 900825490267897902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 1130533260654116912) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648378493627318318) (lf 936857581124190278) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47830836371475) (lf 900818886352986164) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772796951) (lf 936833943771676680) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308436063486623812) (lf 1130534362850115672) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 6346382606463792283672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516143) (lf 1130504671472320532) (lf 516143) (lf 516143)) (node (lf 1728715) (lf 101164599672846) (lf 1728715) (lf 1728715))) (node (node (lf 80999653353768227677749252) (lf 3342711) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7896017197248293535772) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 16510050422) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 114361557975096) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697043081) (lf 819744752848519196) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 7822338320538517733428) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730827) (lf 1130533261190987832) (lf 16040730827) (lf 16040730827)) (lf 7986913395)) (node (node (lf 100615985488007) (lf 116561320345684) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 1130484879725854732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 1130538762373087342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408145))) (node (node (node (lf 4765048839) (lf 3457357) (lf 4765048839) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 7526983234382605828120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115490054320) (lf 1130538756333289492) (lf 106115490054320) (lf 106115490054320)) (node (lf 778271) (lf 9932963860) (lf 778271) (lf 778271))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 7895981169550786134046) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 828753601303609382) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 13959495760) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 105563720015902) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308920467) (lf 954873085050912840) (lf 16308920467) (lf 16308920467)) (node (lf 1071978770662473870) (lf 1130533261996294212) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16443547861)) (node (node (lf 48932092846103) (lf 123159664312387) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526453) (lf 1130522263121756172) (lf 12953526453) (lf 12953526453)) (node (lf 122610110881991) (lf 108860778528776) (lf 122610110881991) (lf 122610110881991)) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 828746454143238280) (lf 6346391609265000529936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 1130500273023090702) (lf 1564843) (lf 1564843)) (node (lf 119311441764553) (lf 9002947931467330224136) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 10268778631) (lf 3539291) (lf 10268778631) (lf 10268778631)) (node (lf 12282290311) (lf 864790094702608408) (lf 12282290311) (lf 12282290311)) (node (lf 117111747289221) (lf 1130533258909286422) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 891795196571336726) (lf 843843) (lf 843843))) (node (node (lf 11745222795) (lf 734172511369134104) (lf 11745222795) (lf 11745222795)) (node (lf 34637770711055) (lf 123158188621868) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 1130504673351368752) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 972874283515314224) (lf 7315497005) (lf 7315497005))) (node (node (lf 6641530511650192507012) (lf 123156845584428) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 10402988040) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 972891879123910736) (lf 14430150867) (lf 14430150867)) (lf 16510550200))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 1279055281468424212) (lf 7896026197850478526480) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953559221) (lf 1098963530759962638) (lf 12953559221) (lf 12953559221)) (node (lf 679963) (lf 135249326424076) (lf 679963) (lf 679963))) (node (node (lf 11476787339) (lf 3162479) (lf 11476787339) (lf 11476787339)) (node (lf 101166882275492) (lf 7896161310237346398232) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453701) (lf 16845946950) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 130853024677926) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035244958226898321416) (lf 954852741401444376) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 167129056133136) (lf 1008916279371300910) (lf 167129056133136) (lf 167129056133136)) (node (lf 130306155323533) (lf 1107982275759226928) (lf 130306155323533) (lf 130306155323533)) (lf 16040911023)) (node (node (lf 87421443301523) (lf 123157382455348) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 85221278810120) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308436063486509076) (lf 138004547862632) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 999903581552459926) (lf 864776900562878488) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 1130512368053829652) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 118756785979406) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787531) (lf 3375485) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964941) (lf 1008906382558543900) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333810761) (lf 828752501791981604) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 108864805060676) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638247921714299016) (lf 900805692213452828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1581233) (lf 1008922876843819060) (lf 1581233) (lf 1581233)) (node (lf 14027382927) (lf 1130537659237564472) (lf 14027382927) (lf 14027382927)) (lf 16443662515)) (node (node (lf 6715326495144419672198) (lf 15033958563) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 738675560435449868) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 6789041405042750504968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162391))) (node (node (node (lf 13355786375) (lf 3342673) (lf 13355786375) (lf 13355786375)) (node (lf 15369347237) (lf 6420241640352802766872) (lf 15369347237) (lf 15369347237)) (node (lf 680003) (lf 747682760361295894) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 135249863294996) (lf 1827031) (lf 1827031))) (node (node (lf 7527046280383705464964) (lf 702640711203520528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 900825489194156062) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 891803996086911014) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781959) (lf 14496366680) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 918821190502998046) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864371) (lf 123158994092108) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432137) (lf 1130537660042870852) (lf 14027432137) (lf 14027432137)) (lf 2023543)) (node (node (lf 48932092846089) (lf 6420151563962208682000) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515701) (lf 1071941932861472780) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 134149546344456) (lf 118211661586583) (lf 118211661586583)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 972878684850667656) (lf 6420241635954756255760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466523) (lf 891797947900542990) (lf 1466523) (lf 1466523)) (node (lf 123709622509721) (lf 7674512144379207122956) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 10268778629) (lf 3195235) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 7379517368183718068248) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 1130537656955863062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 9076734915458884042774) (lf 1990885) (lf 1990885))) (node (node (lf 11745353871) (lf 774708756306296856) (lf 11745353871) (lf 11745353871)) (node (lf 97318524477583) (lf 7896125292435443646508) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531386436) (lf 1130512369932877872) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307900154029) (lf 936849884542795832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957683957892) (lf 918829992434565166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 1130494775062216712) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1062963871671484496) (lf 14430134419) (lf 14430134419)) (lf 958573))) (node (node (node (lf 2483200005) (lf 3277113) (lf 2483200005) (lf 2483200005)) (node (lf 846763051944411276) (lf 7527172381168909221904) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 698140415546802196) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 81373390077966) (lf 1810643) (lf 1810643))) (node (node (lf 24740957888523) (lf 3342703) (lf 24740957888523) (lf 24740957888523)) (node (lf 101166882259080) (lf 1008893188418813980) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852103) (lf 16846094424) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 108863462883376) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605750792) (lf 123155503407128) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879702701) (lf 7379517383576880857140) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629901) (lf 891813891691561016) (lf 130306960629901) (lf 130306960629901)) (lf 16040960177)) (node (node (lf 100615985504407) (lf 123157516673078) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 1071941932593037320) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237829) (lf 138005084799080) (lf 121510599237829) (lf 121510599237829)) (lf 3227913))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 319523) (lf 7895909108658213191704) (lf 319523) (lf 319523)) (node (lf 864796144030826654) (lf 1130522263658627092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101304989) (lf 6789149494732342476814) (lf 15101304989) (lf 15101304989))) (node (node (lf 86321394720901) (lf 3473789) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723173) (lf 7527172387765978988572) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135164195684672269221896) (lf 972867689868099620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 130855037943876) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 954848888547205148) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 123158188703798) (lf 3691421747) (lf 3691421747)) (node (lf 16040845511) (lf 1130512371275055172) (lf 16040845511) (lf 16040845511)) (lf 9224480056519836713138)) (node (node (lf 7896026205551489900678) (lf 918844288233209928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 828747552983023628) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426915254295) (lf 7231799291609604079624) (lf 65426915254295) (lf 65426915254295)) (lf 3424537))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 7822194189957278826520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 828747553654112278) (lf 1728707) (lf 1728707)) (node (lf 123709890961617) (lf 101165136543766) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1171471) (lf 774698305241579536) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 7896125284738862252062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181279307) (lf 972868789379727398) (lf 7181279307) (lf 7181279307)) (node (lf 197919140266084) (lf 135255768875116) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 117108257235091) (lf 783720896249823267) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 7822338331533634011208) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712329) (lf 1130517868967493702) (lf 1712329) (lf 1712329)) (lf 16577880247)) (node (node (lf 84628054252196339615170568) (lf 7379382255796850196496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526425) (lf 1107970729880502284) (lf 12953526425) (lf 12953526425)) (node (lf 8191327264458147414166) (lf 7674674271766769500168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 119307280507029) (lf 6346382602065745772560) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834534455200006170) (lf 1130485979371716622) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1777753) (lf 882780300735184904) (lf 1777753) (lf 1777753))) (node (node (lf 40133852274697) (lf 3490135) (lf 40133852274697) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 864786796167675928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 1130512368188047382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958062288) (lf 135249997512726) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9731956875) (lf 105562780491792) (lf 9731956875) (lf 9731956875)) (node (lf 61026184060971) (lf 1008901985585709100) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663115) (lf 1130533259983028262) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 7969822198936891752496) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 107215270019116) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 698134917183275016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724066449) (lf 1062958374113345606) (lf 114912724066449) (lf 114912724066449)) (lf 16577896665))) (node (node (node (lf 1597579) (lf 3162419) (lf 1597579) (lf 1597579)) (node (lf 1286299) (lf 6715398548333900709904) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 1130522263255973902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14564368585) (lf 108861046964236) (lf 14564368585) (lf 14564368585))) (node (node (lf 13490069641) (lf 3309929) (lf 13490069641) (lf 13490069641)) (node (lf 12416589991) (lf 954868684320047128) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821732469624815622) (lf 11812429872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 114360215797796) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854089) (lf 819738699561877528) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 7379517380278345973806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 96767425970224) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 936856481612562500) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 105565197197364) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 1130511267736879112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 138003205652568) (lf 48933972254741) (lf 48933972254741)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3506491) (lf 11074084997) (lf 11074084997)) (node (lf 1302559) (lf 7896161305839299887120) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1130494775867523092) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 90169483231246) (lf 1827019) (lf 1827019))) (node (node (lf 42334217707533) (lf 3342709) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772000427) (lf 7895990175650529263644) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 16846274670) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 135251742343216) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316511015049) (lf 783715955829489692) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460909) (lf 123158188687412) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 1130522266074546232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130857723101360)) (node (node (lf 100615985488019) (lf 112163273834572) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 1130538755527983112) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1099008061853302892) (lf 121510330671253) (lf 121510330671253)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3375437) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 6715326495137909162008) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 1071941933398343700) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 1008918477186629660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614601) (lf 1107975678689460260) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 13288407110) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 810734798842003486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 1008918478931460150) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 107762542248004) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 13724904574675183108148)) (node (node (lf 48929945346069) (lf 963882476215304259) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 936833944040112140) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038389123694614) (lf 96766150443016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3473693)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 7822122127965194256400) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 747682759824424974) (lf 1548443) (lf 1548443)) (node (lf 48933972287513) (lf 7969930263337716285448) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 9740205143287027277830) (lf 3440987) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 7895990173451506008088) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 1130522263792844822) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 7674728322658879438870) (lf 942181) (lf 942181))) (node (node (lf 11745239183) (lf 963859940119330832) (lf 11745239183) (lf 11745239183)) (node (lf 25841409253391) (lf 1008906383632285740) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 1130537658029604902) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 882802290967740464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 918841537910636588) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 698139315229851656) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027399313) (lf 1098987171132375110) (lf 14027399313) (lf 14027399313)) (lf 16510779608))) (node (node (node (lf 872488965) (lf 3506485) (lf 872488965) (lf 872488965)) (node (lf 1286173) (lf 7822230214356251344912) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 1130533258372415502) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 129751768203276) (lf 14564270233) (lf 14564270233))) (node (node (lf 1006739467) (lf 3195245) (lf 1006739467) (lf 1006739467)) (node (lf 11879620745) (lf 7822338305145354944536) (lf 11879620745) (lf 11879620745)) (node (lf 14430036103) (lf 13154607172) (lf 14430036103) (lf 14430036103)) (node (lf 1925283) (lf 96768163708966) (lf 1925283) (lf 1925283))) (node (node (lf 44531361882121) (lf 900809545872900120) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 963875885051199534) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 1071953478740197424) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958123) (lf 972886378143219782) (lf 1958123) (lf 1958123))) (node (node (lf 47830836371463) (lf 918833290969448500) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772698647) (lf 1130517864806744072) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544182333624451366932) (lf 1130537661385048152) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 6420169582758764707864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516127) (lf 882790749048438804) (lf 516127) (lf 516127)) (node (lf 2056403) (lf 107761669537806) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1008905283046899740) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745221) (lf 16846340214) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 118759604551736) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559501) (lf 105564056289308) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460909) (lf 7896125296833490157620) (lf 12953460909) (lf 12953460909)) (node (lf 14027415695) (lf 1071957876786708536) (lf 14027415695) (lf 14027415695)) (lf 7852679219)) (node (node (lf 118208171532423) (lf 117660630409302) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 698140415009931276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 1130538762775740532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3457297))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 7822131139562495524888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 10403102742) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 129752305074196) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 7895990176750040891422) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 1130504672680280102) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 130855843250256) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004497941) (lf 107215269904414) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 963880284305670216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1071964473856475204) (lf 1712209) (lf 1712209)) (lf 16443547829)) (node (node (lf 31337759285257) (lf 5756068777307456864272) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 85221547245580) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415303) (lf 114358336749576) (lf 135804250415303) (lf 135804250415303)) (lf 3408159)))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 1335429) (lf 1335429)) (node (lf 972861642219094152) (lf 6420178585559972954128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564827) (lf 1130504671069667342) (lf 1564827) (lf 1564827)) (node (lf 14564384981) (lf 972852293282758664) (lf 14564384981) (lf 14564384981))) (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503646887) (lf 7527082313574408159256) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 1071941933532561430) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 7969930271034297679894) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 702645109250031640) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 7527172396562072010796) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 882802294390292528) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 7674728341350577111096) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822122132367603810436) (lf 900815593925050414) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 16845438984) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 1130522267685158992) (lf 16309199059) (lf 16309199059)) (lf 16376332472))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 1279055281468424204) (lf 900825488254631952) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953559213) (lf 1130537656418992142) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 6493992581253686394892) (lf 614427) (lf 614427))) (node (node (lf 7453250302387237781643) (lf 3244399) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96768164659336) (lf 1008922874964770840) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166964805) (lf 13959913552) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 135251071254566) (lf 1876069) (lf 1876069))) (node (node (lf 10035389073414974177288) (lf 954846689523949592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 167129056116752) (lf 7896125293534955274286) (lf 167129056116752) (lf 167129056116752)) (node (lf 130306960629957) (lf 1130538758212337712) (lf 130306960629957) (lf 130306960629957)) (lf 1958063)) (node (node (lf 100615582834835) (lf 105565330628662) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 137997836943368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 130852286480488) (lf 119311307530437) (lf 119311307530437)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999903581552459918) (lf 7379400274593406222360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 936833944576983060) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956932425629850) (lf 9530310670) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055082509) (lf 900825489059938332) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 882795697320525860) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 114362363281476) (lf 15369543845) (lf 15369543845))) (node (node (lf 936845489248256140) (lf 918820090991370268) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1450129) (lf 900825490804768822) (lf 1450129) (lf 1450129)) (node (lf 16040730767) (lf 1107986673805738040) (lf 16040730767) (lf 16040730767)) (lf 16577880275)) (node (node (lf 7895918115861830975622) (lf 15033958467) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 747682759690207244) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 81372987424776) (lf 1761367) (lf 1761367)) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3375445) (lf 10134610055) (lf 10134610055)) (node (lf 12148056197) (lf 6641602569237720039448) (lf 12148056197) (lf 12148056197)) (node (lf 1614019) (lf 1130494776001740822) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 7231871355800711905300) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980976582794) (lf 878287698908119056) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 963875883977457694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972891882211819656) (lf 1130512369261789222) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577781927) (lf 135254426697816) (lf 16577781927) (lf 16577781927))) (node (node (lf 83417800140907063963435012) (lf 954849988058832926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 963886881375436884) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206733) (lf 1107993270875504708) (lf 15101206733) (lf 15101206733)) (lf 7986667575)) (node (node (lf 10330428896601853558792) (lf 6641512492847125954576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 1130534357749841932) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 135249057988616) (lf 135804116164759) (lf 135804116164759)) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 972878684850651272) (lf 6641602564839673528336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056371) (lf 1130512367651176462) (lf 2056371) (lf 2056371)) (node (lf 14564384969) (lf 90169349013516) (lf 14564384969) (lf 14564384969))) (node (node (lf 110511187370117) (lf 3178857) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 7527091320773662916632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 1130538756467507222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1071939182069088278) (lf 1876163) (lf 1876163))) (node (node (lf 6420178585566483398790) (lf 783715955561054232) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 1008918478260371500) (lf 131403519221927) (lf 131403519221927)) (node (lf 12248998395249496195084) (lf 936845489918836784) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676941) (lf 7674737355146901635140) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230220957885309060) (lf 918829986596020270) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 792718755695558664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 1071971070926241872) (lf 16309182611) (lf 16309182611)) (lf 208914994790460))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 990878240020267148) (lf 7896107262643771342864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 1130485979774369812) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 6789068429939049660430) (lf 1810635) (lf 1810635))) (node (node (lf 42333143932939) (lf 3482023) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 1269864) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 114361021104176) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389090457605734408) (lf 711654507528044572) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460911) (lf 7896026217641687826484) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132676) (lf 1130512370469748792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040730801)) (node (node (lf 118208171548823) (lf 109964049014856) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 1130534357481406472) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 135250333057128) (lf 134704738771141) (lf 134704738771141)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 1008892088638734360) (lf 417827) (lf 417827)) (node (lf 106115691389105) (lf 85222084116500) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 7674674275065304383502) (lf 14832804045) (lf 14832804045))) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 7896107269240841109532) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 90170356203556) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 134153572876356) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 10134659219) (lf 10134659219)) (node (lf 7717969971) (lf 7527172402059630149686) (lf 7717969971) (lf 7717969971)) (node (lf 14966907023) (lf 936856485035114564) (lf 14966907023) (lf 14966907023)) (lf 2007157)) (node (node (lf 7896026205551422750854) (lf 954873083104755784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 1130504670935449612) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 7305586267904576503816) (lf 65426780905495) (lf 65426780905495)) (lf 3490073))) (node (node (node (lf 13355901063) (lf 3539285) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 7895981166252251250712) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1130504671606538262) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 107762206408726) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603766799) (lf 878296495001272336) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 7896161313535881281566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 1130522264866586662) (lf 1679563) (lf 1679563)) (node (lf 1621353597059760200) (lf 135255903092846) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339626131) (lf 783720904101576748) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 1008918480139419720) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843409) (lf 972886381565771846) (lf 1843409) (lf 1843409)) (lf 16577781975)) (node (node (lf 10330573028832560988168) (lf 7526956208386795044880) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515673) (lf 1130538755796418572) (lf 1515673) (lf 1515673)) (node (lf 9076798002144061571222) (lf 828737105206640648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260709))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 90119) (lf 90119)) (node (lf 101715094462601) (lf 6420169578360718196752) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 10403037198) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 7674737322161552801800) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 9739988966106397196292) (lf 3277145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109418018) (lf 7379481339386699038744) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 936833944711200790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709823844560) (lf 7305658333195195957270) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 87420906365063) (lf 107215269789712) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189316623) (lf 7527082324569524437036) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1071947981182058534) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535279146) (lf 7305793455477668479024) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 99516071190661) (lf 900814494413422636) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 1130480481410842632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 1130533262130511942) (lf 15101206733) (lf 15101206733)) (lf 16577896633))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 1302683) (lf 7379481334988652527632) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 85221681463310) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 114358605185036) (lf 14564368537) (lf 14564368537))) (node (node (lf 13490135177) (lf 3342697) (lf 13490135177) (lf 13490135177)) (node (lf 11879637129) (lf 963875883574804504) (lf 11879637129) (lf 11879637129)) (node (lf 14430052551) (lf 16845766704) (lf 14430052551) (lf 14430052551)) (node (lf 1892515) (lf 118758262374436) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898505) (lf 105564056256536) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 7896026214343152943150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871749) (lf 138000521297968) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 972885278631592004) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447000599) (lf 105565196410932) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 891797947497889800) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 1130533263338471512) (lf 64327403610133) (lf 64327403610133)) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 10551816850382935736334) (lf 1008923973939544080) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516151) (lf 1130500273425743892) (lf 516151) (lf 516151)) (node (lf 2056415) (lf 91268994875406) (lf 2056415) (lf 2056415))) (node (node (lf 42333143932933) (lf 3252619) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745452171) (lf 1008901984511967260) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 16846323828) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 107764488110136) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059465) (lf 878297595318222876) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686289) (lf 7527172400960118521908) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 101165472481336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15973613744)) (node (node (lf 118208171532435) (lf 116561118781524) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 698136016963354636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 1130537662727225452) (lf 134705007206549) (lf 134705007206549)) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3391821) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 864778000074522648) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 1130534358286712852) (lf 106115624304816) (lf 106115624304816)) (node (lf 778327) (lf 114359142055956) (lf 778327) (lf 778327))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 7896161312436369653788) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125705) (lf 792724804284579878) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 129755660517446) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 819741998096760862) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1008922876978036790) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 138001863475268) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16443662549)) (node (node (lf 31337759301641) (lf 963886874261880899) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515703) (lf 1130517865075179532) (lf 1515703) (lf 1515703)) (node (lf 119311441748167) (lf 101164197019656) (lf 119311441748167) (lf 119311441748167)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1106053) (lf 1106053)) (node (lf 119309428007061) (lf 7895909104260166680592) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056381) (lf 1130494775464869902) (lf 2056381) (lf 2056381)) (node (lf 12691760790363645214744) (lf 936823496263729160) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 9740205143287027277828) (lf 3473755) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11745419399) (lf 1008901984243531800) (lf 11745419399) (lf 11745419399)) (node (lf 125907571875973) (lf 85222218334230) (lf 125907571875973) (lf 125907571875973)) (node (lf 876647) (lf 882787997316579350) (lf 876647) (lf 876647))) (node (node (lf 96217938911371) (lf 963849490866397200) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810471) (lf 900825490133680172) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 1107976778201088038) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7969885249331675054128) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 954857689941966892) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447573) (lf 1130484879457419272) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206673) (lf 1130537660177088582) (lf 15101206673) (lf 15101206673)) (lf 16510779576))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 7896017190651223769104) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499757) (lf 1071941932995690510) (lf 499757) (lf 499757)) (node (lf 8265118743802991411352) (lf 130851279847436) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 12416491657) (lf 7896125281440327368728) (lf 12416491657) (lf 12416491657)) (node (lf 8486466154191170060422) (lf 16845930564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 108862791794726) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398541) (lf 900803493190197272) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189365777) (lf 123158188638254) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724033677) (lf 1098975076504469552) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 972891875701358672) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 954862087988478004) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 972862740790706184) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308436063486623764) (lf 1130538760896692312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 855771350710796430) (lf 6641530511643681980440) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 1130511268542185492) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 108861181181966) (lf 1728667) (lf 1728667))) (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926672416811) (lf 7379517370382741323804) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166948361) (lf 747687708499165220) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 12348883000) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559497) (lf 105563585798172) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686289) (lf 1008918478797242420) (lf 11879686289) (lf 11879686289)) (node (lf 14966988999) (lf 1130534360702631992) (lf 14966988999) (lf 14966988999)) (lf 16577896691)) (node (node (lf 118209782210711) (lf 117660629778499) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 10403020812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 76974940848136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490065))) (node (node (node (lf 10134560903) (lf 3244369) (lf 10134560903) (lf 10134560903)) (node (lf 12148121765) (lf 7895918115857467949080) (lf 12148121765) (lf 12148121765)) (node (lf 581699) (lf 16845553686) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 130851816718356) (lf 1843423) (lf 1843423))) (node (node (lf 6346382602072256233604) (lf 734170311808974864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 7896017198347805163550) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 882796796832153638) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 134154378182736) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 900809546275553310) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 123158725656648) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 1130534361507938372) (lf 44535388905489) (lf 44535388905489)) (lf 16443416757)) (node (node (lf 48929945329673) (lf 5829855753602429288464) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 137998105378828) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 118756383326216) (lf 119311441649815) (lf 119311441649815)) (lf 3440927)))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1597573) (lf 1597573)) (node (lf 972878684850667668) (lf 7379409277394614468624) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056383) (lf 882790748645785614) (lf 2056383) (lf 2056383)) (node (lf 119311441764505) (lf 78074720927756) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (node (lf 15503515783) (lf 7896017195049270280216) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 1130534358420930582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 936831192845123606) (lf 1892581) (lf 1892581))) (node (node (lf 10671480967) (lf 734173610880778264) (lf 10671480967) (lf 10671480967)) (node (lf 91276186993368266130636814) (lf 1008916279237083180) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 1130511270421233712) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 882806689014251576) (lf 15906726093) (lf 15906726093))) (node (node (lf 7822230220957885309074) (lf 900827139535339566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 738675560167014408) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 114359612014672) (lf 14295916691) (lf 14295916691)) (lf 2056435))) (node (node (node (lf 2483134469) (lf 3178809) (lf 2483134469) (lf 2483134469)) (node (lf 103914386137229) (lf 963875883037933584) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 1107970730014720014) (lf 12953559197) (lf 12953559197)) (node (lf 1558297153620230170) (lf 7674584201973245181964) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 101166211170440) (lf 1008923974476415000) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 16846028880) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 101166881374256) (lf 7315726437) (lf 7315726437))) (node (node (lf 82209907429028706310520840) (lf 963859940656201752) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11879702701) (lf 1008918478394589230) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 882806692436803640) (lf 121509793800333) (lf 121509793800333)) (lf 16040943791)) (node (node (lf 118207768879251) (lf 900819991971561526) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 1062934733338279944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 138004682096744) (lf 134704470319301) (lf 134704470319301)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 8191210140077751713934) (lf 7526974227183351070744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 1130517865612050452) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 130851414065166) (lf 15101305045) (lf 15101305045))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416805) (lf 963875883843239964) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 891802896575283236) (lf 57729796874249) (lf 57729796874249)) (node (lf 1099008066820014244) (lf 118760409858116) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 936845489248256136) (lf 918841536836894748) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953460881) (lf 918839889314283574) (lf 12953460881) (lf 12953460881)) (node (lf 16040681671) (lf 1130538758749208632) (lf 16040681671) (lf 16040681671)) (lf 16577880243)) (node (node (lf 7896026205551489900690) (lf 15033983168) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1405154423445291032) (lf 1130494775330652172) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 65426915254343) (lf 82472499068936) (lf 65426915254343) (lf 65426915254343)) (lf 3326231))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 15369412773) (lf 864785696656031768) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 792718756635082774) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 7674728321559367811092) (lf 1826975) (lf 1826975))) (node (node (lf 7527046286980775231620) (lf 734173610343907344) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 123158188507166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882211803272) (lf 936839992360697894) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15503777959) (lf 15972810856) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657363) (lf 963857187447791646) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 123159530963028) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712333) (lf 1130538759554515012) (lf 1712333) (lf 1712333)) (lf 13798700558169410289718)) (node (node (lf 10330573011789929414664) (lf 6715299469142098378768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 1098963530625744908) (lf 12953526425) (lf 12953526425)) (node (lf 135804116066455) (lf 7305658325498614562824) (lf 135804116066455) (lf 135804116066455)) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 1269787) (lf 7379472327789397770256) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 936833944174329870) (lf 1400987) (lf 1400987)) (node (lf 14564384921) (lf 96766418878476) (lf 14564384921) (lf 14564384921))) (node (node (lf 13490004101) (lf 3211625) (lf 13490004101) (lf 13490004101)) (node (lf 11879637157) (lf 1008906382290108440) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172895966150788) (lf 11007123492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 1107967979624923158) (lf 1876131) (lf 1876131))) (node (node (lf 1187857) (lf 810737553325326360) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 864790096179003438) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124497688531386380) (lf 1130517867491098672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 7969885260326791331908) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 918841538044854318) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 828747552714588168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1130534362313244752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 974959))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873428) (lf 1008916277358034960) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864795044384964764) (lf 10403086356) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056413) (lf 82472901722126) (lf 2056413) (lf 2056413))) (node (node (lf 42332338626565) (lf 3178869) (lf 42332338626565) (lf 42332338626565)) (node (lf 3154485291) (lf 864785696924467228) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 2056296) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 118759067680816) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 774708756574732316) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450159) (lf 1008906384169156660) (lf 1450159) (lf 1450159)) (node (lf 8117504253868195217548) (lf 936849887965347896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906513073)) (node (node (lf 100615582834823) (lf 109964048269379) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 1098963530357309448) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 138005219033192) (lf 119311307415701) (lf 119311307415701)) (lf 3326217))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 106115557171377) (lf 137998642249748) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832803997) (lf 82473304375316) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 90671650296583557193433100) (lf 1008916278163341340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 1062939682415673380) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 135253084520516) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 123155771842588) (lf 14161191059) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 7822320307239519846454) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040648847) (lf 1130517868833275972) (lf 16040648847) (lf 16040648847)) (lf 7852679253)) (node (node (lf 1253401) (lf 954873077803057219) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 882790748511567884) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 7674521149379438624776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 125905692565637) (lf 1008900884731887640) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 882790749182656534) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 108861718052886) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81604190059559036492267526) (lf 783715955024183312) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 6641611587432091074604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 91269867831334) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 135256305746036) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525670547) (lf 783720897659125804) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864341) (lf 1008922878185996360) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206673) (lf 1130522267014070342) (lf 15101206673) (lf 15101206673)) (lf 16577781943)) (node (node (lf 10330573028832560971784) (lf 7822104113566684741648) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499763) (lf 698139315632504846) (lf 499763) (lf 499763)) (node (lf 9076770979996205891734) (lf 7305793433487435923464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p32120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c2e750598afa3b36337868283b7076c73181ef1d99076e0f681f31cd1075e0ed801b03ad378e6ea8df30706378a82bc4fd0ac53a0e82b8e691d9a078c7415057a0ae398c0f58e5ea0af07c40f28e7aa0ab05740c950538b1641463148684a09f008406b8f5aa09b236c409c8bd1025412e36f86fea0930afc18c50478daa0a02822c5b90ca9410e05780eea0830444014429d88ae116414e503f88ea1b54140817d032200a406b849ea07b11541e3503b82ba075281cc849114d40de370903580d640ce37f90318f4a2272135c259006e0b74135502f82ba0662400c6df0dfe096416e8037100140b6057811ca05719cc32a5029815e03ca7b1c2271ec6195280dc17f2035409e13090258dea0a72235c45108d5408e23a86570cb2127a810c345203f0fe423442538cee094a343c34508cd1a1634386390d0923b64768847880a212c423501d876e239c419c8cd1065406e32f8f3484ab116412a4241844a090280cc3f908c1405e05780f0a02b08ac11280f0a02716543ad501184c60b0c0144fe980be3fa2807c3af051540363db87a58f4a2154251500b8dd6128e23784a2a01319242b1500788de01ac25250058ffa230645b88c0a007098437886b2a0030a2c7ffcf510f6d17a60b185e90b3d3ff633785629ff701b40594ff9855e0bd27fbc5b51fc13fd604487f98ff23fce46887b89fe32284410c8c710413fbe37e8fed85123fae7a8889c90e32254438481d919e20727f4c46f094602247f3c855119e1eda7f2c4d7097a2ea27f1c8d910f3233443c4fe188ea13b47efc04709393f7635987970eaa1952241c46d09053f363fb8fcb919e21527e4c25904d53ec603780a89f2328044fb81af13dd1d463cb87509f1f11b435d84c909053e1e3e187fa9edb13f429f4f578cde19fa3a8c7510ca93bbe1bd86bd007609b2776c6bb099a1bfa41bc3d71006233c41b40b3858202cc08e40f982ba065207ac0f5002203e2773c4571ead3aee32e84890a7d3abe111844503460922740c5830e91178e113825288d70b0419c8328833b178c3d987ee832f065c009819c88d311ac20384689c8b014424c47a98b36154c2fd47a7801a1ea43d345258162149407947db86723db2041c8cd0fb5002602d805d00be0164041812d025639147708e4f1cfe3aec757831b1d021b640044ea38d7a09aa004cee50012000414f8fcc9d03015c77282610012000414e829f078a3a8c77486bd0dba3b9a722c12d00b601647228e810aa638fa758c4771f613916096805f00b239147588e511f223bb2758ce4500b2154c2a88e569c8b04ac096808300ba016402b80090002391475e8e511d620c6c7c68eeb07760f1414f86db1d963a9435e8f870dfe3b5444f87a90ff209b41b7837b06fa399c777815d00a217240cc82050f25391602c8e450aa63952722cfc90106017402c8f8f1f9611dc02b86f71f1a0eec1e285531c8a12bc2f787929c8b13747268f87053e39127edc5b70b8619527d5c6db0e01002e00580011f553f661b484249faf19742a14fd58ede1e427e9c36107913f46028819890733ecc41c4887919e22723d5c7ab110e183a7d3c2251f4d3f3e0ae81d8907722dc41d4fcd9d461af4773c6ff113e1ea43fc826b05ba1cfc7734fcb8aa6391a7c7c12b025a017c02c833f1f1d3f26095812d00be01647c74fc788ea097c02980289f8b1a9434b849f0ae612727e1c5a10c1d3f063668535092d3efe3668535093d3ef632e865491873ee437f48b3919e22ca3d6c7ad118517ce2a4854f0be619527ddcc31185e19527dccfb3113d3ede36a805309353ed644a88509f6723443fc4fb18bde138c2574faf82ba3eb6027839b03313e1e36d86bb001200047c386ff018a2006453826b0f631ec440040b5845602d27d5c6bb0dfe3dd42424fa9916e221a7d3c655081e090a7d2c65909fa15d429f4fa384e200a27d0c5530aa20ca27cfc26105393e760b081d29f3705740e94f9985820cdc1944f97831e05fc0144f9582f60624014423f8cbe08fa7c9c65d0b993e462aa855f1dc13e3e75e8e490aa63aea12ac677044e046c12a4f8d84c21bdc14e4f8b886e119a7c4c84f0f87231c3e14f878db63de27c2c62d1e653dfe1128f7e8fa322dc3e848af918e22ba7c1c8d11099221600580010d821c5424188af118e213a43fc8e310fd204646b88109107225c44247b38f66220a7c0c885112e20d27bfc43704813df642888950ffd3cf63308f3c9ef720ac46687e29ef3002c00086bb09063dde37f8f75909a234444f4f6b867a3daa7b9c82b119a23627b8c2c106493dbe79d88dc9edb10d42304f6b87ee11821f6c3ed1e7d3da607482409ecf098c13284248fc30b0417d47cf91ae1f823dac7b50f9d3d96137843905e93d8e0b182529053235c4144f6188f211ec32a4f5f8b22178a7aec2c108721092119c22104653d6e120823d087606627acc3e504353d5e11381bb04a53d56368849c9ea71fdc7a8c8cf100522663d288990d293d3e1f28f4d81263d2e0df821a903722f440d481791c6205a7a4c15d00513d1e11382549e8b164c2e748d591ae23523f5c8e30fd53d0e47587f3912e1fca470c8e311c13d061f58f3f8866118279ec22501da10f41204f3b8f6a1f9a79cc1391e6f1f8446b87ca847f08940c2823e9e6b089411f4f33814e0872798c5030ac1) (ReplayFast.packedGroup 6 0x41a27adc4c520e13a8e12f903e91c708947ad48d78dc23fba468c6e10e01233e3709104919b1b8c84e483780ba20da42cc06b10b1232623a9118918f130486e48bd80b2439245bc05d21a522a602e909e912f11d483e489580d642c2449c46f20e5224603590c8911f096475142478446091a125c223049521ee3308f6884d30964134426d84b209b211ac221046908be110822e84630884118448188da1202243c46d090d0936111824c8493088c124428584b60a12252c46f09490a2612d8288850f096c143484b899a443a3fac84b0fe91fa642587e89087225c421486d912e21ea424c89710d91f7644b87dc8f5f21243d747bf90921efa42ec89510b91f2644a87c890d722f443547cd917a1f32415c8cd1055210646b88408f47235c3d1486791ae219a422c8e3108920be471882e911b22dc464486f918e21ba3e0c8d10f810d7e467835e801b233c006470791521c1a31bc8930c6d222e44686369113223c31b4845911218da421c8910c6d21064458636880b2114202483f90821012412c84308091e8e41f840486bf20941af400d8f4600323d7c7af0019428611290c69197019446546af80fa1aba823c06b21410f0e26183c2853b098414e501384be411a2f4c797202509ae361826a88f711ec2f4500b80d6402a722c4751c891f6e22887da9f8311d47e04fbf88ea3efa758c07d1d61059611481648eb71e5c3ad423b844a08ea11ec2250479090e11282428503097c140449988ea126224fc475093d1c363cc870c895f11dc257436d84ca0db22cfc47b0b3d0946113825084af089c12b424f844e093a24dc4750935125e23a8496a1ab1bcc86a4f8d80fe3e327dbc4751f6d4466297849aa22f217444a88a50e0144560d9802890a3133442842ff87ce075a145c6e104b6440c14542f985f2102c17f45b78c7a159a2b4c04708ee1b44300849b0b8616dc2b451138c0a059c10b507b899a41ea345c72b0d161bea888c7350e8d443e01e907aa21b064c01080ee879f139c23b85ed079d442e02384f0910f18e431e856290071b7c4018887209542be36690ae8fcf1f9c2028897108921561b78198901b2124406480384b611bc4018855051612941d485d503b13fb612d8fab06123fb2884c4fd0a851f5e3a585dd07661f5a7f7c25b06123fba7efc6df1fbd441e36f903090a300f47768f7520f51f5e0d8877710a21f5a882c08f22073fac37f51018d761b7c81950ff8ce617f287ec4fd0ac1413e330904ea1f71ae437d487791ae21da83dc46d0d7641ea87cc261056d43de02e86ff21b643aa873c46f21cd43d63a8865502c6167a822c5c5208912162368484a1e7096c14550c384b61b84861509d84b6232c18a909ca1e31b7c80650ef82420222812c07b04c20f1481250ed8dbe128a875c02f03de022a874c1130051439e2ec84a4a10b096c84250e58dc2427a058c0b10ca9438e35d90e18db61bf286fc12b0111437635c904aa0731efc81c86fca1b740e43df50d99ffe021a86bc55d0ca9435623b807d0bee12ba7abc0671ead434e0f6837f106d22b646888ac8ad313f432a45658aca19142b450d18d8a16a43b24837875e20dc04747c5919e1f1245ac8c7116942e616c86c10a3242e2867c81d0661431612d90c4a19b1cac45dc80d109222ea462c80d0eca212446250cb85b21464066483d91c620f4202509f84b6427a42cc5d908de1bac42c90c9875a428285fc20d0ba7010c05445d18ba218ec2e9509980d642fa847c06b011e4264406449d88ea127242cd08f09491f1e08087c710b1431e32f823ca18b0a24199881d903a200a3e9c8cf0fa5430e1d6828aa183192c2fc50af88ea013485750bf8dce423c04750bd80be426e84d808aa17713f42b3408f84b6023a85cc7050e2942de1ca819684a7094c81650b582b606c2859c6a50d4e00a2858c46f076641cc850908fa11e2172857c539093542b6371872a91971b8c251484d91a22134841489b80be128a1e1c05f0dcd0efe1df83c30849214642488ca8d2b234444d86948f5b1eb4428500f84b60174047c6e9201d02360468001011d42ae236803309093f3e1018fcea1531bac7f450a78f9e1fb2852c2c908493fce7f9884ca14700cc84150a184b61bac145500184b6079c1d690010119427e1838288a13b21748478288a1371efc84cc84910be402a84bc04901f11b9e23786e70bae129284ac8a50dfd229e453880ca0c30eb41bf883720c1424e2df8194a1233e0c42b4fdf9fbe2032847c89510154236322853ca1170bbc29c80f2a1131adc37f50879f962272842c3090511420e23686c50b4612127efc84910be128a300c47709c23f7a2ffc5ff0c861802840c61720ff164c2fe507d8e9e1b44359507b8b4a121283cc6d10b7a3f827aac4751ea941de02d81b1000a022a83ac3b320c1229e42488a70df538de018802d1c6d41ce37385dd094941c6825805f20df229404587bd912a1ef21e7c6f300e612ba1e6c3cd08220f3a836c041027e40a2777c2591ddd418612d9060a0d707640eb8013021602a2834c25b075e0a2c7f58700a0cf201c3e3c8c70f8d1abe35786a30bde12ba832c013001e074a831c00f03a94186370806705153d5e12d815b03c60eb414581b110121f5645b87d4874f15fc7ab43a3874e10241d1505f8ce6129c2fc505d837a19d42fe505b830a)) (q (ReplayFast.packedGroup 6 0x41405a529386c20e82948c6cd09394a3e14983c6a51b3e041db528b8cb649ba944c8330fdd4a1e368849aa49710f492552858e6a0c92941c59702c921f63f4887ca497196c925528183060e8293fc26f073d496e21a833924b549f62c985faa4f712ac3595279869a49de1fd84688aff15fc34252758afe3b320c5c18b074149ce03b8028a4e3024c15d526f8cde1a02936c65b20b10d2e1a5901e9ff33fe40ac526b8e42039417d526987de11a2933c6711dcd23b63ba835b11d9499622783e308c9498e0b68232a4c33dcc1c4525f83223cd292ec66d0c321a02476c8ed0f41496e2288466a4b30d6c41e525786ee0b9292ac4270192494e0b9822ea4a3188432b868087ef0fdc927c35108d14936926822e83eb49240fa524d90d61f92441c88311d5492e0708240a4931f3c3ec524780a243d279fc44f07b23cfa922c28d0645490e32d8f7ea483196c1204e87889e0f842324df78f9a1fc26ecce871bee01ac0348dd89bef3a1c6fb80671bb93a1e02d805d00be3a1a91fc05d09861bac0458fe7094948f636491baa47747441be8838a47301640928086a37307b48dc87f9011948de01f91d11efa420a7a4c0751e9148d6098808ca46705747e35231a37604ac7fa522f850203b40cb522d80ee45ea915c6bd00621ee43db8fb31ea2223c136911f084e0afc9135229806204ac7fa91fc8013022c004808ca44f1b8402e911f21e60d6c22192258632206c41252238dc2461283dc02f21d63fcc83d522180960562362c5a90d89487e0198f5aa43b1b5427488c8a43720f44138388a4331ef445292178dc21bfa189c6e11dd90c3635e80310dc201643dc87b71f663d44447826d117a447c879835b084e0c341899215907a203c17152138aa2150a908c02f099e468a907c4d70e01479636a91e4a41b1b1c1c180870ff209b242ac6c910a9482e0258152a413055c07a47538ea60db2903c04908ea1724014849f01ae066a902c8810bbd480e0268498a28b137c8a25201805e07b47ad51ff805a47e28fec6bd237547ee36a8053093d47e68a78088a3ef1b7c262803123eb1af48f051f3805a3fa28f8c0330115453e3de914ea3df19540af859ea1c31af487051ed8d7a1b6c46191baa3d740e4877c02d00b243ba8f4c15d072206628f3c5ef09be41a28f2c0530939478e01686db025a478681c80888bd717ac2f38654a3bf0c5488f4ea39d4603ba8eec4dd1191476e0f0808aa3b316fc72250338db640ca896c0512259232602688c8a1af21ac44445598ab2435a842c6e52109475e37288a8a3a30df48e851d58d92120a8e1c6e5005a04848e151d391be1e728e8c6c704d9473e371802d025a3fa28e6c4ff0e19472e1b083ca907320e41eb51c982ba178a8e3c6e505114716372805d024e470e18a91c181123ffc14451bf897a1bf27d8c2091f61424628384a32122120a8decf77090546ee01b82d51f9146e601e837b04d946de03383ad21e546d6056812310bd46ce03586e10d7612dc81951b18b5e21e444551af9f721c028d6d18f113d3fc61988ff10e0146ae31c85fca353427c7f58eeca057164c81550ff8b2643fa8d3c65d2211469601f86c923460dec42987b104d9468e2d284848e07130438150c580c60c1c37090c4a3431b247e48f7d0909467e461888e834306840064a17947a27ec0d28a16a33b104c17d519ba1ce17643d5c7ab10b5466637091979dde465635e88c2a3271af477791919f66227c37d518f9f6609b28c6c6770bc545361d6914ca317060c21d91898cc23cd28c3c03f0d7a1bf444f8f831f66120c7e48507059641b28c2c6bd0dfd460e370911c90ab00fc242826d0b422152891c6e1224545d61dd91751f1946063d1917f90620eda2a3c05d21d515062a0863d0a8d45f63908744a2f70c848bcc6f11f3d45de01481c5023945d6146811b03ad44968929116a2e7115c1e550e780d2439a3e3c06511960c2c3e3517182ba3f428b7c361073945b616486b2a2d719243298562a2d30c2c39551678b92127a897d1170a2a44ba7c4c6c1015a00e416c80cd1f12120a8b2c5cb0331458e2898f8ea25f44bc2b8516188160902861c0672185448e89190e4a2a7454c872515f913a45767e5900aa2b712c43805159a0163f2c44e911c8e07402c7e58702a2af3e0c8aac89f0e01454e7a88702a2a31c2444b514f914a1c028a6c6bb0515452e35c86fea22f00e488b46c58d8a12128a4d14915f2068c5b05149834e06945785147834e12928a2c5bf0939450e35d88d6a283115c12b513f8e6a159242fc30710bd44f64538288a27710dc79a513988ae093a89bc36302c944d61308028a2670d9c0b251318cc208f2897c86f109d1c0e44e87018e061a24380512d8b923d52895c5010169336666b8cd90ca944a62e48790a24f19dc12851259eea4472891cfeb2239448688e86bb007a227c7c18484a1cb018c872511f8dc20a2288ec6bb0df9446e37784aea233227437d51178a2a3e3a887c7950e9e1e4a882c065101943d6366849aa1bb057483e50d38c86192c2b150c9819e00a2833c6711e8d217e08090670511203680586eb060e217c4068288a18f019436f84bd222e128a858c6b70df542763379056a0fb07540ec907388ae41c633b8f46a0d71c1486650698dee12ba81fcf6121e915a627085689fdf01d48354f698dc2) (ReplayFast.packedGroup 6 0x337a4c6c98d06160c1c683498d8ca61924320864f181a0c247dd49618456089c4b049578f4a103420f82fb0ca608a420a86410456089c6948bd91a5a33444ab82dd0a86151423a802904c20c946738981062a30444b0c57902391e96206841f05f6194c114864104561e946948bd9101a334416e89570a86151423a802904c21a7c673921304d634643fb86eb00d63d44144822712c215542bc8c1101fa23e24abccd105ba08a4115898b0a2e146468e8d1508ea00a4130869f093613ac15a480d97b234a4206841f05f6194c11482250c8208ac12f8fc70052151468a84770a321b0401c8d19131a255c0608909101a276c24180a510a62e743df931c901b12dc69247a5881a107c17d865304521054320822b263631843d283232616097c7e380290a8a11dc9928bd5178e2f7c5f08063101a12dc5f6532585b24c944c0530b882a103420f82fb26361e941918c610ca608a4320822b26460b649858981005211d42a29325931614646778307182d4c8e5ea8bc717a60c1c16b8980a617103420f82fb18c20b649858577044a0b6449f898b0186160447c530b881a107c17d8c610f4a4c6c34f86530c9219042a185631316484c6cd47a598c2103420f82fb2636194c32085550a86157c2aa822904564c2c16c898b1b36145c23a8fc719ee35e40148ea50dd601ac34f826b09361fdc25887a4a6171554114822b044e4c8c5e982d71316366c23a80290d621a7c35386ad09361cd498580a502394c8e2af8be10aaa2f94114822b044e097c7e3802917be366c25989db0e6a047405284f2a63f3ffc044498b845208ac4c5898d0051366e6cd85170a262f7a6cdcbe50a323572630c40d083e0bec98d82290456340c630802904be1a7c6cd8d69242636143758bf104be337c16a8225127e00dc34f931f1316126c06184b111f23fa40528bb6a63f2fc412f8cdf05aa194c32085430af2155447c81231855484e3298641263e484c24d531f89c20ad26cdc40d083e0bec681825f19be2fc416a86530c8211f491e85450fee262c7a885151b364c7c2a88d84a63f1bac035931e98c3103420f82fb2636340c5f886530c8211d423b85451ad2361401c86eb00d6318466f82d50d9226347e485150fee366c7a8931fa13e15546154c618d3a0a046d88d0308ee361403586eb08ea35a425b86bb18c24c7c42e84a2a63f01ac375822b044e202c45290e5051246fc61583011b3637160a3811c98c311d46b484771b0a12dc681806b00722edc15c812b07220e4c0448c611b8a1ee47c186c4a637194c114864104560984014847508ee151498d8bf11ad2361401c931f19be0a8c5db8db102561344990c6df1fd14c7e23a8d690072089416a898d1286030c4c4cdb111fa11dc6c284751ad212dc44789890ffe02943de8bb7263b017c044531b8c82194c23a854508ee4c6416b86c3131a4c6c5ef8be1007e2fb436f84b7233d4c6e23a80370a32359416b847708ea356436186df2322223a98cc47708ea089498c82d9131a250c28c85170186357466a8d5911fa0a8c5d18d65098a16344c45319845208945ef8be117a61b0415082a317b62e145f6803309a2017c36f86fd113e22947c187bd090a022c2d081df03da06545e447ab881a107c17d8bf117b22fcc3a287ab262f2fcc5f886b7081a107c17d8bd9045210541158bd5064a0c244c082d717a6097c7e3802917be11dc5f0806b096e235a4c0c229045626044be80288f571b6c35b822904560984014847508ee2f7c5f084b70dfa22747e5889b0f564c5616b8bd2913708ac1148fc717be1b6c1309313005211dc5f084b70546226c5c25313845608a47e38bdf005601140278b851792134437e88a50f7a4c440f682a117b54c46045923900be2f1c987c55317c11eae23b8be1096e15ec4c446e78bae1eac373530d819208d2985c2b504be00a413c86b2a6131c5c38e86b2a60f1b3436585caa60b19d43c081cf0bf944fe2bd84a7023644fa981c26304c20c8a980c1c7039a00a297fc22110814bf61cd92dca5f70b1c19452f988ae19d40e785e2a5ef115c0dd824ea5eb19d40de8250a5e719d40de85e2a5e3115c0e5824ea5df03a412152ed8c9619142fe52d38c2e4b4a975c57721754ba621680c104694b9e7928e0f09723caa972c29307994b8e3b1879d1fc64b862c886090b5d4a96050835525494b7e050835502b14b763698280a5b718c428485ac865719cc256856a864f0cac2098326a5b319cc0db861f0bf94b5e0c290a0a58710ec96152d5851a0f32969c1850b994b46315857ea59f05dc966c59b02c93dae2288f6aa593114496452cb895a415a957c3fb255d4b2619e8460a58f18ec2fe4f438cd611343ba8f42a5474a8c46c52c58a0a02d2961c1830475495621692550ec61fa446f92aaa583113c23052bf8eaa167a95ec3bb00f63e6a7a1c1af0f423d0c12652758cb649d295dc45125730fbc23252b787f2493a95ac4331d0d3dce1fd92ac870f3dcc1c352b38c561a12958c28d06494abe21b8464a55b0d4c234482788a20d0423346338712209c416883d10da18cc2d752ab8e261e72954c4fd0a794a9e2c08735021a159a952c3fd05754a8e43c85ae820b141408252a18e3e1c64359529f8c564a762be8684a537195c31083a6a5330f7c230529581ba4a5294bc26f07394a560688028820b))) (q (q (ReplayFast.packedGroup 6 0x14c0288cdd18ba096413587f70ff61ffc00687c30f7a032c0b48086890f04ac25c848691571adc26286df23d5226e015855102560b646c0889b0f72201440f8331060222ac0288c510aaa306c872923919e607840f686f11f3e320c1dd8d3a9157194c32085451ab214642688a210b1a2c5244dc6b70ca608a432486410c9e08ac7c18fb304d633647e38d590f4b14642688482817b04ac16c8081000e031c015840d083e0bec32986410a861e9444d85171b36365c6bc80531d4a09648fe87f70ffe1ef42af8153183e016405e92389137194c320854302560b64040840d083e0bec3d548238ffe1ef400447a58ca619042a1812b05b20204063840d083e0bec3d287ab82b228823d2c05f0256145c6cd8d9700a647dc75240bd805608945108a0511f6145c6cd80bd00a200340b48c548e57120c7f98088890f14647c44007883e1e9418080c70056103417d80071046121c44282d70d863f243fb87fb116622bc3958bbb008e35b2395c8850d860b5c180841f082a1c1439587150dc61eac0238d9b1f4235623d5c41f082a2e145d3812f1f422eaa243c40d083e0bec1808823082a0ca4329864108fa151424387ab0e0a226c5c2812f21722eac4558fa1116642b45d3489b808a327a3d5cbbb008a3382243c6c10056089416b8fc90fee1fec3ff88b3115e3ed444d8bf3177614640218ac10f56121a44dc6c108fa1c1439590b90e2a1b8c9878d9a904700ac411889b170a011c0228bdf173a2f4c36083311f9222b67d9881e91370b64198881f115a3ecc85c826b110b22140298047172d22165d1804519a9208e329864117e62eec16c80470a8a35b428c80991441001e20f84150f4a0c941948301018e00ac0038b9d160e1b0c7e487f70ff622cc4108331083e1054180813102562f945f98fa10e0a1cac3718be0800f107c20a87a5064a0ca418080c7045208ac7e38007026204ac5f28bf3176e3e843828be10dc6017c39584a310ba22e2003c04f045608a47e383010056089c003888511362edc16c8331103e208c45687bd2172021c62681df03c207b463f8d3717e30eec8324bb797be12e45f8489b845608a47e380890f721edc3dd8f831f96208419882d917be1b042418d9b11362fb2442c30117e635b416c8db509a23fc2003c22b04523f1c0038bb718c202343dc87bb1f061f04410888517e6432c6b6488580b6017c442833105b22f7c5e48be10d82484437b848317d23ac46cd4c6180b6017c11582291f8e089c0ef8c61110a07540e98cdf077631440f68d3a99bf016c44282a119be17bc0f681f318b122163828bcd110a31fa66fc70517b634dc442c2d90a322212630cc6503da0a846a64bb780be001c5f88bb71ada36242658c2b8aa636725f8cbdf17c2132c2a98be4976f0b64198881f115a1f0485c80cd1ab2154c6cd4b078056194c32486410c9e2e745e98ce102560cc440f8823115a1f043de90b919aa01446208b01010e001c02f80cd19b2145c2a98ea4960308a411381df03da07846698c7111630eec0e947a58f4a22c464f498ba1b60222458c8b10f4a330c5ce826b0ff620844b087450456089c6948c06916322c406387a519862e740158bd3170a1b0c7e487f71ea2262c5ea805d2109262e5e986c300563f247d9889f0fee1f4c5f686db0dfa12c426884c509b22f7c5f08be900a2479c8348f8d17922f342ea83a900b6078485a48b191622f3a4c4c22b044e3712458c6410ca6031c0238545081a107c17d87a519861c145ce822b044e22c4361826b0ff622bc41090b90e2a366c4b08dc5182d25861858123066122c6023822b044e335428c8b010616026408e8c0a8f57026c632816f14f11e9666186410ca608ac1148fc70a8a031c206841f05f6013c022822b04523f1c01582750f4a0b643d58ba3189a04ac4588cef06121b9402e8331103a0a22458c22b04523f1c1508d371aca07b436d880d2112436c004480d882a106c25884c509ae13646ac8d5d1ac23e3483486f71d6217b41e547ab85b2089428c86c121722b0458388b11f6a120c2438173171a134462e47a58e0a011411582291f8e00ac5ef8b850d821e945ea8bed09a21b6c989908917ca227c7c191628f4b0c24372805d219a0a22063c40d083e0bec32982290c8208ac3d280c704be099c7e3880d005215143d5896105b24c6498b8bec92c311dc32086530a8a107c112841517e237046b48d8512c20c946818309133e03244a349618dc600e41518bb71b6204ac25c895780be250e04490db22391eae660840d083e0bec3208653045608a40638fc70a8a262c12f8029101a099c3d2841526320c9489a8c60818f1e94206841f05f608a420a822b12ae25845ce898b18560c941308029018e250c3d58bec928711d428c8cac818f2e74112894317e2337c06180c7131130ae5ce898b045208ac113898118c244d46e08cdf06120c2c01b8d031856098408e8029023e262289ac9811316194c11486490456145c98592131b3a15841848477226a33da985c65304521924115898d04c200a423b856aa42708ac1138d298b020472630c981045208ac1138bf117e60c241858bd5178e098408e802908ea16046cd4b9d973a4c545f8496192ae1e94206841f05f6194c11484150c8208ac2a1854508ea00a4130832512c226344c08b9d26462fc25cec2d505b2) (ReplayFast.packedGroup 6 0x2e8c25b8ba70aa62e241948123061608ac114825f08ee00a411285810aee281c51482710192286a406c22b04523f1c652841f082a13442628bdf1ada356409586db0aa60ca460b80ad00b2217c67782a1101932663dc8086992b30bc6328c95117a056c0f08d0703620ea47cf4b7b9b52438c6b0498b80b2016c6118eb11805255e274852d072b16f424b4169963231fa02acca517260154003898b177e0e54016816912ae4c8432986490c82193c66c922923da017402c805b1b1233cc60d8c8322f62d1e1dd82ba95b735646308cd492af00b45df8653045219041158fc70a7e13cc4ab93211ab1255e0168adb1af21b7c4ab4adb84be00b411482250456445c28a912510a6276c56d86df0f7e00a413a8009009e2d1c0b68c5082d32e4c0038ca500aa262c1ca802d0ca608a411286410c9e08ac23b8c991b2632e466d825f1f8e00a46b0853f09ee013c88b85150b9a31644298adb16f605bc0b44cb9a45247b402c8da90abe308a64cc007194a01545c9898b072a32e464f898b000e32945c98055072a32645df8cb908ee08a4115825f1f8e00a40278d4d1ada31346948faa8d531aa43914d29805a227c4528f830f7a002405e81df163234a26a6c477005a35a444f88a51f061ef46a69117001202f40ef8b19190d35a6871912f1b3932665df914f19313536114822b04be3f1c014804f18aa445c6264d29845208ac6388c871f8e445c63f4c99805a0024877808903be016c58c8c98997300b48fe922923da1ffc02c805b0f7a00240ef8b19192a32662af8c02872b2efc5f48c9919722f4c018914f072a02240ef805b19bd32e664c8477045208ac12f86cf1f8e00a45ef802b009e2f2465c8395017a077c66fcb19179932e63dc87bd1f06229436290e3223a2fdc5f986dd0dc21c245fd8bd50e9e400a64cc22904562f8464c86df00be3f1c5ef803312852efe098812b17c9262e5c98ca5177e262c0958bce9317001c39c8ca50ca61924320864f1316326465c8cd923da362265cc02d264132665e98be118c3017c8fb498b800e1ce4114822b1f8e31845ef8bf317c200cc871805f1315318611582291f8e32646b68d890dbe318264cc02d045608a47e386db18c23fa46ac4c61805a447445287bd1787022402f8cb0977f2e4c02a8cb9000e1ce42c0855309c6329420f841508360ca45db8a27131a1bdc7cf90691d6217b41e583df14692ede092812b178d2e6632986490ac122c603588d6877b02b409187c680ab3294114822b00aa22c45c28ba31f8e0ef45cb48b1994a22c45ef8b990e012e7e2a88d58973304ac016889f114a3ecc3de91fd0012022466a81f300ba34dc1508cee91633294114822504563f1c4588bd30d7a00c4380889f114a3ecc3de826d072a0dbc0ef81e903de2f345e48b8d80a24152458c3bd025608ac1148fc7229e00b41148227001202240ef81f303d201746698c711162333a1cad31107290ef68d791fc872b0234004813117c9015602a8ca48337017c2524055a29e066c5db915700661aec23e884b090a420c2d08ca9072a04ac004808903be015402e82251a1642dc6214055872a04ac044805f001207a40ef82290456098415083bd18a2015463043bd844a089c1de4395844a2f245fb8395032e077c101808b00b62f321ded2bd032e0e5464c419b976e2e145cf819b0db21b6c36e86e117762f0c5cc83bd1f3e48b4150830117122e5c09182d51fe1066e01c86bb0452089437f8851113e2e347c18fb3090a420c91e85a1177e2e5c1ca804f03352ede35d8229044a337c37f8851113e22947c18fb30f7a2edc5c28b8d007248f42429083172e16845df804f1a070e6c0cd4cdfa2aa1b8436f822904563e0c7d9884b0e0222943de8bb7170a2e9c5cc8b8d247a09845cb804f18c311dc0144bb7806607cc046800902624c445f24bb38e12400a5d7c25f04c20aca5cec6cd11712c6611482270bde075258ac6bb0d7a34540298cd0960f1b7437f4a218d9a13a445cc52d093522ce2649124910b07cc0454823845208ac85948018d421c8a3d5c82304d505a63df8008800f001c65240c7825e14545104007800e330205ec05b03c2021a003c0c7081a107c17d8007017a22cc3d5809f0c9e190402380430b9a194c2a2816905b2200428c8b151632221462c88b9098e31442a88c54910b169465c4801808e32b23d5c8b3018e001c05e8169175e1eac2a88ba71002146444286c304d63ecc44f8bb30dbe130437e4801817a001c063840d083e0bec0b488b30f5620042a88ba7175e0b6401588b9110a09ac3fd87c3158215545c44ac1815a048c06648b98ca6190423e84b50a8a2c52400c0c7000e02f40b487ab0ca61904400847d0a32151445c4801896222145d186c309ba2ecc4008ba69173031c00380bd081a107c17d81690f560b642aa8b890246054451047ab85b2103420f82fb0ca619042a18bab0a2e04bc3d548b3881a107c17d80c7000e02f45c98169008e32b43208653008e151416c8519113613bc2a88b15115732c425b8cbc91370264510812f196905a60158b85008e01145ef8b9d17a62fb4360888f0ffe3ecc7da889f22c62f942a88be1096e412a05ecbcf000e031c015840d083e0bec09580bd113605a42438555184d121e02f86b7098a1b7c8f0416980be11bc09582d9005602b445584871aca)) (q (ReplayFast.packedGroup 6 0x35f244dcd591aca13046b0481d91363602063cbcf045608a44a2802908ee001c02a80bb117232942068415018e1ce440e82a90546118c4c2890917320b5466e84b71381207620f8225082a0c944c4898d128e2604064899e818f2f3c1158229128a00a423b800700aa02ec45c8ca50ca6107c2068649082a0b2c17a82a3132e20746ac8cef0dbe01ac06388b919de15548da8c16932f11dc67f8d810dd601ac4cb8555236a309a4cbc4770ca6107c3248415018d207623b841f082a1ce41928989131a265c25b8cf318363624872881d12c125160038055017622e4652841f081a089420a825f04c20bd439c8325131226344c08995128a266c48480c917da2fcc25b84cd0f3e2f845f483cf17f522e6366804709d622e250ec8ab1959226e25a8da2818f0c944c4856a8177031c6cb80550176098451d80c71aba1aec5f286530c8214fc652841f0452103411582a905460bd450f8ea523763ecc44f889b005211dc6bc8a05896e1b7c88e489b9d4a34fc20682250836010c04c8c55073a226c1bd8abd01862872063c6530c82015405d8261147614fc652841f04521034112841b04562f3c09782a905460bd45dd84770052010c04c809f01360e7450580c7099224246268a0513e205b450e40c79aca337416a80c697772eec6b28cdd1b02145401c82d50d923f242598bc99efa120a5ddc6530c9219043278bbb1792445c89288530dbe1ec48fe8cd89793356466a86df177f46548fe4bbb897a13246ac4bb7805211dc2b14ba388ee158250fcbe505aa3a92484cbb717bd23fe0b892e281770154652841f081a1054115822712120bd405d8a1f11fe0c9408e811f130e286e5e48bce930f286c4c048ff8176261c47f4b998ca61924320864f17c20b5466c4a1f8176261c65288ff19420c2466148ff8abe32c205dc909196a329447f80bb0f920b544be91fd0ff62084097833492fb309c1838cfe8f93333c1838c0a817732d465288ff025e105420f8323081a242417a8225143e25f44a282d50176333c605806302021f244058b97999e439466e4a1f996a329447f812f082a107c1918987081a242417a8055045208ac51d8a1f172e00a450d82d519aa132466e4a1b8132286a51dc229045611d40238028943f32d465288ff025e107c4c3840d12120bd402a865304520894320822b0a7e2e5c50f802891ff261c65a8055194a08a41158be117aa2f1c23b88ff0052011c5ef8a3b22462fb247fccb5082a107c1918ca517aa2f1c094830702aa23fa51dcbdf09922fb24c3c6530c9212842b18ba30942103420f890905ea32d402a8ca5000e194c3208bbb17322efc29f8987097a12cc6b24987825e08944c38a1f813e0264505ca3b1416032450f4987845208ac4c38028977f08a4115804700522efc4c3c9870456089c05287350239261e4c38bc985aa327a5dfc40d083612c425e84bb252233746d185bd0b7e0b546dc8c5d074a0e0c4c14bbb97aa2f4c5f684bd174f457c9114ba3996a11d45d18bdf17aa12cc375915917d92e8e5d3841f0ca6190423a853f196a015420a928517452ede16a8cd4974711d41158227023a32b428a84b317452e9e32984a12011242665a822b04523f1c32986410a7e097c02a804500522e5c6528bcf045608a412f804500523f1c656812f0a2a12cc4848ba3814a276a5cbc47719612e2612f804500512e1620f84150456089c08e855f06492c863c083ca95ff31640f98c48942702247ff9084940f017486c9084933b154c6134999845208940278391041e064a02ac05519790e56274839492ff00b40198bde8dc71b8c7f4485f80c6217a4bdcf87019923ee018802d17a5066e25c819a8f4f013c97e419b8aa23602065c5d50335015600380cb0e7201520d0c551034213442628b9e83432e9c25b8ba280ab001c065870900aa329420f8229081a08ac40686cd1f8e0bd40d08b85172e2eac16a803723fa12f43fd8ba70f86157c5c48ac10a0e1c8a0d0c40d083e08ac1148055101a3f1c17a80cb0962329411384d909ae13145df8d9317ca38dc7528d7904b20b548fe855f22361fdc3ff8153183e17bc3de88fb142602b402c8c87034248e2065c055045208ac06587a71f8e203640684d109ae3572406cbab09922e8a3d3c0cb00aa329411582270f4e2e145dd8b9717560b548fe812f0ff620844b0833117120c040ac811c8f4f08a411584d909a2135c2628bbf1aba364c5f28e371b3a3a946bc847505aa47f43fd87ff10421ef4198830919ee09848f38029190e014405e8c54819701542588ca5000e107c206880d05ea32e426c84d1098a032c5f48bd317be2f8401886cd0a5a491c24b8553179216f45db8bc717ee016490681df03c2337a065ca291986154c4bd80cb19b61e9c611497b99aa1e9c60b40cb8aa6103420d86cd144214b402884970b7a0e940658c4117fe1e9e16a91fd115a2582065c41f082a154c194812b005a089406582d5181602b402c830b103e032459087a702da326240fc581140d1e9e064816b133226743d340cb825600b440f87c11f6647f460580ad00b20c2c065897b12fe2bfc0b587a6903f04ac01687b9103e02f44b083311806479c4c64a298ca61924320864f19b228a46c44cb9901a32945c28bbb172e28a636d86bd232247f2406c055194a107c114841504563f1c4068b851776) (q (ReplayFast.packedGroup 6 0x227c4528f830f7a1214044808d0b42015c02d81df1906074c1dd8d3b03da425c6284a29998208a41158d5908ea0134014889300ae47d2509c101044a08ac44a80f101ee050c3e3c2f31d49040629985391ab9000e1308cc1045208ac000802b000600cc018802f128a224c3e3889500ee00a423a8adb189a0bcc97e81011ae1224e32982250c921904327822b19b2224c6ac4945844a08ac6b6889319c12256112822b182e224c60547c581fe3304112822b173a0ef60158894852f03fc660822504560a5c37083bd1a321f147f48895806600c468a8cd1112714e417980f6877b0ef414b47c580563fa21deccc30dc201747f6429781fe02046608cf31a0e017c6308ccf0d9e0bcc02582b905020e4c68581018d7240ca07fccc1000e0154007805701fe040403b8075052e1f1444983bd17aa33cc6398d07005a1b7c8e7808919ee1edc3de8fcb114a439c4cc8a2119f50ef6003810100ee0a5c66080ff0f8a224c03a805700aa1b8444a802d17b22f845e683bd17e622c480086b917b61e1c5fb48958dc2001c02b805501121edc7a8911f112a0c247f48d18912b1b8402a8fe91b11224e003805700aa34945f68cff1b6a00b450947c5800e003c4a287c517ca36023e2c4c517310ef65f68bcd17aa2fec2628894852f0a5c0168bce852f0154003805701fe040403b8cc10e720a5c0078a2917ca42a467f42979b022f846bc802d09ae47e2080c0ff000e015c02a8cc10ca6192414b83bd1b02346460d8be1015a2e6487787b70f8a040418588931b112e6626b8d79096213446118d58877b001c02b8055077a131436f91f30dbe13145e3900d18b128a636f84c500aa3fa247dc6bb09050ef66608d25184e2fb4003800f17ca0ef46da80ff0ca61924449c7390ac50a5e07f800700ae015466088fb128a02243dc8fb3052e360468c8b99111e335a14bc05511f6330407f89452642001c04082b5052e01ec02a805711f6330407f894501121edc7e587b91f6600746928cdd17da309c647923d24620ef44498d650d8e36d46de91511b712516003800f128a28a42628be597ca12fc6cb4a299b022f8426b8d790e7228a25f2c4c5098612e46d18a211ac92e764a28d191a4a34b436d8fe881ff001c040807f01fe0ad250fc4dd1739225e69284d11a2903fe003807900fe01f402b80550102330415c80ff0aa225fc44b8d2d1a2a339c6088d2517b213448e14897912e287c6178c27181a450c60b4a1f98b21edc3de8f51114a266445e91d71b69266667f8d0721c633ba4bfc4dd1845225e66084b1184625fc44b8a1f09a224246778c7f133222f4626880b0f7a02f250fc89712fe2fb46478cff12fa359405684cf1865225e61384d1182d03fe040800700fe0ae403c807d00ae003c02a8897143e03fc61384d7183d03fe25880811982322c26b880d09b2321c5f28cf72522364c01680ad060e16fc07f8c550f6e02f2645cbed191e33fc4be8d97005a02b426a8c3381fe368c3db8999017a317250fc07900fa01fc02b8c3317da323c6138cff12fa287a619c0790ca619242b3801d19821c24367801f0dde1acc03c807d00fe015c6458c0d18062f1c370802d01121edc3de8f51114a41d437e8c370d721d3c6194c8b80fe31643db8f5121ca328262cd0ef179d225e003807900fe01f400e8cc119ce30446928bd918ee3474370802d09ae47148778d2d0f721edc3de87090dde3e0c7a888a5222e41d468a8d33112e452c6974c238a5a3eda5f4ccf7060e307a42dc6cd08ea336c26c82610ca608a432486410c9e08ac02889970052336403d86df18e207a42ec90e710b63ea47e19291093e14b427a48f580a223d23d6c7ad21a12f7e0e1821697a714cc80a4bc9827e05140034bbb80da45aa5c4c8530f7e0232560c5c91a052af60f78f5a943f00b487780ad01fe1eda50dc7f91ddd0e563688394933f01342979014933712e42514997845208ac130807f00512626364803f1fea3f224c3c1e70119261602e80888d271b9445941a9845208ac5c440ff84b61f147a88289050a03fc34981a90019260626b86e123e9251e335824a928720344a18d5c928b34942628d189213134426c8d6091fb135c35e91e291f3182c0d28c8a91eb08a41129092915b47f445683309137436c84447c3897e473a063c309219e421205dc6b92069027e0f485d9247d01560038ca5179e048c0958c0700da2e4a003c007194a015405d88b9018e12c4272809f0f860a8c5e78cad197a32c465081230d7622c4603855519851f0e04f80bb018e12c46528bcf1212048c2aa8c06813f015406380a5013e329420f8229081a08ac3e1802904be0bd450d88f88f8702ec02a80c7000e22e405284b1194a107c206822511ea2f3c3e182f5128a032447e47c3881a10541578461120d031e00387c30e42031a3e1c00700aa02ec45c8229082a08ac3e1825f0d9e0114140802908ee3d0450e89c08f87001c02a80bb117232b465280550176001c45c80c7179e251c2838039193e0b5491e87fb0f862b0444d49478a0e251664f8cad115700fc3648bc92479226e60385531155031e00380550176031c0228ca50e72226c484ccbd179e327c8f68cc2913702ec0038739081a01540638045083e0bd445c8ca5082a28742a98fa1179e327c6618c0705aa048c1858986903b226c40e84b7099a) (ReplayFast.packedGroup 6 0x22f4179811f143e33540448cef061a305a3d8c0c7000603fc6608225045611f43e287b1001e015c03c88bd0a6615445e980f7023e0b2c1798089131233443e48894917b347445e8cf68f631f1406380030f6225162a88cf700ba262c2a8855f117b307c092931f11791ec63e286bb08fa031c001847701fe02043d88ce71a3a01744a2804b056925166608533045208941158bd3005203dc08f825f0596262466847b190ae26343d88059112a250e0928088912b1edc3de8f51114a447c4cc47b1981a1ec442dc05d11ad215e04080fb170a1ec408f81430db633dc02e89428f8b031c001847701fe265c024885b194a04943e28c550aa62ffa3e2c945023e11dc4cb804b0dee01fc35d8cc1044a04943d888570db6227c45291211f063ecc3de85a5112a2c5404580f50f8a0b2c2a9888f1d4925162af85511a3a049460f485b81fe000c23b89970096012435d80c7128a216c62a90e30aa2319242dc00308ee265c07f804900961aec4a280c701023304112885b0f721edc7c18fb31ea21f4c58a8485109626042af85511d4a223c16592089317154468e498180fe11dc4cb804b0d7622540248081083e089420a898106523e3415d83e50776262c6688d1d1a4209b4271817314a9262e37b87c500fe11f48718b7b1b3a325427185d520d1260607d885690b711dc4cb804900961aec4a286f70112023402c81ef0f8a157c42bd0e30f611f1602c898b183d1ec632986490c82193c6158fba818f000c07f80c710ae0134024804b10b61ec43e2855f11261aec3808945801e089c44f88a51f063ecc3de84850112023402d81df112a30ec5f88b1915fd225644a8b009127089c66a8c4d0d7a35b436d86fd113e22947d987bd1dde023405e8d3703be2fc463f47c5809a1ec4025804908ee33044498cd5189a305c35e805901121ee43de8fb3114a09b437e83830dba1b6c6b88d750f8a35b2449c04d0f62012c024856d08ee02046608225128a3e3c283815701ea0b2c4c087b90f7a3ecc452888f21c6447462086dd0d8a224a4c0c08900b2301a4a2c22710a63e0c3df889f0112023488e805900b6077c36e8c03186e0f14832489582e209b2449cce119ca338c3e2c7090e9e1b2c80147b19982089408f8131024e3454608855f1a5a1b6c88e889f1f063ecc3e287b101e9216e42b800f0006216c08f8131024e2e14608485b81fe215c024800f018e000c42d8089011a017402d81df188631cc58c81ef19f5216e07f8857009601240268015018e000c3de88a510b6224c02e898091271ef445287b91f0611dc6608cef1332310c38486ef0d8a447468586dd0d96343c3a786b290b733548c18cce90af031c001847701fe3304114822b132e215c283853910b6224c4a280890f721edc7c18f510f8a3e3c66a8cef04be22f4014807911292516114822b00ae0174014825f199d224e0018477132e020413382b490b73304112822b023e04c407787b11efa1f1242bc00308ee265c07f80811982089411584a381ee0ef617982b4818f000c23b80ff01023304112822b000200ac0198031005e0ef44cb8131052e14e407b82cb05e6333c063894522a6157c44a429799aa313436782f305020e4415c400381fe02046608003052e128c0158033006200bc44988570ada216c29c8cac90b7089411580f705e6335462086cd215e127c2df84f490af020466082250456040450980f705e63a9466a8c410d9a127c51085c919b6216c6718b971fd6231a251ccc1044a08ac42b899f1452047c0788bd301de2c5416582f310a6128c7524a29933e215c9908a28962b141c47d810094533304112822b1af214cc5e9814301ee306c16582f300b2335c04487f9111d267e42b8131133e1ee45e1499f8262330432982250c921904327822b1f063ecc4cf8cad1f1e141c07b82cb05e6223c9908cd8933f04c42b680811982194c11286490c82193c11586cd0a7242bc24f80f709ea16f416582f3111e3364671805f0dbe1ae404490db237d215e660800f009a012c514899f0a0e037c42b8f8311f635640808cd515b704c46304a298096003c16580dd10ae3ecc4478c9e90af28a442b90ed196128a6115822700be017402c8cf318360c8408e499f809601240268225044e03d408f899f0f720224046805f00ba016c0ef8d5918a2335c6798c830d7646e45f88d3a933f2b6c7c186bb2642314466b91b90d8a212c69d8d8d0f1635f214bccc1044a08ac68c805f052e0ef404487b90f7a3e0c7d988a50f621f1407b8b1520951f1628385330a7234747c78d148f63330416582f3111e33421dec22504560ef214bc05f19820894115811f052e00ac01980f10a72345214bc11f19820894115829701e22f4c07785070a72347416582f31a2a3e3c668885309471ec44474297823e1b7c112804b19a2128c0268d15162a1b7c848400381fe3304001811f052e3464696805f0f8a194c3248bd30ac11f1658a9032894703d416584a2852f047c660822502620a5c02f86df0f8a36742998bd301ea00ac02582cb19c2128e4478fcd09451f1636f8cc1044a1f14080901501ea00ac026804b0596335435e919e8f8b1b7c02f903121c50a5e66082251b1235e42998bd3133e03d4015804b1ab20b2c66b90e31f72223a001c0ff04520894113829704c21f1400193211b121b6c51490e30d76))))) (q (q (q (ReplayFast.packedGroup 6 0x91a63fcc7f0749334645787fa974711e45d14cc3809a127a660c02103b132f607d819f049d32e6244853c996b02dc8844cb18322090a513c65f144d31963898c64995b0b148e64ca58cd2092a5ccc43b173132860d7866904913266325853c992b09dc15d4c8f867e1cbc3a14c8b851a0f22641c6b318e60a6c1e44c7f88320bf263bc62d0f291d7e3af869498e71dec3bf86b298cb03141714c5d84ee0aca62cc72d0e621aca628c36122e531363ae879c988310ec79a4c378af61d1a619c26f057530be21c833b04fa0b0417b4c2b894e17fa397c72f0e661aca613c049245d307e368920698371b848d44c1780a63a8a4c5c66f1315203626c880c836312f40d84c118dc24222442c05d11091eae01b87aa981b133483d4c0b897a40ca601c6df237d2ffe264912297f712dc8804bf78022413a583c6b9160d128e36384a29337017c4cd48ff885623fa5f9c59b25b12fc62c992d2817b00bc05e4bed88764a025f4c42924c50026016800897cb0d3c9354be1887249fa2a3c4d90a8d2f6e02e91de97b300fc8d04bd5807a468a5e9c04d21152f36031909e86bf09741af4bc983c641825e3c42d2619281e3378a06978719bc4c649098cb224225ddc03f23a92c6603e8b18976f133c85146c5807a1b125cfc20325792e7621792aa9733197c92f4b9780a245125c2c07d23cd2dee229906690f7089443d4b15886e08fa4dbc677136d215e36788568f931b443e4499788ee265a580c07f20d12bfe0299012947b114c9794a299f6e42bc17a4a279e6a09040578f96943b063c1214a1782de2856218823294270a3481e4a098ef61dfc9844a0789fa15d42b349b788b2046c12b499f8ede173a4cec2c1087a0bd407380d500520a3c1594995932a1acc3cb83651eb926661b18956932b0a443998f70839f073c89c498d8cb215d433e419d833a092209dc24b1bee04ea4c5c57d0ace18f433e49898cd2069412449818cee25f60858f4692df11549224957864a0ca40579272928b1dcc1dc490989fa15d42a148f995aa030c5b448cd80ee409a45ec051208a4a42454c6610481225e2188234912b15dc88448938862216e061823490af012c1798280904713f432a852b0acd207e01886bd1eb5207602e911e901b1aec7bb90a28fa73e0c7d988548f9301448b347c7807e1b2424246538cba13f4815422b80de057410081d8818f08a411580c689470e0c13643d18d9a255a10fc61d0f2506c6035903283531af482541a185560e820b5d103051104061d6828a812f01d40ee40558d76133446b400380062e4c02a809700da2f2204bccc10202015404b80910962128c00381b1215e32d465684c9098e368a04bc0550946330432982290c9208ac0488007036202945db8ca5180e10541309303132a0c1c65040559982128c02a816b000d015604b81011982107c32484150c9e0684003805500e601c4036806f064617ec0d483d11a4a346463b8d21043e176451e43d1820206840038055082a01c420f806d064606a403986490c9e01bc2fd8cc1044e25f410f83d10126285a1e8cc73060e300a10fc81d1172087c25e84d31af906a603986490c9e01bc2fd8227144e28ac50a809311f227ca0d0c4a302d6330207fc6c901fd04060d0810100e6139c23b84a3132e08ac11480290352001c66090af0362208c25785ef079e106c20a83d1197a128c3d88cad196a089c05084c912de26dc49687c5834631b23d8c0a904220aca14bc3cb1f1904060018b9302020a5c3d886530c921cd42b047b1844e194c324822b0ac62f2408e42979776040625182971982107c20a88b903620404003807100da0c8c3e287b119491f160368c068f6301c450e8ca1060e024451344a3801e010400340ff807e03fa186c06b11990a5e0018b9309de0a5c04b8006852f33043298649008205ac09f8562843f2fa468e41b182962f4a0d0c0031725066e01f86c91f9105ae112822b01de05a639080f08203047c5e9805481ff120c7be8fc881ef03dc4fa816f141103de0b9817113d9015e3fb87d30361000e0408cc1083e089420a80ff000612c4857889700ae131426b84d1101a24240808d5901ee003c0158049009606846268cd51ada154c19486bd182e0164092830b103e05a40438a070f721edc6778fb30fa61bdc8348f8d04da3ac42ea83a902d606c463f416983be07840b440f788ee3304112822b132e2f4c07b8cef02860b2c17986e1182e335445480311ea6223a02bc00301fe330425890af112e0204112822b1aca12e42658d811b2e11dc2998057132e128a02bc4cf1b46132c6cb84b91b0200cc258841f082a003c0248057033631746da8553184e0ca402c821f010e281c3db8cff0fa61bdc8348f8d1d6217541d490b5191d087e0ef81e11632323a063c25f009600a202bc131024a26746cb4003997a03fc0408cc1044a08ac0018477018e015c0158033006200bc4cb8101052e03dc18687c680af031c00180ff0f62015c4a284770942265c0268b9f1ab9015e07f8003018e1ec423b8057132e0134024804b1aba345444981250aa6305a02bc0ff0006031c3d88057198208a4115821f1f8e0c347528d9d1a3a33dc35e885a843f33bc42b805d1a2a305c092821f01110c3636691dc843f34544c6889480af330408080b7043e0894115800f00ae01fc03c80f7202a) (ReplayFast.packedGroup 6 0x1594281927a9b8b15dc82b425d88ae0f2209cc1391f6a4ab44e989d704ba41843ed811f20aa19dc6e25061887606341d1804b0475415633b89d313ae2e6421d8bed073e0e84027817d1a663d1c12884570f1e1e542f8907d0c5e40f400c857b110e415c66f503d80fa07627dad05504ba1f6c9568d8d02722c4c3ae82bf206a10ec4eb89d316e6198443d8f3502fa40f266bc4571f6904e69568af70fb64ab482a844b04ba2c4c07e843b19ae04e405b80c5048219845b94139857e36343f687f110221f3440d8139063215b439287410e1e10bc1714405880a335a82ad2ad165d36366c68b2e880b1fcc202504f8e4a1d1a7fac42f05c6204c46d879c9fe30acc15d80711f3d212615f90348c6b0b8c90a88150c6a147e424851e9b1b0cbc5894d199a320b8a12ed2ad04ba2b626bac277073d1ca60c38d8c8e4f15dc8d3425d84421c9c3ed836f255a2cbc589843101820cbc15f92e91aea1ca47f8840704ba03ec07e907115ed35d621687df101e08bc6ba82de9fe310b41cf83a104ce059c7f84f458c2a3d127f8cff1045d35d60b38d749133112466b472986b20d8441e844316b51c9e82792ad15b10d767fa8aa884bb112c15f832f0fbe1f9440b883d0f9a204c18c831704ba04cc17182df0e521c9c02e86c3006209b43fb8f5121e60d744ea8898a09f4ab43ed8b2f162610bc974832f057e03043f2881305c61c3c3ae8b13165e0cbc15f903516e6274c4eb876d0ed23164826c5770e8140f6699903ca083197429e503d8cee4bac3b6876918b140d62178b9d209a31927f9c6771dcd3fc668c82de9fdb1fa48e94fbb8af613d27bec2bf0fcd3d963ef844b0fd6335a0eec21d0426187c0ee419d8b2219a40ce4d2f9e6e04f20ffd24903fd06e60dc9126980f05bc1194be182de4b8213dc43904f63fc24cecfed0f1d1f6e1f987db180e114422a8b5b08b22bdc4e989d70826104421c826f066e2f841ce82f50eba02dc6978aa91d5e1fb43e7889715b205f44ce4d6d81aa02d2603c3f306923df421c87db082209bc1ce84131eca012417b8be10eba33fc60389d313ae35b456c817d01aa00a403b8ff29efb10e43ed841104de0e742098f6500920bdc5f0875d19fe301c4e989d708b60a4c6b68ad902fa3eea697c26f0872060c6978ad90fd210c446f879d0e1e3df2813c1a51bad3fce03d91269efb0d2417b4ec39a66449a67fc34919fd34be0b38183142a2b6267fc3f31a5d301e1f7834508d126562cc87790ed233fa386d2a10e1a1aca3edcc071d861f6c4e989d713293b0e19b8c06932b0b0421c826f05ee1c3c00189949d5b187c2ff4ea5896e381a3edc3ef0fb6301e1f98c0682d305a417a4e4f8bc601d47a34e3f88720634073823a99bb3ab472483151d853366699824e985f106417a4c07869210e466c8d2f0526118459789d313ae047c71f8af719ba03f46038c2e9c7f10e423089d313ae089c6174cd984de0aec21c846116b609bc6978b2f13a6275c08f80711c9e2aa466c8af719ba03f40d18e3f1d4a074a66cd18d1efa09bc21c8ea51fe619d466c8f469efb09bc21c804300823df266cd30120223362727cd2f00e23f347c6843908c22d6c597811f0136029c5b7902715ee337407e8e4f1cb2395472583b1098238fc1048e52a0670104054502793a6275c0d94ce78ce6339a809c0110239403644b8f37026507d621881f504650e2e1c58424a013067c0d782190c3e2de2802c56f16dd35b6218870f0e421e746b68b72836719dc2f181b31e8d400630f821a9feb02145b74ff380de07627f8c04105e93fb63b987a08fb321dc3ec4fbb81aa00a2617c36117c210e46ae87691f752656617871913293fae15d82b31f9b01c48134fc380e245e27ddcd610d6631cc14a83c89f6b072c9474f898c1a07fa617c71f185d3e1e07382f49ebf18247af4f7d9eca10641ce4cb18cbe32c2757c66b1d5d3d7686985fa9ea740143b24ea586c605741ce4ea381f60a0c1934e3790261fc26acc8150ade35626e2c41106c637066998f469b7b15ec27b4db98c3e06f410b4db58ce62c026d8c70f191d36a63b987250f41368e1a482f8836706cc6994d9d8eda09dc1d14d9b8e420be26cbc2c90e19339e67385fa9b2709d41ce4d8d84ea0e8a6c4c72105ed32d639085770cba32d26c2c06d00ea08526c0c275057535f63b48bec8a4315bc23f85209333104420c89989af31cd42bb87469ae319dc39a8d709aeb099c1d14d7182364baa67dc26519f526de0de89b69adb237479d885a9ad3060c94b4d658f02187c3c94d618f320b142124d5d887209f43b6839e9ab311fc42485209a9b19cc9754cd78cd6335a69fc1b9222933ce0768cf29a7706cc9414d33822e4102697c26f056534b630b859320b50ed6201830f076934a6224824a9a4b04648744d21862e100c1dc4d03822a340a68ec18d25dd329607e84491949346640987e49a2b40b400790289a1f05f40c680289a1712242a04d078b524482615c61d1855338e13783a2883f1064205841f19c5340e087802899ff0d943ad47ad8f5a1b12386c5030e1933ee1b1802899ef1fb46778ad899e719841214cef8f9e4ba2673c64b0ac1339602684f699bf3cd466f824099c73d9c8b6842499c3012c8214cdf809203ca66ec0b3205a3d9266dc12d1c3d33660578f6499af03f41254cd5835e)) (q (ReplayFast.packedGroup 6 0x10ec6584f2389a23c8a687cd0f1e693c7e78f8f2709723cb2930c26305ed497e25b8e089e3f13142688f1ea4b343543c852539f1a0ae22a0d1e50a81492602f8bfaa117422c81443a39f6e125c72286d10745336e75e874498ff014c63f412f825e336a354c69b0d51491e81285f8a1f3097c87c40df81be00a2400c697100149163ed8125025237b2008c011001e0472794cf291e5e131470650c1a182158275ec6cd092d330e3668cc29c9304940918dce8fb739243ed8ebc830f019c0804179830e05e46994c7f887201340288c7e825f04bc713812b1bd904be09781311b9d336e75e8cdb1bc948fe25786a30b3d48c62c9902b0a9217ea759c30b060e3aca454c0e3115148be325856a998300646604635857e18d2911cd932427429c650520d82164bd24ccc76713313f5e27e80e50af23f5a904c457130125f633b845312f9481e14a82b897e3197c5f847f981161fe47e451f98cbe09022b9c4fd0ae614f28fbc6b3002e0a02809c06d202602a28fac6cf0501025e8f580969b3b0fcc6ce4f8784e23e1a1e0c0e7030208ea0b0c3c102c147ce70f8de5024239228f5c021003604723abc55f0aaa13c20b0c16106db1d5c1b64bed888a2fb28f3c119064d478e2149252957708841118abaa3bf1b2c3b851cf8cc206048e75081836a42020c5c76f0315475e0e0806d043533ce21e8cf2943b197c21e80e71439427e223909e827703f409d510d82da44328eac67520fd474e3c081d4a39f03a411e4a1386ce284a8e6d26122f547162cc8654a3871de42cc85f8a37f1de43be92a0a373197c81551b587da40ca8d7c6150ee106e669981b9005146a62cd8165083a19527eec6f31fb9469e2b7813ca34705c497051a1857e109c3d1519f810a04d28cac4ef217d45ee215879ca2f31a5c3678ff094270f9c50951738fda20a41c4516d802200840cc516b81ce090a170c8110f460ddc17051678ea21dc2232c43708a60fe4232515984e60be28a9c273056541561fe82b8964310a45908d928807008c00e811c862f100c1ac9055062d0ede1ea83b6a2a3110c92c51458092064a3acc7590b360db28a1c369079144e639a8742a26b1d8c3ce45b78c7216da897c337051a11547b8512589ca02a2891c447213e1dd40d3901c901b1b6c406436b8f2e0dac212511f8042004c078509f8cce427a626c70f18990d161f38435068a4b0288ac7490aaa1d0a886c17115d14406138809b057543a62bb917c964305cc59050d984e203ac17c5019868a114c21a9018a1a30d9c1e550cf82e63862830c2b320c20ae2866c44f2531432e387874086eb10241e542df86ea0b7a85bd0b712dd42e619f901ea16f106450950b586a60f7c23441f983f21f8a859c049221942061b38a12a0c3011496e437188060dc416f500987f24ab23f3c2210fce4ba27c9c3690bd31d9c2f441f582da07d2685c5831a153dee169864b1d753d760e1867321013cfe39087269b631dac3ca4d93885205cc1194cf78086064a650c44519410e163f1882b07093176021801b03252fb60d78669076e4a241244b219ef60e224ccc76b0d65251e2188fed112d1f6e0938de4874b05bc6ea41a183420e92394c3a1009e0e7a1f6c019001e03ca1aec66b089a0922167c44d128d04e609c8255059d0cf631684f6859f0b3c1ee835d067a0b3c57b813908aa0d8414683c9067e0fb4112843b212e274c4eb8c5d18e50fb63ed813908aa2c4c1b08aa90cd6113456c92e90fbe1fac4c4824916f2067c590435d867a0b3c57b89d313ae04e422a836106ba2b64112843b17da425c641435d889a19ac3ed8b1302720d8497487df0fd609240cf8a12867b0b3c09c833d1e7d0b3e1f983ed15ee0fb45ad87db059e0fb43948b13085e2aa44e989d70346111409c833f0cd63abc3f687ef0fe6235404188eb1b621e3c3ca87730c0a1e8439287471332059c1ae81f69333418421d823b13320e821aec57b06b91ca65ad8b13155233dc75743ed827210cc96442cf8fb60fb47ae8af716b6111409c811f1b260cfc1b28411030619ac6ce89d313ae1f6c58992c302720b3c39787291331364e0c18d9d1626462c5b9871315ee2d6c222842f13a6275c961843b17da0e746c9875d0ed203cc3ce80190042234c0ee87eb055a1cbc8044f5d87da10ec7b5813887db04e43ed811f07da2c4c4eb89d316b62bdc56c84450cd64ba43ef87eb128e092407d819f035e2de430f86730436085c0c38179012600a41638f5c87db3e4c09c833d07d93e4e09c87db023e104c22084511626275c4e98b5b15ee2b6433592e90fbe1fac4a3824901f6067c0d78b790c3e19cc10d8217030e05e404980291ebb4b1407a8e358e6a4baa68ec4a712af19cc7ae46138d961c8a1c6c6130b260b4e2448f92859f0d8c1b2841906b209941c6875d044610bc4eb876d0e5e0ca407d824b0fda23543d18b9d0f3a2dcc16882d3059e34744ab8e34a01319ac5ad8947049203ec80482a3064d42b61318261064942466929090a14b140c81550a385220c9a84fc7750f41320e1b0876d0ed2320a84bc7992149424e0e581c5005136c63ae876d0ed236c43ce5091864e4bec14c8028a117012402583a282730fcc09c4d1d8cc210ec68e507b8b3619526c9c43b031a364a6e0c6771ec23702834c317033e415614183c683f3020c0fc4fb58ace) (ReplayFast.packedGroup 6 0x3d1a5f2c4b1008a1084207841d0daa126c83c83a117ca0a02602d313144a32cc58fc4c1097a33f46a28daf262201ac04783358d6e229a142c285144a0cd435f4a25944a12dc2608d62944b35fc2668d5a866b12c40228421081e18fc3268697066a35fc26684d30efe356c6bd822b23ca22e446485cf05f61dbc1404335898232ea142c4b1008a108420b8fb1066a346c67a8a250dda0c946c583091a7a103c20b841d0f0a1dfc2318d8f0456314c1d08284944b047c35f8d5b099235ec0a390c518390cd698984b10f2e12dc25e83350d7e1e0c67883a90f0a411c24088a6866b1dfc34b80451f62047c210840f083a08ac3c283a105020b2c24083351a2e347c45c88c905f50cd698986fb1142208419a44818d6e1ae46b98da11172371a142c37f163d002e0058481050a360a240c00b26320a8c8ae8d00850b002c98c8f51055e35241518d01055a349c2408c910f2e2894614830700c62f34142808f0db20ea48b28dbe944b0a8c15682af0016349c23b93191ea2352468087990ca2108c323863f04be157c6db85530dca0c241438a25075e3f746df4a258d9e1d12240c06711220eb48428d83050a4c5c6db400ba6323f2c7a882af055a0a8c20b841d00161c0444f8f83144a0f1c67486e121ca30b42408067236e421460a8d4f1a8a439c2af8d3c89031e5c323864d18fa30146468f79193a120464285fb00d61e0c84286ed192d12063cc86510846191c31f825f08ee1bcc7ee86bf0d9e1b4c6408c93193612042a98c889ef332341d790991fdd30b687286e1185a31f46028f79193a0ebc8238fef850e3214184855f192d3de61e7900b190930b637091b720ea355c1e7900b1a7928961518701113e3e0c51286d90dc230b49894a2585460ab4157931900163d443cb8a2519d2439487983a91ef23fbc98dc6f322cb17dc3c14fef9f963d4484290f307521e5c7f787830dda402c6c54fef8baa12946594f79a6323d4484282af1ef230546a7855f22ba34f27bcd3191ea242147e5808f1872372c2af900b1b2133a61518ca2985b107420b82a3055e30b41e48477008a1e643cb863f0c9a097c35f86b319e21b4c13b8d0d0d8a3114115820102ba17bc8b24c2d88ee1e6432884230c8e18fc12f86f3079e43547ee86bf19fa139436786d319e233e468284811a19289615182ad055e4c640058701113e3e0c7a887990ca21e5c21186470c7e097c0008a25185a11dc37983cf0bee43547ee86bf0f061b4c1d48ce919fa33c48418d0c99d34394143830919d2309460c9083186933a63ab8cc4985b0a8c6164a2585462894616ccb300d6328a609cd3d00d633b2512c2a3055e28946518cab075e3332512c477083a105c15182af07920ab498c800b1ea21e64210879704be304c1918a2519d243941848c310dde1afc3598c190d9e15447bc8c2d0a263082674c4770f321e5c12f8c0f0616342437786bf0d6633c436785511ef234142898cf8944b0a1c5928c0f09ca029467c81291449304e15193191ea2304c1438ca298270a8c65182a3055a0abc98c800b0612107420b83c921d2193460984e120be157c1158dab1ade21446334c1385460abc180841d082e0f248748477008a1e643cb825f0f221b4c359847709563fbc05081b3012d002e7a88417083a33a468986e1218631e4380889f1f064c6c1e48d35075e023c82380631a36304c00590e989ce17bc1048fee80170114691800b1a2e1b5427086010abe126c7ea90e90501002e000804510a2002c8418c470b4234c41cd8201205d4c6e7a88d130e02227c7c190c318f23f2c3cc86510846191c31f825f2636348c8058d1b08ee1bcc86a8fdd0d7e139436786d31a2e347c69584811a614c6e7e583cf2016346a98cc89d0e0232fa35fc7990f2e097c23a86d50d65120635f85a30a26120298bc3070abe30a298ad0892296371a989c6df0dc233d2988cda711723652604cca3194e4394604530f99fa348c8728c24a61b360c6b384b9176935ce35d86b91ae54c2e16b8fc8a607018c183816a8f5b0dfc3d652fd8e0a0b7438a416b8dc205aa815cb010a9240aa0fcc16f03f2301a977c65920b11a1e21a86869f7b19c422985e282eb13f47de403d83c6056c01e81748ff30b5c3fc52e3883610541e351698d221d9245dc30b0dca0a2445d9168a1bf00b486f52d980620222969c05b0115401e3759006a3f310dc8fc52c98c8619f2939c43324e6118a960c65d0b95423632c908d0cf9429e50a90a7049142065f490a7131108ce214823298ef0ff463b4bf7844a2fda66ac44519a9365e1f290809a7705ec69d44a38076128a39bc7371b2d200e035880291db111c476517780ea45da345c6db0d151f5e03587d686d708a41b552bd8216055a955c5ef2489430633990c09c07380c2648e14a53310b411a52978de61e0a947c6d1093d4a262de83a09bcb37942688eb8a50b059c1094d2981fa34a22b3c6470ca2159a940c6730bf5497e58082b6a45f190c917524580fa12ba8f9c019001e03ba728c6f70d6539268f98e491ba204ac70b4cc3809a126a63fc53919851f6e3ed92451ba204c4728427d8eda09f2386cc7f093109f613e86d6858b1acc162870c9e3f3c7c701925f1c2949fe34b84aea4f714142b152738822101c1cf40218042004c079526b82be0652930c25f24c1498e0f9923a9963))) (q (q (ReplayFast.packedGroup 6 0x1adc37e878f114a1e9c3de8c45005e022a192c6dd00ba403c7b48f510962135c26c84d1098a227414286fb0d6a0c941b7883703ce325c39e8c88864b1e643cb825f064a2bfc8fb86ef1add0c963b986470c9a180c6ad91e50b4216fc2de8760850b35fc6b18dab0dde1afa080c00b176a2e6c5c890751ea22274404888d00ce0ebc370800b1ed21bec258868d0d761ae43bb8ba51782176c8f285bd176100ae19a841d082e0f1c0058797005604045da8b9b17222f1437090c30de63d4435f8783113a2e942f68eed1761040623b87990ca21e5c21186470c7e097c0808d0118ea344402d81e70de63f7435f87830da633c42f68d0d045633f414287b88203017408086d90de636fc64e90c303ce202c7a887bd113a08ac6bb8481096213648f28daf0b7e16f4462422b89a247c2080c05d08ee1e643cb825f0d7e1acc35a86d304560c9408087830bda0f5a080c10119390f5e370805d02021bfc6408c9b191a0a1444f432584561e5c6488dbf1ace36ec0f387830066022c2f687b91b4a0a167c18bb684571e5c1158dbf1ace1e0c26785ed1b4908ae3cb84d909a235dc6b185ed0f0500ae20e8417078e002c3cb802b0d7e159c1928285261a08ac3c193130baa0f5c26284d11ab50f5e00583d71751159e6ec883b0ace2ed45cd914d1749159e41d87d50acd20ee3cb8c91193a321464093130f061754252908714091f561d681e70faa22448618d828fab1e5c404880b0faa1ef483b808b0baa00cc3c18d768acf340463a8cf519e2079c35d921e8057002c6ec83350db200ac6808b9b18ea33d468884c50dda34242b387b70f7a3f2c45290e7229633f43c28d0c8acf079c262800901162f5c019802f05d633c462287a71a1a1ae48a58c0b113a33e47e5921d21ce33f2015c6d90016376419a802b0dda36fc5e28c9d1b22131486181e710163d443de889d09030024045914b17fa00bc6e682eb0f4e31aa015c00b1bb20cd437c802b075a2e446488c85098a441c24043d78962002c5da8b91096e3d5c5d28b8f0b7e4792015c6d921e63d4444e802b0016360c6c58fab17523f9426884d91af6356c6bf805314421e146c3837f8f36363a015c6d921e63d4444e880b0f7a202441d8697001612041a4802b07ae2ed450284c1097a1bec5d2837f175a1adc0298a2117710f5e00581e7098a0f5c986836f15fd00ae0058701176a079c1eb808b06de00ac14044819722324464b84c51f550dfe6d284c517610cd600582b8864b2f146c884b91aed0a165cd8cf5097233c2115c22b176235fc25c8d62845708ac5d284c31ab508ae25a84cf1751002e3cc86510846191c31f825f05460ab4157800b197e08ac2b38285064a11dc3798fdd0d7e1b3c1bf85510aa60cd460a8d1319da351469c806318350dfe6048d630992365219ac33519fa348c6468dab1b4e1b84861830920d50cd626684d3190233c468b8d6b1ade357c03387050aa622ec60c4325850a107420b83c70962011421087970c8e193498985fb144a1e0c36a849b0dda0c941bf83351a3633d46428d8b1afe0eb418484d31af6161c5944335898212f467e9311066a2c7a1bfcd45098234f2142c4b1079e0a1435f91e520f216fc1bf8d3d19ea2f94642437f879e0a142df9079097a1204207841d07421bb498984170c4e118c37d889d1ea20dfc6898ced1a9e304c842437f963e31d46228d0d03c60dfc5494b1f80d6224463c9085192d0a169898285096e32046788d3921863d4444e87850faf35cc37d4285a6260a122b3c22b197e002c25882af0546159c9898b1f0fae2cf4142cd3d19ea32146ad828521852cf625b8cae8faf191c3268603008a103c20e86d523ca126c83c85a10b7e0e841408cf30fae355c6888c9d118b31ac5e48dcc8faf103c20e83a12626105c1e3876119da31f469e8c4b1aa60ecc2ee815b0fae2cf40b68ad08ec34c4c3b08c7519ea311468683b10bba0dfc59e4761875e1d8464d8c3d190a1ae41bf874b118a411a3b0d0c3101222343b085dd17cb363c5e48c528ec30ebc7ab8b3d0eee1d846344b1fa62612c45128b1f1afe479469e8cf5190a36442ed8f572252314a2b3c2a3055e08ac00584b1055a191c32680730ace17f488d8be4981313342698d5e97cb108420b83250c8e19342fe841d078e32ec6538cab199a31bc6518cc5075e176c1848b268acf08ac65f800b055e0a8c2b38be4972f1b545cb4be5996e32ac6668c6f1946132436e90c3195e3d4483c889d21f6331a2b3c07308ee08ac65f800b09620ab415180450842194420e864d04be160485f81650052154c05a921d199a302465786dd050b3d4435d91188457002c25882af0546011420b841d00de08ac86a83c9050a08242f78fb121d2446c0eb8c2d0acd0a16142800b096208ac86a8477197e0abc15682a30f321e5c12f87910da61acc36c86ef17ca13346574be599fa348c6a28daf1b56358c1d783090d76229c143428588420ab411586bf0dde002c25880450daa126c30082af21aa103c5f288b911920bec1424be5a2fa0a167ea828084570ab415182af001632fc11582850d7e191c3268be5180b1df42fc4be58962011414291e51f6216fc5f24285995e12dc659422b8962011420b841d050a0f241158c0504123ec40eb8be5185a33a425e84c91ab533a66bd84b71abd30b63238417028e) (ReplayFast.packedGroup 6 0x1b843cb81a1113a3d4404790f3178a0ea498d41a18d76048637086fa817702ec080c4c50e02131402f9106817701ac00582b9195600ac12f810119e2017437080bb201e3d4444e8f6909ae357c858873f1ad502ee6ad87971aee02ec2fb86f321aa1ad43c184b107520a2a080c4d122ae00ac655810104ea134435d90ab0b4204843de88a50dfe485c3488d0d05da1eb46224121805632ac080827509a204840d0830d1a1a1b14622430d89a21aec3cb805d051608ac1d481ed06fe314c2f8929682431aec01984d1215616840158cab020209d412f804f02ba0bb402e8121051608ac1d481df033209dc65987990ca2108c323863f08ee40f47ee85ef1b5d0bb60ae804f0f32194421186470c7e097c67a8d0d1a2211dc5db90d51fba33f43168277033109d626886bb082e10743b986dd07921bfc44f889d1f063d448078cf51a1a01f45db86c519fa31142f7815d040a0762080c4d10d7600cc3cc87970da60bb436e86ff113e22744528f831ea21ef48558483201e1684283877104ea09bc1cd8723188a34140f68101011602345eb8059023e40a460742ed8da6134435d87990ca21e5c21186470c7e097c17684770d663f7436c86ff113e22947c187bd215606842d0839b0ee10bb626886bb006633d46c89217114a1ef409087851afd06866888c6b00ba07b411540bb8f32194421186470c7e35dc6ad84771fb901ae655800b0572068403580bb078600ac186815d098a0bb419a802d07ae1ae46d6914f11090f5e01684c5242e3d6c45281df03e61ef440190ef00ea30921e1c30d0b920f5a19ac00b05720cd435f86b70d722fe46e382eb0a72200219accab00160ae40d0806b01760c3417684c5206d0bb6262805f0d7e33f40f982ed005a2f5c1758aff0f4e343435c88c7113a22947e587bd07860234688811f0dda34244658c0b181e33e4297908a85db33f40f983351eb60bb435c87a71a190c36262805f061a33f4622914f21d50c361bf84c500be128435f800b061a13d484d84c5005e120462d8c57215e42646318c6b0d6e1bb40d88c66861b0dfc26286bf00a61294017848118b60534175852f213240a46358c010dda0c3463343d789421b54029800b093e47942c184f486ff07cc0f68c5a866b33f468281f30d6e3d6a05dc1a100d6131402f86d519561e5c05d83351a1a16f43b8839b06fe311219ac6bf0db240c48a540bb80d6068435f800b057200ac05d86ed0f0a103c20e833507ad129626290bc890300b40178bca866b131435f86d90daa014c0ae82050b7e127c8f284e9066a367c6d0830d0d72308403a8802866b13148ae889d229637243e18c1117f214e46e340bb834201ac262805f0d7e1b646558335090202ec6e644818daa1e5c2de8771073631ac1bfc02f03da41bc3804335898a423a035c1a100160ae46558b9b00d60cd41bf85bd23ca12c43c28f6917890dfe35f800b081e10745e086b906fe47942df83d686ff01ac25884e9119e2eb45e281b10dda2ef219ac00b0e062ec2192c0531581068600581a11752191c36a825f08ea18fc3cc865108463f743c787930b7a137c8f241a18d7e002c15c8335034233d46c3805d05da200439f85391af62f8c26b812d23fd068619a8cab00160ae436a84750f32194421186470c7e097c7ee87930c8e1b5412f84750c7e1e6432884231fba103c20e8b9709be47942de81a115fe0bb468283251df50cd6655800b057200ac207841d06fe0cd45cb84df23ca16f41ebc1a106922bfa19ac6bf0dde191c36a825f08ea18fc3cc865108463f7403e86b70db20f5c19a8ca287af1adc35f86d91a22372c6d7805d09b207cc844816b114a0c543de8c390a8e00240468c6b09022ff21bfc6b71956002c15c86bf0db200ac67a83351b221bb46c583d7113a22947a887bd17b6307403a837f1afe13640f98547001202346298be30903047c17580af182d0dfe3c2837e87af1afc36c90b0866b229c807432598c622dc6e3412189b2221204fc02d025a0222015c00b0f2e105c20e83c7066a00ac5d08ced1a9231f402e86e10242355c192809f1a72447445283d70f7a34f411586f303d21e0c2f68d4487af1b8402e889d114a3d447e587bd208e12940d3822a813f002c5d08d49064a01743cc86510846191c31f825f08ea1b547ee8d3d220e002c5d08d49064a1b841d78d53013e0bb48448d4a875f1b848a5409f8c8e097c23a863f0f32194421186d51fba34f43d38c4b005e027c3c28d44864b13442628d391a7a1bcc35f4121801600ac5d08ced00ba31f46a4840f083a41d44058f510f7a227409083250962136426884c51a8a34e469e8b9715fe4a248f24325960e354c3d38c4b005e476a090c335005635246768c7d20ea3d4444e86e105da42c46a54101805a1adc3d240878a32120a015c33500161e643cb825f00561dcc08083251a02324402e900f03ce201440587bd07ae359c23680330116021c98684cb08ee366441b836f0242120413983af0d651206374825b25ba0a046dd86b50d9e1d2c6d986950e0a15446db412180962fbc090855318510f5e680900f10161ef40f387730d7e0ebc57f836f106d0ebe680805d05d62fbc0168087024204b46148d990aa6155437c432580561e7c01586dd066a04043b9841d082e0f1c1a4832518ea342402d81e70e7a1cec67c8d0509ae)) (q (ReplayFast.packedGroup 6 0x2edc2838beb205230921bfcd311a3e3ac43808d23109a227a080c25f0056108c13b82790da61bdc05d808f00d60484150829f0c7e19340808d271a26347c2528eb10b960dfa080c25f0056108c13b827904e61b4c03f86f70176023c03581210542002c08083c5197e12941c9cc7d00b60e4c87185511a9d129638088a50f7a261c63743c59b323504644914f130d04060808d991b42129462b87011eea1b12080c63f0c9a3ac42e5837f006635246dd8da502022e24841437f80660dfc6a98d4522ae420a1bfc10105db453c046410183be40bc1bf40bb995e023e080802b04be0bb2035c121020200ac150829f04be01ac36984231a7a360c68d81310176356c04787008177097c015806b0da6108c08080bb1b0e360c0908799078a141c28a872305e62f8a1e2c6bb0066455c24140bb8056040412f806b0da6108c14f856d00161e6432887970c7e1c3c05d853d09e6356c28989db20061d1205dc12100560a7c080825f00d61b4c2118d1b0262360c1508d3d0d7e1b64844808f914a1ef44c3808d190a077c0f981ed1afe314c2de8fae80d7048401582a1053e002c12f806b011e120437b84230d7e1ad413c80bb078a1bf444f88a51f061ef41868d391a2e32040988986878b349c6b38c91026200cc289805b0e5502ee21186b500fe15b425284fb078a02ec6a48d391aa6341c62540bb8a3e04c405d85710ace144c3de90951acd02ee43988710f7e229404690890175147e68b8d351a62147c62345678ae2023428981ed189d147e3a587ac89f715b427d44a588ee057401484a509f713dc92c44a58c8e105c2f78205207604447a34481820232ca186c03322c5023e080802b04be023c176c6d5084632ca047c30d00d6048401582a1053e0bb4367827904ee352c6b58d2b1b8e4c54098889f114a3e0c3de84a50d8a261c04685a118c6023c64942ed861a01ac090810100561e6412f84231b1e356c8a580331166227c5f18f831f1e141c1768d8688471e643cb84771ca10c36080802b0f321e5c12f8d831b6611dc37b830c80d70484080802b05420a7c3cc879704be1b6435f848100d6360c6d98477061b1b3c359406b80560a7c150810102421b6435f800b04be1204186856d0f321e5c20784170dba108c09884fb0d9e1acc23b84f300d513ee6a58efb1b8e1c0444f88a51f061ef45db89871b4e0f146494423820200ac14f87990ca2108c323863f04be346c69a8d2b08ee1b3c7ee448189020c3669c8d671a2e356c36e81311aee1c0445287bd130e32042fb830c89031a2401985130906213c7c1886f113e1c0469383d7826215c2080c00b02022e521e2c5f1061904060808cbe872700cc44f88a51f061ef447d80890a0e047c095812517ba40a460a43358736215a186c7970dea0f143c14285809e47a212dd107118d00ae651802b0243002c5ca402b997e096c01584c500ba3f7a015c25b1ea222744028f83197e00ac19a8121061a11f41eb8d95050a135c7d5412182420c36186879707261b4c3b885a10902129635d84d1215512066b183d789b22342090c1210d6e1c0425884d91846369a19ac25b1ea2227440587bd197e1b8401582ab0f160f5c37d805d0d6e1ae419a8d311b1e371c26b90df09be42bc5fc43d780561e2c12d8f51113a32fc186c6e10fad0bb6179872284b7017465f802b0556096c26b84d909a2131418683f307ae345c1768d1e87af439484283d705da356c2a88d6e85db0bb457f43d79b3e35ec2af8c2085db014c210840f05d90cd635b86b91b8e36844bf8d8e861b348c842828484b732fc015825b061a1204468430d80660cd212dccbf061a0f5c240825b198d120602e802b055632fc1868ca7113a42148728d6f1832157c8ae8d5a84b732fc18683d7113e3e0c6b986e104b611b4855875f00560aac65f830d194e0f5c45287bd00662614098889f1f06017447d90df103a0c0c842871109f6147c38343d79ae6485a19ac6bb0f2e0e4c36987710b4212147ba9216861b00ac1558ca700ba32fc370802b210a0c3419a8d9f02620f5c1c983911b92319c35c802f08eb1bf486d898487af017484290e518621b5423a86e121e61e6432884230c8e18fc12f84811b963f746c5914f21be02345fa88571b86304444e8fcb200e069c64b807507ad120602e908521ca30c435f877320ea1be464b807907ae2fd48a790de87af017442b80af1b863f1c608815d114a319c3de802f01110cd665f8701197e017418691070d7e1bb437790e5183a36446bd9075026232148a7807500ba437c0448be3005e02bc9198c52861b01748428cbf21ca1afc186889d114a1ef486f83350dde0f5c2aa8c1c87af32fc02e910706190cd636a8bf523ba45746c5430d80ba421435f86d500a611d465f802b05561e6432884230c8e18fc12f8c11061a1bb47ee8dc31b1628846d588c70f0e3722186cc1100ba421487286bf066a1bbc18683c38e723bea19ac6bf0df225fc6e1430d960e1afc029805d0df23f142aa85a1186a17242de8c01261e30740f786e685db487451082fa805700ac65f40bb83da317a047c1df205d01ae23189c0805732ac015800b057201ac05d8b9b174a1b8435d91b31752023c000806317161bec370889f1f06002c176855317590bb600588b31f1e2e1c283827580960bac0d0c1412051023e00591b31752) (q (ReplayFast.packedGroup 6 0x24fe00a802301de4624079483986f63bbc0f888389237260c48d816d127d2fbe1e38beba3a60f224f1c0a7056d16e62dc8558935b26b43b189e297cf244c060891a876f0d6c1db4be580ea01f444343238652276c1914a3f827228fa148c00b0f321e5c1598baf05221aca5f1c019001e03c25edc36107b60e8240ed2510ee118c60b7881d08fe1f943f1886b10f2147431885ac97af11648334bd18216449a5bdc4370cb649045bd8f34979719dc7a38e4f14492e362cd81c70bf92dee7de8bc516f50b86170917a90e7129c94040c785820c8c3f080c705e9173e16080d502264b122e5c5cf171a172a3d2c1730f4902761bd8872812b027404a802885b31aec02e92190455033616c80cc978b02bc024801697833d1c5dec40704812ee6036813f217d2ede0319084976b1c243914bb380761bf4890889f02e2463a4a1c059128522ae0f088aa976343947ff923897531c2437786b2824f3bc472c81271be92e96314878c85e3012c178839925b9050e0a19028974712fc91a4017802e3d225d0c0171a1d0b1600b82c49737005c67d4179802e05e24ccc01713312e5e00b90928373005c0dc4b91802e34fa5c7c017237d2e2e00b8ec29713005c8484b87802e320a59ec0171f692c7e00b8c58960f005c66c41b3802e06ca560c0171a492a4600b8d32944f005c681441f802e107a512c017144d282600b8a0893b7005c5d949d7802e4a82397c0170e5d272e00b8c8e938b005c63949c1802e4c024b6c0171f29254600b93089257005c7cb4907802e4a52468c01722ed233e00b90108d67005c3594029802e00a2177c6e100ba1af401882ef21e6233c04583d5235a485a467c6bd20710bbe37086bd2205068617781a0919701749158314918b011c03984e1095e1804329849a917b1ae48b4914a9177049c7f446c582ba08142f7903d00fa40ec22b8b8511760f747e942ed82620bb2360c6c10d8a37aa45dc5bf040a45c245bc5bf1fa122b60238498915700c496947d382ba080402187d291231b6c7dc90b0911b3ee4777487383c62a4453181af152d0c5602e92d882d70c54031816a8e8b157c3a24871a10e231a427c14b2065213609180de8e7b1cf42b1483b808601bc10080a8906f057c7b18827880e3cd240ec16f0461150e2a188bd1ed91f5e00b82fb05ee02bc7d140df85aa22b2069c01701a6037a3bbc01701b6432237cce7b1bce078473140c7802e1b3c5d94007802e031c00346bf8026418a355cb7716f218245544017802e1dda352c08105751a2607d868887b3113c1ec469d9d6a3bf418a8e588d133acc66e43d987b2472a323c44d13111016111844d080911de1a98746877b10843eb411d897a135c6ff40178afa1afc3bb926d002d009622b85e2803f188494e40178eee4bbc00b801f0eee4a742c7867b0cf21cf437c8f61082e103c233401f8eee005c352801f004a191c1a6925b0d0e114c2278f9f08ee0474344813f077a1d22344c01f004a1ddc92d868708a60d3423b811d082611a421a8ff88c8f005c355869d0e4611e61a98748802f1ddc94e8017004a27144a8847901e2241c06186470ade18a44e044798d1225b43bb858f08f21ddc3ef87eb059e03ec23b447992a21ddc94e8a150c561884495816f139511de23b84791ff91a263bb858f0d1120262c8816f25b62112323d29d1c4e19ec33c8bcf0c8d1fe6708879b1c2503fe16b80fe8faf002c17b47d5886e3daa29fc6610a7d118621b84608f7f0f9c96a47ad898a38020ffcc0702de07fa0fcc1a703f104ee224813a8f4b364c43e85ae8eef40244eb47618ec639c229fc0e30a7d1d7e1ab92688e971c3c2a2473988fe39da27dc4fb1cd10fae1f5846308471044211471188661c42395ced31bd2131476c44b9897237c2388c36107b20e82383c44f078d1c1622992b88e070fcc67146f9803e005c80a80068dd31dc43ca46e78cb61a0236ec6df0df51b6636d90b08d83130c36046c5896a37a2360c4cf1da51afe3378ba28d6b19bc32a469589a23a92348c43325751a2623b84790cee1a22346c7e310f216b2344c10b0ac5191e5e88f608be3010467245db8d861fe22ecd11709923dda2ebc059024e135c04445a580b616922d3cf511f96451c87945a58062079c04545a3886e209a2b8c6710d01159e75f8def024a394a29ec515115500e636080388a3f147c73f85db1dd1147e2ec85d71d0913ee27d8e650b4639c227dc5a70b4a3b72240c6c3261511d632b867e88471dbc1d043c598fe1d121c9c6e1026211d21bfc1290ae10a5e02e816a84f30c2440e4121825601748e04087a1063dd4776406580ca43b201cc039010d04060f5919a817722747e5808f8dbe266a035c05f005e07b4045402b914e4392005c421082e1074005802b053e0a8403584b109021bdc58086bf017604045da84cb099e36640478da4820312c458086f70842105c20e84d1099a13245d8808f175902ee2588b010dee108420b841d174a359c26b84d91abe358c047cfa1255617b414b406b890202ec047806b024200ac150829f04be1bdc21186cf0da609cc13c810106fe32fc1e284fb0726350227dc701114a1ef463784a580b6079c11543c59a2631e402d81e70e02436c115437f997e047c01986510c7e0dfc0958125078a14f45f3902918410f167588cc700661c0444f8f8311f6) (ReplayFast.packedGroup 6 0x157c77e802b1de23be402384e100e60cb413382830f6225642698ef48dcb268c6fa86eb1dd2015476f8ef900563bc4270830721ca213409488071c66208485783310d930b5c77d402b9df21b8435e86c90056396202ac05510be3bc202ac0551cb21bac7748b3d00aa39644d18df50dca2e2429e89631c652e262648ef8970f157c7744b3d8abe3bf242fc0551cb21b2637585338aa63ba202ac6eb1dd2268c6fa8073065a099c14180630d9238cc0208533023e04a477884e50aa23bf477c87b100aa3bd2299c03f0a663bc45ff8ef88a67268c6fa86c91c66010403186eb1dd215440a58efd0dca42144028fb30902066c77d82cb0a6603cc055885e8d93018c36486eb1dd20b5491e8123015a1fdc3408f510a2a42144ee49a39df2268c76f86c9006201743758ee909a2235c1c989dd93523bf24d1c05d0dd63ba477c86e1134642148728efd135f157c72c49a3806220147a88fb3134647f424084b1135b38cc8578efa9353154477849a58aa23bf24bdc13121511bae77c8ba71df21bac1968267050612c426284bd096e13046fa8ef11dbe3bd44bd89a5008e1ec48fe806d0fee39647a88bcc934b3be41968267050638cc5d384b1098a12dc2608df51dbe3bd44bd80410a5e1ec45f183ed2406197c21e85bf1e69268e35e889d0df9263e8728e589307457c601497b8dd6052c0a38e331cb20b5401b8bcd100a3ecc4478ef892c7461c77c495980e60cb4133828309c23be405486bd11ae0acc10380671d091b8e36d82610262135c37191e10dfa3ba402d88a51d0a1ef45e2808d1ce6077c0f79175129717bc77a4949855a0a8c1798ec51d6a41b45db8e58927f1b6c264911d113e3e0c35d8169177600040198eab1bea0ab41518ec511ae3ad249bc6bb05620ab41538ed11d563ad40c391a506263a14499ce730fa6227a496cbc51ce5248e0f781e91ce62f14742491f8ef60da41e5491d82e616ba2cac59502e91f8619d87e09237094412786391779245e24d849d0a56148c2da8654922719542f586790c5d24362df8c7e8d87004c00781d88a2f145c361826b19a24bf2485c7811eb923b622a88ec903b0f7440e41938cba064a382c4330e091a5626486949203017486f4689869e1a22131c65704c523de33a8b8c850b080c1424065897a019220fc413083d0ef620783bc8e371c6c656440180ba48aa18bc401062d23c61138dc091df110c69048eda15a2e2240ec455170d1f163398b3c8ec3199c476470d9d7a1c321ffc43b17410b1658f82c486e30ffc1b846b1885e31921dac4430769062e1fa818a88430fa46b2441f8842107a356c6731c691a260728d9a83a70ff40e9402387e6008a340c03712f63f2233ec68919ba395c1848e468c23019c8428efd20ea3bda2d4c42910b5162e2da847a89f738a471184cd1c55117e963867c882b16443d243b3816e2422132c19f0bc1098e33686110cf90796060822e8327160c65c4169899246f2011c7c5256e05a43e2929f0d3e005400e80270d62079421b819304c6188431487710152243424e85a9004602141324023802a008c07780270326247c477891317ce433c4994263804e4a7c00a87c503ca10dc0c981690d5a1a7c35882630ce2207492886810cb2408c39183b3123e244c49981730ec10ece1d989af12b205b43b042638f8a4a7c13183e30829098e0b4801500461f140f2843701de009c94f8193003a097c0e9826308be3a0c48f88ef17ce387470c837b1c41098e80f87c483cb1f149328169253e1a7c00a801d004e1ac482980a9253a188430c87710332127448681d90b5224fc7de924304c602140f2891e82d305a492584fa82d31f14478816883cb499449183f903c9098e94f890111de162c47b4169886a0054131825f00460d340b4926091e34adc3e2d29f122e240c94d8927134a1a7c00a80270d621dc40cc87c5138d1d867368e710ec626b4389898e84cb2404478890b02da1d8212ec261003a009c13281d504ba076248bd0530d3e005494f929d0c42127401381990d621dc408f801d015224342d48085124d16a612f8de91baa378c6f985a9135d243600a802703321a7c3588771125a26a44ee87c582e21d82360c6c11e3d13ee337865b24ba089494f8015004e1ac492886830332238c2cf8f35081e10f4292865487670ecc27d441584c200740138265089e2fac20a47078eea2fb22c5c90d11e2113484044638b161d1a20ac26104ca1c1a202c775076d100e05482b483f318240fc43b382de05c44a44383810a3e220ffc60d03fd0796493891308520d6c1c18027003a0794220845308a2074c92789170cd6247413088ef0806101469480fd0fe6396c72088eb061e0ecc3d041e597de07947b38027002a064c62589130046118c1a6835701de246c47780c117b90e0e5f78383134a0f54493438386a62eba0f2c015003a009c113822517de064c20a81d31296079448f87c512c50796013801d044e10540e986490c9e098400a825f130633ac6698c7b18920ecc1c18d551aa21e145d790f91a8e350c37081e510a2245c69b81af126e17ec27080a906a2249a4c1c26104be260c1bd8c71075a333a4c1cc43075a30ea4a5c027082a00541128bef0326248c4a589a302da30fa20ac415044e260a5f7c015004e099412f839f073a1dbc0ca498384c20074013826517dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48637080cd854a3ad202ac0551dd23be477a80351bea13640178ec51ce6033475582ef232e20e475a86db07523bf418e8f8c819b3be477a80351bea13640178ec51ce60a7c75a914f0a8d01567398ef5006a37d477c84d900be015476880bda1e201aa02acef91ce63bd401a8df5005e3b1402a80ad85563aaa02ac1ef103d00d677a80351d5601540178ec51df239cc15382b11d6a46647684055805e3b1477c8e730982134c7748ef11172154477d8efd05623b444488eee806b00bc1568ec4805f0154774802f015a3aac02980351cb23be473980cd09da41e477f81211de212f405e4121828e0abc1518fb11da23ad45e48e84817b3be401780cd20f23bfc35c80551dd21b7c37e889d005e02b47558055017a3ba2066c02f00aa3ba40568eab1df23bd42608701113a02f6151915d1d69015601780ad1d5600d472c8ccb199a01542ae8569055e1e4202acccd0daa332c30084e11f6e197402a402f815a3aac01a8e591df239cc6658ccd1bea00bc05e80cd1dd2048425884d923ca3bd42dd85b50ab104862a98df51d6a017477c8ef1026202243db8f5104f22cf2066cdf5017a3ad477c8e73005e1314066897b1de1033677c84c5017a3ad402e8e73005e02b475580cd02423bec6088487114a04ac0d441219ce600bc0298ef914422af477a40cd9df200d472c80ad1d5639cc01780bd1d6a033477e86b707850336370805d00a60c2446b81210d6e38cc77d853905e6050a05ecef91ce600bc0568eab019a3bec35b83071dfa1b6c05e8ee9098a121c02f86fd026204ac4528ef1035338cc3de921d21d63bd205ecef9060e3bf436d80cd1df61adc0568eab006a396473981a90aa61bf477888a50f7a02f2183c0cd1df63be40568eab006a396473982a11da22e1c26286df113601aa066cef9015a3aac06687bd114a0c1c9078ef088bb16f48f24307a2b6308a066cef9015a3aac0298e73017a3bc44bf8c2314423ba42588ef500be43aa05ec4d7026202340f682a11da102b601a8e591df239cc01d802b0d7a3ad40568df5060e3bec36680bd113e3ecc8fe888f1dde38cc1658ed1009a14e40a18bb51de21b8c77e40bd9bea3be406680bd1dd103366fa8ef90352157c06643079bea00ac75a8ef90076099c19684810ffe3ecc3de889f017a3ba40d4918511561b6c7428efd168e48b20d4c4d70aa63bc205ec4c5035102b677c80ad1f66227c05e83070a523ba2183cefb1df2157c18340bd80563ad435e8ccb199a1b3445c8ef118063ba437b88c4815b47f444784811c660b2c77d853920d900d677c80351d561af405680bd1bea13842758ee91de201948438c02817b02b425880351d563be4739803b00b204944a19229017a1ee43de8e331df63ecc45286cd0a72223c1658bb5019b438477e40ad806a3aac0158eb51df239cc01d80cd06020c2c77e80ad1df612047d9889f08ba37d409280bc88bb39cc01d8ef9199633341548fc31da20ea42948ee91b6a11742b48e851dfe078c91d45298d7a1b7222eced11df239cc5c288391de902f677c80351d5639cc01d84810ffe1ef40158eb5128602f463084d91d0a3ba45c28ef4815b00d4755802b1d6a3be4739803b019a0c2c77e86f106021af419686cd215e38cc09180ad23fa0b5434087ff0a0e1ef424d800f008e3e7c6fa82bb017a0eec74243318aa23ba2066c84d1c6642bc0668efb1dd2120416b87fb1f66208444f833102523bc42a883078db23bf2066c6df0d7a42bc77d9191090100d677c8e730daa033401a802f1c6637d41518eb5060e4394403880b1ea222d442e889d0a523ba40328ef109d62322066c45d1bea0a8c22e8df50daa3be475a830721ca2014403880b1ea21f0445a885d113a14a477480651de213ac45c8fb711923bec2838e33024602b406645299df21b546658ccd118a1bbc3458efc88bb1b540298ef91ce6332c6668125076e07b40f78ed11dea0a8475a90e510161ef42eb89851de212c426289170a9e3ba21dbc3b70962117428bcee909ba0bb4778445d876e12c491c87b71f96016487643b7a4721edc7e58bb11d6a04946658ccd23ca3edc14b8ee9090e019477d852d1de10a5e3298b00836312fc45d4145a2ba3ba20a0c02b1d8a0514719804d028206c46fa82970962134c77a82b120f23ec45dc87b11da10a5e036802b1d8a050402686e10d7a1bf444f889d1f663d448ae8ee909c202a41588ed11dde46dc37241b1828a38cc0158ec5028202bc5e98efb009a1b8435e80fb1992332c666805d0062135c1778c11052e3b4444f889d114a0c047d98f510f7a223c13690f301160b2c16d82d106b6110c814883f244e14a429b883303620edc774819f03d2069c03c82531dea117426f85eb16d9051607d802b199205146fa805d09ae04b447e88ca828b1b8435e802b1d8a01b40a285171dd212f437584ed1dea029c1588ed110b2465c7428e7302ba200a375c04700563b1405482b11da21bac77a90791f6242fc3d8ceff1d0a2f2473946eb8dc221648cb86e48a6b08047394517808e00ac762814500da1b8435e8ccb199a157c2708efd0152145c1588efb1da21b3487a853500aa3bd42699197030e1b9673982011d0901567fb855880571bac77489a31bea3be43728e590abe3bf4184802b023e04fc06f8e328057015476f89a31bea1bac77486e51cb2) (ReplayFast.packedGroup 6 0xcb41768261005e01440f981e91da23a140ae8b9f077600a414e8f9f144e4bea01bc03509ba3bc426f8ef50dee12c401780371d8a0bb40f981e900aa3b4201bc02f006e172477f803509be3bd414f831d054a3aac7c68ed100620ea49314037806a137477884df1dea1bdc258802f006e3b441528ec505da07a402ace85173e0eec2ad829d245a3d1a01bc03509ba3bc426f8ef504c212c40178051199607cc1768ec5053e0c747558f8d0d7a00c41d4923b1dfe1f2401b8efb0f561c04719889f114a3ecc3de826d0b4a0dbc742815d183d00de36889db1f7e149c2ad8750806b00bc028912d1dfe00d401b8df500aa3aac01891d11f66227c03592911df61b6477e8701098a135c4d48ee880d701547558035005e44b477f80371bea00c48e88fb3113e1ff4460837d0b4216fc45e84d91de90156017912d006a0f4c8f285bf0f2100de02a803700af0a8c755403780ae3bd402a8035005e44b477f86b9199633341be806b0b42171401b87fd1f66230444f88c7117a3ba4269902b1de100de017912d1dfe0df48e88269006e38cc15390af0d923b12035c02f225a3bfc01a837d00aa1ae402892911df601ac13482d7054e3b12035c02f00a24a4477d8e450a0e015c77a8055225a3bfc3fd8fb310de227c46386d91dd23bf4153855f0aa23b1472c8ef109a60dfa02bc055005e44b477f80350d7201442df82a71c8a47949488ec50a0e3aac77d82d706fa09a43fd8fb3115e227c38a868f0df50156017912d1dfe00d435c8eb5017a16fc8f28eab00aa061c1778e851bea080402b4055805e02f42df91e51d563ad401a912d1dfe01546fa84c500623ba48e886c50fee3a147a890c280ab3ad401780bd0b7e00d410680571d0a430c4028fb300a9015e028849d0d3e0574037806b0051015601780bd041a3ad42df91e51d5600ac762805125223bec7228035225a3bfc13580571c6602a42978054817b00d41e9802f225a1e4202bc2ad02923aac719803723a100d6017912d1dfe1ae476880351d56097c8f285a10b7e0aac15782a11dea3b146fa8eb509b2017490b88d7113a228c4528efd1ea23ea43de90e512023964719855f178a248c28f860e806b3b44017912d1dfe1ae40288057006a3ad415282a91d8a37d401880bd0b7e391494885071df6120416b87fb1f6622bc44f87150d1e1bf205ec2a91bea00c41528ec500ae00bc6658ccd1dea02f4742805b03d248a42ed89ac817b0984028815d173e080c03d83bb03b200a433a806b0a0a4112035c0511c8a00ee5fb80f8806b3b4402b802f225a3bfc35c8cc90dc200ac76282b11bea00c402e80351dea485c145889f113a22947d98f510f7a223c136828901160ddc1c08443057e07a48c0403580563b141588df500ba1b8402b802f00a2332c666820f0b7e39149488efb007600d429785230a56057c0ae8e3312263a1413587ab1dd2169c3fb4057805e332c66680571d6a00ac76282b11bea136426284d71dea3ba4778820f0b7e00d4722815f0a4614ac4894057805e332c66682a91bea136426284d71dea3ba477885bf1b6a2c042f385530aa2208c722403b9bea01743708031005e44b477f86b91de2050409391e0806b01442df88b71c8a06541c7852f0a560902017c1451dd202f402b8e85035200ec768802f1d8a3be473980351dfe48045e480ad1be900d605e81451dd200ec76880351df239cc83c85bd1bea4794262806b14363aaa05ec1451dd200ec76880351df239cc25884ed1bea017c05e405780ae06a601a8ef90d7a1ae4755845d1dfd015e0a28ee900763b4401a8ef91ce606a47558eef0ffe1ef402b8eff20f237d4262806a80af00ec7688ef91ce606a47558eef1f66227c0a28ee900ae00d40178ec52402452c6fa84bd008e3ec40a78ef083530514774803b1da200bc7628ef91ce648041568df4828b015c01d8ed1006a00bc7628ef91ce6332c66684df028a3aac14f91e51d6a16f42dd85b51dfe1ae45e48e8525561bbc2ac869d1cb2018c89e414580ae00ec7688ef9232639ca056c2a71d69015e01d8ed1006a00bc7628ef91ce61b7c37086db1dd23ad477e84df053e2e1458082a7063a3aac74285d51bea3e34777805b03c2056c1d48056807700bc7628ef9024200bc76280cd1ce602b475581a904f237d402e803b009a38cc0a28eff09461fdc3ff87bd013e43bc7788e5922ba14ca0a2c78b006900ee0568eab1df206a413c8df500ba39cc01d8035005e33241418e33028a3bfc36885bd093a137c2748ee91de21f0c0d88401013d051602e8e73006a128c3fb87ff0f7a027c77884e903de0512141c0ad1d563be40d482791bea1af473982831dfe230c25142839df239cc01d80350da216f424f849d0a5e137c7788ee9028206c472c4279805e0ac476241a9815a3aac0178ec503520ac46fa41a989623be4141805d098a135c7748ef103de01342a88e3304f21fdc7a881a9051109e601a8e73094609ac77f83d11df507be01a802f1d8a332c6668a1f1df607bc16582dd1c662324297814d0d2e480c1f685250b7617ac25741ef9df239cc01d8283111e1fdc7a882890aa206a62a9869c815b00bc1558ec480ab01cc77884bd1dd100d60178ec500aa3b440568ef9005e3b1402a8ed102423bd401a8df509b239cc35e81a921ee3ad20d4c02f1d8a01540a1c2a51da1)) (q (ReplayFast.packedGroup 6 0x2c02065c0091dbe3be435d904b017b1bfc0338ee880d700d46fa8033128601a62a98e5880cf3be436d89a480c70174066403b82423be201acef900763ba436f80351d6a002476f82a305523aac7688063140a465c49940639d0a01a477c800917f63b7a01dc06300763b1401a8eb516023be46658ccd05460aa47558ed100ce38cc0358ef1017a3bf42ab85eb22aa002476f803f1df21aec7c18fb30f8e3bbc13685a11ce60dbc1068239032d02f677c80091dbe1b6c871918711423964410812906160cca035c03b1d8a00d475a82a31d56019c71982a91da2018c0388ef900123b7c2a8814b1dfa42fc871888d1ce5019e77c80091dbe47b429e89dc80c73bd40048edf006a3ad41518eab05523b448d28e731df200ec7628db51602018c3e9915480c7002476f8ef505463aac1548ed1246e3bfc77c803f0d7641fc2fe859900be227c7d9848104da3bec1b791de80bf1c0477c403b815a00d601a8eab055a3b1401d8ee900be441472c405f9df2002476f86bb006a3aac1568ec500763ba44588efd00aa155477840559df2002476f86bb130500ee01a8eab055a3b1402a803b1cb101560048edf1df21aec5ff80631de2235c4d2403b80e600d4755803b1df60ab476280451df21b840048edf0d76157c77e88d721c60c240008067113e22748de8e851f063d442838949050e38cc1d488b321d23bc477a814717aa14d4054403b806a3aac022825f1df21b840048edf0d761bf444f889d1f063d4401c8e33055a0abc7628ed121ca430c72c8e85027e2f147d88e7310963bd201acef9006a227c01840359df2002476f803f1f66223c7c188fb006a1c4c77d403580563b1477c86e100123b7c35d873b0e7e3bf4778869302d638cc8c38e58806300248c18ede805f002476f848317aa144c28a8e731df60cd4719402d9d6a3bf434e91c680133be40188eab001237d401a84eb1de213b477a84b1005a3ba436f802f007622747e590e700ca3a1472c81411d6a09841538bc51d8a2efc719403b80623aac35e8035096200b48258ee8806300d40048df5005e00c477f85c90f921e9c1cd8f3d014e065a018c035096200b477486df001237d42768ef500623a1443890e6806300246fa8031006f0a8c75a4031801237d401a802f02ba08040188eff0d7201bc258802d10063ba2018c5c91f5900b60048df509c200d477c40099df200bc01a84b1005a3ad40048ee90dbe00dc3e48eff006213a477a803b1d56207c46381f303d222747688e851f9601ec1dd80cb1f9d00ee01b8035006213a477a802d1d6a002477486df096200ec15091fb00f63b442d081011d0900c601b802d1d6a002401a8081005e3bc427a80310b7e47ec7554037805a3ad40048ee9006a12c404080551de200c4755803b054201dc03d8ed11cb2049c74280651fce261a018c02d1d6a002477486df006206c472c8077006e2b6c7624055806a12c401784e90a5e14b477a8e331df6015475587ab03be07a40358e8480ab14ac297803509d212240168eb5010200bc028803b0542006c03d821b11c60652016c035096200bc370802d00aa1ee43db8fb31f96017c24480bd09d21374297852d1dea3ba47198efb21ce09ac74282851d5502f601a805f0a0e01543dd886f005a12c477880bd1d560aac1eb8ec4817b01543de88a50dc200d4258918480bf01543de88a5006a12c401787c9075e3bfa02ac05d006a12c4040802f00aa3aac01883150116077c02f84e909ba3bd477481e91d0a01ac3e4825b1dfd01ae0ae8051091214bc29588e301f1017e7788141024d01560168035096200bc36a839105563b144808e3300aa12242978c271de2077c91a405584be00bc016839110ae3bec35b803509620aac76293031cb22f147428c11113a3f2c37091fb0b7e3bd449190e70a2d00b63708035096200bc768805505de3b14755825f00be00b471982eb15fe1e9c77f86b92296061c44e8e851f962f14035852f029a47ec5cc80f480d712c404081272016023477481f309be3bd202fc6e1006a12c401787b70f7a3d4445290c322963a1477f815d0f921e9c79e8324805b00b402e84b1013e221405e40559da2020419680551c660ae4016803509620024774805f24523aac01d807700f6396474281e7076d01560358055001301fc004406b865a020415c40559dd23b44095803b00ee01ec72c8e85024a079c02a806b1de904ae19686a4817b3bc42748ef4807700dc76280091dd21b7c130803509620a84768803b1c6600b40958fe880773ba436f8081006a12c401d8e8503ce01ac77a84f50a5e04042d091fa80d71b7c01a84b1005e13a44868ef11df6226c5d1403b805e01440ae8bc50052396409280551dea16fc102803b23f5015677486df010200d4258802f0c0a07cc27a808d0a5e1ef43e488a522963bfa01bc0091dd21b7c1308035096200bc66580551dfa1bc418e82a5053e3b44755803700623bd42748ef103623964035811f025a38cc5e28253053a40b2035c031264101560048ee900aa3bd401b814280ab017c01a802f0b7e13a47788c0b0f861adc7198c7f1df500de0f9881f053e3aaa004c261006a12c401784df09ba3bd477880371dfa1b6c02a8ec5053e3aac0189185114a1ef42eb8e59054a3b440f985a500123a145e28e3280ab00d426e8ef1006e137c77a86f70962) (ReplayFast.packedGroup 6 0x38d45d780310efa1de42c986150e1e275c001803d0afa16043ca8db113320a4420f83230af6140c32a8fdb08a215ac32f85c70bee03d47418217155613ec02480091ca600fc75f40499caa3b0401fc12313f1002626c84cd1cca37a476d86db001100f62c985b7260e1f1201dc33f175e00c43be87790e6a164c30a8673222a1e546d887470e1e275c4cc876f0522154c2a6800320c2195493e831f0cbe058484b8469087d00de32f892b1e8900c619f82550b261854339907f0bf2417c25680310f321a6439b87190e2e140c164870f254e000c32a8793006b197c07a86570e1e000c1f983fd07f20f9c21f90651f3a10940548281056a0c7c019ce49147100c612a86730c2a41fc2c985f9095a00c419f8735004e00545d788ed03a500c62c986730c2a17e425589990f1900be3a387090e9100b608a810f00522e5c509402b867e003615c80450565002642880090546464c75040099d8e214473140019df2002476f800109923bc425b8ee900ce1aec4538ef900123b7c00084d11bea132477884b71dd2003475582ad1d8a15442668ef5005617bc7428611006d00ae77c80091dbe00042648ef1096e3ba42588b011d6a154c4c7400d805a3b4400084b100123b7c77c84c91de212dc7748067099a3bd42688df508da332c6668259007e00bc104820d1d0a39cc0ad8eef06f61fdc3fe8f510fa246dc01e8eb5045a2c0415385530a923b1472c85eb00560184719800d0082052c29880ab01e100be0168ed1000212c40048edf1df2132477884b71dd2019c2688df500e6133477a884f1c6600ac76282a7029e3ad485f80a91ce6004c77787f71ea246dc74285ef0aa641f2015cef900123b7c00084c91de212dc77485511dfa1aec015402d9df2002476f800109a237d42648ef1096e3ba42a88efd00e6133477a84b10d760844158884f1d8a38cc1578eab005746ec16a87fb1042258403440019df2453c01a8ed100120004016803109e63bc40158ec51dbe37d40198ef90d76175c2528e591d0a00ec02e8eb504c200bc14f8efd1d561b6c49f85150dfa38cc44f8bc51f663bbc739403b805a0024000803109e613dc6fa80351da23b7c77c84a51d0a17bc0198ef10bae3964045809f03be07b4719825d125900d6004800100623bc40158ec51dbe37d40198ef90076018c01a889f114a3e0c3de88fb061a445c04485071df638cc0248126806b00240158ec500763b7c88e8ef8806300046fa80091dbe3be435d80310f6e1ef47e588a5011e02f2018c0011bea00b477c80091dbe00c42718553094e12a477a8e5900b230341158e7303be07a486e8e848063002476f80011bea03e477c402b80123b7c0008df500663be402f889d114a3f2c3de89431cb200ac2aa85531dfa3ba436d899a805700046fa80091dbe00cc02f88a50f7a250c72c889f1f0600ac75a8261005a3be435d8ef109e604c488b855f011202347198efd00b61b8c7428ed1178a032a017c059135d00ae0048edf000237d40198ef90d7601741c988d71de23bf4198915f00623be2000c02d1df2002476f802f1d6a000477884ef1dea0c4c01680011de21394774802f22be3ad2000c0011df600d4762802f1d6a00ac755804504be3be437080091dbe22cc02a8bff1c663ba472c813f015e215c179807320da410c29d83fe80033be40178eb50dc200d4762802d00123b7c35d86fd2606227c44e8e591f06457477484e51de2458c00088d7167900be01a8ec5005a3be40048edf005e1b7c77484e51de2019477d851301fe015a032cef9005a00bc36f8ee909ce3bd436d8efd00123b7c3848701113e3e0c7d982a31d5600fc5dd819b2106141c16586131dfd00be035802d00123b7c77c86bb0dfa46f444e85071f9602b4778851311663bec719802f09ce3ba40328e59230e41b41798eaa805f002476f8ef900d61aec37e80ad1de222cc71991bd113e3e0c7d98507005a3bd40438bd51dfe39cc0178eab014e066c165804110aa029401040ad80123b7c77c86bb113e3e0c24285a1113a3f2c01684ef09ca3bd4774808717aa439c77f8e731d0a08043e9815d1f5a3aaa035c0091dbe00fc02b403580123b7c77c86bb00d63bec01a8ef10a2602b40b4803f055a3aaa056cef90dc202b2035c06b0e763bf2035c0091dbe0ab47558ef90d761b6c01a8ef1116638cc8c38e5902d602b201ac02d1df2002476f84ef126e3bd2016cef90e02033477480bb00123b7c01a8df500663be435d889f114a3e0c3de88fb0a0e0404719802d1de2458c2eb8efb1cb2157c77e86db00923b141c986e31d6901260048edf1df21aec0318275034208ac7558049176639ca016c0351bea22747a880cd1dd202ec0358ec500c6154c2a882a5005901ae45287bd019a3ba4004806b1dbd040677c80091dbe00d46fa889f1f0622943de80cd1dd2445c87780691de103360048edf006a37d49248ef8817700d46fa8ef900123b7c06680bb01f3492477440cda29e3be205dc0bb1de23b440048edf006a37d40198ef90d76175c2528e591d0a157c77e86db0dfe176444f8e331f06033477a9211110a39cc75a82611789033601a8df51df2002476f85ef25562c043538eb5178a0b64065c1ed1ce502ee76880091dbe00d46fa8ef90196227445280bb1ea23ba43de84a51d0a15442a98e5900b208ac01681f31296))) (q (q (ReplayFast.packedGroup 6 0x19ac4bb897d0e0a4bbc48789b113ca030c0b9924d04c106562b6825f20a606e44f0819504be414c4f086670d0a181432d89532566074a0dcc56d03723b3211cc025045611b4239846f227610dc0b38e870471065634186710cca1a143028025045611b4239846f2566074c0ca913b086e059c93282398b5a21d443f81790bbe088c3ba8966832b24f40ca891483a700941158221047208140e9844f07c649943b9819f06e908e6236847308e20884445820510f21dd42d6816f124906e62b686850c0a06e2107c02504562454492817307b224820dcc65b0cb206e42b6802504be083c333866b13ca25dc2b7826a841f0094115825f08da11cc238888b10f216b4107819f1f7a08e44ae893d2566069448a4239845611cc2368471111621e42d5875d0b5a059c012816f02e608e410287752566248438889248473097c9598938841f08ac12f826912ba4acc0b78938837308844aa856f04b50096115825f20a611cc2378471137e273c30380251252199c0dc896b24ce26d43ba85df1102083c2b681b325fe253a107c25f139e199c0128929037225ac93389b50eea08ac82989bf0c0e11cc23785df110221dc433846d08e24bbc10789c28373009449481b90ada4aca0dcc22304be273c3338025125208ac82989bf0c0e11b4239846f08e22104134817910c6067c0d7887509b626d42d6808107d24a12012c25f139e00944a7822b20a626fc30381b882f311cc238866710890096115825f139e414c4df860708da11cc11c8025110221dc2d6402584be273c333822b20a626fc303847308de05e42f0896b033e069c33880248473196c115816702e231044d3420588e611bc102422b8456007c4e4422b845608e4338812124a2256a11cc26d04560974829847308de08e44b88975127a2e6421b8b1512ca499448c89670c16069c22384051f02178211cc2390c564a2c115801f12b5092632d8ecc84731134136822b04ba19bc11c893504ea245211cc25f20a6069412487ef0f6605e430286e7047109d631086e684db08ac12f895d13ce196c310926e84bb097c333866b12ba04844bb422ba53e0974110825f20a6007c4f389df126a08ac333826d12ea3ef40cf81d284db199c0cac44d032a262212ec25d1391009601289b484bb088412f89cf0cce11c4239826d138618dc3f486210cae224c12e426d8c422f0a135c97d121d09a633381d284c311b423880c30a39097e30c929c835311b423984710442030c0d4425d874e241212dc221044623cc4a7897d1279074e239846f03a5096602d802909261732129c62108e908e64ae860b12a508ae115860d0c16279a115c9350c0e24e2108c7351315083e28d879b0b5508160ad92048403126424b800f24fd07be0bb80cc83b3129c9408ce712ae16642cd87570156123c04441d382b622042f041b988da11cc0b7868d142d06ce338865b0d0506c628284f109ea011c02e41a9a1ae14720c9c669044611cc23886091082064a0d0c47308de1dd42f2419b844611cc23886370fea09220cac7ef0f6605e20c9c88102f1061e3b9875d174905e6239846f034a17820b5c67524f905a61a4827305750586160840906ce0bdc3f0804b005105761a4826f1fd5056e23884731081053e2ba909c829b160c27b414b821e458405a4149866e25ba0a3c0df0bc5005e33b84fd0cc202240a38417081e178c00b8f34828f089441b8654828b19bc2be87350b6e1a0a0a1ca3f1691050621e8240827f18ac2b8412d8cde15d487e40359ea609b200ac015006900b600a802c825700545e54127802a2f1204ac0150129048e00a8ba8824300545bd4115802a1f5a087c0150eed034e00a80d2802f005400b4101802a0ffa07fc015058903e600a817881e300544cc40df802a2e5a066c0150371032e00a8b90817b00545c740bb802a2e2a056c015103902ae00a8b1e813f0054583408f802a06ca046c01511e1022e00a8ac0811300545484087802a289a035c015144901a600a8a0880cf00544eb4065802a1cba031c0151395018600a89c480bf005451d405d802a270202dc01512d9016600a895080af00544954055802a241a024c01511a100f600a86b28053005401440278326192c1694023847608f420386390bc5005600a901f13a600540118bae803b10ec454401586aa0d4c4e9929f007a4a740248969124e005400e802720a6186405489bd139a075404290268093012432d86710afa1a0a024d29f007a25344938015003a009c829929d015226f43108085032a0e944e3403f88f6195201ec353120500ee33885870d0500de0f581e71bdd00d64cc80368063164c30a867309563012004c735067e00241fe87470af61604019803104be0054130840280670a3c8f34031867e1cd401880090e8e1e1c3c08255006600dc01d8113082e4bea019c33f0e6a00c400487430ef21df44eb83fd07f21d1c2be82550b0218543c085770f0e15ec38780030b2619cc07a803d0d66107c3cc85030caa00d42fd8553064e0aa4019403d81ea164c33983010d9a1b3c2e88f9b0bf6154c19382a91c9200f401f8e2b1c52388c6e78e31101a38ba01fca0b007e3b6477984cf1be100fe06f8de4807b03d47538ea11d5238742668a0a80131cd419f80090e8500ee2c986150ce6089432f905b1e8a3e6c91840098e6a0cfc01d83270ce6) (ReplayFast.packedGroup 6 0x75c562822b01fa2b74042856f1bbe404c721428595ce2b8c11584530e0a1a1c8288acb032e2b0c07a8add02e203142b78e1a828b0aa4144814525de2dc20a2c22b15ae224c3ef87eb050a2bd444c82cf165a03ec0a24285850a2cb439a811b003e262c5ba862905aa2db2142c8930fca204c1428b1105d70cbc16ec2bf0d610a162be828505b30d243a442d78ed21db40554285803e2dd416a8b6d0c52030c38789470eba1d8c142879485ab030c2b7860d0c610b4e04291a6859305bc85342c59e72225a157c2cf1bee04d2155c01125210aa69368288829b1224312814c825710f409542a78a0a35b2152d2e911262c6a148c13d061604d2145c34d1e810a268048b78850f197c0a0428587e62d0a141c7211d0109e644c8eaf164d09d6575832f15d90586033816084d3113c1ef8460845728dc13a8a23086a0d348669277146628041348a0f04f228543ef87eb1d5e08aa13cc16702da05bc51783eb148909d651b8269141e09e450c844d0cd609d451583410d22114493b8a2f140205b45f490a70fbe067c0d187eb11c228cc16783e3219a03ec204840b079636a41944279948e19c401d92510e0a29045229255145d09d615f844b04d2283c110842f146e291c335801f0afa29149598a01142e05bc3ef90a70fd6238441e819f03460b3c1ac8a3301f60f8c22783c707961dcc3d08725131615943148b0084d349b4523425b8c42263201dc659007508e606b80ca846b0194194422ba03228620d0c7930e92443c3a386ed00cd066e0bf82d2832309bc952417981e21e3a063c77d0ef200f2012c025018e27520adc2c701bd031e063802502b60fdc49d415b818e00944be89790cd611340ad826913d5056e0c88025018e25f44bc844d0cd608ac0cd87df033e068c5f489bb13661e041ec40c7804a2444012817913d611c42398191044208e442287df04b624ec0ad8881018e06844bc40c7889a031a0d0c02508a619dc2f18ee7033e06844dd40c788e211cc0128191044208e442287df027226cc2148235016e4ba44c9843502f227ac12d893b0c6e1fd444c819b059e32844d0819f01f626ec228833908d6031c1f0891e82f3009423884730322088411c88450fbe096c49d86370fea210c475817913d2164c51e861712f2113444c819b059e4ba44d0819f01f6264c23586731b5217f212dc191004a04e413a4239804a19ac4bc866713d628f449d8191027226cc5f487df085205e44f485930442185498289bb088e0d6c41e80250cd625e433389eb02f227a4229800913420afc343899282f300940c8846d08e605e449d816f0472244409c89b31b261f8c43c825a847306440128179127608ac3ef8a1684570094115897d12f105e60c8802502f21f7c6c98239136505e60128191044208ac4bc8179147a27aa13acbe9136502ee0bb80ba832300940c8893b004a3dcc4ea4191804a09d44bc819113d209e44d989d508e211cc012827512f2088c33588410fda257c21d8eaf24ca26ea13cc46d08e605c43b185b1045621d213ac02513aa0094232895e832300944af865f032244ec4ea426b837e098211bc0851ba106a611b818f0162049c035807902d50646012895f04d608dc0c889b3030a24ec0c7817f04ea25e4044812b0162115c0d489ea84eb009413a89a112be09ac11b8185127609e44dd802524ca275213cc66b0892068c0cd4275804a257c0c2893b04ea26ec0d184450cd6066a13ac02512be063c0bf833f04db1cd4476426b804a257c32f8f7f13a906a60d489ba84d306940cd4265895a098606b80e9005109767f185b084b71d8c2d8424f815e08546c28041005102c633a85930cbe08941288f471782017420b80b0802f044400b423982720fdc488422b8cd6088c2398471108905f62cd81c702fa44da107c91b020f041c0818028840b061411f91cf25ae102406b8d3b019600a420386271b0a093a043c459010e093a0a5c1d308ae197c1278f47038a1914087814b0371074e08392f08373015c85041a98cce111c3ba81a703420f541ad928c832b01cc93f8600832719dc085914082430d5c7c54025804a08ac23684730352199c090822102f221d40c981950c0e09a410285ad0b56067c3ba816702e61d747de89670e2225920cac66702b62204012822b20a625c47de819f04d2068430489b924ce24ba0c9c1a90cce08ac090822102b61fb40bc87df004a414c2268989032624bc6508d9313724ad44d54193824211340d48667045608840ad87ed131205e443a8861045a0654012846d08e611bc30384db04d208142d68081033e06bc3b98167041e0fec1094121a5de06a433380250456414c0dc89d912aa181c32d8121047225cc0c98930837306a433380250456414c23684730372088c0e9886510d221fc43c825b0cb6048489d897102ce181c2d6425b804a08ac829847308de254c49e860704ca3ef20e9c195004a11b4238851b0a3a1c4c05b92431282406449e41b983520654012846d08e205e4432851b0a3a1c3c38980b72486250421a834d233a1a1a0d4c02504be06a44ae825d04be009409089770446490c05b819508da11cc238888910d6147497789e4835306e4110847108e622244358195004a097c23692ef13ca06a428e851b121e02dc064870f06ae15f40ac899108d20abc17c41b984be10c41158195004a)) (q (ReplayFast.packedGroup 6 0x11142544159814a05620d0c3ef0341121e5e380c91a31120e2178713178e03243ef87e5128e20f4409925685f710c4853889702ce02dc1d08c4d05f50fee24583fa886f19cc21b861523f2406c0878109090e055a1fdc4a70c3a15ec1fc848284fb12044ca83fb0e8e1cc413e44e38122055a0d8c57b036102d646780b489c308a48d441ef830207ba245c61509150a0e1a48282872f08948dc438b872e0e2a18ec45506390c8e1f8832289b70ff47c2428f867e0a3a177c34905dd09e619f827889731e5c2ca4405888e10120cac4e1032905261608148880b069c20244b18e621df425590c083b3129c0ec44a982da429a0d8c675094e18742b181b11a39122e2c98673094e15ec82f91c309e2122c06380ab1e6106364ca83fb04f905f65398bc71499041e02e85e28163197c33a80b101b62f02067c67502fa063406d80cf020e0174128420f8ec60f541ad81710c65063633a817d031a083c02e810706fd063621d818d04750dfe7a3841306fe2f02252cf8d1f3e1cc42b241d98c3a07647dd44a385660ae402280a8800f0b0400344938ce60da67c6836925010cc61b6833086d33e3492342998f3242920b0cfb714520bda003c29902c2001c212416186d20a6c0b0441983ce3a520b2c41902ca233a092ce5d1e0604946fd448f808e010c2e6448780de01cc93e448589ce494a15ac2730569120e3ca84f1090613d219ac793066a1e52241c047251d07c60f38dd483b7076c6ea8de703e237ba237c64f08dd1206339861d0af6129c3a3874923861cc40334475a21e1ba219ac6d3018d01d68168075066911ce8f58011033111c617d86cf05e90dd62c9837488df19343ac8424816b00a418680b4854f0b0c1534387870e45ea236c3fd051111ae26c84cd1c0111865ac8b5708fe2d52045c3d90115117631d8c9888a319cc07f8423815612ac1f144038eda1e52200d2f501f2085a1ffc3f31fa907662bd910b03b10fee24b86d10e190fde2c9861526090e3e30a91d50c2a1df41c743eb96d62b546c98b4087c713f42bb856083b315ec253867303b20174088927a870707341c143e18aae17aa1efc72b07be12dc25c43df9dca13446f5438381120e0a1ecc22920f50f5e0238051042909fe13f86d687070e0c06c802881ef03dc50689ff02da28b21e8c26f1fe10f1e17d82f9009e233a1e1c3810475074621e8f34839307440e4802887770eec5f843c18c7646aa1ddd2871a590e0e1c1802882d718540b543b78a02015a1d7c4ff0a890e2e005838a874f4b9c34a87ad1e390e0606a8380874b02242cd855925010e4e255877d0bfd0e462cc85fc85fb002c17e438f8b2603c4063849125810e0e467912a8703039c02e437f8c7a02d21bec43d1f0d0dee2538fba86ef48bc94041b7838206da186c0d5061909f6033827d01fd0dd621e863b0b36050479a80e703310ce60399124866f12b4756406d81523ec40368250866b12b42ff41b7836e00a2199c1b702ee085a198c8cf08490ca621e865f0c2a05040d48f34864b187c15592f5037a3ab447b905d00f218ec01480af028102ee0de83fd017636e2191c43d1ad107662bd81d8863f006c0078198811b19dc8e4808c863b0a341f29142863316cc3ec8382862b006c25743138e3600f216fc2df23410c3607380288337165c0cd43098eaa058c2cf430788aa4ac2179c6f50f050a3e147809320a90bbe1fe910085db0cb493b42e988a64aba154c3fd042d04ce154929f02650b9e32d862b24dd06260c48216855710f41e040cb81aa18ec06680cb02c90aa65bc8f7302650a261a49152847319dc8e78661002e449c11c8bc0850b0b9c174842484af03ec12b427581860b12125c7971fb108ae13986d6804b00943d741458586037a099c28902662a9c1428145068209d20a2c28502662a9c144822b155e168c52d834108a21a4454b814514de224c226866b0fbe1fac125857d0e6a03ec2b2846316020c9a0a2c67124a21a1c0a2428582662a9c1448a8d04560a1401d8a6f01fa49b452d82cf0fda1f3c97482ed14f90a161158a8d24da296c55782a5050a29ba152cf6511250a16557926d14b619c4382901924a22a5c0a2ca7d24aa2aca099c2a90266051213ac587222105d62da817482670a249778289026609d41a082798afa444213ac22b04ea2cd413c8afb01fa0b3c3f687cf17d2285c50a82a5169a2e040b3843505160fbc21142798456114c1428687055509d6115889301861f7c3f287e90fd6204c46f828504ea09e41f1834505de2e743ae82eb05ba2cc400f82d516710b76314879484eb224c3f488df0fca204c2188aed0afa007c57e82d515f218a41798aeb04ea0b72179c34d0e92068438783ef0f3a1d8c57742ef91322c0a142c67108a61c14343925101ea065c1428e188557030458d428582da05bc5a84133851204cc142425b8ec645ea099c22b0076161c3378bc304b618a456e808505da2b0c1778ab9089a08ac56280fd11321fc43e6881b057e0cbc18c81330e4a02dc503890905563e92176c587069a1c843a4428595c615f400f828505da0bbe1a0911085db08ac55c8ac511321fb440882ed05d62b0a171c2bf065e0b8a176cac504562ae444c87f311d61fb446a844b0cd615f421a834d219a1d1c39287a10ee60bb45d287490eba0b5c387917b15950bb655c8ad10346) (q (ReplayFast.packedGroup 6 0x3cb2056d097015914d604c8d8083e3078c0f84045808a482a299c9950e8e02ac38e87488a630cbc824452b80b21d02051c61f01450dee33985792595028e051837a8a530acc00691f4824719d409145278ede0512292c677021615e485d8227092112e607287210a821a22248c73109fa12e405580590922410228fc3f306aa09dc7f842658ef63e4a091c5770112099497590570e3a048a132c6610cea13f4044889504ca158a166c223088a32843f687cf0f460b3444b451586b6110c8d0917e8a0f08743d3879484b3197412c45038c2e2f7a27fc42b0ec644d42c8860725450b8621588d505c113e627c847d0e950c5e07d831689df115c0a344e388d6138a263c0770ac911ae263846b03a5131e26384d309aa3812273ce0f1e52130470344e39c063832249c06b1106427a241c6ed0079118e1c4847f0c1a20b443685b282a716040a9444fa40e00f2035c66700d50fee1aa874887df0d9c0bd9282875b0afc41e43598cce10143ba81a70a0d0d2e2c084fe85f711340d78775203a427a16ec0a11eb1054e08481528587160495e428b86aa028482a427d8a1a16c213cc60716dd08c602a8150837306f48004105858604120d0cb1301922b620ced1e310fa24720c3c68317a2042c5f285b72236221a0bec35509dd041e33a81068297042427141218242061c0be925b02962a2480c8a6b033a27f444c8345153a1fb446a87cf0cd611241a684350afa49b400f8a57155a364c54a828b07de09f42088413026606bc17d419da032052c535834d0afe1a1c234844f07a62a749348619152a0c2c557414b868a0d2c80c834d0afa49b400f814b149227bc5328a6d11261f7c0ce827d07f6298c0cb842714d205cc2b78738833b23842be8133209e427a0a5c34d06960d142be82530296067444982a50fbe2a0c3f582cf06ba328407d819f02661864937898b07821cb4063419d82960d34936834b20320d14335844d003e15f44fb89ff033a186413e83fb24de065c4fa80f7084e27ec31d835b0ec6429c23f849316420eb473a419d868a27dc226834d02663e449118775033a27d430281a082970d34936834b068a1134111801f0afa29344f68a5114b222643f687f311d6052c30c827d07f649bc527842714aa18ec215835b0ade11fc24987a31e020c0c784414b94a2113409981b9035e427c0a5872508c629520dcca510eea296a0bec187024209e495b817d14f22a244fe926d01ea295c0608cef0fda22645358705003e065c54a90cf155905f695b926d01ea06e40be82dd0462293453087130ce21c144a3925115021d8c54542dd9496297c338870524a2065c281423184620cbc1a98e1e846327bc338870524a2139a0bec1b9046229cc0be8a4d13e61c4c3f2894710d61d7400f8a8b24aa14845408a8707de0b72118c44d0cd606e41188a4b054a27c2118c223057e14544f684310e26225c4a384830fbe1d744fa83f906a620f41ac82308a2b14546944501857e120a0c3c12104f2061a1a7c5011941061e0c38aa284a71c7c3a441878242094c542834f0a3e299c4fc857d003e06cc5528a530186224c3f2886b030e2a84290870f05b1061e4fc851f14ce15f40d98a5311261f7c47080c30896076409986670692118c3a487250e1e1e840c389468a3f27e400f9053253a2a9455086050c32226423f81330fda164443b85ad0b56059c3ae87630e062a4a28dc7630f490d3e2c782d90e3e1c3c1a7802f0e8e492c5298431003e02ac552851f0a362a4c6c987631fd9147e1f38061221e1e3c30286190eba1da455384151525147605587468a370fcc67f8fc31865094e090827904a50b1e20582c719bd121e38784fa886f18642bf44279d7a1d22185c35b0e0d094e090825315462a1453b89f9057e0cbc2be842f0e260bac243880f14a61fac0d9889914cd094e5518121150a29dc185858f036619c4129842f0e260afc5528a5324aa121c549832d0e920fcc904839e86172a1453b842f0e260afc5338223089219ac93a8a53178e032424384830fbe251c54987eb11c21d7416783f306162672090caa920422aa485c8aa9024229c42138a99027225f45014427824229c453f8a8f057e2aa4558846514ba08842258482824329fc5478aa91562048454c81390ebe280a090c44904460afc213848314ba048454f835b2342211c41287ed11be204c6508b9d05d62adc3b18a030b022ad41ab84368243088c22482bf0906297422781211406145e44c85159c6e0baa281ca75219e29ea0e9cf251e5e133c70741b9837203140618a4a837327b406489f08297181c0ce410f821e2b240b88ae0821f05b40b78b4a82070a3425140db8fbe140c3f1406b834e1dd47af405783a6052c081806b0372015c20480db021e037c94145079f023d7a281c879044220221d0c0610f1d0e7e01791790e4508c6216843324e60e84133816704621f9440982e487171d8c8d141458872089c22b83dd06c24a4c394839f1ac235741c58061028914063f988eb213d056e07d8148828b0514628402d87ce0cfc146802b005a25bc0ad90b686e30dc48d04351a05e43440cc412b88ae04aa134c35104d113fe398874689f70cfc3a144ef8b1a0562276c03101e113ae19f87332145139e07b81971c311396272835c86870d0c39a85810e8d001e005800689cb067c3df448b8346) (ReplayFast.packedGroup 6 0x4cc30f81090056008c57b4109804204cc30f80190056187c5898b4516e62ddc06287130a2e096c59788d311b61cd43f5886b06ba0b3c290819f01f60ddc5b7408b8cc21ab408c8113011610741c240bf853213b205ad1cf042a44c406b81b681671984130802903de0902056c65f030a164c96b8617091e0eec19982170382098203cc4e3050a01e40e984cb1e4d01e626b8f2280eb363451c4065824a04a40988dd2804b3e342638f9e803349e400c80210266009419d80bd22710096010813300320aac2e78bf3036e0cdc014401980320092015c66d0dcd00960108133004a1e0422d80bd0ef21df41558f3d087a08fc30f822501fe00ac8f5836d00ca07048eb80ad093202d2032d1eb016602fa015c3fd0556008409982a7036e00943c0861f042e086c049802a804b0084099861f087a0894192802523d601d40328141047602cc31f83c10386080c22d8078804b008409982ab0c3e10f415381b71d5a4bb41e08f35095a009205fd02d05fa0cc205ac787222a042436b40ad90e6129c7dd8ffb08dd01e621287530f2101960e080791d5900ae21e8225030205dc0128651066100960c0817701690086012825500ca00ac961918b00420fb405f83f5004a02b40c1843b03ba41b411a40bf87ea0d946be406580564b0c71f80d5049500ae173802500561f545a2402b804a1f54015802500ca1d743b18b770c4e02e61fe879480cb2d6c19f82550e6a2bdc226877500c902562bb8b772196096a015c02b004901960d7835b0e861c3c8bd88d30fd620bc66a8ea307710126897828d08da0192015c3e9067e365c146802b04d900961738f73004a2d1401cc1391471009601280390cb604fa01cc039165e0ba40124039804a0ba451c801916260cbc15f817b16ee1d8c81a823916e50096936900915ee28e459782230cd203f4224802516260cbc15f81b516b60fa401c92d716ee16443b1903516e61984898824102ce102420380950ec621dc170884109f216c201ccaf7165e28e407e802516260cbc0da8b5b07d200e40248b77030a189c1f7826b042d012606b91cf0cc202dc5978a3901fa0094589832f036a2d6c1f482bf089219a42c887631fea1c3c024816702ee098405c881920921c9482640b990ee16bc3028f4c80930afc22482231e6a10242038049012b1fb440c9069049901263b18877053609bc2d78e3d0c0a012410b4039816e2cbc58982bf14720cbc57b844901fa088c2158b731a2a1c4c81a92150ec60dcc1bc8b77030a38f2012cb2f089203f43348223087a08fc79e82ab16ee2dcc012832d07fa00e43f68cd5049a2d6c0cf80b9012a050411d816702ee233c1e382f508e21c3c38c8fbf00c213fc1e68b6f054618b46de4095812a05dc18640b981260e5a04ac43d1e6a084c31d809322660c3201cc7630b2221dc46a8841037e096c0b3850d09b609e42d54025887a08fc5bb87630b223cf45b982ab089203f4334822313a206d45ad80950476059c0df87cb0fda09340cf81ab035a0b7c09b80bf01720094429825d1116211425c887911a6181c2d8803904b509763b1850f0a220972106c5910c0a18b425c8b6f0a2213fa09bc3e9041a0c9c09b42df8ec60b7c445884510f2234c2d8851304b50b7e3b1850b0a12097612e825a841b2dcc5bb862d16de126423f83491c7106fe3b1887711aa21042d8850d04b506d62248223085606bc1ad877519aa3d0c3f687f10fde1e8c40d8833061e23ba04ac095036a06fc186409587d2035405b8f3d16e610f411f8b7705560b7c3e5837f02ee0c34106821b012a02041b8420d841a0d241cbc29320a90dfe1098217010218b41b8d005026d0b7e3b1887711aa210412d850d0b62444c2d5429b857e10ac40882de84df20441b8424b87ea09bc191834924e22e6a0c4c7811915021e31383e9037606240434007887a08942e7873506760b0422a824b0a820a6c003806705ed093e97b83ef05de0222102c397026507be205912a81970f9c1d0408f865e18d200cc08f02ee07bc10280190619023e155808f082210f411d80cb1e69081633b818102ee07bc044837e82f70ff411f8627030a081496b8407043a3ccc836824f02f50ede055874283370cfc6bc414d8e6a30da05dc583029a1224312819b09e201cc1308ebb076e3dea011d2f5017606f40114317862e4bda10cc7950f2641847f58fcd204a1e9c10c45559fd63fc43c9878f0d461a5c8d7454fa3e640ca1c7c2bf22a103c6113865d053200c42c98615071e03c42e5454780d21e4a2a2c2bf0fcd01be03781d48a830cec7b8452b8aee14aa1c2c1b7259e00a2119c385046514f630a87670f19043608686ac8a770884280451b8b22146a25cc763236105ee0bd92d682a702440a944919f3e0a2a0c5c43903150dee3908fd706f511ae2bb849086f7162425c42858c0a11aa084c00b05090416084837a81a30344082420f8856083a1d2c227074900d6363803489d313a448b4095812a3d2c0144377894e0dda275c28d20c1107e1ec826087df06d41f743278102086a0bdc627030a197c82d85cd0ed6330a043c08702f6085a127c6431e8d008e0098181049e008a16ec1bb05b908d619f8d9d09d6107c0328235064e1044151839c815b060c21d822506c211540568bda846b0cfc11a442d885a346494c408b8ce613f40454539897e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c6b88b23065e2c2408c872102aa027c1de801b0b3605ac329819702c9050e01c8acd00aa008c54c81b908a6047c0ec814305aa2d4c0048b23065e1a1c58440f180722b3402a8023153210c408f80f1164635c45a7818b227e050a078c039159a01540118a990862088459f81b9023e110c0ec8143010a062c5a780f116a605bc50b860d03fe1f7c3f1808303ee40841d583ad1611062e42d80c3031506e601c8b4500462aa456c8be90fbe088421592f904aa2cbc5ad80d322a20afc1a48b12833b05542f1416b886a0dac0ce827308a105560e38382822f05bc5a94115818603140d540ff96662c5c1c78b6280ab03e44be805481f3402451c4039807225f408f805480731c1401c40cd892a117202dc0ff06920ad2011c3fd0c3e06f433a92f50436085c0888043019a1ea4342861f004628f456c92f9147a2d6c4db8a3d165e483451e8a3925ea04441fe81bd0c3e085c07c811700b64bcc2208a3d168a2ddc1ad8151022a2c4a0a8c42904420afc060883d0fbe478a08ac61f037a0aa40de861f07264bd408b92f3053a104c2038675017a054410582890692045407f877917e5054697a86750c3e06f41c980bd037205442a9855f0e810546979841725ea19d430f81bd072602f4756928123861e1c31d80ff074a0f5c13f40d3a5f2034c0de861f136e05440aa8b4507ea10020aac36f07fa08620a8c0d3037a187c1c981510c3e26541fa840301fd05464db861f037a02e41fe816b0aaa1b4c23a40d396b62aa40698b4507aa0d6c02a81d916de02142238675044e05545b9856f02a22c4c0d88b7702d6067c0fa832915b105ae30a80310cea02f40b587490aa21d0a0d8c42b0ec605c4231415186b610ac0628713011e2cbc004815082ab10ac2bb87470e9211ac387815196ee05c402040d382720152067c0c50e26356417540558cea28e408581cf0b020d0c02a820304a2071c0e680cf02aa034c1fd83f3073d033e1aa8a388163094c28e405581622b6451c810b039e0d0c5978b5b088e16049068aa906aa2d141ad816d0862088433a825102aa071c0e680b700aa08bc7be8b12816328e408581b116de073c1a18b2f16b6111c9068aa902a2033c0588b13168a2ddc15f860d041d081e4498b7284070344085834713022f4420981c7039a017413d823082a303841a3810b01a22f440a8809900b905662c2815883df1b2c3c641b596da2b5433481b483bb3a2c6fd81e91e31074e0e484bd1c2907260df81c309a612ec70541c389ae135429c41bf89ce3ca426c84c31e5504760df83a70d2a04720e0cb5b09262dda0dfc3a7037e132c2598e0a837f381425f8f20836f037c8688028836b069485341ad8ec60d6c1ea8b208357402455f418b9e6e0b4a0c1c6592551056e37c8dd703da397a054cc5503c2321a025cc3f17260784636404187aa0d6c3b191cc802319dc22b8f470bc607140448aa9059604e45a2801115b210a40b680a9016e0104025804d024e08bc7328dd51cc21f8c042887907162f62054c0110cee115c7a385e3038a02241388139168a2aa456c816d0692046417c813703062dcc38c80c31c32065c02183e700c217a4227401182722d1433b84571e8e178c0e280891c9e2aa421e812b061a2ddc11d88ff009e1c3c6d14007868a03ac5b992f915ee001c56c80c3112e1f7c3f58899059e056c5974007868a4be409c8b4515ee03ac5b9811f087a001c597889901fa1fb446a80a901ce2874008823b16ee385c028825b0a323932054d2f915ee2cbc07e813906ea10f433987811552047c0c580d50392180c61584ad16de02a4816823683172d145b9823b0482197c5bb902f08e6096c1e08c2b1c2e14648ec8e4c81d70d1408f81ab01da03640758ad9031606b409987810c2a072487f41ad868a2aa409c8b45035603b456c8be90fbe1fac07580d90c8e2bdc22b80df231906ae1a28f3f03163cf456c418b868a04e45a28aa917d21f8c43c87df0fd605b4116811f16ee065c1c581330f024be457b800111321e7c59787351cdd05261a28a3912162de401081491fe62b642188af7059e1fb43e7885b112e32d45b9414981f64bdc57b80fd02922cba00cc345147204e400c8ad9168a10a41108b2f03162ddc0b980c3045e1f7c3f187e910f2237c3b1825b08422de4333859104fa21120c5c34507de06ac1b0818a835728e400c8ad9054a2bdc22b81bb013d02ce31380b316ed0126024877b0639067621a834d1b1106461aa82b8830b1b343a440ad832202b205ec0bd0722019a0c1c409185d06063b4878e82f719a40d282c882ef02fc7a2413f8e1e23fa09bc71f22b104a63cb879900790496909889282330d2439090d8822701cc2574109823e006401083f10646060c099836325860aac06a830d036e024c10940b59f6e0a5c8f240b38b221d8c0b982210c0a08340ce40ad8b024a9496f885707f502563b186070829022e01081330c3e00ac04a8bc30115025630f81851a5a164c11f92d7071a02d420480d7015a081c96682590f0e01cc756408b803200ac589842f168a473c01081330c3e008c57b8223011601d4597844d01fa0afc2108b5b06b602cc9128725012902ce5a2835b162610bc8e7861f11a620f415f8b2f051e0cfc1fe80b90666443c8ef906101660c8427d402b804204cc112802b0cbe02fc696402b8042) (ReplayFast.packedGroup 6 0x7c5928b6316aa28c480c8af111320a943f68b5d0f9e1c841d98896803f2d545b1869106822cec93b8a9b17d21f7c3f580a71616007c5ae803b15e20b3c1ae80fb0d5a452200fcb6324aa007c5af40a7a4b62d5204fc72509f502666c98f6f04b502560d08b72811f10bc5894089968a10a456c4071804604ca00dc11f003501762bd80a708fa0cf202ac0170265013e07a8e1f0037045400d8b1c803302941614011827216a45a240078032197c5bb8a3902722d143b1808b155205c40038b5b06b610ac1ea8389105a21b49708b790cc22dcc02087131626023c5b783490901001e51c8139168a006432f8b7701161d8c3308b7300222de43c092f9000e2bdc5898b9d0a2e234c59787eb09c9004609c8b450cbe2ddc554866116e623fc1c5871310ea2c4c3f5864700222bda00cca390c72013c5ad8139168a2b641f3801916f21e042108793155218545f486630fbe1fac02a4019809e2d6c1f38a3902722d1456c84310442199c02e8b770cba2dcc42d87df0fd60064554864715ee00b4597805b0a0200445894019886228e442d87e911be030c1f38139168a02cc05c910f0eba1dac4a38b9d0e1e2c4c03182ef003101762ea8b4515b216843b180950cc610545b786050d5631dc2c180a708ea1b4427b40559472005c57b82cf113203ec71a8b2e809f013c56c8a3900aa198c5bb8139168a0d6c00b8b79088e35c404a8b2f16de05441418b1280ab19745b9805503722de202acad9147210c442d87df018620bc40b88e102722d14218822104aa2cbc8a88775080a427c1888aa9076a0c3c18288ef0c4e0f4c806819f064d013e56c8a3915ee01545bc86691942013c3f6865d0f9e081a02acad90cd6013c32e8b73054a0024597404f82722d1456c866316ee364c3ef87eb1a52066c5974043837e07240e181d31c1100e604c92208063196427e86b48037006c52180c91421006e06280c115c9005e12a81d90036119402a86750062013c01c865f16de033c021855f04a2076401c805500361194018865f16de033c21e80170785010e00d843d0c76005c33a83c30e5a4a0430187890f02031c1448fc302d100e60278731004600c40ec80170036119402a811f0cea089c0bb8b6f019e10f4021824309320e0402e803900e219542cc80ab00ce08aa038c72d0c96155c2a592810c0604743c480c7206601c414440398036005c21e8243070219d401c864b0aae4a043c286028073017400d8017087a090c06a8043044e05dc01c867507b2027c8b380890052104c38f86d3095a1cf417b405d8036005c21e8243082e194404f404f8062076400b801b08ca015433a822700ba013c32684170ca22dbc7d3809f02ee033a04fc017003619d4021838109c2027a02ec05500361194018865f03b22dbc02e80ce811f05c423f860d0ec60c6202ec01b08ca0d24069405b88962cba027c0170036013c02d823d0062089c33a86550a0a0174026802303b2015408f91b50036005c41384651e8e156405e405d802e006c02a811f01e601741218409080e4b3404f405b802e074400d404f802e006c325859b009e10f4021824301120cac186404f80aa00c400d846503b2164c0678b6e808710f48b54031803619d411384fd0cc215dc02186550062166407887408087006c33084fd002e19d432687971f4e035c074805d09c2048a018c7310e5a15dc00d866109fa19d411383d90caa166402c803d019a048a00bc1d90086116420b8023007200c418f801b08ca01540478b6f019e010c22b801b0072008c0278459002e3e342558055023e00c418f81d90ba6104c208834900b60df42cc87790332046447b408f8cea089c27e86610aee107c2a1404f8086116422b80171f1a008c02a811f007200c418f81d90ba60adc251804f06920a0434c83350086116422b80171f1a008c02a811f007200c418f81d90ba60adc25183490f4e17b43c740178046015401c803103b2010c203801b0cea023c232825101fe21ec00b40ff823e0c7c2e98e450179023e232811f038e20ec7e880bc80870764021801b08ca2dba021c0ff011e014402180790d8219d42a98f46819f2cbc5bb8b73019e2c4a07fc61d011e0144021801b08ca19d42f185ef017b0f7c5b7408f804600e4018916d020d00c600d86150cea063c0bf80890cbe06a45e0401ba5f206e42298055003610ac0a1815502ca0d6c0188ae915ca111c0ec800915be2b1c2b78687022a06ac389808e8063006c215822102ca0d6c0118143024201545f487df01fe06e4223883d057a05545c1861500620f540b6823304ce19d40ec800916fa2cdc04282bf03ea2c740cf8435069a02f417b40ff8036008c0a1812102ca01545f487df04420f540aa842b0372114c09a81d916fe002434380fe826b030c5f487e50f9a15bc0428135197a07d20b2cad3044205545b3814316ca006c0dc845300122ca422585010d0e2c320aac0230286048402a815515a62d9416a81d916c50556011801b028604843b1835b07aa2c8457281b103b22b7a0a1c1430372114c33a834d0e4243640ce4143828615dc23c81b8828706e401c85771ae2114c33a81431f1a05546a6873b07f214a20aac1b90abe11da0a1c0f10b320f8c39d846708d210243bc85f902331e2c3ad40f18e3a108c02c401b8372114c02a80390046089c078832d0286)) (q (ReplayFast.packedGroup 6 0x2cc0808075013e059c0458ad902e62ddc0148b5b06b62cbc57b80fd08922aec0448217033e091c3f687ef0f4620cc18189450f2500a6597811f00fe022c56c8af71e9e0f941f78503043a04cc04d8ca500521fb43e7801116e61c8406c8726813f0124059811f00fe022c57b8ad9165e3d9450a4049823e01fc04f8101065a0fa402484eb0171027e08f807f011602cc0bd813315ee2b645a28b5b0cd232841ad84450fda1fcc3e788eb00222dcc076818916261e84390809e82f7047c03f808b00122ddc5a28ad90e6a121c04c410185da04020a4c021026504be775815b1da902be58080ae8213047c07a801b025e39246e7855302fd040608f862b0c3e04cc01086270c0a047c03f8b4515b2146c5bb40db879e05ea059d29f065a49dc12a811f00ea062c05987210aee0b62059c11f04aa01d40848ad9044204e45a2808916e600443ef88e1002e04cc33380b301b62d6c8a88305213d036e1fe813905de047c0ef814925ee036c08084748317095459741898eea2d6a0c3c49d024d05fe71281371c5505ee58083cc82ef42cc6858196826b1e543c981350e8d05be0298151052105ae3779244826b1d3c2414127826a3b9477981271db104d60b5813502aa3b4a0b5cee302523b5a0b4cf0d1e22049c78941659e1604d4783401f899e007a0adc4d1003d0556266801e82a315bc00f41478996007a0a2c4c9003d050e305801e827f181c00f4137898a007a09ac4c1003d04c625f801e825b12f400f4129896e007a093c4b5003d0496259801e8247135c00f411d89a6007a08dc457036d046622a8188822f0b041634115814a0642015c11f0055041e1fe89e282030d2409b408b823e022a078c5f5061103b621882cc816b10ac1c340afa3ca01aa042c60d003d01fe09c80f880cb188433d867923dd014e042801e806f467c00f400b80ca00dc0058053132e02d426e86d50dee231414f807f02ae03e203fc00b0daa014c4cb80b50cde408c26f84dd0cfd019603280af18fe002c0298997053e02d48fd81590016014c4cb829f016a00dc03291fb00fe157426e84df0cfe03e2057c00b00a6265c14f80b509ba1d1203fc6590a6e056407c40658016014c4cb80650b720a8400586d500a6265c37b88c5016a137c24480f080cb002c0298997016a122426f82a10daa1bdc46285c501e100de0058053132e02d426e86d50dee231414f812f006e047c02989970dee01fc36a800b00ca02bc01480db0a6e03b467085590b3a157c18940ed80a600dc03280db0a6e01fc05780ed02022bfa06dc11f024240a4084901680cb014c4cb829f00161b5437b88c5016a13743ed40378016014c4cb80b509ba137c15086d50dee231414f8107006e045406d80651d6d045601b800b00a6265c05a84dd09be0a8436a86f7118a0a7c0ee811502623c140f48e8881b7049c0ed4037820e002c0298997016a137426f86d50dee231414f811701b61f6c01b812703e607b473c41178016014c4cb80b509ba1b5437b88c5053e1f6c0058053132e02d426f829f006e04c40f98ebe806f00dc083c00b00a6265c05a84dd0daa1bdc462829f025d00de029800b132e02d426f82a10daa1bdc46281db006e041a08ac00b00a6265c15086d50dee23146f34107824e375a078c21d03b6048206dc0db03e6106203cc07909ee007a077cecf1d92392c8638eca81b738340f58dde81ab1b347f040d3827240245a240cf803e02141658139045a077c08f816d019e37548598dce819f153c70c8c5d0ba5033638e805902524712053ccc10d8603ba021c4f50086007a035c4f3023a007a01dc45701d2051a011c47f003f40245b7801f0c42402494e8b6e803f40245b7929d0c0a40240118b6d0cce033c57980f1014e2dac0668a3516de034c550803b16d223e450b87df0fc6036c43f887900d62f841c5857d003e1d745a08e27028a03d2069d0090c562dba011d009019e2bcc0668a3516de03c40538023161e186406a8b6925d21f9440982eb1656046c1084023a0122dbc30c80cf15e603c40538b6b01aa008c937857d154218ec2589305003e06340d68b40819f40240678b6d2012097c5b740cf889a03c4053900916d6033c0bd8aa0819f40240668a35019e1fb444c82cf165603ec8048b6f0c560842067d00916d6033c00f80f1014e033451a87cf25d22c3c07890090f9e0fac21c83db019a28d45b780a70c56285444b816711f245bc8f287210b0e4232067c5910cd603c40539009019a28d41228b6f0eea32840d7834f0fde1c943d985e5094204b406940cda0120454579810716da033400f8447019d04568048b6f0b1e19c40c38107a01210dc5b740cda0124824579844d0cd62dbc07880a70b1e4b440678aa116da1e0430c80cd04c6067c1648b6a819f175407880a720122dbc2c792d1154206d4840817b02ce2d040678b6a81ff447c8a240f3855a141a06ac0d516dd03c6936900916dd035633686191319033e32b8621019e267a069cb69024a2bca067c63b25910336336845e81931be40f8815a817b02f452e8a9902e62ad205ed10d022e2b32053d00915a9007e5aa801f16c610dc5b08b63003e0d5c2c792d10afe49a454d862116762d7c09f8748803f2d8c00f926d159d007e5188b63003e2c940538b0b25d2030419782bf0fbe10b43f5871316ba00ec44c8af0814f) (ReplayFast.packedGroup 6 0x36c40148007002e19dc05587830d421bcc1f1872306920bbc61b849b01b100ae1fe811f001a189c3c9910f1b62018c02080b90ede022c02280071fd60d240b28029002e02ac1798741056e15b42bb8081003600aa022c0ab0e82004457b4041823e003431383fd221e0edc01ec3fd069203ca01dc11f0266413c8914037a0122aa2015cd2f112d007e0178134802300ec008802b24ed00462c0802b0afa03e401d80490aee01fc045804f02ca00342bd856d16e609d400880c3006e03ec3f2873505823e643e68407027a05840408eb9003e189c2b3402b80560cec2bb85810afa03e41a9803b009215b403f808b02ca2dcc01bc0f904ea03f4597402b8aee16042be80f906a600ec015833f006d00ee804803d0b0215f407c8577024209142bd800d0082404c0228b2f01fa00ec70b807516e6030c14381648077160407c857b0ada19ac01d4045807a15ec2c0857d01f215dc09080530ada0152020c5810afa00f407c8577024215ec029856d0082011402ac0b7165e03f415740458afa1604006865f01f215dc090857b00a62e5401e856d02822cbc6c680fd00763744334854d0409010603f812101f205940b68dd501fe01046e7403d8b0215f407c8577024201fc2bd80530e6a00f40b280d302da0cfc0199009008a375408480ff225e373c08080c303ea068c5b240458b0215f407c8577024205b40b2857b0ba640cc70c804181862dca01ec5a30b0215f403f800d007a0404004813316b60c2c5a2403d8afa1604006865f0aee045c39a833f060d00ee029813a806f160403a80f90ada059400d80f5009e0b1439f80fd1c5a2c143898b36806b113457b402d8ec6096c05a88d904ce20ac952838902e20482013c16502da0792003d0b5000d008602c82950a51001e01b80210b420ea40038027168a01fc12a805b0a4a00165898b2f057e0594110808f012a2dcc94c87130fbe1f944a3883d10261d3417286c7006a1d94002835f117d001e01083f716f2199c01b8b1300762aa402b80f907ce00b46c6805b165e001c5b980c510920bac3ae880f102a1e3c3ca88e10f6a1dcc312816f0f41001e016805b0076008402b83f716f2199c132803d0ee61dfc0348007103623a43d087250a5500f61f3865f04ca1e3c3c9876b0b7a170401e840906ce090c074826101ae072c020403d88ae335c1e483cb052a071401e805904c20eba013c037004200ec554816517d21f94409804504aa1494597816506de023c5898aa901f2030417180cf0e1e009a022c165006e2c4c5b9825500b614ec59740378042099401b80f906aa01141a58066808b00dc07c8581006e03e41aa805501ba0be4085804480ab00dc07c805501a2037a02ac037032603e2020d2e5023500de01085270076115c5548b4501d62dcc33b812b20e605940b680fb02222fa406185e309de1f940e287cd008215b42bd80368083047c05981510c4a12342f8807919ee386201dc03b049e008201dc03b0042189c16e807f07ee0524044816501f20fa402080c11625010602d80490376115c44b87df102e2cbc58983170a8900ee043802182ee047c85a800d80fe2d14006802100a9001e0168b2f000e115c07c80eb162619dc2bb88950e8203a406b872501be095c298402196ee008455481710ec64b8443c88d911fe1c3c020800d00ba001c22b80f900e22dcc0758bf7007501c63878713162610f41a48141077a039c0468f3480bb2ddc0b292f902661aac28d403b96262e745b9867700762252020c021001a2ddc5ad8aa906b20152010c07f001a03e40458165168a2ddc03885911b261f8c43c81730ec6146c2d8805d027d003603f80f9001a2bdc5bb8b4502ca364c3ef87eb11320264597870f0e6a13ea006cb77168a03e40458aa902e22bdc0108133000e10ac3b1800d1e6a39c411e8409080e10f41788e6100821e041f383c902320a4c597902d01fa38ea020cb450ec62aa40b8822302022d6c0948040801b2d145bb8763085603e40458aa902e22bdc0108133031e2cbc0c8800d16b63abc1ad9172801b063c59780f901160084099878108aa0f9c006419187a604043c08455001b0cfc146800d06a1063e07c808b063e2d145bb876308562aa40b88af7004204cc18080fd113211cc3f68829031e0f4c0808781043e014c2e98dd0831f392c1c4835b07ce2d6a010c18f00422d145bb8af71552191c3f688770715063e0b28abb168a2ddc57b859102e6364c33487df0fc6211400388790a361d8c04c85b1027e1c3c23e850d0ae62dca0c6cb7716b607e45bc416d82da05920c5c1a7028506261aa80a5057505fe6f481451be1051e7338e6b02463752097c17f025e051c0a28dfc82ff3c546fd815b1e3504be6fc81231e2d04960a38ed8821f3a5c0a38e8e81ef04bc6f640bd817a125c36888ad1d7a043c0ef812501ee014c0a887f8824b02f41aa8426817b077c2be80bc81db03b40bf8ed9024a3b920bfc145025a3b4a0bdcb7700462dca0bbd20901f105b60b680d2804f18940bb80268287050c02981fc82d30a2c952800b8086002c03c4165a0122b620aac7510f1d04a65ad8b13088a0d6c16882db2435040604f8aa881db3b8476a81291dd503660b481650252055478740b39cce03fc713404f809e03e2015c1390055027e5ad83d516890126176802987fa047c03f8049168a))) (q (q (ReplayFast.packedGroup 6 0x3a32027c0f702460492026c131026e3a5a022cdf1025a37aa01ec5dd1c0d00ae88d8746804f002c00c802d23b201442df852f0a4613a4022869b0056057c013859e8043006401686550042162c34d8496805701440af88e324d5008e00c807d005600c40ef803c8007007c00184fd0046005c0ba85eb002100c60118549008900460088031009a127434d8697062a167a015c019005a1abc2a4801f008a0484015847a8043008401685b5008901261f386c2808b002c32a40439d963b3c0a28ec68083377c6ed81451bc100f60b185530be641f2001c183000500ee0328002806300c400140398366000a01bc14f000500d6977800280672f5c001402fa0b2000a016c679000500ae31180028053188400140278c36000a012c6190005008e33780028043195c001401f8aea000a00ec6850005006e3418002803319ec00140178cb2000a00ac62b000500464848002801b18a4001400b800618fc82c4007800e000a004c57d0005001e2c38120800b0924001d00900120044387800d01f2002c00383e7002a0594001900915ee2aa45a28005089a42045bc87810c2a1e4a002c16516ee02645a240038036005c00680f907ce0d5429a801100320624159829500b243d4005812100ce0a3415d809106de00541d4870f00061604207843300b62dcc00280ed0046168404284af0e8e198c1f08ed68033003407c858106aa09dc00b8399005e032a00bc36107ce003407c83550b02005c3a34015801a03e400a836107ce10ec2c083550e8e006c00bc0ab05ae35d200ac00d01f209a4008870f168a002c554801516f223fc5bb800715ee19a40d2800d01f216041aa87470e4a00bc0038af707ce1134132842b0446002c55480110e1e1cd41a580ab003a2cbc0bc8db10d9e2c4c3b9860505761e8404088e511ce23548d080830f3a0de41b981fa802b003407c8269168a002c55483e700221c3c2c087810f1e00643c9875d0c0a18545bb817104b6236443c85b308fa05ec27e853e8023003407c858107f5002e050800b0c3e0042005c5810142002c14540118b0205a2004c00d01f20d54008800901ca05641bd4009801a03e400885790012001c1aa808f16b62aa457b8b130446005459782bf07f61d1c1a5870f0e4a000c00b866101c6007c5bc8761038232c45a2401f89fa19cc0664017800e2bdc3358aa9001a03e42bc835502ca122c1a78b450a662de200ac00d068603e2008cb73002a2c4c389800715ee088c004812116b6068c047800d01f20d542c0834307f62cbc3a3834b0d520afc39280ab0a3e04045a2835b0a2a1d84016877316f22ddc30a8010802b00240908017000e003407c835501a22d6c57b81a30cd616041a183fb0e8e00bc1a5870f0e4a007c0808b4508560d6c254802d05f605945bb8b7901c2054c00a401f87e60f4200ec3550b0202c2004c009001a03e41aa8581003a4154005d2a50016189c31680ae803b003405080f88013003407c861f0b0212c4004810d020a1242004c00d01f2160430f84b10ce6002400e80251f1a48b48698368803b003414580f88013028c2c0861f06aa1cd400480a119b601e200dc3dd0ef6060200cc781043d005e01a8007802e003407c858106aa00bc3a480190ede001c12a83f30f1e45e40ae85250e45005e00680f90036005c1aa82c304122f4200bc01d0036005c317401d801a03e41aa801924d2006c003861d0c5a008400e801f02c900762c0825506aa00741f98535014a121464a849f00d5008600680f90b02001c12a835507a602940be8115090a055c91683c500d5007e0038431031a2aa200dc01b07e6006200dc019001a03e42c0800704aa0d5429a801b1f1a010c04880a51f9a3e7c34b83ff030d006e00680f900320d5415982770b02007a00cc017001a03e41aa80190036003407c80072012160412a835502161cc40a584a50cfa2cba00dc01b001a03e42c0800700420ff40858bd10cee491436180ed1b8a126a010c00d01f20d5412a80071fe2006c2c0803905024024056810b17a2040492280ee8037003407c835500321a5c00680f90b020d540c28bd1248a03b2008c58103de0fea006d0090272006c01b811f0022005c099800716b6027c5a2835b080a448c41a87250fba00345898349186e062a006c11f0022005c099800716b6006c01b8b45080a20d43ee883110221f3c04f835b22461c9421581a7001a050c01380bb186e2dcc19f82eb165d004600d8037023e01fc010809f168a2d6c57b801116261114111835b023e00343838eaf02661fb400491a1165d004657b801100422d6c08f801b00fe2d141ad8037013e00341a48253007602c401780c70a79008608f801b001a09941f3802900b62bdc597889901fa1fc4010881b06922c4c28b853116e61c94295877f0f3e0002010c01b023e01fc1f38af700522cbc008800d04ca02c43a480211626145c5b940298e6a0cfc019814d0205006e08f800d0c4e02e43b7808b02ca02240158041008a047c006862701721dbc045802b07fa1e4c6d8802900c2151c3cc87190e1603d421f804f00362f3c715803d0e7e38a41df8107023a389a022c62707fa443c3c98db101561c3c05c875d023e1e7446e8f3b142a059c10e84db042e024c04d90d5024e017c2e1849b0a5a02fc0cd80970ac90106015811f001a189c1fe910f0f26) (ReplayFast.packedGroup 4 0x14006800f00820324636800b003200b401280290a9200c401d815f257e0552007c027001a009400a802900e6036c01985810032465419c805d055a004c007923f006100ce0068027004a01cc88d83cf0066003401b81451d3e1e7c74e40379d321e7c74d4033800a39f2013c009000a008600680ec803f015c6ee4007809a3a4c0918e90800b001c0068025002a00a40028027004200cc00f8121115a0322019c00b003200b435f849d09321a6c291803e804300140058019005a001c0068025005200cc22b85e320e2008429180528043002c2a680208067005400680050b0200b4019804700d900ce002800d005247940128015056e0aec0198037224e1b0c8128058806f233402d878e80670c6c0194005800a00540068029006e011c028803500a900de0068029006a1262003c007002a23d4006802923ca0094007401b86aa0aca007c22703ae103420d839d18da30fc64f809d1951001e1148227001a00a48f28025002a001c03781d500f60ada003c01511ea19243208061001a00a4971800f00be006c0258006801f003c03b803709310186006802923ca00940ca925e80bb01cc58084a280b7007c1ca402380162c6401140599eaa1e3a02bcde1025a377a02ac121074602f40a340538caa40fc078878e80830104087815b0246)) (q (ReplayFast.packedGroup 3 0x5c884400180420004100800f0022000a010cbad03c23222003c005004a005402440018002001c0f0803c803f00a40068fc1005d006e07b804f02fd00660028025002a0bfa003c007003d004e0048020802323d458c80a8801f08045d68bab0021002e00a80350241001601a8005255a00340128015005204840138b01001e002c017801900260f3c039811301b61e3c35186970ee2006c02181e30046399200dd0bf0736006a011c00107621182009c12f03ce05fc6f6400f801e009c00692ab0d2e1abc01490d50f1e1dc40128b0119fd003e0068027255620040068025004e05ac00a80230e81002e01380150242) (q (ReplayFast.packedGroup 2 0x24002800300360ac4039802a8007004c000c009000a003401480030002001c022813102463b92003c029001a009401a82008003002c014800d000a00240018001006a3912001c2b101aa1d22000c009001a051c00480050f12003401280150052007c3a483550266000400c800707ce0b6401c8499014e) (ReplayFast.packedGroup 0 0x120074012800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32120 : (runProg 6 (evenMask 217) (s32120,get4 s32120 0) p32120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h63 h64 h80 h84 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have good : Claims4 f s32120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z593,Z4745,Z593,Z593⟩,⟨(R u29 Z1473 29),Z6104,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2240,Z6840,Z2240,Z2240⟩⟩,⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z934,Z4966,Z934,Z934⟩,⟨Z1733,Z6256,Z1733,Z1733⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7299 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z323 u39 39),Z3998,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1148,Z5422,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R Z6428 u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7589,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z496,Z4316,Z496,Z496⟩,⟨Z1325,Z5796,Z1325,Z1325⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6578 u116 116),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4804,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z6140,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2280 124),(R (R Z6935 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u84 Z184 84),Z3795,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1017 84),(R Z5002 u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,(R (R Z6298 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z4071,Z354,Z354⟩,⟨Z1193,Z5512,Z1193,Z1193⟩,⟨(R Z1950 u46 46),Z6466,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2776 120),(R Z7735 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z513,(R Z4403 u48 48),Z513,Z513⟩,⟨Z1356,Z5988,Z1356,Z1356⟩,⟨Z2136,Z6620,Z2136,Z2136⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z721 u80 80),Z4870,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z7057,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨(R u93 Z1070 93),Z5093,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R (R Z6330 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2528 49),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z382,Z4131,Z382,Z382⟩,⟨(R u120 Z1236 120),(R Z5598 u32 32),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1973,Z6504,Z1973,Z1973⟩,(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩,⟨⟨Z547,(R Z4516 u32 32),Z547,Z547⟩,⟨Z1402,Z6020,Z1402,Z1402⟩,⟨Z2178,Z6674,Z2178,Z2178⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3652,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4923,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1653 u80 80),Z6214,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2364 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1117,Z5158,Z1117,Z1117⟩,⟨Z1848,Z6386,Z1848,Z1848⟩,⟨(R u49 Z2579 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4194,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z5666,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),Z6542,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u62 Z2953 62)⟩,⟨⟨Z567,Z4567,Z567,Z567⟩,⟨Z1445,Z6066,Z1445,Z1445⟩,⟨Z2211,(R Z6773 u116 116),Z2211,Z2211⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3503,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z600,Z4755,Z600,Z600⟩,⟨(R u93 Z1485 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2246,Z6849,Z2246,Z2246⟩⟩,⟨⟨(R Z164 u20 20),Z3733,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z959 u20 20),Z4970,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1749,Z6264,Z1749,Z1749⟩,⟨(R u49 Z2490 49),Z7332,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4016,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1155,(R Z5438 u48 48),Z1155,Z1155⟩,⟨Z1925,Z6436,Z1925,Z1925⟩,⟨(R u113 Z2708 113),Z7644,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,Z4332,Z500,Z500⟩,⟨Z1330,Z5958,Z1330,Z1330⟩,⟨(R u120 Z2072 120),Z6586,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4817,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R Z6148 u116 116),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2285 124),(R (R Z6939 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z189,Z3808,Z189,Z189⟩,⟨(R u84 Z1023 84),(R (R Z5007 u32 32) u48 48),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1798 103),(R (R Z6306 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2515 113),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z363,(R Z4079 u32 32),Z363,Z363⟩,⟨Z1198,(R Z5527 u48 48),Z1198,Z1198⟩,⟨Z1957,Z6474,Z1957,Z1957⟩,⟨(R u63 Z2805 63),Z7769,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z524,Z4430,Z524,Z524⟩,⟨Z1360,Z5996,Z1360,Z1360⟩,⟨Z2156,Z6638,Z2156,Z2156⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),Z4904,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z6190,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,⟨(R u93 Z1083 93),Z5118,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R (R Z6341 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u49 Z2532 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z391,Z4138,Z391,Z391⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5612 u48 48),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u103 Z2004 103),(R Z6512 u116 116),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩,⟨⟨Z554,(R Z4527 u32 32),Z554,Z554⟩,⟨Z1408,Z6034,Z1408,Z1408⟩,⟨Z2182,Z6692,Z2182,Z2182⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3674,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z905 u20 20),Z4927,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6224,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2395 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,⟨Z1132,(R Z5173 u48 48),Z1132,Z1132⟩,⟨Z1855,Z6404,Z1855,Z1855⟩,⟨(R u49 Z2590 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z460,(R Z4210 u32 32),Z460,Z460⟩,⟨(R u93 Z1293 93),(R Z5708 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2028 103),Z6550,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z574,(R Z4655 u48 48),Z574,Z574⟩,⟨(R u124 Z1449 124),Z6074,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2219,(R (R Z6783 u16 16) u80 80),Z2219,Z2219⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z611,(R Z4763 u48 48),Z611,Z611⟩,⟨(R u93 Z1489 93),Z6122,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,Z6858,Z2269,Z2269⟩⟩,⟨⟨(R u84 Z173 84),Z3739,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z969 84),Z4979,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1755,(R Z6272 u116 116),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z7362,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4031 u48 48),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1164,(R Z5458 u32 32),Z1164,Z1164⟩,⟨Z1934,Z6444,Z1934,Z1934⟩,⟨(R u62 Z2742 62),(R Z7654 u116 116),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z504,Z4347,Z504,Z504⟩,⟨Z1347,Z5968,Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6596,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4839,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6156,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2306 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1032 84),(R Z5024 u48 48),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1818,(R (R Z6314 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z372,Z4087,Z372,Z372⟩,⟨(R (R Z1224 u20 20) u56 56),Z5545,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1965,Z6484,Z1965,Z1965⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z536,Z4447,Z536,Z536⟩,⟨Z1370,Z6004,Z1370,Z1370⟩,⟨(R Z2161 u46 46),(R Z6654 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z772 u80 80),Z4909,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z6198,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2325 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨Z1102,Z5132,Z1102,Z1102⟩,⟨Z1834,Z6354,Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4148 u32 32),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),Z5632,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2009 103),Z6522,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z558,(R (R Z4533 u32 32) u48 48),Z558,Z558⟩,⟨Z1412,(R (R Z6044 u16 16) u80 80),Z1412,Z1412⟩,⟨Z2186,(R (R Z6733 u16 16) u80 80),Z2186,Z2186⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z921 84),(R Z4932 u48 48),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6238,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z295,Z3978,Z295,Z295⟩,⟨Z1138,Z5248,Z1138,Z1138⟩,⟨(R Z1865 u116 116),Z6412,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2614 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,Z4215,Z475,Z475⟩,⟨Z1309,(R Z5719 u32 32),Z1309,Z1309⟩,⟨(R (R Z2053 u39 39) u56 56),Z6558,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R Z2997 u126 126)⟩,⟨⟨Z581,Z4736,Z581,Z581⟩,⟨(R u84 Z1453 84),Z6082,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2225,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2225,Z2225⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z615,Z4778,Z615,Z615⟩,⟨(R u93 Z1493 93),Z6132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2274 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u84 Z179 84),Z3765,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z979,(R Z4986 u48 48),Z979,Z979⟩,⟨Z1760,Z6282,Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z7373,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4055,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1172,Z5474,Z1172,Z1172⟩,⟨Z1943,Z6458,Z1943,Z1943⟩,⟨(R u120 Z2764 120),Z7705,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z509,Z4385,Z509,Z509⟩,⟨Z1351,Z5978,Z1351,Z1351⟩,⟨(R u109 Z2121 109),(R Z6608 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z715,(R (R Z4854 u32 32) u48 48),Z715,Z715⟩,⟨(R u93 Z1531 93),Z6164,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z6972,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z251,Z3824,Z251,Z251⟩,⟨(R (R u84 Z1040 84) u116 116),Z5067,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1822,(R (R Z6322 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2524 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4099,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1229,Z5566,Z1229,Z1229⟩,⟨Z1969,Z6496,Z1969,Z1969⟩,(R u120 Z2869 120)⟩,⟨⟨Z543,Z4475,Z543,Z543⟩,⟨Z1386,Z6012,Z1386,Z1386⟩,⟨Z2171,(R Z6662 u116 116),Z2171,Z2171⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4914,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z6206,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z283,Z3876,Z283,Z283⟩,⟨Z1111,(R (R Z5143 u32 32) u48 48),Z1111,Z1111⟩,⟨Z1838,Z6368,Z1838,Z1838⟩,⟨Z2575,(R (R (R Z7447 u16 16) u80 80) u116 116),Z2575,Z2575⟩⟩,⟨⟨(R Z405 u80 80),Z4162,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1254,(R Z5656 u32 32),Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z6534,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z562,Z4555,Z562,Z562⟩,⟨Z1440,Z6054,Z1440,Z1440⟩,⟨Z2198,Z6766,Z2198,Z2198⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z925 84),Z4957,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6248,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2466,Z7265,Z2466,Z2466⟩⟩,⟨⟨Z299,Z3990,Z299,Z299⟩,⟨Z1144,Z5271,Z1144,Z1144⟩,⟨Z1871,Z6420,Z1871,Z1871⟩,⟨(R Z2626 u116 116),(R (R (R Z7477 u16 16) u80 80) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z488,(R Z4235 u48 48),Z488,Z488⟩,⟨Z1317,(R (R Z5738 u32 32) u48 48),Z1317,Z1317⟩,⟨(R u103 Z2060 103),Z6570,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z588 u16 16),(R Z4740 u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6092,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2236,Z6829,Z2236,Z2236⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z594,(R Z4746 u48 48),Z594,Z594⟩,⟨(R u29 Z1477 29),Z6106,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,Z6841,Z2241,Z2241⟩⟩,⟨⟨Z148,Z3719,Z148,Z148⟩,⟨Z936,Z4967,Z936,Z936⟩,⟨Z1735,Z6258,Z1735,Z1735⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7300 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z328,(R Z4006 u32 32),Z328,Z328⟩,⟨Z1149,Z5425,Z1149,Z1149⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6430,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7635,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z497,Z4318,Z497,Z497⟩,⟨Z1327,(R Z5797 u48 48),Z1327,Z1327⟩,⟨(R u120 Z2068 120),(R Z6580 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4807,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z6142,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2281,(R (R Z6936 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z185,Z3797,Z185,Z185⟩,⟨(R u84 Z1018 84),(R Z5003 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1788 u39 39),(R (R Z6300 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z356,Z4074,Z356,Z356⟩,⟨Z1195,(R Z5516 u48 48),Z1195,Z1195⟩,⟨Z1951,Z6468,Z1951,Z1951⟩,⟨(R Z2785 u126 126),Z7741,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z518,Z4422,Z518,Z518⟩,⟨Z1357,Z5990,Z1357,Z1357⟩,⟨Z2150,(R Z6630 u116 116),Z2150,Z2150⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z722,(R Z4871 u48 48),Z722,Z722⟩,⟨(R u29 Z1564 29),Z6182,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z7060,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z262,Z3848,Z262,Z262⟩,⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R (R Z6334 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2529 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z383,Z4132,Z383,Z383⟩,⟨(R u120 Z1237 120),(R Z5602 u32 32),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1974,Z6506,Z1974,Z1974⟩,(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩,⟨⟨Z548,(R Z4519 u32 32),Z548,Z548⟩,⟨Z1404,Z6022,Z1404,Z1404⟩,⟨Z2179,Z6676,Z2179,Z2179⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3653,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4924,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u128 128),Z6216,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2381 u126 126),(R (R Z7191 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1119,Z5159,Z1119,Z1119⟩,⟨Z1849,Z6390,Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R Z5667 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),Z6544,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u62 Z2965 62)⟩,⟨⟨Z568,Z4594,Z568,Z568⟩,⟨(R u124 Z1446 124),Z6068,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2212,(R (R Z6779 u16 16) u80 80),Z2212,Z2212⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z605,Z4758,Z605,Z605⟩,⟨(R u93 Z1486 93),Z6114,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2251,(R Z6850 u116 116),Z2251,Z2251⟩⟩,⟨⟨(R Z165 u20 20),Z3735,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z960 u20 20),Z4972,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1752,Z6266,Z1752,Z1752⟩,⟨(R u49 Z2491 49),Z7345,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4022,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1158,Z5444,Z1158,Z1158⟩,⟨Z1927,Z6438,Z1927,Z1927⟩,⟨(R u113 Z2714 113),Z7645,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z501,Z4334,Z501,Z501⟩,⟨Z1341,Z5960,Z1341,Z1341⟩,⟨(R u120 Z2073 120),Z6588,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z3094 124)⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4820,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6150,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 Z2287 124),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z194,Z3810,Z194,Z194⟩,⟨(R u84 Z1026 84),(R Z5016 u48 48),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z1808 103),(R (R Z6308 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2516 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z365,(R Z4080 u32 32),Z365,Z365⟩,⟨Z1199,(R Z5532 u32 32),Z1199,Z1199⟩,⟨Z1961,Z6476,Z1961,Z1961⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7770 u116 116),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z525,Z4431,Z525,Z525⟩,⟨Z1363,Z5998,Z1363,Z1363⟩,⟨(R Z2157 u46 46),Z6640,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z4906,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6192,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2322 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z268,Z3857,Z268,Z268⟩,⟨Z1095,Z5121,Z1095,Z1095⟩,⟨Z1831,(R (R Z6342 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z392,Z4142,Z392,Z392⟩,⟨Z1241,Z5618,Z1241,Z1241⟩,⟨(R u103 Z2006 103),Z6516,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z555,(R Z4528 u32 32),Z555,Z555⟩,⟨Z1409,Z6036,Z1409,Z1409⟩,⟨Z2183,Z6696,Z2183,Z2183⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z906 u20 20),Z4928,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6228,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨Z1133,Z5216,Z1133,Z1133⟩,⟨Z1857,Z6406,Z1857,Z1857⟩,⟨(R u49 Z2591 49),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,(R Z4211 u32 32),Z465,Z465⟩,⟨(R u93 Z1299 93),(R Z5710 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2029 103),Z6552,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 Z2986 124)⟩,⟨⟨Z575,(R Z4675 u48 48),Z575,Z575⟩,⟨(R u84 Z1450 84),Z6076,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2220,(R (R Z6784 u16 16) u80 80),Z2220,Z2220⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),Z4769,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z6124,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2270,Z6860,Z2270,Z2270⟩⟩,⟨⟨(R u84 Z175 84),Z3741,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z970 84),(R Z4980 u32 32),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1756,Z6276,Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R Z7364 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4050,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1165,(R (R Z5459 u32 32) u48 48),Z1165,Z1165⟩,⟨Z1936,Z6452,Z1936,Z1936⟩,⟨(R u62 Z2754 62),(R Z7667 u116 116),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z506,(R Z4351 u48 48),Z506,Z506⟩,⟨Z1348,(R (R Z5970 u16 16) u80 80),Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6602,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4843,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1527 93),Z6158,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2308 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u84 Z1037 84) u116 116),Z5036,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1819,(R (R Z6316 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2521 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4094,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(R Z5546 u48 48),(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨Z1966,Z6486,Z1966,Z1966⟩,(R u120 Z2820 120)⟩,⟨⟨Z539,(R Z4451 u48 48),Z539,Z539⟩,⟨Z1380,(R Z6006 u116 116),Z1380,Z1380⟩,⟨(R Z2162 u46 46),(R Z6656 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z773 u80 80),(R Z4910 u32 32),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z6200,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2326 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z277,Z3873,Z277,Z277⟩,⟨Z1105,(R Z5133 u48 48),Z1105,Z1105⟩,⟨Z1835,Z6358,Z1835,Z1835⟩,⟨(R u113 Z2557 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,⟨(R u120 (R u84 Z1245 84) 120),(R Z5633 u48 48),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u103 Z2010 103),Z6524,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z559,(R (R Z4534 u32 32) u48 48),Z559,Z559⟩,⟨Z1413,Z6046,Z1413,Z1413⟩,⟨Z2188,Z6737,Z2188,Z2188⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3696,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z922 84),Z4952,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6242,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z296,Z3979,Z296,Z296⟩,⟨Z1140,(R Z5258 u32 32),Z1140,Z1140⟩,⟨(R Z1867 u116 116),Z6414,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2615 113),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z4219,Z478,Z478⟩,⟨Z1311,(R (R Z5720 u32 32) u48 48),Z1311,Z1311⟩,⟨(R u103 Z2057 103),Z6560,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2999⟩,⟨⟨Z585,Z4737,Z585,Z585⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6086,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2230,(R (R Z6790 u16 16) u80 80),Z2230,Z2230⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z4799,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1494 93),Z6134,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2275,Z6909,Z2275,Z2275⟩⟩,⟨⟨(R u84 Z181 84),Z3767,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z980,Z4992,Z980,Z980⟩,⟨Z1761,Z6284,Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z7375,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4062,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1180,Z5475,Z1180,Z1180⟩,⟨(R Z1945 u46 46),Z6460,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2770,(R Z7706 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z510,Z4386,Z510,Z510⟩,⟨Z1353,Z5980,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z6610,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z718 u80 80),Z4859,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z6170,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z255,Z3825,Z255,Z255⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z5068 u48 48),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1823,(R (R Z6324 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2525 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4103 u48 48),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u120 Z1231 120),Z5588,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1970,Z6498,Z1970,Z1970⟩,(R u120 Z2870 120)⟩,⟨⟨Z544,(R Z4495 u48 48),Z544,Z544⟩,⟨Z1394,Z6014,Z1394,Z1394⟩,⟨Z2173,(R Z6664 u116 116),Z2173,Z2173⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4915,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u127 127),Z6208,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2359 109),Z7096,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z284,Z3877,Z284,Z284⟩,⟨Z1113,Z5148,Z1113,Z1113⟩,⟨Z1840,Z6374,Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R (R Z5658 u32 32) u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2020 103),Z6536,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2942⟩,⟨⟨Z563,Z4556,Z563,Z563⟩,⟨Z1442,Z6058,Z1442,Z1442⟩,⟨Z2199,Z6769,Z2199,Z2199⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z4959,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6250,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2472,(R (R Z7296 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z300,Z3991,Z300,Z300⟩,⟨Z1145,Z5279,Z1145,Z1145⟩,⟨(R u45 Z1879 45),Z6422,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7481 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z489,Z4313,Z489,Z489⟩,⟨Z1321,Z5754,Z1321,Z1321⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6572,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u124 Z3029 124)⟩,⟨⟨Z589,Z4741,Z589,Z589⟩,⟨(R u124 Z1458 124),Z6094,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2237,Z6831,Z2237,Z2237⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z595,Z4753,Z595,Z595⟩,⟨(R (R u29 Z1483 29) u61 61),Z6108,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2242,(R Z6842 u116 116),Z2242,Z2242⟩⟩,⟨⟨Z159,Z3722,Z159,Z159⟩,⟨(R Z957 u20 20),(R Z4968 u32 32),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,Z6260,Z1736,Z1736⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7305 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4007 u32 32),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1152,(R Z5426 u48 48),Z1152,Z1152⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6432,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z7636,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,(R Z4328 u32 32),Z498,Z498⟩,⟨Z1328,Z5954,Z1328,Z1328⟩,⟨Z2069,Z6582,Z2069,Z2069⟩,(R u124 Z3081 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4814,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z6144,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 Z2282 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u84 Z186 84),Z3799,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1020 84),(R Z5005 u32 32),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1789,(R (R Z6302 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z359,Z4075,Z359,Z359⟩,⟨Z1196,Z5522,Z1196,Z1196⟩,⟨Z1954,(R Z6470 u116 116),Z1954,Z1954⟩,⟨Z2787,(R Z7742 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z519,(R Z4426 u32 32),Z519,Z519⟩,⟨Z1358,Z5992,Z1358,Z1358⟩,⟨Z2151,(R Z6632 u116 116),Z2151,Z2151⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z724,Z4883,Z724,Z724⟩,⟨(R u29 Z1565 29),Z6184,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z263,Z3849,Z263,Z263⟩,⟨(R u93 Z1077 93),Z5109,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R (R Z6336 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2530 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z385,Z4134,Z385,Z385⟩,⟨(R u84 Z1238 84),(R (R Z5603 u32 32) u48 48),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1975,Z6508,Z1975,Z1975⟩,(R u120 (R Z2889 u116 116) 120)⟩,⟨⟨Z550,(R Z4520 u32 32),Z550,Z550⟩,⟨Z1406,Z6024,Z1406,Z1406⟩,⟨Z2180,Z6678,Z2180,Z2180⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3671,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4925,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6218,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2382,(R (R Z7192 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1120,(R Z5160 u48 48),Z1120,Z1120⟩,⟨Z1851,Z6394,Z1851,Z1851⟩,⟨(R u49 Z2588 49),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z4203,Z455,Z455⟩,⟨(R u93 Z1287 93),(R Z5675 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),(R Z6546 u116 116),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2970 u60 60)⟩,⟨⟨Z569,Z4599,Z569,Z569⟩,⟨(R u84 Z1447 84),Z6070,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2215,(R (R Z6781 u16 16) u80 80),Z2215,Z2215⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z606,Z4761,Z606,Z606⟩,⟨(R u93 Z1487 93),Z6118,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2257,Z6856,Z2257,Z2257⟩⟩,⟨⟨(R Z166 u20 20),Z3737,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z967 84),Z4973,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1753,Z6268,Z1753,Z1753⟩,⟨(R u49 Z2492 49),Z7354,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4026,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1160,(R Z5449 u48 48),Z1160,Z1160⟩,⟨Z1930,Z6440,Z1930,Z1930⟩,⟨Z2731,(R Z7646 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z502,Z4336,Z502,Z502⟩,⟨Z1342,Z5962,Z1342,Z1342⟩,⟨(R u120 Z2075 120),Z6590,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z671,Z4831,Z671,Z671⟩,⟨(R u29 Z1508 29),Z6152,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2288 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1027 84),Z5022,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1809 103),(R (R Z6310 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2517 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z366,Z4082,Z366,Z366⟩,⟨Z1201,(R Z5536 u32 32),Z1201,Z1201⟩,⟨Z1962,Z6478,Z1962,Z1962⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7776 u116 116),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z530,Z4434,Z530,Z530⟩,⟨Z1368,Z6000,Z1368,Z1368⟩,⟨(R Z2158 u46 46),Z6644,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z750,Z4907,Z750,Z750⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6194,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2323 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1098,(R Z5122 u48 48),Z1098,Z1098⟩,⟨Z1832,(R (R Z6344 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z395,(R Z4146 u32 32),Z395,Z395⟩,⟨(R u120 Z1242 120),Z5619,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2007 103),Z6518,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u49 Z2902 49)⟩,⟨⟨Z556,(R Z4530 u32 32),Z556,Z556⟩,⟨Z1410,Z6038,Z1410,Z1410⟩,⟨Z2184,Z6704,Z2184,Z2184⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),Z4930,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z293,Z3886,Z293,Z293⟩,⟨Z1134,Z5229,Z1134,Z1134⟩,⟨Z1859,Z6408,Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z471,(R Z4212 u32 32),Z471,Z471⟩,⟨Z1304,(R Z5711 u32 32),Z1304,Z1304⟩,⟨Z2030,Z6554,Z2030,Z2030⟩,(R u124 Z2987 124)⟩,⟨⟨Z579,Z4733,Z579,Z579⟩,⟨Z1451,(R Z6078 u116 116),Z1451,Z1451⟩,⟨Z2223,(R (R Z6785 u16 16) u80 80),Z2223,Z2223⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z613 u80 80),Z4770,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1491 93),Z6128,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2271 124),(R Z6863 u116 116),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z176,Z3756,Z176,Z176⟩,⟨(R u84 Z971 84),Z4982,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1757,Z6278,Z1757,Z1757⟩,⟨(R u49 Z2505 49),Z7370,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z4051,Z343,Z343⟩,⟨Z1167,Z5464,Z1167,Z1167⟩,⟨Z1937,Z6454,Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z7689,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z507,Z4382,Z507,Z507⟩,⟨Z1349,(R (R Z5972 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z6604,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z4849 u32 32),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1528 93),Z6160,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2310 45),Z6947,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z244,Z3821,Z244,Z244⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z5037 u48 48),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1820,(R (R Z6318 u16 16) u80 80),Z1820,Z1820⟩,⟨Z2522,(R (R Z7421 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z375 u16 16),Z4095,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),Z5553,(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨Z1967,Z6488,Z1967,Z1967⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z541,(R Z4471 u32 32),Z541,Z541⟩,⟨Z1382,(R Z6008 u116 116),Z1382,Z1382⟩,⟨Z2164,(R Z6658 u116 116),Z2164,Z2164⟩,Z3337⟩⟩,⟨⟨⟨Z87,Z3642,Z87,Z87⟩,⟨(R Z774 u80 80),Z4911,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),Z6202,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1107,(R Z5138 u32 32),Z1107,Z1107⟩,⟨Z1836,Z6362,Z1836,Z1836⟩,⟨(R u113 Z2558 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4155,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z5653 u32 32),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u103 Z2013 103),Z6526,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z560,(R (R Z4535 u32 32) u48 48),Z560,Z560⟩,⟨Z1416,Z6050,Z1416,Z1416⟩,⟨Z2189,(R (R Z6749 u16 16) u80 80),Z2189,Z2189⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z923 84),Z4953,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6244,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),Z7217,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z297,Z3980,Z297,Z297⟩,⟨Z1142,(R Z5262 u32 32),Z1142,Z1142⟩,⟨(R Z1869 u116 116),Z6416,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2616 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z480,Z4227,Z480,Z480⟩,⟨Z1315,(R Z5732 u32 32),Z1315,Z1315⟩,⟨(R u103 Z2058 103),Z6562,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u63 Z3018 63)⟩,⟨⟨(R Z586 u16 16),Z4738,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1455 124),Z6088,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2231,(R (R Z6791 u16 16) u80 80),Z2231,Z2231⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),Z4800,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1495 93),Z6136,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2276 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z182,Z3793,Z182,Z182⟩,⟨Z988,Z4993,Z988,Z988⟩,⟨Z1762,Z6288,Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R Z7384 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z347,Z4066,Z347,Z347⟩,⟨Z1181,(R Z5476 u48 48),Z1181,Z1181⟩,⟨(R Z1946 u46 46),Z6462,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2772 120),Z7733,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z511,Z4387,Z511,Z511⟩,⟨Z1354,Z5982,Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z6614,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z719 u80 80),Z4862,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),Z6172,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z7042,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z256,Z3830,Z256,Z256⟩,⟨Z1042,Z5089,Z1042,Z1042⟩,⟨Z1824,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1824,Z1824⟩,⟨(R u49 Z2526 49),(R (R Z7426 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4123,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1232 84),Z5592,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1971,Z6500,Z1971,Z1971⟩,(R u120 Z2876 120)⟩,⟨⟨Z545,(R Z4514 u32 32),Z545,Z545⟩,⟨Z1395,Z6016,Z1395,Z1395⟩,⟨Z2176,(R Z6666 u116 116),Z2176,Z2176⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4916 u48 48),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1637,(R Z6210 u116 116),Z1637,Z1637⟩,⟨(R u109 Z2360 109),Z7120,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨Z1114,Z5151,Z1114,Z1114⟩,⟨Z1845,(R Z6378 u116 116),Z1845,Z1845⟩,⟨(R u49 Z2577 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1267 29),Z5663,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2021 103),Z6538,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2946⟩,⟨⟨Z564,Z4562,Z564,Z564⟩,⟨(R u124 Z1443 124),Z6060,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2209,Z6770,Z2209,Z2209⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,Z4960,Z927,Z927⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,⟨(R Z2482 u128 128),(R (R Z7297 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z308,Z3992,Z308,Z308⟩,⟨Z1146,Z5292,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6424,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7484 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z491,Z4314,Z491,Z491⟩,⟨Z1322,(R Z5756 u48 48),Z1322,Z1322⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6574,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z590 u16 16),Z4742,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6096,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2238,(R Z6833 u116 116),Z2238,Z2238⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z599,Z4754,Z599,Z599⟩,⟨(R u93 Z1484 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,Z6848,Z2244,Z2244⟩⟩,⟨⟨(R Z162 u20 20),Z3729,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z958 u20 20),Z4969,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1737,Z6262,Z1737,Z1737⟩,⟨(R (R Z2487 u80 80) u128 128),Z7323,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z331,(R Z4008 u32 32),Z331,Z331⟩,⟨Z1154,Z5434,Z1154,Z1154⟩,⟨Z1924,Z6434,Z1924,Z1924⟩,⟨(R Z2705 u61 61),Z7643,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z499,Z4330,Z499,Z499⟩,⟨Z1329,Z5956,Z1329,Z1329⟩,⟨(R u120 Z2070 120),Z6584,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4816,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z6146 u116 116),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2284 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u84 Z187 84),Z3800,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1021 84),(R Z5006 u32 32),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z1796 103),(R (R Z6304 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2514 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z360,(R Z4078 u32 32),Z360,Z360⟩,⟨Z1197,Z5526,Z1197,Z1197⟩,⟨Z1956,(R Z6472 u116 116),Z1956,Z1956⟩,⟨(R u63 Z2802 63),(R Z7748 u116 116),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z522,(R Z4427 u32 32),Z522,Z522⟩,⟨Z1359,Z5994,Z1359,Z1359⟩,⟨Z2152,Z6636,Z2152,Z2152⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z745 u16 16),(R Z4889 u48 48),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6188,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2320 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z265,Z3854,Z265,Z265⟩,⟨(R u93 Z1082 93),(R Z5110 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,(R (R Z6340 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u49 Z2531 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z386,Z4136,Z386,Z386⟩,⟨(R u84 Z1239 84),Z5608,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1976,(R Z6510 u116 116),Z1976,Z1976⟩,(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩,⟨⟨Z551,(R Z4526 u32 32),Z551,Z551⟩,⟨Z1407,Z6030,Z1407,Z1407⟩,⟨Z2181,Z6680,Z2181,Z2181⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,(R Z4926 u32 32),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u128 128),Z6220,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7194 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨Z1122,Z5172,Z1122,Z1122⟩,⟨Z1853,Z6402,Z1853,Z1853⟩,⟨(R u49 Z2589 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z4207,Z459,Z459⟩,⟨(R u93 Z1292 93),(R Z5688 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),(R Z6548 u116 116),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u124 Z2975 124)⟩,⟨⟨Z573,Z4651,Z573,Z573⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6072,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2217,(R (R Z6782 u16 16) u80 80),Z2217,Z2217⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z607,Z4762,Z607,Z607⟩,⟨(R u93 Z1488 93),Z6120,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2266 u60 60),(R Z6857 u116 116),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z167 u20 20),Z3738,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z968 84),(R Z4974 u48 48),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1754,(R Z6270 u116 116),Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z7356 u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z340,Z4027,Z340,Z340⟩,⟨Z1161,(R Z5454 u32 32),Z1161,Z1161⟩,⟨Z1931,Z6442,Z1931,Z1931⟩,⟨Z2734,Z7653,Z2734,Z2734⟩⟩,⟨⟨Z503,Z4342,Z503,Z503⟩,⟨Z1345,Z5964,Z1345,Z1345⟩,⟨(R u120 Z2076 120),Z6592,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),Z4832,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6154,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2290,(R (R Z6942 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1029 84),Z5023,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1815,(R (R Z6312 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2518 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z369,Z4083,Z369,Z369⟩,⟨Z1204,(R (R Z5537 u32 32) u48 48),Z1204,Z1204⟩,⟨Z1963,Z6482,Z1963,Z1963⟩,⟨(R u120 Z2817 120),(R Z7797 u116 116),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z531,Z4442,Z531,Z531⟩,⟨Z1369,Z6002,Z1369,Z1369⟩,⟨(R Z2159 u46 46),Z6648,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z771 u80 80),Z4908,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z6196,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2324 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z275,Z3866,Z275,Z275⟩,⟨Z1099,Z5128,Z1099,Z1099⟩,⟨Z1833,Z6350,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z398,(R Z4147 u32 32),Z398,Z398⟩,⟨(R u120 Z1243 120),(R Z5620 u48 48),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u103 Z2008 103),Z6520,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z557,(R Z4531 u32 32),Z557,Z557⟩,⟨Z1411,(R (R Z6042 u16 16) u80 80),Z1411,Z1411⟩,⟨Z2185,(R (R Z6716 u16 16) u80 80),Z2185,Z2185⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z920 84),Z4931,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6236 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7198 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z294,Z3974,Z294,Z294⟩,⟨Z1137,Z5241,Z1137,Z1137⟩,⟨Z1862,Z6410,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,Z4214,Z472,Z472⟩,⟨Z1307,(R (R Z5712 u32 32) u48 48),Z1307,Z1307⟩,⟨Z2043,Z6556,Z2043,Z2043⟩,(R u124 Z2988 124)⟩,⟨⟨Z580,Z4734,Z580,Z580⟩,⟨(R u124 Z1452 124),(R Z6080 u116 116),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2224,(R (R Z6786 u16 16) u80 80),Z2224,Z2224⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z4774,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1492 93),Z6130,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2272,(R (R Z6886 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R u84 Z177 84),Z3763,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z972 84),Z4985,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1759,Z6280,Z1759,Z1759⟩,⟨(R u113 Z2506 113),(R Z7371 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4054,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1169,(R Z5468 u48 48),Z1169,Z1169⟩,⟨Z1940,Z6456,Z1940,Z1940⟩,⟨(R u120 Z2763 120),(R Z7691 u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z508,Z4384,Z508,Z508⟩,⟨Z1350,Z5974,Z1350,Z1350⟩,⟨(R u109 Z2116 109),(R Z6606 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z714,(R Z4853 u32 32),Z714,Z714⟩,⟨(R u93 Z1529 93),Z6162,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6951,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z5042 u48 48),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1821,(R (R Z6320 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2523 49),(R (R Z7423 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z376,Z4098,Z376,Z376⟩,⟨(R u84 Z1228 84),(R Z5554 u48 48),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1968,Z6494,Z1968,Z1968⟩,(R u103 Z2829 103)⟩,⟨⟨Z542,Z4474,Z542,Z542⟩,⟨Z1383,Z6010,Z1383,Z1383⟩,⟨Z2170,(R Z6660 u116 116),Z2170,Z2170⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z776,Z4912,Z776,Z776⟩,⟨(R u93 Z1591 93),Z6204,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨Z1108,(R Z5142 u32 32),Z1108,Z1108⟩,⟨Z1837,Z6366,Z1837,Z1837⟩,⟨(R Z2574 u116 116),(R (R Z7446 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R Z404 u80 80),Z4156,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 Z1247 120),(R Z5654 u32 32),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2015 103),Z6528,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z561,(R (R Z4536 u32 32) u48 48),Z561,Z561⟩,⟨(R (R Z1437 u20 20) u60 60),Z6052,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2197,(R (R Z6764 u16 16) u80 80),Z2197,Z2197⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z924 84),(R Z4955 u32 32),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6246,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7249,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z298,Z3982,Z298,Z298⟩,⟨Z1143,(R (R Z5263 u32 32) u48 48),Z1143,Z1143⟩,⟨(R Z1870 u116 116),Z6418,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2617 113),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z486,Z4231,Z486,Z486⟩,⟨Z1316,(R (R Z5733 u32 32) u48 48),Z1316,Z1316⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6564,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z587 u16 16),Z4739,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u84 Z1456 84),Z6090,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2235,Z6809,Z2235,Z2235⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z618,Z4803,Z618,Z618⟩,⟨(R u93 Z1496 93),Z6138,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2278 124),(R (R Z6934 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u84 Z183 84),Z3794,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1016 84),(R Z4997 u48 48),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1763,(R (R Z6294 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R Z7386 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,⟨Z1191,(R Z5510 u32 32),Z1191,Z1191⟩,⟨(R Z1948 u46 46),Z6464,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2773 120),Z7734,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z512,Z4388,Z512,Z512⟩,⟨Z1355,Z5986,Z1355,Z1355⟩,⟨Z2133,Z6616,Z2133,Z2133⟩,(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z720 u80 80),(R Z4863 u48 48),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z6174 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2316 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z260,Z3842,Z260,Z260⟩,⟨(R u29 Z1044 29),(R Z5091 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1825,Z1825⟩,⟨(R u49 Z2527 49),(R (R Z7427 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z380,Z4130,Z380,Z380⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z5593 u48 48),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1972,Z6502,Z1972,Z1972⟩,(R u120 Z2882 120)⟩,⟨⟨Z546,(R Z4515 u32 32),Z546,Z546⟩,⟨Z1401,Z6018,Z1401,Z1401⟩,⟨Z2177,(R Z6668 u116 116),Z2177,Z2177⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1643,(R Z6212 u116 116),Z1643,Z1643⟩,⟨(R u109 Z2362 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨Z1116,(R Z5152 u48 48),Z1116,Z1116⟩,⟨Z1846,Z6382,Z1846,Z1846⟩,⟨(R u49 Z2578 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4171 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1278,Z5665,Z1278,Z1278⟩,⟨(R u103 Z2022 103),Z6540,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u62 Z2952 62)⟩,⟨⟨Z565,Z4563,Z565,Z565⟩,⟨(R u84 Z1444 84),Z6062,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2210,Z6771,Z2210,Z2210⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z928,(R Z4961 u48 48),Z928,Z928⟩,⟨Z1723,Z6254,Z1723,Z1723⟩,⟨(R Z2483 u80 80),(R (R Z7298 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z321,Z3994,Z321,Z321⟩,⟨Z1147,Z5418,Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R Z6426 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7486 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z492,Z4315,Z492,Z492⟩,⟨Z1323,(R Z5769 u48 48),Z1323,Z1323⟩,⟨(R u103 Z2065 103),Z6576,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z591 u16 16),Z4744,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1469 29),Z6102,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2239,Z6839,Z2239,Z2239⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32120 ok32120)
