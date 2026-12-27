import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s33966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135805189939383) (lf 1130533264412213352) (lf 57349)) (node (lf 3825508361) (lf 95662008287248) (lf 9076734923155465437220) (lf 3825508361)) (node (lf 565315) (lf 918844280247222288) (lf 565315) (lf 565315)) (node (lf 1007709) (lf 9298167925027583557696) (lf 1007709) (lf 1007709))) (node (node (lf 9740205138888510980100) (lf 9408965512754617893054) (lf 7674674271766769500168) (lf 9740205138888510980100)) (node (lf 131404458762415) (lf 16913031292) (lf 7674737348549831868472) (lf 131404458762415)) (node (lf 119310502125765) (lf 109963242962996) (lf 119310502125765) (lf 119310502125765)) (node (lf 15101305041) (lf 1107970729612066824) (lf 15101305041) (lf 15101305041))) (node (node (lf 44533509398537) (lf 3359007) (lf 8560226075896518934540) (lf 44533509398537)) (node (lf 101716973625493) (lf 1135002774548742190) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040681671) (lf 8264961085922410414108) (lf 16040681671) (lf 16040681671)) (node (lf 136355080093924) (lf 792716006044074006) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10478164998020038606868) (lf 3375445) (lf 6493992586751244533782) (lf 10478164998020038606868)) (node (lf 1548443) (lf 1117009268907638868) (lf 1548443) (lf 1548443)) (node (lf 9002984002601856041108) (lf 9150449847353957941294) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111830139851395719213236274) (lf 1130512369932877872) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1335435) (lf 8121131113) (lf 6789032397843495747592) (lf 1335435)) (node (lf 15772016811) (lf 136350381572112) (lf 1098975073886666790) (lf 15772016811)) (node (lf 117111747322053) (lf 100066027552796) (lf 117111747322053) (lf 117111747322053)) (node (lf 1728667) (lf 9372081006510169096264) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 8389402689) (lf 9002902895471056437256) (lf 1155085)) (node (lf 4362477615) (lf 954852741669879836) (lf 8560181070686570725444) (lf 4362477615)) (node (lf 119311039013001) (lf 109964048269376) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892547) (lf 936833944040112140) (lf 1892547) (lf 1892547))) (node (node (lf 29139004465171) (lf 3440941) (lf 6789140487533087719438) (lf 29139004465171)) (node (lf 65424633258023) (lf 1008913531129298998) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510223437) (lf 7895981169550786134046) (lf 6510223437) (lf 6510223437)) (node (lf 8389501005) (lf 1130504672546062372) (lf 8389501005) (lf 8389501005))) (node (node (lf 14966579351) (lf 3473755) (lf 8707655918795945803798) (lf 14966579351)) (node (lf 4362575901) (lf 1117015860944044099) (lf 4362575901) (lf 4362575901)) (node (lf 119311441748119) (lf 7379562419573154644020) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434528969722038816768052) (lf 1130512370469748792) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 10000343173) (lf 136905641107641) (lf 738665108229881864) (lf 10000343173)) (node (lf 95119232770189) (lf 12080930868) (lf 1108019656671526950) (lf 95119232770189)) (node (lf 14430052551) (lf 112160789856286) (lf 14430052551) (lf 14430052551)) (node (lf 15101305037) (lf 698134917183275016) (lf 15101305037) (lf 15101305037))) (node (node (lf 918820095354028164) (lf 3482023) (lf 6493920523659648335884) (lf 918820095354028164)) (node (lf 105564995961004) (lf 1008913529518686238) (lf 9076861048134287851600) (lf 105564995961004)) (node (lf 59928551710789) (lf 117661435084876) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443580645) (lf 936833944174329870) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087049461892) (lf 3473719) (lf 9076680867865308987406) (lf 954862087049461892)) (node (lf 1107989974287311026) (lf 1135012667535679552) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14295916691) (lf 8264925065921484406828) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413527748780) (lf 1130537657895387172) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1400995) (lf 3482023) (lf 7305703376888051138596) (lf 1400995)) (node (lf 16980091037) (lf 1144052856904466556) (lf 16980091037) (lf 16980091037)) (node (lf 9076798001593970114710) (lf 9298122882434240004148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 1044942876092203076) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617368583) (lf 8389566573) (lf 972852292208607240) (lf 2617368583)) (node (lf 1433647) (lf 14227767363) (lf 8560181059691454447664) (lf 1433647)) (node (lf 44535120453641) (lf 136350985551916) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101321431) (lf 882790748243132424) (lf 15101321431) (lf 15101321431))) (node (node (lf 10671480971) (lf 3457297) (lf 8560027917512914272268) (lf 10671480971)) (node (lf 31339638464533) (lf 1008900885470511148) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 139653010145376) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798631) (lf 1130500273425743892) (lf 7986798631) (lf 7986798631))) (node (node (lf 819742003734659206) (lf 3342661) (lf 972858889278373908) (lf 819742003734659206)) (node (lf 136901614297269) (lf 963882476215304259) (lf 136901614297269) (lf 136901614297269)) (node (lf 102762974726246480931749908) (lf 7822338316140471222316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449944145) (lf 138004279394342) (lf 7449944145) (lf 7449944145))) (node (node (lf 3691372583) (lf 3219847) (lf 7969876235535350530084) (lf 3691372583)) (node (lf 12819292335) (lf 810733698323546128) (lf 12819292335) (lf 12819292335)) (node (lf 119311441764553) (lf 7527172407557188288576) (lf 119311441764553) (lf 119311441764553)) (node (lf 113039213249465437307715638) (lf 1130538759688732742) (lf 113039213249465437307715638) (lf 113039213249465437307715638))))) (node (node (node (node (lf 548883) (lf 9150697582724241866934) (lf 1130538761970434152) (lf 548883)) (node (lf 7046897713) (lf 100066497314832) (lf 9076770951952484466724) (lf 7046897713)) (node (lf 1614019) (lf 963882476215304208) (lf 1614019) (lf 1614019)) (node (lf 104576584825608356753915930) (lf 9372081002112122585152) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 109960357789828) (lf 8523849793) (lf 8781478916191355863048) (lf 109960357789828)) (node (lf 1071961176731410602) (lf 734173611149213724) (lf 9002902921859335503928) (lf 1071961176731410602)) (node (lf 128107132035271) (lf 136351522422836) (lf 128107132035271) (lf 128107132035271)) (node (lf 942181) (lf 666609718919331852) (lf 942181) (lf 942181))) (node (node (lf 10035389090457605734408) (lf 3490079) (lf 8707836057283482812428) (lf 10035389090457605734408)) (node (lf 6936804533563976614036) (lf 918833285130903604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14966907023) (lf 8265006121918684200988) (lf 14966907023) (lf 14966907023)) (node (lf 136355080077512) (lf 1044920335768289302) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14832345237) (lf 3539285) (lf 7674584207470803320854) (lf 14832345237)) (node (lf 1564827) (lf 1144030864524427348) (lf 1564827) (lf 1564827)) (node (lf 48934106587159) (lf 9298059828740921819182) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880275) (lf 1130522265537675312) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7158066364012550996100) (lf 66528305946681) (lf 6493893499862860808200) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 139646432993296) (lf 972878680487821350) (lf 26941055082509)) (node (lf 125908377247941) (lf 116558702215196) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810525) (lf 9372062994310682837068) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 794689) (lf 8560262102494514708488) (lf 42334217707533)) (node (lf 401453) (lf 1134992876326379548) (lf 8560262135479863541828) (lf 401453)) (node (lf 7969930299079227113608) (lf 123158187999296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925283) (lf 1044920335097200652) (lf 1925283) (lf 1925283))) (node (node (lf 46732801122309) (lf 3359023) (lf 7969732108252646506510) (lf 46732801122309)) (node (lf 93696104730989123407855654) (lf 1144014371850010678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5436416017) (lf 7822230222052832739358) (lf 5436416017) (lf 5436416017)) (node (lf 139104127639757) (lf 1130512369127571492) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12953313437) (lf 3408225) (lf 9076861016248450646038) (lf 12953313437)) (node (lf 4094009373) (lf 1135030264486920288) (lf 4094009373) (lf 4094009373)) (node (lf 119311441649815) (lf 9150449850652492824628) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641320629) (lf 1130531062167699512) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 11074117765) (lf 1121531563521802424) (lf 7305649318299359805448) (lf 11074117765)) (node (lf 97318390243469) (lf 13087719478) (lf 7969822198936891752496) (lf 97318390243469)) (node (lf 118210990497927) (lf 136350046027806) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980353237) (lf 698139315229851656) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828892453707908) (lf 3211529) (lf 7969660049559096819724) (lf 918828892453707908)) (node (lf 3691421747) (lf 1134993975838007326) (lf 9076897092324469669996) (lf 3691421747)) (node (lf 59928820162573) (lf 139651667968076) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676933) (lf 1130531059349127182) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836371475) (lf 3506491) (lf 6789077440436839301140) (lf 47830836371475)) (node (lf 1515577) (lf 1144021520621748288) (lf 1515577) (lf 1515577)) (node (lf 8929188018558074372242) (lf 8264952087519248678956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718443) (lf 101158828163099) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020201989) (lf 3195253) (lf 8707655926492527198244) (lf 3020201989)) (node (lf 4362592303) (lf 11677319184) (lf 4362592303) (lf 4362592303)) (node (lf 66526426882133) (lf 8265006136212335362102) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618382004) (lf 1130534361507938372) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4765048839) (lf 1139548161054703836) (lf 1098953083654029320) (lf 4765048839)) (node (lf 61026184060943) (lf 14362001475) (lf 8707800048277673082928) (lf 61026184060943)) (node (lf 48933703852101) (lf 100067235512366) (lf 48933703852101) (lf 48933703852101)) (node (lf 1827031) (lf 936833943771676680) (lf 1827031) (lf 1827031))) (node (node (lf 11745222791) (lf 3195157) (lf 792710503452688396) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 1144008874291871788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132676) (lf 6641539521041959993372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257863) (lf 1130517865612050452) (lf 15638257863) (lf 15638257863))) (node (node (lf 963870386419851398) (lf 3260743) (lf 7674674278363839266836) (lf 963870386419851398)) (node (lf 1116998273120780468) (lf 1117004865827602499) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 117112149942421) (lf 9150548925446248644652) (lf 117112149942421) (lf 117112149942421)) (node (lf 893033) (lf 138004682096678) (lf 893033) (lf 893033))) (node (node (lf 3825524773) (lf 3359103) (lf 9076680879959936892964) (lf 3825524773)) (node (lf 17114325167) (lf 864785690750451728) (lf 17114325167) (lf 17114325167)) (node (lf 136903762043081) (lf 7822338327135587500096) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204444672231) (lf 1130533262801600592) (lf 140204444672231) (lf 140204444672231))))) (node (node (node (node (lf 1204357) (lf 8121147509) (lf 1130537662727225452) (lf 1204357)) (node (lf 10920940896786848186376) (lf 109955995164688) (lf 9076861023945032040484) (lf 10920940896786848186376)) (node (lf 1613893) (lf 1135030259721961488) (lf 1613893) (lf 1613893)) (node (lf 2056413) (lf 8265096218100487585864) (lf 2056413) (lf 2056413))) (node (node (lf 1006739467) (lf 1040481) (lf 7969876220142187741192) (lf 1006739467)) (node (lf 1450033) (lf 783712101566103580) (lf 9002947957855609290808) (lf 1450033)) (node (lf 128106595147913) (lf 109963377180726) (lf 128106595147913) (lf 128106595147913)) (node (lf 106994141370981130044981282) (lf 1130493675819008012) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3227943) (lf 6051198666989325418510) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1008913530995081268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999913480043151502) (lf 8265060165114212745244) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906726091) (lf 1107970730551590934) (lf 15906726091) (lf 15906726091))) (node (node (lf 8117414155484147122316) (lf 3539287) (lf 9002749780780306956310) (lf 8117414155484147122316)) (node (lf 2056371) (lf 1008923977362178134) (lf 2056371) (lf 2056371)) (node (lf 65426915254295) (lf 9150548926545760272430) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 1130533260654116912) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 66527500640313) (lf 8559928836122088685576) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 13087506460) (lf 936856480001851430) (lf 90671650296583557193433100)) (node (lf 8412634141899923931268) (lf 138548935098396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321693) (lf 9371909876321398472788) (lf 6510321693) (lf 6510321693))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 9076861008551869251592) (lf 81000834017453136196747268)) (node (lf 4362477585) (lf 810737553727979550) (lf 7969930297422576746566) (lf 4362477585)) (node (lf 8560262142083443753096) (lf 112163608428616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876069) (lf 698140415144149006) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 3375413) (lf 828740400520151054) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 963875879145463872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101206733) (lf 7896125284738862252062) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590573) (lf 1130517866685792292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12886196380) (lf 3162467) (lf 891802890870767652) (lf 12886196380)) (node (lf 12953559213) (lf 1135043456478969976) (lf 12953559213) (lf 12953559213)) (node (lf 135804653068487) (lf 9298059832039456702516) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028069) (lf 1130537659237564472) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 13221798021) (lf 1040507) (lf 8707601867903835865096) (lf 13221798021)) (node (lf 130304007577741) (lf 13087801408) (lf 9002839867066505691184) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 98967589650476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980353181) (lf 738675560167014408) (lf 16980353181) (lf 16980353181))) (node (node (lf 17043571204103) (lf 3178765) (lf 6789077436038792790028) (lf 17043571204103)) (node (lf 12282388627) (lf 878297596391964716) (lf 12282388627) (lf 12282388627)) (node (lf 100344827885064449117683724) (lf 138552693194836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15369543845) (lf 1130534357884059662) (lf 15369543845) (lf 15369543845))) (node (node (lf 10256777044238822162438) (lf 3408193) (lf 7231862348601457147924) (lf 10256777044238822162438)) (node (lf 4362543159) (lf 963880277192015939) (lf 4362543159) (lf 4362543159)) (node (lf 64327403610181) (lf 7379562415175108132908) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 138001863180326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 125906229502117) (lf 3162487) (lf 7305739405685070168100) (lf 125906229502117)) (node (lf 8523341879) (lf 13422362640) (lf 8523341879) (lf 8523341879)) (node (lf 53332287332425) (lf 8265096208204882935862) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 972886381565771846) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 9335178535360133824700) (lf 7674638242969750470664) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 15033172035) (lf 8781695110963702595632) (lf 91276186993368266130636814)) (node (lf 48933166948361) (lf 116559910174766) (lf 48933166948361) (lf 48933166948361)) (node (lf 1826975) (lf 1044920334828765192) (lf 1826975) (lf 1826975))) (node (node (lf 26939175854093) (lf 3277079) (lf 7674638245168773726220) (lf 26939175854093)) (node (lf 93091568025198314593222676) (lf 918829992434565166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854107422429315212) (lf 8264916049926136627228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1108016365787996358) (lf 1130533258775068692) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 221203) (lf 3375437) (lf 7674728321559367811092) (lf 221203)) (node (lf 499755) (lf 1144026463994478659) (lf 499755) (lf 499755)) (node (lf 119311307415701) (lf 9372062976718496792620) (lf 119311307415701) (lf 119311307415701)) (node (lf 7315529777) (lf 138005219033126) (lf 7315529777) (lf 7315529777))) (node (node (lf 3288653833) (lf 1335312) (lf 8707755005684329529380) (lf 3288653833)) (node (lf 106115691389105) (lf 864790088797028368) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904298930377) (lf 9298077853035035983936) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775440055) (lf 1044953871208480856) (lf 136905775440055) (lf 136905775440055))))) (node (node (node (node (lf 1204359) (lf 8121147481) (lf 1130538762373087342) (lf 1204359)) (node (lf 11745468587) (lf 117653516083216) (lf 936845484885409830) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 86871887822876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056415) (lf 9150593976835685220424) (lf 2056415) (lf 2056415))) (node (node (lf 11476770955) (lf 8389599329) (lf 7674737322161552801800) (lf 11476770955)) (node (lf 3288719405) (lf 864780749122306076) (lf 9076861034940148318264) (lf 3288719405)) (node (lf 128107668906181) (lf 123157516910646) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876163) (lf 792710508485935116) (lf 1876163) (lf 1876163))) (node (node (lf 14161207443) (lf 3424553) (lf 6493929531958414721038) (lf 14161207443)) (node (lf 31339772698647) (lf 918834390481076278) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978770662473870) (lf 9150593952646429409308) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224444023324234301610) (lf 792723697592205339) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10551960982613777399822) (lf 3293529) (lf 1107967979624382486) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 1135024762163740739) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 103366625961301253300994070) (lf 9371954891426951331886) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 1130537658700693552) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 136905775456441) (lf 7231790284410349322248) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 11544059948) (lf 1044949469739221030) (lf 90673421238059478307602444)) (node (lf 12027664485213765386246) (lf 98966650126366) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389369933) (lf 9298276029010826690656) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093893) (lf 3318163) (lf 6789041407241773760524) (lf 112710479093893)) (node (lf 106114751783085) (lf 918823944785068062) (lf 9003056051943247773766) (lf 106114751783085)) (node (lf 13758980235) (lf 136352864600136) (lf 13758980235) (lf 13758980235)) (node (lf 7315693637) (lf 85221680922638) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136283269) (lf 3506485) (lf 9076590795872761413646) (lf 117110136283269)) (node (lf 135802505339063) (lf 1116998271643877440) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 9298167906335885885470) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 1044925283906158628) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15033958558) (lf 3342691) (lf 1062939679260983332) (lf 15033958558)) (node (lf 12685058205) (lf 1144050653250650179) (lf 12685058205) (lf 12685058205)) (node (lf 8191327264458147414166) (lf 8265096207105371308084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641205941) (lf 936856485035114564) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1543577607) (lf 2089211) (lf 828737101985267720) (lf 1543577607)) (node (lf 8707655931444491223180) (lf 13691543628) (lf 7969876242132420296752) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 6510338079) (lf 792718755695558664) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961376916589078724614) (lf 3211535) (lf 7231862344203410636812) (lf 9961376916589078724614)) (node (lf 31339638579237) (lf 864785690951942188) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886871749) (lf 138552827412566) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274535) (lf 1130493676355878932) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782145171) (lf 3195205) (lf 8560027921910960783380) (lf 118209782145171)) (node (lf 66524816023605) (lf 1144024269602144328) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327135043605) (lf 8265006130714777223212) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449976937) (lf 138002668584998) (lf 7449976937) (lf 7449976937))) (node (node (lf 1026919682631049378) (lf 3309943) (lf 8707691955289546227748) (lf 1026919682631049378)) (node (lf 12953575607) (lf 15033171984) (lf 12953575607) (lf 12953575607)) (node (lf 12691900403601495457864) (lf 9150593966940080570422) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69826975031351) (lf 1062958374113345606) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1122313) (lf 1148555360443678942) (lf 9002803816279254106120) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 16643981379) (lf 7969876246530466807864) (lf 91277957943850287122137102)) (node (lf 57729796874249) (lf 138550143057966) (lf 57729796874249) (lf 57729796874249)) (node (lf 12986944728738600517712) (lf 1071941932593037320) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44533509398543) (lf 3440925) (lf 9002803818478277361676) (lf 44533509398543)) (node (lf 134702322573477) (lf 963865983540813870) (lf 134702322573477) (lf 134702322573477)) (node (lf 14966988999) (lf 7896017197248293535772) (lf 14966988999) (lf 14966988999)) (node (lf 860233) (lf 1130538756333289492) (lf 860233) (lf 860233))) (node (node (lf 1269899) (lf 3490125) (lf 8560226080294565445652) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 1008922875703066708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 134704470204565) (lf 7896026214343152943150) (lf 134704470204565) (lf 134704470204565)) (node (lf 663601) (lf 1130504673351368752) (lf 663601) (lf 663601))) (node (node (lf 7046750217) (lf 86865915133968) (lf 8560226089090658467876) (lf 7046750217)) (node (lf 12953559225) (lf 963870381587218448) (lf 12953559225) (lf 12953559225)) (node (lf 1117015867454570696) (lf 9371900858127027437632) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 135805995245751) (lf 1130534362850115672) (lf 135805995245751) (lf 135805995245751)))))) (node (node (node (node (node (lf 90117) (lf 9372063017957968363734) (lf 1130534363923857512) (lf 90117)) (node (lf 7046897701) (lf 107214061027344) (lf 8560262117887677497380) (lf 7046897701)) (node (lf 581699) (lf 1135017065582231568) (lf 581699) (lf 581699)) (node (lf 778315) (lf 9371954901322555981888) (lf 778315) (lf 778315))) (node (node (lf 9195012228) (lf 8523849849) (lf 7969822176946659196936) (lf 9195012228)) (node (lf 131403519221903) (lf 17046986878) (lf 7969885253729721565240) (lf 131403519221903)) (node (lf 128106595147973) (lf 112162266251316) (lf 128106595147973) (lf 128106595147973)) (node (lf 15101272273) (lf 1130538755527983112) (lf 15101272273) (lf 15101272273))) (node (node (lf 10035244958226898321416) (lf 3408159) (lf 8707800028486463782924) (lf 10035244958226898321416)) (node (lf 134702591025317) (lf 1144009973803499566) (lf 134702591025317) (lf 134702591025317)) (node (lf 13624729743) (lf 7379562406379015110684) (lf 13624729743) (lf 13624729743)) (node (lf 128108541542600) (lf 1130504671606538262) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10478164998020038606860) (lf 3391829) (lf 6789140491931134230550) (lf 10478164998020038606860)) (node (lf 2056381) (lf 1135023665269669972) (lf 2056381) (lf 2056381)) (node (lf 9003002017000365523092) (lf 9298023799943902789678) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 936845489918836784) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597579) (lf 8121131097) (lf 7674476113383164837896) (lf 1597579)) (node (lf 8633859947400709554314) (lf 136347495456784) (lf 1107982273275625510) (lf 8633859947400709554314)) (node (lf 125907840344261) (lf 105563585773596) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056395) (lf 8265096220299510841420) (lf 2056395) (lf 2056395))) (node (node (lf 42333143932939) (lf 991329) (lf 7969930263337716285448) (lf 42333143932939)) (node (lf 3288719377) (lf 1008913529384468508) (lf 7969930296323065118788) (lf 3288719377)) (node (lf 128107132035209) (lf 112163071557696) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892515) (lf 1130517865075179532) (lf 1892515) (lf 1892515))) (node (node (lf 46732801122323) (lf 3457325) (lf 7231862345302922264590) (lf 46732801122323)) (node (lf 34638307581975) (lf 1116992774085738550) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750395921) (lf 8264916051025648255006) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389500973) (lf 882795697320525860) (lf 8389500973) (lf 8389500973))) (node (node (lf 12819095695) (lf 3539291) (lf 9076590800270807924758) (lf 12819095695)) (node (lf 4094074925) (lf 1117015865977405536) (lf 4094074925) (lf 4094074925)) (node (lf 122610110881991) (lf 7527136372163099492404) (lf 122610110881991) (lf 122610110881991)) (node (lf 112434676557187076642734132) (lf 1130517868027969592) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 11074084997) (lf 136904835801273) (lf 6493992579054663139336) (lf 11074084997)) (node (lf 130303739125925) (lf 12080144436) (lf 7231952435987167510576) (lf 130303739125925)) (node (lf 15503794375) (lf 116558836432926) (lf 15503794375) (lf 15503794375)) (node (lf 16980386013) (lf 1130480481410842632) (lf 16980386013) (lf 16980386013))) (node (node (lf 918828891447050372) (lf 3514795) (lf 6789068428839538032652) (lf 918828891447050372)) (node (lf 12886352046) (lf 1116982328389730334) (lf 9076861052532334362712) (lf 12886352046)) (node (lf 42336231399437) (lf 123158993305676) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241477) (lf 1130517865209397262) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957683957892) (lf 3359035) (lf 8560226076996030562318) (lf 7822230220957683957892)) (node (lf 1107986675685277846) (lf 1135014321366990912) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16309215443) (lf 7084360466799689891884) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 96760244781083) (lf 1957999) (lf 1957999))) (node (node (lf 1466531) (lf 3359091) (lf 7674638258362913259556) (lf 1466531)) (node (lf 9298023808193998979228) (lf 10469212176) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1777753) (lf 9298167918430513791028) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 1130531062973005892) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4764852231) (lf 114852565098911132447113276) (lf 1044909887320277000) (lf 4764852231)) (node (lf 26941189349415) (lf 14228676692) (lf 9002902917461288992816) (lf 26941189349415)) (node (lf 57730333745223) (lf 138550008840236) (lf 57730333745223) (lf 57730333745223)) (node (lf 1843423) (lf 1130511267736879112) (lf 1843423) (lf 1843423))) (node (node (lf 11745222795) (lf 3490065) (lf 8707601870102859120652) (lf 11745222795)) (node (lf 64325255864357) (lf 1008913530458210348) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 138555109113976) (lf 130306960629957) (lf 130306960629957)) (node (lf 6912794663) (lf 1130504671472320532) (lf 6912794663) (lf 6912794663))) (node (node (lf 963857191810515078) (lf 3162439) (lf 6789194534027151147028) (lf 963857191810515078)) (node (lf 136902151184567) (lf 963882483530252364) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307530437) (lf 7896125292435443646508) (lf 119311307530437) (lf 119311307530437)) (node (lf 909393) (lf 129752774836262) (lf 909393) (lf 909393))) (node (node (lf 56628540203047) (lf 3375485) (lf 8560172045895129923620) (lf 56628540203047)) (node (lf 12819292319) (lf 900805692213133328) (lf 12819292319) (lf 12819292319)) (node (lf 136903762043093) (lf 7822320312737077985344) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204444672243) (lf 1130522267685158992) (lf 140204444672243) (lf 140204444672243))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372063017957162926262) (lf 1071986464089030764) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 107214597963792) (lf 8707908128071660404772) (lf 7046832137)) (node (lf 1630403) (lf 1117004865827602448) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 7822338331533634011208) (lf 1827037) (lf 1827037))) (node (node (lf 13422895238) (lf 1040505) (lf 9002839845076273135624) (lf 13422895238)) (node (lf 1071953480082866318) (lf 711654507528044572) (lf 7969930289725995352120) (lf 1071953480082866318)) (node (lf 114912455614601) (lf 138550545711156) (lf 114912455614601) (lf 114912455614601)) (node (lf 827459) (lf 1130484879725854732) (lf 827459) (lf 827459))) (node (node (lf 1204243) (lf 3522847) (lf 9002983962463372509196) (lf 1204243)) (node (lf 9002857885867424759972) (lf 954862087988478004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040648847) (lf 9150449837458353291292) (lf 16040648847) (lf 16040648847)) (node (lf 1925227) (lf 1130531059885998102) (lf 1925227) (lf 1925227))) (node (node (lf 12684861581) (lf 3359063) (lf 7969732112650693017622) (lf 12684861581)) (node (lf 2056383) (lf 1144030862041055299) (lf 2056383) (lf 2056383)) (node (lf 52232775720983) (lf 9371846805035894243374) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577880243) (lf 1044931880975925296) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1089541) (lf 8121032793) (lf 6789041405042750504968) (lf 1089541)) (node (lf 59926672416805) (lf 139651063988240) (lf 1044936275599491110) (lf 59926672416805)) (node (lf 117111747289221) (lf 117658213859356) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321749) (lf 9372081008709192351820) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217805837) (lf 3162371) (lf 8707836055084459556872) (lf 42334217805837)) (node (lf 35737416605713) (lf 1144003926019784732) (lf 8707836088069808390212) (lf 35737416605713)) (node (lf 8560226109437932765320) (lf 136352327729216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990851) (lf 1130531059214909452) (lf 1990851) (lf 1990851))) (node (node (lf 10182981046450943836164) (lf 3408175) (lf 8560027918612425900046) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 918839888039215168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223377) (lf 7896017198347805163550) (lf 6510223377) (lf 6510223377)) (node (lf 139104127639725) (lf 936838887815544859) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15100797085) (lf 3440993) (lf 792723697592221732) (lf 15100797085)) (node (lf 8389107757) (lf 1144037461594194016) (lf 8389107757) (lf 8389107757)) (node (lf 135804250415255) (lf 9298023803242437673012) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 1062950677531951160) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 1121531562716496056) (lf 7674584199774221926408) (lf 13221601413)) (node (lf 130304007577765) (lf 12885426211) (lf 8560118009296671146032) (lf 130304007577765)) (node (lf 15503909063) (lf 138549069316126) (lf 15503909063) (lf 15503909063)) (node (lf 14832803997) (lf 1130484879457419272) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171471) (lf 3227913) (lf 8559955859918876213260) (lf 1171471)) (node (lf 12282405043) (lf 1144003926154002462) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 117661971955796) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 1062934733740933134) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832447049751) (lf 3522875) (lf 738671705299648532) (lf 47832447049751)) (node (lf 35737953558581) (lf 918844286085726280) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 9371756731943835041836) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 101165472088102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29140078338053) (lf 3277173) (lf 8781442902787499622436) (lf 29140078338053)) (node (lf 4362592287) (lf 12080021520) (lf 4362592287) (lf 4362592287)) (node (lf 53332287348809) (lf 7896107283534492270646) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150688575524852891828) (lf 1130537660042870852) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 9597689991) (lf 1139548161054703804) (lf 6789194527430081380360) (lf 9597689991)) (node (lf 25841409253391) (lf 14362894422) (lf 9002947953457562779696) (lf 25841409253391)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114587351) (lf 1130517864806744072) (lf 17114587351) (lf 17114587351))) (node (node (lf 11745353871) (lf 3277077) (lf 936825693676027916) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 810743601377476654) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117504253868195217548) (lf 7895918118056491204636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577847527) (lf 1044920335634071572) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551422750854) (lf 3293511) (lf 8560117993903508357140) (lf 7896026205551422750854)) (node (lf 136351858475188) (lf 1135019267223158860) (lf 136351858475188) (lf 136351858475188)) (node (lf 134705007239381) (lf 9150593961442522431532) (lf 134705007239381) (lf 134705007239381)) (node (lf 7315726417) (lf 134150821412902) (lf 7315726417) (lf 7315726417))) (node (node (lf 2617548809) (lf 3383707) (lf 7674737337554715590692) (lf 2617548809)) (node (lf 17114325151) (lf 900814488306286608) (lf 17114325151) (lf 17114325151)) (node (lf 123709622493385) (lf 7896125303430559924288) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204444672215) (lf 1130534362313244752) (lf 140204444672215) (lf 140204444672215))))) (node (node (node (node (lf 1335429) (lf 66528440393817) (lf 1108015261108060268) (lf 1335429)) (node (lf 1400875) (lf 109964249595920) (lf 9076897052742051069988) (lf 1400875)) (node (lf 46734412161093) (lf 1135043453861691408) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810587) (lf 9150539933640156676168) (lf 1810587) (lf 1810587))) (node (node (lf 2885804043) (lf 1040449) (lf 8560172030501967134728) (lf 2885804043)) (node (lf 3288719405) (lf 810733699330375708) (lf 8707836081472738623544) (lf 3288719405)) (node (lf 119311039013061) (lf 112162400469046) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892581) (lf 85221546704908) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3260711) (lf 6493920524759159963662) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1116991674574110772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071971074081079438) (lf 8265096193911231774748) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906726059) (lf 1130538756467507222) (lf 15906726059) (lf 15906726059))) (node (node (lf 1302559) (lf 3178841) (lf 9076536757075279380502) (lf 1302559)) (node (lf 1400987) (lf 1117010366271782998) (lf 1400987) (lf 1400987)) (node (lf 52232641372183) (lf 9371909855430677545006) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727597867093) (lf 1071953478740197424) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 4630585349) (lf 136905775554793) (lf 6051198663690790535176) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 10940039198) (lf 972885277557686310) (lf 90673421238059478307651620)) (node (lf 8412670170696942895236) (lf 139648446742556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241820749) (lf 9298167936022699835476) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049483) (lf 3260675) (lf 9003083039456151584776) (lf 95118293049483)) (node (lf 532529) (lf 819744752982736926) (lf 8560226107782356140102) (lf 532529)) (node (lf 1663051) (lf 116561655005256) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 1130485979371716622) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626117) (lf 3391797) (lf 1044913185855160334) (lf 99516339626117)) (node (lf 101717107957911) (lf 963877535526600768) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206729) (lf 9150548917749667250206) (lf 15101206729) (lf 15101206729)) (node (lf 130307497500845) (lf 972867685371379739) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15033680028) (lf 3195235) (lf 936838887815561252) (lf 15033680028)) (node (lf 12953559197) (lf 1135043453861691459) (lf 12953559197) (lf 12953559197)) (node (lf 122609976533143) (lf 9371846808334429126708) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028053) (lf 1130538758749208632) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 7231862348606289805445) (lf 1007731) (lf 8781388844198808289288) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 13423108168) (lf 9076626843361478115376) (lf 130303739076749)) (node (lf 1646665) (lf 100067101294636) (lf 1646665) (lf 1646665)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911))) (node (node (lf 25839664226311) (lf 3195149) (lf 738667307253137420) (lf 25839664226311)) (node (lf 16308920467) (lf 810742501865848876) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 139652204838996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 698140415546802196) (lf 1892455) (lf 1892455))) (node (node (lf 10256777044239291965446) (lf 3522881) (lf 7305649324896429572116) (lf 10256777044239291965446)) (node (lf 66524816023607) (lf 1135017065582231619) (lf 66524816023607) (lf 66524816023607)) (node (lf 48933972254741) (lf 7527136367765052981292) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 108862053597222) (lf 16040911023) (lf 16040911023))) (node (node (lf 125905692565637) (lf 3211639) (lf 7674674287159932289060) (lf 125905692565637)) (node (lf 4228243487) (lf 13690830864) (lf 4228243487) (lf 4228243487)) (node (lf 66526963769429) (lf 9298113876334496874550) (lf 66526963769429) (lf 66526963769429)) (node (lf 69827109511255) (lf 1130522267014070342) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 13355835527) (lf 2089087) (lf 7969786148149640167432) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 15033983072) (lf 9076861030542101807152) (lf 91277957943850287122169894)) (node (lf 57729259970569) (lf 117659421818926) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587295) (lf 1130531058946473992) (lf 17114587295) (lf 17114587295))) (node (node (lf 44531361898509) (lf 3326231) (lf 7969786150348663422988) (lf 44531361898509)) (node (lf 101716973740197) (lf 918829986596020270) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 7895990175650529263644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1908841) (lf 1071941933398343700) (lf 1908841) (lf 1908841))) (node (node (lf 1286299) (lf 3391821) (lf 8781532965983954173972) (lf 1286299)) (node (lf 516147) (lf 1144026468625399884) (lf 516147) (lf 516147)) (node (lf 134704738771093) (lf 9372080991117006307372) (lf 134704738771093) (lf 134704738771093)) (node (lf 860241) (lf 828759092217905179) (lf 860241) (lf 860241))) (node (node (lf 7046832167) (lf 548880) (lf 8781541981979301953572) (lf 7046832167)) (node (lf 12953575609) (lf 918833285130780688) (lf 12953575609) (lf 12953575609)) (node (lf 1008925627905638600) (lf 9371864829330008408128) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905775308983) (lf 1130531064315183192) (lf 136905775308983) (lf 136905775308983))))) (node (node (node (node (lf 1335431) (lf 8121147449) (lf 5239505895649074839560) (lf 1335431)) (node (lf 11611234443) (lf 117660831105040) (lf 972874282441244710) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 94568469331996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826971) (lf 9298167929425630068808) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 8389599297) (lf 7969885227341442498568) (lf 13624254603)) (node (lf 3288719377) (lf 900805692213452828) (lf 9003083065844430651448) (lf 3288719377)) (node (lf 119310502109321) (lf 136351656640566) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876131) (lf 1130500272888872972) (lf 1876131) (lf 1876131))) (node (node (lf 14161436819) (lf 3457321) (lf 6789077437138304417806) (lf 14161436819)) (node (lf 65424767508519) (lf 918834384642531382) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 9298167905236374257692) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 792723704772952100) (lf 1941613) (lf 1941613))) (node (node (lf 86441664369572064459407374) (lf 3359067) (lf 6789194535126662774806) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 1135024766928781398) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 7822239241346715402292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389332) (lf 1107982275759226928) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 4630683653) (lf 136905775325369) (lf 7305577260705321746440) (lf 4630683653)) (node (lf 97318390292645) (lf 11543273516) (lf 1044953867785797670) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 100066161770526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6241755165) (lf 9372063005305799114848) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835717) (lf 3326211) (lf 7674485122781442850828) (lf 112711552835717)) (node (lf 105564995961004) (lf 918821190502998046) (lf 9076861042636729712710) (lf 105564995961004)) (node (lf 1925323) (lf 138551887888456) (lf 1925323) (lf 1925323)) (node (lf 7852564549) (lf 792718756098211854) (lf 7852564549) (lf 7852564549))) (node (node (lf 810733704834072708) (lf 3359031) (lf 7674674275065304383502) (lf 810733704834072708)) (node (lf 135802102669463) (lf 1116998268757762112) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 9298275992726942973982) (lf 5839167571) (lf 5839167571)) (node (lf 1067481769849749676) (lf 1130531060825522212) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15033958556) (lf 3285391) (lf 1098968476816818212) (lf 15033958556)) (node (lf 16980091061) (lf 1144050657881211000) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571222) (lf 9150539922645040398388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641074869) (lf 1130517868833275972) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 2617319431) (lf 2056435) (lf 882780298319020040) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 13690830915) (lf 8560172052492199690288) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 116559775957036) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604055) (lf 1130500272620437512) (lf 8523604055) (lf 8523604055))) (node (node (lf 9961448974183116652550) (lf 3244303) (lf 7305649320498383061004) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 918828892922937388) (lf 31339638579221) (lf 31339638579221)) (node (lf 112713566560397) (lf 139652339056726) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927751) (lf 85222083575828) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171532423) (lf 3227973) (lf 8707601874500905631764) (lf 118208171532423)) (node (lf 8120639541) (lf 954875276826345507) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632900) (lf 9371810775139363586092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 909421) (lf 118757658394662) (lf 909421) (lf 909421))) (node (node (lf 1026915284114751620) (lf 3342711) (lf 9002839860469435924516) (lf 1026915284114751620)) (node (lf 12953575599) (lf 16643981328) (lf 12953575599) (lf 12953575599)) (node (lf 12691900407449987498056) (lf 9298167919530025418806) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113039213253971786519593046) (lf 1130533262130511942) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 1140924423) (lf 1148555360443678910) (lf 9076590792574226530312) (lf 1140924423)) (node (lf 97318524510351) (lf 16644595832) (lf 8560172056890246201400) (lf 97318524510351)) (node (lf 57730333745161) (lf 139649654702126) (lf 57730333745161) (lf 57730333745161)) (node (lf 15101321433) (lf 1130534357481406472) (lf 15101321433) (lf 15101321433))) (node (node (lf 26939175837705) (lf 3473693) (lf 7674674273965792755724) (lf 26939175837705)) (node (lf 134702322573461) (lf 1008901984982138926) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040730823) (lf 8264952078723155656732) (lf 16040730823) (lf 16040730823)) (node (lf 136904835915977) (lf 85222217793558) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1286173) (lf 3539277) (lf 8560262109091584475156) (lf 1286173)) (node (lf 1564861) (lf 1008922871206674499) (lf 1564861) (lf 1564861)) (node (lf 9003002018649834406084) (lf 8264961095818015064110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577299093589848621104) (lf 882802294390292528) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 3825606693) (lf 94568939094032) (lf 8707800041680603316260) (lf 3825606693)) (node (lf 12953559217) (lf 1116998268757737488) (lf 12953559217) (lf 12953559217)) (node (lf 1117015867454554312) (lf 9298122889031309770816) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204310323415) (lf 1098997064589541464) (lf 140204310323415) (lf 140204310323415)))))) (node (node (node (node (node (lf 155653) (lf 9372063017957968363702) (lf 1099005862830047336) (lf 155653)) (node (lf 7046733833) (lf 98966985670672) (lf 8707836070477622345764) (lf 7046733833)) (node (lf 614467) (lf 1144024264971190288) (lf 614467) (lf 614467)) (node (lf 680011) (lf 9298276011418640646208) (lf 680011) (lf 680011))) (node (node (lf 109960357789828) (lf 1040509) (lf 8560117987306438590472) (lf 109960357789828)) (node (lf 131403384971407) (lf 17046683715) (lf 8560181064089500958776) (lf 131403384971407)) (node (lf 110514274869385) (lf 116560312827956) (lf 110514274869385) (lf 110514274869385)) (node (lf 1013431976714764496) (lf 698136016963354636) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10035389090457605750796) (lf 3440927) (lf 8781587004781436207116) (lf 10035389090457605750796)) (node (lf 134702591025301) (lf 819754099167117364) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040681615) (lf 7822284264148849655836) (lf 16040681615) (lf 16040681615)) (node (lf 1117020816129425608) (lf 1130511268676403222) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 85837127663780156267462668) (lf 3424597) (lf 7231862349700968775702) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 1135023662652096579) (lf 1564851) (lf 1564851)) (node (lf 9003002018649834291348) (lf 9371810776238875213870) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662547) (lf 1130517867491098672) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335443) (lf 8121131065) (lf 8559919828922833928200) (lf 1335443)) (node (lf 1417261) (lf 138546787147792) (lf 882806686598234150) (lf 1417261)) (node (lf 112713432342661) (lf 109961632350236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1663131) (lf 9298113888429124780108) (lf 1663131) (lf 1663131))) (node (node (lf 24740957921293) (lf 991297) (lf 8560226073697495678984) (lf 24740957921293)) (node (lf 4362477613) (lf 1116982328255512604) (lf 8560226106682844512324) (lf 4362477613)) (node (lf 128107668906121) (lf 116561118134336) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990891) (lf 972862741059141644) (lf 1990891) (lf 1990891))) (node (node (lf 29139004465157) (lf 3506477) (lf 7305649321597894688782) (lf 29139004465157)) (node (lf 65424633159703) (lf 1135007172595253302) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436448785) (lf 7895990176750040891422) (lf 5436448785) (lf 5436448785)) (node (lf 7315497005) (lf 1130511269615927332) (lf 7315497005) (lf 7315497005))) (node (node (lf 14966841503) (lf 3318163) (lf 7674674279463350894614) (lf 14966841503)) (node (lf 4094074909) (lf 1135030262339436640) (lf 4094074909) (lf 4094074909)) (node (lf 122610110881943) (lf 7822284277342989189172) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104933028083) (lf 1130522266074546232) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 13221568645) (lf 1121531563521933528) (lf 6789140484234552836104) (lf 13221568645)) (node (lf 130303739125901) (lf 12215148598) (lf 7305739412282139934768) (lf 130303739125901)) (node (lf 13490512007) (lf 117658348077086) (lf 13490512007) (lf 13490512007)) (node (lf 15101304989) (lf 698136016694919176) (lf 15101304989) (lf 15101304989))) (node (node (lf 918828892453707914) (lf 3547567) (lf 7231790286609372577804) (lf 918828892453707914)) (node (lf 12886352044) (lf 1116979577060089886) (lf 9076861061328427384936) (lf 12886352044)) (node (lf 59928820162629) (lf 136353133035596) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241445) (lf 972862741193359374) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087519248516) (lf 3391803) (lf 9076861011850404134926) (lf 954862087519248516)) (node (lf 1107989974287310998) (lf 1144019869408149568) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14430134419) (lf 7822230229749414133804) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 96767425511462) (lf 8523735143) (lf 8523735143))) (node (node (lf 1351717) (lf 3424627) (lf 7969786163542802956324) (lf 1351717)) (node (lf 1564735) (lf 10603446288) (lf 1564735) (lf 1564735)) (node (lf 53332287348821) (lf 9371954894725486215220) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298276040563618513108) (lf 1062957274601717828) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2617434119) (lf 139104664527069) (lf 1062924286098194440) (lf 2617434119)) (node (lf 26941189316623) (lf 14362001443) (lf 7969930285327948841008) (lf 26941189316623)) (node (lf 48933166964745) (lf 139649520484396) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114603743) (lf 891797947497889800) (lf 17114603743) (lf 17114603743))) (node (node (lf 96217938911367) (lf 3522833) (lf 8781388846397831544844) (lf 96217938911367)) (node (lf 64325255864341) (lf 1116987276527599660) (lf 64325255864341) (lf 64325255864341)) (node (lf 121509793800333) (lf 139654620758136) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927463) (lf 1130511268542185492) (lf 16040927463) (lf 16040927463))) (node (node (lf 963870386419851410) (lf 3211591) (lf 8781442893991406600212) (lf 963870386419851410)) (node (lf 136902151184565) (lf 1008918473160097859) (lf 136902151184565) (lf 136902151184565)) (node (lf 134704738771155) (lf 8265060173910305767468) (lf 134704738771155) (lf 134704738771155)) (node (lf 909361) (lf 138004547862566) (lf 909361) (lf 909361))) (node (node (lf 88859811120685952352403462) (lf 3416479) (lf 8707745998485074772004) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 783720896249823248) (lf 17114325175) (lf 17114325175)) (node (lf 123709622509769) (lf 9298059838636526469184) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775538391) (lf 1130531063778312272) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 1106053) (lf 9372058511608756486326) (lf 1130534364192292972) (lf 1106053)) (node (lf 7046897673) (lf 105564055535632) (lf 9003056033251550101540) (lf 7046897673)) (node (lf 1663171) (lf 963886874261880848) (lf 1663171) (lf 1663171)) (node (lf 1810643) (lf 9371864833728054919240) (lf 1810643) (lf 1810643))) (node (node (lf 13422895236) (lf 8523817057) (lf 7305793433487435923464) (lf 13422895236)) (node (lf 1071961176731410574) (lf 774704902311346204) (lf 8560226100085774745656) (lf 1071961176731410574)) (node (lf 128107668906183) (lf 139650057355316) (lf 128107668906183) (lf 128107668906183)) (node (lf 827427) (lf 698140415009931276) (lf 827427) (lf 827427))) (node (node (lf 1543675923) (lf 3162407) (lf 8707908114877520871436) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 963869282075697204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040845455) (lf 7822338307344378200092) (lf 16040845455) (lf 16040845455)) (node (lf 7449976939) (lf 1062934734277804054) (lf 7449976939) (lf 7449976939))) (node (node (lf 14832345229) (lf 3408215) (lf 8560027923010472411158) (lf 14832345229)) (node (lf 1466539) (lf 1144030866671910996) (lf 1466539) (lf 1466539)) (node (lf 65426915254343) (lf 8265096203806836424750) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 1130531061630828592) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 872488965) (lf 8121032761) (lf 7231763262812585050120) (lf 872488965)) (node (lf 59926672416781) (lf 10940022812) (lf 1062950674377408550) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 123155772080156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321741) (lf 9150548947436481200212) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 9002983960264349253640) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 1144000075715338268) (lf 9002983993249698086980) (lf 4362477613)) (node (lf 8560262138234951729288) (lf 138551351017536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990819) (lf 1062934733606715404) (lf 1990819) (lf 1990819))) (node (node (lf 10182981059645083369476) (lf 3457327) (lf 9002749776382260445198) (lf 10182981059645083369476)) (node (lf 93696104703966975552176150) (lf 918839882200670272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12396644407632368042000) (lf 8264961087021922041886) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130307900154029) (lf 936838892849070116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15101075615) (lf 3473761) (lf 828752495148056612) (lf 15101075615)) (node (lf 8389107741) (lf 1144037459110920259) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 9371810779537410097204) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 1130533261190987832) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 1121530463204868280) (lf 7969732104954111623176) (lf 11074183301)) (node (lf 103915728511117) (lf 12886237248) (lf 8707691961886615994416) (lf 103915728511117)) (node (lf 14430036103) (lf 139648580960286) (lf 14430036103) (lf 14430036103)) (node (lf 16980353229) (lf 698140414741495816) (lf 16980353229) (lf 16980353229))) (node (node (lf 17043571204107) (lf 3260681) (lf 8781316788803793485836) (lf 17043571204107)) (node (lf 12148170899) (lf 1144001175226966046) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 123159530176596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 1130533258372415502) (lf 16443547845) (lf 16443547845))) (node (node (lf 10256632915856606773254) (lf 3350935) (lf 6493992585651732906004) (lf 10256632915856606773254)) (node (lf 3825655861) (lf 918844288233209928) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 8264961094718503436332) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040943791) (lf 138001057775654) (lf 16040943791) (lf 16040943791))) (node (node (lf 55528894341157) (lf 3309941) (lf 9002803831672416895012) (lf 55528894341157)) (node (lf 4228309039) (lf 12214255632) (lf 4228309039) (lf 4228309039)) (node (lf 66526963769431) (lf 8265042165009354391606) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298262528114529304756) (lf 1130538759554515012) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10134560903) (lf 1139548161054572732) (lf 7231916385199915925512) (lf 10134560903)) (node (lf 61026049810471) (lf 15033172003) (lf 8560262124484747264048) (lf 61026049810471)) (node (lf 44535120437257) (lf 109962840309806) (lf 44535120437257) (lf 44535120437257)) (node (lf 14967038111) (lf 972862740790706184) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206178758790) (lf 3326229) (lf 1071933684510408716) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 819750800632234030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707800064226900869260) (lf 6641602571436743295004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911047) (lf 1130531059751780372) (lf 16040911047) (lf 16040911047))) (node (node (lf 237595) (lf 3342663) (lf 9076626827968315326484) (lf 237595)) (node (lf 136352328261814) (lf 1135019264605519939) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510599237781) (lf 9298167914032467279916) (lf 121510599237781) (lf 121510599237781)) (node (lf 893009) (lf 138005084799014) (lf 893009) (lf 893009))) (node (node (lf 7046750245) (lf 3408255) (lf 7969885242734605287460) (lf 7046750245)) (node (lf 1581121) (lf 864786790262095888) (lf 1581121) (lf 1581121)) (node (lf 136904298930389) (lf 8265060184905422045248) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204444672183) (lf 1130537660848177232) (lf 140204444672183) (lf 140204444672183))))) (node (node (node (node (lf 1597573) (lf 66528440393785) (lf 1130538762238869612) (lf 1597573)) (node (lf 3154485291) (lf 112155286855696) (lf 828759092217905190) (lf 3154485291)) (node (lf 55531042086981) (lf 1144050653250650128) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827027) (lf 9298113886230101524552) (lf 1827027) (lf 1827027))) (node (node (lf 5033287691) (lf 8523620417) (lf 8707745983091911983112) (lf 5033287691)) (node (lf 35737416622125) (lf 819744752848519196) (lf 9002983986652628320312) (lf 35737416622125)) (node (lf 128107132035269) (lf 116560447045686) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925349) (lf 137998104838156) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3309863) (lf 6051207674188580175886) (lf 14161191059)) (node (lf 1499191) (lf 1135006073083625524) (lf 1499191) (lf 1499191)) (node (lf 1071978771065159822) (lf 9150548916650155622428) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943819) (lf 90170355662884) (lf 16040943819) (lf 16040943819))) (node (node (lf 10551816850382935736334) (lf 3211609) (lf 792716001010827286) (lf 10551816850382935736334)) (node (lf 2056363) (lf 1117010363385823299) (lf 2056363) (lf 2056363)) (node (lf 65426780905495) (lf 9150593962542034059310) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 1130534360165761072) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1409392645) (lf 136905775554745) (lf 666607514191822856) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 10603749406) (lf 1044942872669356070) (lf 90673421184014633310388236)) (node (lf 8412670172895966150788) (lf 94568603549726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369941) (lf 9298276022413756923988) (lf 8389369941) (lf 8389369941))) (node (node (lf 112710479093899) (lf 3285391) (lf 6051171644292049518604) (lf 112710479093899)) (node (lf 401425) (lf 864777994370547742) (lf 9002947965552190685254) (lf 401425)) (node (lf 1679563) (lf 117661166649416) (lf 1679563) (lf 1679563)) (node (lf 7047258181) (lf 738675560569667598) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670533) (lf 3424565) (lf 7674638246268285353998) (lf 117108525670533)) (node (lf 135802102669491) (lf 1008911880586788928) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 9371909846634584522782) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 972867689868099620) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 123158188507292) (lf 3260771) (lf 972867685371396132) (lf 123158188507292)) (node (lf 16980123837) (lf 1135043458626453624) (lf 16980123837) (lf 16980123837)) (node (lf 135804116066455) (lf 7822338320538517733428) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028021) (lf 891820488761327684) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1105927) (lf 1007723) (lf 9002749773083725561864) (lf 1105927)) (node (lf 6936768500368374268044) (lf 13422362691) (lf 7305793455477668479024) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 105564659515436) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338135) (lf 85221278269448) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603766799) (lf 3244301) (lf 6493992581253686394892) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 819749701120606252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114897932) (lf 123159664394326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944167) (lf 1130485979774369812) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615985488019) (lf 3547567) (lf 7674584206371291693076) (lf 100615985488019)) (node (lf 8120639543) (lf 1135017070347386952) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610133) (lf 7822284272944942678060) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718383) (lf 138001997414438) (lf 17114718383) (lf 17114718383))) (node (node (lf 125906229436549) (lf 3252619) (lf 7969822192339821985828) (lf 125906229436549)) (node (lf 8523341871) (lf 14227767312) (lf 8523341871) (lf 8523341871)) (node (lf 66526426865737) (lf 9298122883533751631926) (lf 66526426865737) (lf 66526426865737)) (node (lf 69827109511223) (lf 1044943975603830854) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 13355901063) (lf 8523800687) (lf 8560081958509419560968) (lf 13355901063)) (node (lf 91277957880799342247591950) (lf 16643981347) (lf 7305793459875714990136) (lf 91277957880799342247591950)) (node (lf 57730333810761) (lf 123156980039726) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843297) (lf 1062934733338279944) (lf 1843297) (lf 1843297))) (node (node (lf 26939175854089) (lf 3375389) (lf 8560081960708442816524) (lf 26939175854089)) (node (lf 101716973740181) (lf 954858789453594670) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027415751) (lf 8264925057125391384604) (lf 14027415751) (lf 14027415751)) (node (lf 8121032777) (lf 1130534358286712852) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302683) (lf 3440973) (lf 7674737328758622568468) (lf 1302683)) (node (lf 516139) (lf 963886874261880899) (lf 516139) (lf 516139)) (node (lf 121510330671253) (lf 7896017207143898185774) (lf 121510330671253) (lf 121510330671253)) (node (lf 860209) (lf 828759098861748272) (lf 860209) (lf 860209))) (node (node (lf 3825524745) (lf 1597456) (lf 9076689887159191650340) (lf 3825524745)) (node (lf 12953575601) (lf 1116991671687872528) (lf 12953575601) (lf 12953575601)) (node (lf 1117015867454570708) (lf 9150539929242110165056) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204310421719) (lf 1062968269717995608) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1597575) (lf 66528440295513) (lf 630578717172793352) (lf 1597575)) (node (lf 15772000427) (lf 123156241842192) (lf 1044931877552914470) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 95667980976156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1728715) (lf 9298276015816687157320) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 1024097) (lf 8560181037701221892104) (lf 11476787339)) (node (lf 401455) (lf 900827138327379996) (lf 7674737355146901635140) (lf 401455)) (node (lf 128106595131529) (lf 138550679928886) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925351) (lf 882790748511567884) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3375405) (lf 738668406764765198) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 954863187500105782) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448841) (lf 9371954881531346681884) (lf 5436448841) (lf 5436448841)) (node (lf 68726792478797) (lf 1130500274499485732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671546511) (lf 3391835) (lf 7674638250666331865110) (lf 10671546511)) (node (lf 4362575925) (lf 1144031961552699459) (lf 4362575925) (lf 4362575925)) (node (lf 119311441748167) (lf 8264961099116549947444) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389300) (lf 1130538758212337712) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 4630814725) (lf 136905641238745) (lf 7674512142180183867400) (lf 4630814725)) (node (lf 97318390292621) (lf 11678277678) (lf 1062968266563715110) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 105563719991326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389369885) (lf 9372081019704308629600) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552966797) (lf 3350935) (lf 6051198665889813790732) (lf 112711552966797)) (node (lf 105564995961004) (lf 954852741804097566) (lf 8560262142076933308496) (lf 105564995961004)) (node (lf 1663115) (lf 139651399532616) (lf 1663115) (lf 1663115)) (node (lf 6778560549) (lf 1130500273023090702) (lf 6778560549) (lf 6778560549))) (node (node (lf 954848892909928580) (lf 3408183) (lf 7305793436785970806798) (lf 954848892909928580)) (node (lf 135801968418967) (lf 1116999922857476160) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430150867) (lf 7084333445201925619756) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930401964) (lf 1062939682415673380) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 319523) (lf 3408241) (lf 6789194542823244169252) (lf 319523)) (node (lf 12684992669) (lf 1144052854756982908) (lf 12684992669) (lf 12684992669)) (node (lf 9076770979996205891734) (lf 9298113875234985246772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461525) (lf 972885282054144068) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4764803079) (lf 2056427) (lf 891787497707978760) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 13691805772) (lf 8707746005082144538672) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 117659287601196) (lf 48933703852103) (lf 48933703852103)) (node (lf 6376054815) (lf 828747552714588168) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879765196806) (lf 3375377) (lf 7674584201973245181964) (lf 9961448981879765196806)) (node (lf 29140480991253) (lf 918841537910636588) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 136354475212896) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927719) (lf 137998641709076) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782210711) (lf 3260741) (lf 792714901499199508) (lf 118209782210711)) (node (lf 8120705081) (lf 954875282128011340) (lf 8120705081) (lf 8120705081)) (node (lf 102762089264516544363790356) (lf 8265042159511796252716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449976913) (lf 138003205521446) (lf 7449976913) (lf 7449976913))) (node (node (lf 1026919682161262724) (lf 3449251) (lf 7305793448880598712356) (lf 1026919682161262724)) (node (lf 12953575583) (lf 16912449552) (lf 12953575583) (lf 12953575583)) (node (lf 12691900407449987481672) (lf 9371954895824997842998) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 113039213253971786519593014) (lf 1130534361642156102) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1140924421) (lf 1148555360443547838) (lf 7231952413996934955016) (lf 1140924421)) (node (lf 131403519221931) (lf 16912769148) (lf 8707746009480191049784) (lf 131403519221931)) (node (lf 99135754527527676485877828) (lf 100067638165556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15101321425) (lf 1098963530357309448) (lf 15101321425) (lf 15101321425))) (node (node (lf 44531361882121) (lf 3490077) (lf 8707691942095406694412) (lf 44531361882121)) (node (lf 103916265447589) (lf 1008913530592428078) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027382927) (lf 9371756723147742019612) (lf 14027382927) (lf 14027382927)) (node (lf 136904835899593) (lf 137998775926806) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10478020865789331144716) (lf 3178833) (lf 9076861015148939018260) (lf 10478020865789331144716)) (node (lf 1548467) (lf 1008922877850550356) (lf 1548467) (lf 1548467)) (node (lf 8117540287063797563540) (lf 7896071250339426730030) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 1130511270421233712) (lf 1990771) (lf 1990771))) (node (node (lf 3288637449) (lf 94562496643088) (lf 8781587017975575740452) (lf 3288637449)) (node (lf 12953526449) (lf 1135012667535654928) (lf 12953526449) (lf 12953526449)) (node (lf 778333) (lf 9371909865326282195008) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 1130538760896692312) (lf 140204310323383) (lf 140204310323383)))))) (node (node (node (node (node (lf 155655) (lf 9372063017957968232630) (lf 1130537662458789992) (lf 155655)) (node (lf 3825606665) (lf 107214463729680) (lf 9002983975657512042532) (lf 3825606665)) (node (lf 680003) (lf 954875276826345488) (lf 680003) (lf 680003)) (node (lf 1007699) (lf 9372062987713613070400) (lf 1007699) (lf 1007699))) (node (node (lf 109960357789828) (lf 8523849825) (lf 8707691939896383438856) (lf 109960357789828)) (node (lf 855780697969082510) (lf 17047249022) (lf 8707755016679445807160) (lf 855780697969082510)) (node (lf 119311039013063) (lf 123157382692916) (lf 119311039013063) (lf 119311039013063)) (node (lf 843877) (lf 698139315498287116) (lf 843877) (lf 843877))) (node (node (lf 10035389090457605750792) (lf 3473695) (lf 9076734909961325903884) (lf 10035389090457605750792)) (node (lf 134702322458773) (lf 900827139937992756) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040845511) (lf 7896071240443822080028) (lf 16040845511) (lf 16040845511)) (node (lf 136355080093896) (lf 936833944711200790) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10537312397) (lf 3473749) (lf 7305649325995941199894) (lf 10537312397)) (node (lf 1564843) (lf 1135023667417153620) (lf 1564843) (lf 1564843)) (node (lf 1761367) (lf 7896107279136445759534) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 972874286937866288) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 66528306077785) (lf 639585916427550728) (lf 1597587)) (node (lf 26941055131685) (lf 139648916504592) (lf 936849882931986470) (lf 26941055131685)) (node (lf 125907571875973) (lf 112160655638556) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224371956932425629850) (lf 9298276018015710412876) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42333143965709) (lf 8120967233) (lf 9002947931467330224136) (lf 42333143965709)) (node (lf 3288702993) (lf 1116978477548462108) (lf 8781587035567761784900) (lf 3288702993)) (node (lf 8560262142083443769540) (lf 117660629778496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925315) (lf 972854493581082636) (lf 1925315) (lf 1925315))) (node (node (lf 46732801187861) (lf 3522861) (lf 7674584203072756809742) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 1135007169977540662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223433) (lf 8264925058224903012382) (lf 6510223433) (lf 6510223433)) (node (lf 68726792233005) (lf 891802896575283236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 8191210140077751713934) (lf 3375457) (lf 8707691947592964833302) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 1135030259721961539) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415303) (lf 8265006135112823734324) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641320661) (lf 1044936279022436408) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 10000375941) (lf 1121531563521933496) (lf 7231862342004387381256) (lf 10000375941)) (node (lf 103915728511141) (lf 12214362166) (lf 7674674293757002055728) (lf 103915728511141)) (node (lf 127008023060679) (lf 123155906297886) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832804045) (lf 1130481580922486792) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980775231620) (lf 3178761) (lf 7674512144379207122956) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1134996726899245086) (lf 9076870070726705397868) (lf 1466419)) (node (lf 44535388872717) (lf 138552156323916) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443613413) (lf 1130522263255973902) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3473723) (lf 6051207677487115059220) (lf 1237015)) (node (lf 1107989974220161174) (lf 1144019866924638272) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16309182611) (lf 7896017206044386557996) (lf 16309182611) (lf 16309182611)) (node (lf 8523735087) (lf 138000520839206) (lf 8523735087) (lf 8523735087))) (node (node (lf 3557138469) (lf 3178869) (lf 8560081973902582349860) (lf 3557138469)) (node (lf 4362592311) (lf 11543085072) (lf 4362592311) (lf 4362592311)) (node (lf 48934106603593) (lf 9372080995515052818484) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298276040563618513076) (lf 1130533261996294212) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4764917767) (lf 139104664527037) (lf 1071931485487153160) (lf 4764917767)) (node (lf 61026184060967) (lf 14362632278) (lf 8560226095687728234544) (lf 61026184060967)) (node (lf 57729259986953) (lf 98967723868206) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321375) (lf 1130512367248523272) (lf 15101321375) (lf 15101321375))) (node (node (lf 10671480967) (lf 3358995) (lf 9002749775282748817420) (lf 10671480967)) (node (lf 64324987297813) (lf 1135001675037114412) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 139654889193596) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577798375) (lf 1130512368053829652) (lf 16577798375) (lf 16577798375))) (node (node (lf 963870385950048390) (lf 3227975) (lf 7305739396888977145876) (lf 963870385950048390)) (node (lf 105565532897460) (lf 1008918479804039244) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311307530389) (lf 8265096202707324796972) (lf 119311307530389) (lf 119311307530389)) (node (lf 7449747505) (lf 130852286480422) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288653861) (lf 3539325) (lf 9002893903664964468772) (lf 3288653861)) (node (lf 12819226783) (lf 810742494416699408) (lf 12819226783) (lf 12819226783)) (node (lf 136904298930391) (lf 9371846814931498893376) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775538359) (lf 1062963871671484496) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 1138821) (lf 2039929) (lf 1099008061853302892) (lf 1138821)) (node (lf 10920940896786848202760) (lf 105557613084688) (lf 9003074047650059616292) (lf 10920940896786848202760)) (node (lf 1728707) (lf 1008923970718318608) (lf 1728707) (lf 1728707)) (node (lf 1810635) (lf 7896161336625625464904) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 8523817025) (lf 7674728314962298044424) (lf 1138699)) (node (lf 1071961176664260750) (lf 783715955829489692) (lf 8707800052675719594040) (lf 1071961176664260750)) (node (lf 119310502125705) (lf 105565330604086) (lf 119310502125705) (lf 119310502125705)) (node (lf 843811) (lf 738675560435449868) (lf 843811) (lf 843811))) (node (node (lf 82814444134824463330082835) (lf 3211559) (lf 9076861010750892507148) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 1008905283517022260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978771065159878) (lf 7896125283639350624284) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040960235) (lf 1130537656955863062) (lf 16040960235) (lf 16040960235))) (node (node (lf 103914386137229) (lf 3424599) (lf 8707601875600417259542) (lf 103914386137229)) (node (lf 1466523) (lf 1008923970718318659) (lf 1466523) (lf 1466523)) (node (lf 48934106488855) (lf 8265105211006091182126) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 1062946279485440048) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 8120901689) (lf 7674485120582419595272) (lf 1409359877)) (node (lf 59926403915789) (lf 10469531676) (lf 1098979471933243430) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 136349911810076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389402717) (lf 9298122900026426048596) (lf 8389402717) (lf 8389402717))) (node (node (lf 81000834017446539126980612) (lf 3195139) (lf 9003056017858387312648) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 783715955963707422) (lf 9076861041537218084932) (lf 3288702993)) (node (lf 8560262142083443769480) (lf 139650862661696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8929278100447367282850) (lf 1130533258238197772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10182981059645553156100) (lf 3506479) (lf 792711602964316174) (lf 10182981059645553156100)) (node (lf 93696104730989123407757334) (lf 954868679756505152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432137) (lf 9150449838557864919070) (lf 14027432137) (lf 14027432137)) (node (lf 139104127590605) (lf 936838890701586468) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15101075613) (lf 3514795) (lf 882795691481808932) (lf 15101075613)) (node (lf 12953559221) (lf 1144037463741677664) (lf 12953559221) (lf 12953559221)) (node (lf 118211661586583) (lf 8265042163909842763828) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 1130534360702631992) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221666949) (lf 1024123) (lf 8560027915313891016712) (lf 13221666949)) (node (lf 130304812916909) (lf 12885450816) (lf 8781478938181588418608) (lf 130304812916909)) (node (lf 15503777927) (lf 95669054717996) (lf 15503777927) (lf 15503777927)) (node (lf 14832738461) (lf 1130485978969063432) (lf 14832738461) (lf 14832738461))) (node (node (lf 25839664226315) (lf 3326217) (lf 6051207673089068548108) (lf 25839664226315)) (node (lf 16308936883) (lf 783720904101576748) (lf 16308936883) (lf 16308936883)) (node (lf 100344237589254090412032012) (lf 136353669906516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 1071941932995690510) (lf 16443547813) (lf 16443547813))) (node (node (lf 10256777031044682629126) (lf 3375425) (lf 6789140490831622602772) (lf 10256777031044682629126)) (node (lf 66524279136309) (lf 954873085252239432) (lf 66524279136309) (lf 66524279136309)) (node (lf 46734814781461) (lf 9297978762848117375020) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718439) (lf 107762541953062) (lf 17114718439) (lf 17114718439))) (node (node (lf 99517413499013) (lf 3342709) (lf 7231952429390097743908) (lf 99517413499013)) (node (lf 4228309023) (lf 12885426192) (lf 4228309023) (lf 4228309023)) (node (lf 66526426882121) (lf 9298077847537477845046) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298276040562678857908) (lf 1130517868967493702) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13355786375) (lf 1139548160517701820) (lf 7305703361494888349704) (lf 13355786375)) (node (lf 61026049777679) (lf 15033720928) (lf 9002983982254581809200) (lf 61026049777679)) (node (lf 57730333745221) (lf 112161863598126) (lf 57730333745221) (lf 57730333745221)) (node (lf 2089183) (lf 1130522262853320712) (lf 2089183) (lf 2089183))) (node (node (lf 9346855575561) (lf 3162391) (lf 6789194529629104635916) (lf 9346855575561)) (node (lf 93091568025196665124454420) (lf 864786790463569966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854109071898132620) (lf 7895981168451274506268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781959) (lf 1062934734143586324) (lf 16577781959) (lf 16577781959))) (node (node (lf 253979) (lf 3457353) (lf 7305793440084505690132) (lf 253979)) (node (lf 136352328261812) (lf 1144026466477916236) (lf 136352328261812) (lf 136352328261812)) (node (lf 134704738771141) (lf 9371954890327439704108) (lf 134704738771141) (lf 134704738771141)) (node (lf 892977) (lf 135250333057062) (lf 892977) (lf 892977))) (node (node (lf 3825606695) (lf 3506559) (lf 8560181053094384680996) (lf 3825606695)) (node (lf 11806208975238779568176) (lf 900815587817930768) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 136903762026697) (lf 9150503900445091135552) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775440087) (lf 1130538760359821392) (lf 136905775440087) (lf 136905775440087))))) (node (node (node (node (lf 1138823) (lf 8121147497) (lf 1130537662861443182) (lf 1138823)) (node (lf 7181017131) (lf 112163272884240) (lf 882802288551657510) (lf 7181017131)) (node (lf 97926681115943860034904130) (lf 1144052852273938448) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827019) (lf 9371900862525073948744) (lf 1827019) (lf 1827019))) (node (node (lf 9597722763) (lf 1024121) (lf 9002893888271801679880) (lf 9597722763)) (node (lf 26941189365777) (lf 819740898585133084) (lf 9003074058645175894072) (lf 26941189365777)) (node (lf 114912455598217) (lf 117659958689846) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990885) (lf 792718755963994124) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3326247) (lf 675618011981463566) (lf 12013723795)) (node (lf 31339772796967) (lf 1144013272338382900) (lf 31339772796967) (lf 31339772796967)) (node (lf 1071978771065127054) (lf 9371909845535072895004) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943787) (lf 137999715450916) (lf 16040943787) (lf 16040943787))) (node (node (lf 10551960982613777399830) (lf 3277145) (lf 828744798566662166) (lf 10551960982613777399830)) (node (lf 2056347) (lf 1135024764781297750) (lf 2056347) (lf 2056347)) (node (lf 103367511432038939215151174) (lf 9298167915131978907694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528305913909) (lf 1098975076504469552) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2483134469) (lf 136905775456473) (lf 6789068426640514777096) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 13087522846) (lf 1044943972181000230) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 95668115193886) (lf 1630279) (lf 1630279)) (node (lf 6241820701) (lf 9372062999808240975958) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049477) (lf 3293443) (lf 6493893502061884063756) (lf 95118293049477)) (node (lf 4362477585) (lf 900806791725080606) (lf 8560262136579375169606) (lf 4362477585)) (node (lf 15772262603) (lf 123158724870216) (lf 15772262603) (lf 15772262603)) (node (lf 7852630117) (lf 1130493675953225742) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136348821) (lf 3473717) (lf 8560081961807954444302) (lf 117110136348821)) (node (lf 105015777091735) (lf 1008911876090257472) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159329734856) (lf 9150593953745941037086) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930598604) (lf 972867687720615972) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 123158188507292) (lf 3309923) (lf 1044925280483065892) (lf 123158188507292)) (node (lf 12685058221) (lf 1144050655733727352) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571270) (lf 8265060178308352278580) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641205973) (lf 1130512371275055172) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1006706695) (lf 2072827) (lf 792708304429432840) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 13423370312) (lf 7674728336952530599984) (lf 8707709976289488486564)) (node (lf 48933166964805) (lf 109962706092076) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523620447) (lf 137997836402696) (lf 8523620447) (lf 8523620447))) (node (node (lf 25840603750411) (lf 3162383) (lf 6789140486433576091660) (lf 25840603750411)) (node (lf 1482805) (lf 864785697394393132) (lf 1482805) (lf 1482805)) (node (lf 114912724082885) (lf 136353804124246) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047274567) (lf 738675560972320788) (lf 7047274567) (lf 7047274567))) (node (node (lf 118208171532435) (lf 3178821) (lf 7969732111551181389844) (lf 118208171532435)) (node (lf 4362543157) (lf 1144024264971190339) (lf 4362543157) (lf 4362543157)) (node (lf 51132995510293) (lf 7896071249239915102252) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712696983726) (lf 114359611818022) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 810742502000967812) (lf 3277175) (lf 8560118002699601379364) (lf 810742502000967812)) (node (lf 8523341855) (lf 14362001424) (lf 8523341855) (lf 8523341855)) (node (lf 103972048137830297584173128) (lf 9371909859828724056118) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528440148023) (lf 1130531063107223622) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 891795199122014343) (lf 115457101795695841518534718) (lf 8781442887394336833544) (lf 891795199122014343)) (node (lf 91277957943850287122169870) (lf 16644333688) (lf 7674728341350577111096) (lf 91277957943850287122169870)) (node (lf 48933703852041) (lf 136351119769646) (lf 48933703852041) (lf 48933703852041)) (node (lf 6510288977) (lf 1130533257969762312) (lf 6510288977) (lf 6510288977))) (node (node (lf 44531361898505) (lf 3391773) (lf 8707655913298387664908) (lf 44531361898505)) (node (lf 134702591025331) (lf 954858784151855150) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040730827) (lf 7527082315773431414812) (lf 16040730827) (lf 16040730827)) (node (lf 991337) (lf 1130537656821645332) (lf 991337) (lf 991337))) (node (node (lf 1269907) (lf 3457357) (lf 8560181044298291658772) (lf 1269907)) (node (lf 417835) (lf 963886881576763476) (lf 417835) (lf 417835)) (node (lf 134705007206549) (lf 8264952088618760306734) (lf 134705007206549) (lf 134705007206549)) (node (lf 7047094321) (lf 828759096714264624) (lf 7047094321) (lf 7047094321))) (node (node (lf 7046897703) (lf 85766403489808) (lf 7969930278730879074340) (lf 7046897703)) (node (lf 106115557171377) (lf 1144013269854748688) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117012018962530504) (lf 9298113881832055013440) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 140204310421687) (lf 1130533263338471512) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1204363) (lf 66528440164409) (lf 6493884492663606050824) (lf 1204363)) (node (lf 11745452171) (lf 123158389325840) (lf 1062946276330831910) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 98966515908636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2056403) (lf 9372062992111659581512) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 1024065) (lf 8707754990291166740488) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 918820090991370268) (lf 7969885260326791331908) (lf 35737416622097)) (node (lf 128107668971721) (lf 139650191573046) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990887) (lf 891797947766325260) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3391789) (lf 6493992582353198022670) (lf 1220629)) (node (lf 30239992635415) (lf 1008906383028650038) (lf 30239992635415) (lf 30239992635415)) (node (lf 44535388905489) (lf 6641602572536254922782) (lf 44535388905489) (lf 44535388905489)) (node (lf 7315693613) (lf 828752501791981604) (lf 7315693613) (lf 7315693613))) (node (node (lf 12819095703) (lf 3440987) (lf 8560081966206000955414) (lf 12819095703)) (node (lf 4362575917) (lf 1117015863829921888) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415315) (lf 9297978767246163886132) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187077582258228) (lf 1130511270958104632) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 9463472261) (lf 136905641238713) (lf 8559955857719852957704) (lf 9463472261)) (node (lf 130304007577771) (lf 11677491246) (lf 1108015258624950310) (lf 130304007577771)) (node (lf 12027736550504384708614) (lf 109961766567966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101305045) (lf 9372081032898448162936) (lf 15101305045) (lf 15101305045))) (node (node (lf 774704907278172292) (lf 3449251) (lf 666609713215078412) (lf 774704907278172292)) (node (lf 11879694508) (lf 963857187447791646) (lf 9003056057440805912656) (lf 11879694508)) (node (lf 1679437) (lf 116561923440716) (lf 1679437) (lf 1679437)) (node (lf 15906709733) (lf 891797947900542990) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087519248530) (lf 3424567) (lf 7969876223440722624526) (lf 954862087519248530)) (node (lf 855785096552530070) (lf 1135012670153392192) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 16309199059) (lf 7895990184446622285868) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 1130533259848810532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1351843) (lf 3457393) (lf 7231916400593078714404) (lf 1351843)) (node (lf 16980091053) (lf 1144052852273938499) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061472918) (lf 9371900851529957670964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 1130522266879852612) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543626759) (lf 2072701) (lf 936823494652772360) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 14228414548) (lf 8781532981377116962864) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 123156845821996) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523603999) (lf 1130504670667014152) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911371) (lf 3408145) (lf 7969732107153134878732) (lf 96217938911371)) (node (lf 64324987412517) (lf 963864884029186092) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 138553498501216) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798663) (lf 792718756500865044) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782145159) (lf 3293509) (lf 828743699055034388) (lf 118209782145159)) (node (lf 106115288719541) (lf 954875276826345539) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726248130400632852) (lf 9371846803936382615596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 909417) (lf 127553751547942) (lf 909417) (lf 909417))) (node (node (lf 8412526040113556504708) (lf 3187075) (lf 7674728330355460833316) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 17046683664) (lf 17114341567) (lf 17114341567)) (node (lf 123709622509781) (lf 9372080996614564446262) (lf 123709622509781) (lf 123709622509781)) (node (lf 113038991888536552793096246) (lf 1130537660177088582) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4899086345) (lf 1148555359906676926) (lf 7305739390291907379208) (lf 4899086345)) (node (lf 105015240155279) (lf 16912449603) (lf 9002893914660080746552) (lf 105015240155279)) (node (lf 114912455614661) (lf 105565196386356) (lf 114912455614661) (lf 114912455614661)) (node (lf 15101305049) (lf 1130537656016338952) (lf 15101305049) (lf 15101305049))) (node (node (lf 44533509398541) (lf 3522845) (lf 7969876222341210996748) (lf 44533509398541)) (node (lf 103916265447573) (lf 1116988376039227438) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040730767) (lf 7896026204447548293148) (lf 16040730767) (lf 16040730767)) (node (lf 1117020816129425608) (lf 792718756635082774) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10478164980977407000588) (lf 3244369) (lf 738672804811276310) (lf 10478164980977407000588)) (node (lf 1548459) (lf 1117009266760155220) (lf 1548459) (lf 1548459)) (node (lf 9003002018649834406036) (lf 8265006131814288850990) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 891809493645049904) (lf 7986913395) (lf 7986913395))) (node (node (lf 7046832165) (lf 107213926793232) (lf 9002947946860493013028) (lf 7046832165)) (node (lf 869299194305118384) (lf 1144019866924613648) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 761931) (lf 9150593972437638709312) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 1062977065811017832) (lf 140204310192311) (lf 140204310192311)))))))
set_option maxRecDepth 524288 in
private def p33966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba4991848323be100401993f0a647102c22893230a964de2a14c70f0e75509e35f8700a8331024a0c541d880200cc20e93f30aa650748ff830522a950962da9188a6f315442aa91df26f24552a11c8e3120508861108398a71b4e344ac5421831e050aa0fc03327e55076019841d27e6152c8ff86c1101550660279418a83700ac019802f22aa477c2b884090d86506624c8432a82f233c4a6896d273950560c3804726bd504e20186df0b1a10f2a08c00d003a1b342b78432a81f061c00680190ae204f2a06c82123fd0936126823d0731502e4498cbca8134c0c4b25407929a25b2a02c57328070c140a0540187fa0db2403c80710121bac26a53ff8c2e13a29dad3b512ad4ff64b589a5122a07949fdc26105854fe63528756a7ef094427380c2a7eb0cec90053f388021aec9f8c55108394dfe4a6896d273510e620184388b7f102c242937e8b7b16f430a85bea7df14f42dd53ed8f061b3435753eb8aa610729f4c6cd0ade4e024a9c40912a54f9e1fe81b0a7cb100c21e814f279a25a29f1c58f19690d1636f859508790d0e1a1838506894f86360883d0e094f7e360883f0e094f7602193db80de02229ecc91127af275446d53d58d561a7c2d48450a7a700440068160a7a300340b153cf8f0620d440453cd937623c21bec4a501190c4e3f587ed02c90c3e189837d061d4f2e33484410b6d4c461f49310a7931b0c37f53c78c22182c1f2887c82d300fc0418017018505960b4801902c94f161ab87cea78706fc02481d68f9f32241ae8c7e8f9312d428847418f9e1a5c3e4473d8e821a5439e487f87060dec43f49239382248a6fbc7950f2e37da493c955124d4f0610a82768ad315a43134097812e02fa9dfc339066a0e629dec3e1067d4eee0888162a7731a4c9dbc6950ead34460548d10a76b277c4b1939aa76704440a053b1826e0c329d7c09701d94eb604b80c290171e0c3e54807900e1a7c405493f93ba24fa9d5c7d70fa6327a9d4c25704be086c06053a782f205cc06053a58a7e1e3a9d1c96513c227229b4d3690ead4e860e0821b00514e7e00d86aea73b1b8c9cdc40308754e66201806908794e5e4dd89caa72b0b2c1cc5393809e04f29c8c1190b4215229c7c3810c4d4e364f088c892fb4dcc4be538b92c6277c463538988f2117c733538784320a1a9c2cfb105c23bda4c2c9dd13094e0e0768510a703102424d937f808a10ca9bec6af10b61e24313537b89321bfa9bcc04f08654dde3728700a6eb100420d537393be258a9b8c6130c4a13aa9b7c06d01094db65eb8bcd02962f129b2c85b26c94dae20086b508d6106a9b4c21907314d9e11f8398a6cb1e1431353638432027407653618f8221b29afc1110279032633983eb10fd0316062800f01914d76291810490df216433587ff10f91ef61ef88590fc621f23d5c7bd0f561aba2ffc85907be199443e86eb076a190c437870f02891356332935889a313442ff84d4a6b7215c32487b310e14d6642c83df10fd166e2cd88bf12094d5e44288971c754d5644b8cdc9a33225c68c535399be22146705351a6a2380c4428e00a6a3224c44f8e3ca69f337c44f8ca8a69b1934437534b89762174337874910fe0e1c38c414590ae21b443787830d8e1aba09fc13f002205129a4c1bf00861b3c18181dc811b0234006808aa68f01b40455345809e10ba458c00b116222ba9a1c8590fc621f430a878ea6830fa4440533f8d8610b299ec6c50e05121e2058486a67715cc2fa53398b4e114299bc6c10e014cd60ce899702d2058c1f0827b022e04641cc85030a120fec3139333837219140d85331881612243748450932f06744cb80eca65f013c0a04997803e058a45ac8b5132e1762996c11102cd220642c8880a5f3102497c532b881206fc0288028a65314f431352f9886a14bc2194ed18c8e189a000c00700024be245cc9e111d116be45c89cc89f313d427c85af0c4d3b3e7688ecf0c4d4c9e368805108614c960ce8161003e03b297cc12d25f21762991c5870bb1121e2d4848708a123b62a98cb2917b22f4476409f82f2027a990c9bb132d36ee1728dbaa63f1bb414453178c8212d429884ea92034c5c480531d90b221fa98dc11102c14c6661e81ab1845360e44e8d82a62f27ac4d353158c8e15f2989c1ad035e3062988c8590cde1d5443f52ffa5fe3132987c6410a6a13aa46ac9d511a94c364ae930b937623aa984c64109d54be697c88e8a60f190c1dd930590ae21ba981c9e112b14c064d3898b93d6262a4c7c8e31351247e4f2891e917f22fc4c752ff835230ca979c3b125e54bf62ec92fb92b24be64f08994a5ef24d44ee88f8a5ab1a4496a895690f7216443d4bef856e0a845f7470984320a22383c7070d261c224dfc6eb1009230646089bea5eb07040e18398a5e7086412d52f19182238408248f792a2238e4f288f69187230c47152ef92a224ce4f28932a5db10342078626a5d71e0c3e452e98a76166a973c0bb039e0972972c723046d4b8e16592e184320edc1cc52df82da18f40c049b185920caa4a9c6cd086524364ef890c918b23144a948ad915a26c4348492d938224b2494c9eb12514b7629e857ea5b7253c96cc9eb120124264d7890893d327ac4f452d7876e095a96ac9df13614b4e46188fca5a305b40528183259f0414966c8f713ca237a965c4bb0a1d) (ReplayFast.packedGroup 6 0x1ee7988f2d2672203c03d807d2862210c41c883f23ee48048ff947123d651cc8e191b328da462499190dd01de449c1fe85b2a6474ce4407807d2862210c8fb883f23fe01eca3891eb264620e49009473238646cca3691890efe50f48fb83fd06ce50dc16b91550aaa1e82991c9cb139226ec4f0895d132a4c8aa36c6e10b220c94a36543d90724804407884323ee20fc8ff91b30dc23cc4796831506c651b42c89189066e0ccca1e547383e246caa38c839240220fc8ff877f108647dc40794130dbe51be2c6896b12c626944ef89d913261f6c44885daa8db1dfc3ef89d313a227844ef895913264c8aa35c6bf0e0551064078837107a48048ff88750efe1f722d9c19d266a06e499985b30d0950de023818726be06c40dd863f03421a12991d32327e650daa12c31b06325094900541d92b2154c4f089950bb94ce603d807d2882437407d80ef2386449c8d981bd03ea474c1fe93390dd25114a1591df23ee0db418a941d24021b84161828323fa51b4380541d83ea474c0de941d12be269448a82c304c20a0c0f286dd23f94ce6a2090dd01f6470c8d981f523a60ff40de807b23d61b8c1b6831528b209840f28917129a25b499c5465a5c60b12a20c07d00f646cc0fa81f123a6470ca20946528d551b620086c10d7e47fc8fd877f27e64b5638692d4a8d750ac8fb91b324021b84a2291df080206f41fe836d062a0b0c13081e5121e27844ac841d0a964fcc2a991ff22aa061c182813ea8cf061c0605465a36607c48e181f523a63cc479683fd058a0db419a83390499510603d91eb236607c48e181f523a60ff47988f2d06de0db4165944128ca0cdca1e5465a4020c542019189068e16541a283e312d206c44dd818711e24554a31c10d02a151060fa91d306da0dbc16581f123863cc47968339287b09341625401830e06c299fc6a10d4600a299cc05d2739236e273843089cb139426d86268fc319a4313479d88161b9c24693388d1b1b6c9cd43f7830e011c0604003a3f21e7434386890d620fdc407868d24021f848fd937923a6210c41f91f723fe46cc35d805b23be000c37486e523d647f4a09858d10ea5192001c1f12386016c381848323d6504c2c6896b12c6259c4d289df13aa276446388db0fbe1f6c0f0887310ea47f438780028fc30fdc35b91ff107e50c2346d43d07ef1ac4a209463236607c48e181f523a647ac99f94270d461a7437291fd03e2470c0fa91d3267e480402d887528021a343448687062a1f848c48333066e0fdc0f2937fa6fe245a1fbcf311e5a0984137912728ce0e6412783f70579519e11f809d04454cfe900805b0d621a243438f3123f61adc35c91ff23be1c0434f933f23ee504c2c6896b134a2764a339469862a5002a33d1f710321f7a99fc409093215bc3e5933f0f8a0eec9a6546592d651543ed54638d624e32a21c7e30d5d50be02e9412939b1e1c1cc479da3f21e7435f942f101e50f4900937923a6210c41f91f723fe1dfc8d981bd0dc207c48e189cd23be510c8f586e928a3120c3815443a85e50f4900937923a646cc370805b107e47fc3bf884323ee203ca09858d288625ac37289a523fa276443a87da939b3cc4796840100664fcc2a8945300b2257c42f9189134a26dc4e686910f421c2c16b8739049e08fc1fe836706660cdc1cc5443a85e50f49bc91d3236607c48e192010dc2016c0de883f23fe1dfc42191f7101e100ca09858d12ca25ac4b1896713c226944ef89d51366276446388db0d221f6c3ef870b10e621d40f091fd00071d5c1418003224d016602c9442a85f1e7435f94410f3a514490091eb00ba1b7c8d981f503e2474c8e1942f23ee504ca30c96b134a2454a2fd401037a0c54a2ec1e528b70984a2cc3fd0585515e4f089b30d214d9e39b873b10ce4d9a3f0c6df08060d142ca896b0fc251564d289d8a8a31afc9c6c6e70e011e768fd879d0dd24e34407943d240246cc0fa91d3108620fc8fb91ff0efe2184a289453806615449f9879b0b5f16bc4af5451a3be513e241944d8d861c0aa25c4830d8651263748702a87b20e4a18538d8f3a1ba48fd943d288a477c019938d2366016ca2481f1238607d4a0091d2a893480437081bd080247dc18a87010d2a1b048ff88130efe4fcc4af89a5136e24544ec869103ca1f74386944784c221cc3ab91fca71b51148ef803323ee46cc02d81f523a64e34a0e54458dd2120c9e4544380664fcc9c6d38d010151063748700a87f20bc5ed543d8f3a50ae24687068f3b47ec8f5942b101e0174a1c91f726f2474c41c883f240247fc8d986df282616343bf886112ca25ac4f089a5139227643cd879d0fbe152c2a8855505ae0c948ef9155231250ee02793b28007020400180daa873210ca18d37923a550ae8f591fb26f2474c8d9942b0d3e1a4c37286e723fa1c3490086e3037a0174201942f23ee504c4b2896313c2277c4d988c70d2202043bf8033005e47fc8ef91550af20c143e5542f80ba506ca17542ba36607c48e186e3286247dca159400a86f1b0c8ef542b862a0174a15918906764804a09896313be231c040803323be1b0c380542b80ba100c2c7942b087950d64b2939ca867011c0c38099047a02faa18d41b23660174a17d417010150b60c3813ca857258c4b489df1376231c4788081000a05429f8c01f018d4de60fa91b2a647)) (q (ReplayFast.packedGroup 6 0x274c4f089c9267216148ef915505ca50aa002c51726f201bc0024dbb8a2e000c22991f90dd251924e5d1f90a2e1ba400189b588a61c0a489c5851b7500168fc800308a6145c37487050d8247fc8e9879d0b0a48048aa830f000923a61728c888a2f47e48f584030a2e0154140880f1226412c036918923661b8c47491d3108620e441f91f7240247fc2c78325136923a68f585171226412c8d986e3037a01ac893806d2312015420191f90632272c37286e723fa4804137859511d1272e8f5800308a647e44e591f708ae2746a2691de9397145c489904b236601b48c4831923d61b8c140880f00aa100c8fc8837107a48048ff8595136b1dfc3ef8e1313ad244e14091eb000647e4232943923ed145e8f5800308a647e4140851710864fd228bd1eb0a2e244a474c8e903c9244e00191f708ae477c22984652672412a3eec4b50c4d145e8e98281101e47ac001845323f220dc41e920123fe1b7c3bf9431209616148aa82e52672477ca1589c713be274428b86e5236647f418d94408a2f20f48ff82e523d620dc90086df080646cc034831b037a20dc900883d23fe1dfc40786bb2856272c4e389bb13be26d448989d10d220794a2087dd0e16511a289c5130c2e145aa15c6bb0ab21e82a0cc19302c54fd68fb846508ae412c8ef9339808a0222709c9bb12d210fa46bc9df11ad23a648b894d12da10fa0a9c6c302a520560ce8162889319bc9764281a3f2000c229870682a715c4a0c405993d6250c1bc400585ca20546444003a3f2000c02a828100ea01bc03991b32312412c89381bd11d201644078843107220fc8fb920123fe0c9437085910efe1f7c4eb89db1376253448988cd11e607940a88153000a0354040405991d201cc893806f209601d48c491b30dd20154a1591f703e2470ca2291df1c2611249fa9201064a164438084011e623cb43588059267203bc8aa807d21b94fd67988f2d0e021a5c02c880901de0cd419c90dd049a4c8e1fe82c49c273cc438293df0d7e47fc8fd882310c2154470e8e130c9221a2474d1b300de412c0fa91d28503000c02a91f923d6100c9fa828100da46248d986e3264623a4a1b91f70b1e518421e5437894a1c1a991c6e3101e210c41c883f23ee48048ff858f28261dfc4b5c325286d23a68d9806b224e470c132805500da462437181bd0806003400b837d23ee163c21e896512d627844d2895911d224540f28315064a0dac90082d70dce51448ef89d922aa0c148ff93f30aa21aec01c841721ba12fca3349d9821a1f6e2a9803b02590a068fc800327ea47ac7988f2d209646cc3719323101e210c41c883f23ee48048ff942f0b1a1dfc4b58963134a277c4ec89930fbe1f6c18a887523fa07c48e1941722aa0ff41b382f505fe0b0c140941b84fa0e62a0bc5550bb14c8e8fc93230005501e34e8700a6475174038912723d646cc82593f500aa4c8c8fb81f123860ff41b6945b280d4c8e8f5941b282e020407a9322a8ef198c342545da31247ac8d986e3037a412c9fa840300aa51dc9008345064a25ac0f889a523862454a2e5477a7ea412c8d980771e623cb40f891c307fa0dbc1b68339066a0b0c072827b03620ee41cc543f8f06200a9fad1eb080601548e9937900da01ac8c491b3224e0c640de86e3287e0df48fb858f087a25ac4b489a51376245447881e502a603545e693f517ad50fe8d986e3037a474c0369189063201ac893840300aa0df48fb858f087a25ac4b489a51376245447881e502a60354a1f5379a3a64de482553378d7e50a24ccc687273522be06a81528147218470e40598d861b048ef805923fd000e8fc80032096028c40cc4910119161602080848147000c82591f923d6100c2c2837d0116020c8fb849d002200ac02091df22aa154c05188af236601a4371843d12ca25ac4f089a512b227644cc841d23fe1a24358883f0e024ddc37391fd240221d440c87da8147000c82591f9011612748ef837d014516168f591d30116020c252849d008247dc8ef91550aa646cc03486e30b0a51dc2c6882f240236ec3739336a8ef100c21e896313be264c41785d89b7747dc8ef91550aa6474c8ff830f0b0236ea9ecd3d901b551d63f98342990b221c2eb4999805601149f991de8b0b477c8fb91d3101e45542a98999240220cc8ff830f05ca32142c0c5810c1a16124ccc6e30806163418d8553007617644ca899913c226944ac89d9083a1a243ef54738fce1abaa38c041010551be1d88254a7eb1fcc2de48af8b0e16349fa8166814747dc001904b23d6100c8c480670b1e46cc0de86e3087a25944f08959115e23a4041802b008200fc8aa90dd021a154c005812b01461062a03c6e3037a0c5419d81e52402245ca03941288671024219543592b227840349434a8db00fc04154658d821c12a28c49d27914ce601d8553021a10740a8895700f7277c4774003a3f2000c99c86e900f61ac4a189465107e47fc35d945123bd519699c807b0dd21ac43805455891a1c12a1ec61d0b6d4ce699c880f23d6017403d86890d0e50f48fb943110724804a379412a87b50e499c48db8812012c46d468b8d161a243438595068a0c74a1bc96b28aa1f7aa19c3050ae61f2a99cd1b303ea474ca399323a3860ff41b6836f1e623cb4a2c85b387c2519203ec3fd2866061c0d8836f06da0f8c17f82f50731) (ReplayFast.packedGroup 6 0x19646b8956800723f46dd848f23ee000c12f91b2800701940018831103a209c8e9920123fe16d4377833b279d0c8e2a5940284bf36ec12f80410b11097e22084531b76123c8fb848523be000c36c81bd04be455434a895f134a245428381e500c20c8c893450788a6000c6dd848523be123c8fb91550d2a154c4ac89e1132a17740f991c303ee474c220806500da0984191912704de47f428385890022059c161833b06c643722c4cdbb11e20192191c0031b7607cc8e1806500da3cb4798933484bf110418a8dbb27d6019212cc25906fe097a047c60f0a2901966dd918923664ce4047915500820194045812b80de020a049d3f325f61772047c065011636ec47e848523be1004229896323ee0d2400186d9037a3cbc795810d0aa61a5401d895f12ae25644ae89a513be27844dd8915115623bc4ca88eb00162764095808f224e0254049832303ca035c0a64323874a0c7c19183791296250c4aa89eb134624c417588270bb217742c585890c621822047c065011636ec47e848523be1004086803b037a000c4b191f708a61a544ab89df1156002c04788ef12be269448a806f0db2245c0f2814d04c2064c076491780ca022c6dd88fd090a477c4b191f70006114c34a895d137623ac4ec82d7062a245c1fe836693a711bc4e949639b760194045848f11f9245e0f991c291fb02346dd48db808a121404448298122036a34ac03b13a516ce00f80be8a2f1b2446d43398b660b0a19bc3e125c50bd647e8379135e2522045c00305ea022c41591f681170cdc17a880f0006145c8e9808b24020ce4a06443b929a245a19ccdbb008215cc1828783280a04fc9759433004e00941e086510d261a540a242f5800647ac21d91f708c636ec19b80410dae100c7988f2d2366412c41491fb2312163c21e8cd712c616f44ef81f31326470c2ec854b010600640a083fd05ea0db416282c306724b828fdca751b75412e8d9800323d610ec8fb84631b760cdc02086d708063cc47969339209646242c7843d12c6277c4c985d90bb6152c33a93412386020c00c814105ea0d9416282c325c20f9c0dc504b9b760cdc53ac04111e301b40414829800607dc8e9443b9b760cdc8f5841d087512e625c84ee8877000c36b843b14ea46cc82591d32682470c1fe836d062a4ff4414443b9b7601048d9904b23a610ec8c4806d02224dbc2f485ef265a0d840a0433780060cdc41591fb000647ac19b84630b8646cc99c91550dae100c3798cb9094e4fd48c4858f087a25a44dd81f311e2470ca349462a7eb36ec03691f91b7547ee19b91b3267245548f593f523f646229fac00308c61b5c201858f087a258c4b489df1376264c47885d928c6155419291ff106a48028fdc00323d60cdc23185c3267245546dd86f300da47ec900883523fe15548fc84a70b0232ca9a0c1f3000547ee00184631b761634a09896313be264c2ec855323be47e6022808292d712d427743379b760cdc20ec45301190cde19b86f700050cde6dd933923ee46cc8aa91eb0806000c19b9189021a10ec65c81f30936470c8ef86b5007647e44b591ff0ab210744ae89bb11d604b416b83fd06dd47e600181f32386043436b8403087a25a44dd88f128d205424b5d1f70876000c53b8a7b0b2a48043c1875f0ed247f48fd86eb0d8e4d0221dc0030dae100c41d8841240247fc3bf859512d60d1219bd1eb22aa36ec00186d708060cdc8ff86b30b4a477c01d855908751696022849b26dd0cde99c91b30006210465c81f323860cdc66b85a50b56179466e90dd115232aa86ecf3107e221f420dc89119c90cde0018dbb27d2477c35a91eb0dae4ce48d99155108207cc8e1803b0806161c9f583370666106c2fa854b0877107421d89568837000c35a91eb0dae100c6dd8f311e5a4e6c4b2866313c2256420d84bf23f2437426591fb0d8e4d9c38792caa7d701b40b3801101054de637593418e1e1aba99cd1d3000607dc8d951f9849a05a2825c1f70005384e45889649b77000c82581f92365366e25a850e93b726a44c1c9e51305274e20086b527d527460c981b6939723dc1f7471d88061c724e4d3650c4e04642a44575a7f2200a2b4c5750ad126ce200841c91e70eec1cc48298006205e36b939a81c7038c014471d8b1e10f2370c56f0bf5145e41680028877277c4b1843a850309141cc408b902e000a002c7552681000e00184530a2e00148c480750e3a022c8254005800a47e4140883f23fe20e4900877f23661b8442191f7101e145c001845300ca164419287df13b62534479946322aa1c74825806f0b09159e2b386268a131424313479d881601d42da84508e3b00148fc85170dd2000c2298281108647dc23889d0800b47e428b86e90816000c22991d3236606f49bc806f08a2161ca12800523ee1e7440789cb0d621b0c36086bf23be47fc8fd84010aa220a4900877f1b361b843ef89d313c226cc4ac89c90d22107c38e879a9b3700ac0434829a366474c8fc89cb0d8247fc00291f70d86477c2a8879d0a2e000c22986e908164de40378451284a1fcc2c288289227191c2bf4829a3fe474c8aa830f0b020b946cd479d800a47dc8e9851723f2000c229937900de36ec8ff8829288a244a002d1d32366145c8fc86e90006114c205937900de1144a1285870f3a48043708005101e20f48ff877f0fbe))) (q (q (ReplayFast.packedGroup 6 0x2f644e494768baf01840a49341011a170c253804508a6175c8eb91ef10fe25a44b693cd0876020c036918d0b1e22be18c8bd7115e07922ebc08d0292170c2538045010601b400b8453000607dc8e8918310fe163c4b3896912c64c842eb80f321ae4fdc3b591d88baf114c00186770a5a175c3b584bf0a964764999c6c908694b8e33b85daa3f721fc2c791e992d24c842ed4149811a114c001848f00de12140a4911d236e46d4455d46d21a603cc33b91af21a643749714149800605242c8c773225505260de808d090a01bc247800300c247ec2c8920323c21004a3690df01e60244798803923d2255c8c588d7115603640a48bd68b2302340378453000616449ce947100de51b403081bd266646348ac942f21c14cce030933301e614aca0e90bca6674ff41fe9332a7fb1a549fe533392ae235c16182c504c203740c981b126660ef40c8539d80de51c49ce5405860a15ea9cec06f28da01840de88d10db24e740798083217a0ff4008869502ce255c18a890d28074fec0f2539da8da47a41fe8083217a004434a816312ae064c46b93fb01b9234646890e0a3d310040488f310072500c4ab4591811a1214037848f0006478ca369405230a51c486c80f322a24e745ed8bd7106a16448f4540580de51b486c80f300de51b486c80910db20184041801102c6059c0c9831501b24f5c488945b03c947ee03081bd011a1214037848f08a6000c90094190ee651b487088d1281a4632468c4c7007202440798401132a500c2a5855311a24564056804102f64d7a4cac40101e6024426394032809264e086803b0aa647ec2008061037a26544c99303116201ec48689b3029a1a1c06b81e4a85f00ec04884c72811509612891d8a83b507434a5419a3c607dc8e7540d812200e4263940928e24562a04c401021a154c455940592ae1062a01c8d7115603640859418a7fb3cc485e53f583260c549b653ed8c7e189a9f2c58f17ad4f662e68bd6a7ab19dc5ec53cf8c8213a29e2c4bf098a030c1289204a74b064c06c539d8b02479c2aa8bd480cb036c0328418a5d7475c86b92eb239d3cc601c8f30a7231aec4d9537b8cee14b29b3c57108654d863b991c6a69b19c41f181a6a68b210c38349e18dc609944f053418db21b8c8f753398dce20e43825335808a4f6a8c8c6c30d8246148c8803b27e5464e8c5858d23254c9e8bf918d03e6460204dc09b01814c963738833287d27964f291d7235a07cc8de5319a81210f2705c5531c154bee25a84eaa5d700e479892e58dae4ed28fac58f0b2247d2971c0391e6214b44b1895aa5c3433c2c790dea5a31b244b55201a3aa480c0fb91b4a3ff15e44a951fda31647ee33b85dc93ab01bc4ea51f79012200c1f191eb8ce6069a8efc6650d09474e26393749333018c86991af21ba024406c88d927ae4c0c4b3899926e9470e33887c8a36720f42c1518981f203cc86a515580c621fc4b393d701b20374048826521a9449e8f791b103e6470286ed0d3098e46ba825c6ed08a13cc6263936a9e5f21343c1884a9e5b00d42a984c708313cae01a88b09b7720dc41e878f0d5d27ae30a861d0a2127964f291c703de46da4f2c1f7041246aa4e4c60b139127869ec81e493bf198c3e449dd862a05924ebd30b0015275637484509393183c28849c58d8e4d9a4e1d2ed1391270603393e4937711c4a2949b987524b422bac6eb0ae926de23293e28d17019c34549af80e24c924cbc071132d26961d592e489bf102426f49a38dca1c0a4d0c40927d9267e4209432868b100c1a2499d87da4f124cdc85726c117fe2ff84d492f31b0c9bd4955a6264c620c0c16d030106560b78194833305bc0cc4863909e218a0c1c16d030506160b6818482fb05b40be417f82da05fa20bc401082d10662008418883f100420f419b82de066a0cbc16f032d07960de81e4887b100c21e487790a221da21fc403087d1a5623786949217255448548ff92aa23fa472c95511c925364d789789177253445d48cf929a233a45bc9a5116d25de4e0897692df27044b7491b9382246a470c9c111c1257e4ee895e926b277449a491993ba24624a2c9e5128922ce4f288b292e727944b9478193d61e024a3c9eb128d043e4f5810e927727ac49d497f9376275a4b1c9d512fd234e4f088d29157277c455478193861e024afc9c50f011a464dc869092b326dc3484609934618224a5c99f0c1125264d08608928f266c3044945933a18221bcc94906f1239e4a38378916725141bc410f91ce043a005c8b3001522ae455800a916f22dc00548bb9176002a4a1c6a50e711a36031868c922f01d49ea491580da51b247ec465285d23be42d93a491d7103c9c8487f80d24e7243ec66510fd21e642b934c90e310249a2448780ea121a08ec17702391e3e42d878e84470704111486f90b221e2436c85910f906460b9819083bf06fc0ef41dd837e07720ecc1bf03b1076e0df81da885f10242174435881210d238cc85d0e3121ae42b886c90d3215c435483190ae21a2228c40b08a10b560e182d48a93103c2a441d7837e075a0d3c175034d207642b887088631024218442d881210b23cec66f000916d6377879c8b170f9443740c990b203222c4c409264d15de03180692239137e26f843081170e341c383408007000c8f5808b00d246ca283c53d0b6d097e0c4857726bd) (ReplayFast.packedGroup 6 0x12945fc80ad11a24f6429684bf281a00fca368919002e519a48cc08d092212944078453000622ac60748d180c201b4478801102c6064c06e8261274922ae2c79193228e1b9c8c8870080f7023424e8491094a203c229800323ba20bc8e888ab07fa3ca479380f321b6470c48a807d230e01ec8a948ab901e303c2e48bd50a2627244f593770d8215ea06cc6e3080601840de810d007622c406689c081af025400180d701b2018c001880f011a114c43f896512ce4c0c46993d712c622ac46892030936478c9a090e1007e51b400b801927fa482c1288169017e12fc0c39159007610642a585f5035e0b12468c453000621fc4b6843b0dc6018c407945f08a621fc4b2930300c607dc8ea849b25d6473c01f946d0d6a0064468936b082e00ec2a5942d229d234625f84c5284a05a2455c08d08a6000c43f896d087625a49e686e300c610dc40785c3094e0114478882b1e763ce48c6858f115e475c1fe836d181e0c54079946321c201f48ac40d78006023422988d1236e46c406b806f090a22aa468c08d012a234437b91ef091e480a468c061037a02342298003105647bc037848528da020c8f190e111a200ac0208091098e4634a04915881af46c424791b4812b0234229800301ae1294248849d012a44748949125224615dc3718593222a163c21e896926422462191c039098e4fcc20c83232259246622985db0a562f5a2ecc5530bb1164e48a88f1216a00ac02084c72222154ca1a84188a5b21fc4be852c812b023406b849d092212942298003012a46c48da91af00c605348bf858f087225944b3896911a64f5c4b1932123fa4d04869803f28da005c00c91af236a000c4c992012295155e2a9914a829b01b448a88f121a6004401580f302c6064c4cc4095811a035c24e8491094a1bcc2298079000601840a6887f12ca259c46993d712c6460c971934121be00fca368915002e007400c801b231602549044211830e04f405f854b04a2105c35c9204812b000c030887f12ca234c4b393d712c64d0486f93c51e6e3ccc4b6843b26061b8c20181bd052248048ab803b021a106445d854f0aae025406780cd03ca270418c82110b2624644a5520980064f145ed8bd717a61bf437d851313921f2425a85950ce213a4904936d0e1e51ca9a0c0f301594b8e001808d08a612948c1887f12d24c844b3896327ae259446986e300c212749ea91fd01e64d040208083002e0064001920125c24b8a9a0c003011a114c43f9183094a1b8c9ea9341000547f6001808d0922129422980ad23fa01040418017281a061c06084bf26f5503600192e1181d47f604684a508a647f400153f7a28e00ec2a98419097e13140b48251231d4f564b6843b00c201b448a88f1002201040b18167062a079413093a501e6264c85e53a5858606b49ea534190fe25a499091fda3fa163c97151fda28e154c8fe4f2da19e3cb48a3520d8aa610628c1c08d08a6000c43f89692642259c9eb8061093a12948f08bf901e6436448a91850b1e176c33b91e097f3023424e84a523c2000c2488bf9230a163c6074bf980da245447890d9002202449d28162932725a49908965260600ec2a985dd0a4610620a6c08d01ae124424e91dd094a47b40018bf9007e24548c3946d002e00648c1899323a2470c1fe91dd23da114c03d920122a501ee0868553007601840de9409083203344ab895d00f64c2c0a689d9062a0b5c1b34993a3da477422980032402264c8a95201830e02fc09e80c104a2191c8f9c4b509d147c65eb8bdb107247d22ebd18723a20c645e685d717b61b9c37e87e70d5e1d8c3b691f30e1e47c24c9c31913252fe604680d7092212948f6800321b603cc8c145d7868647d45fc40d78006035c2c8414987ca0e6206bc5d70292023422980032402129c9fb840300c603640de934110fe035c4b2896d01e64c0c21d877323c6438401f891528da463400b801927fa482c1288169017e12fc0c39159007604349ba88b10d76033c90681e5062a0c648eb83fd10820db29fec4c50d72105c9ba854b007650b48ac40d98ee646da06bd3f700c6114c9a0887f12ca259c4b688d327ae258c21d80d70ee6478c8c680ad21c203648fdc0dd27ea079206cc26123f61db490540ad812200e426380d9015a14b40c9817b27f719d40d940d790fe25b421d896727ae25949a081bd00c6100c036891527fa035c06e826103ee516497553f78ee647ba900c453008a126c8da920323da018443f920112ce0ff404193d7002e1dac90293f721be03cc04893fb01b547ee12882be81af4c0c03081bd0326058c0b293bb02160c540f280d7116247ec86c803b217947ee798803522a1470e25f84c502d209448f845d78292023422985c3094e01142eb911d225644949a0857711e244540fb912123f60ff4892858f087a25a499091c3000547ee9f29124a3d3504c2c691e88baf175c8db87730005175e04681490b86129c02284530006175c8fd91ef10fe25a499083fd010601b48c6858f181e470e2ed86750a46470c0dc4c0f8b86272433b9477181d4ff6036946d21c2024406c819302c64eec0859159006a22ea8fdc045011a020c00b806d23f54e763218830a3f7114c001918301e64ff49ce91fb21b64fdc3b591f0a73b1dac9ce53fd8cee000a8e1d1c319814e7686793f7231d460e00186770b86)) (q (ReplayFast.packedGroup 6 0x259c4b693d7087648fc02f816924e6099437191fa91b3042c88788d1807e15b245cc4ff2581159e01f8084821702340b4927302164aec248848b258a1ddc960410ba58646a4085914500d6159c21b858f0b7a234445c92c491a3028424e84a3255e4b0427684c7181122e60b49273116b07cc91f456788a605a493980ff2582122c2b384a328e24aec95792c522fa019c2c780390dae4c644e9410b811a05a493980f123524b0c08592bb0b7a4f92458c6d103b9042e050848509164abc96084ed0215206614a8bc682d305a491f4593894202322b3c045092e021a15dc6d103b505a60b492c3083a0aec8be8567258a164c0368577255e00ec2a9808d0946124496092bb10fe259498189b308321ac435e84c72422443c02185db8492076a2c9c567258a46a42c988192575164e15d917d02d24b0c086841d0b26451403086e30672163c4b489c1279a4c840c99463062a0c6494c83fd03720db433a85da8acf05a4961841d057645f436c81f703da4a64908934900864b2441385550ace4aec47891a9115f0ce42c788ab916a25a238ec10d012200d438e456780de159a38ec4031c260ce20b4c41d057645f4046849b091e128425292af25764b04962803b10fe2594981936b1e6212fc8878169049207b490842bb8e3a4aec03782bb2586123c2c2471da47e023415d92c309364abc25292c509424b042c9914500c61b5c229939b12ca4c0c798910f008207dc94c81ed2422092418081d68577010415d88f123510bfe33485b68577010491f82bb257601bc04284910ace4b1215dd23f0b26451402f81470b1e1b8c38e83fd011a114c19c896912da4c8421d9403062a22ac1b381b903760bfc18080d7030e0e1c1f3825d057522ae33a808d08a60c541b685db901e176a38ec5c3028e10dc2de858f247e4a641a18319192d1a3e03785d78922021a2c9c06b0b2647e4957459380d6020c91f808d08a600ac0218041242245f435e81ed258a129424892c32576154ca1a89b28b2301ac279457980d602122bbc045093a021a2b6c06b0105159e0f6921109e7010c04144ed89da183c279452d8076483220bc56d0acd0ce6033871c86471e9435740958e260252032c091098e0192108c92311cd053e1658308829b185430e85148217131c5e940d98af210d206bc671034d026638b80958132088a03dc095000601ec3bc911e812b01ec0468003012a46ac06b91b5094a053206bc00300f602548d580f901ae023406c93e522fd03763dd857a81b303e4229806d122a036424e814c81b3434c03191af21ba00e44cc81932776452c2a9899508321a3c9da409580061de40468095093a129422980d7000621fc4b6843b12d24f344b293030dc6018c03d810b238a46fc8c0858f01ba462406c88af007e51b48a691bd002e00640c39467027604f425f83050a96473435d841681bb035c03d8003011a114c0859181012a12949f291c4812b023422980d7000621fc4b6843b12ce4f5c371806300f6053c07c826501ba079404a93f5264d053e03d93610005042e43f8965037a018c201806d122a46248aa90d5032602449dd8163229a042c7954095812a037206bc07b011a000c06b91ab236212440a6c777236d035e03d808d000605348e09127029e023424e91dd094a47b4132800301f2035c86d8915230e2f5c5e491f50b92144c4e489eb0eaa2f54992857a829f000c046807b029a449c24e91dd094a47b48e080f901ae436c48a946d230e007400d91f10bad035e13280f900c2035a0a6c49100de1214a36918926c207cc132806123c6438406bc0910072131c06d88d911a60aa405740ad8cea06d204ac19313ba079203ec6e5284d01ee0468003012a01ec88e80d7224a15dc03e9129094a164203ec08d01ae44943718eb71d6a203c2298003105e44841fe836f05ae02b424e91230b2644542c7843d12ca4c0c45c89d92222010403e8083216a006419140d7891e124489480ad905644aa03dc08d08a6000c06b84a50922127403d91b1236a46bc2018063029a45fc2c7843912ca259c4b4930311a64f5c4b193cd2682434c01f946d002e00645eb80ad2296061ca33813d017e12fc2a58251082e1ae48dc40ad821a00ec0a78a65019a22c203dc08d01ae127424884a5012a114c001806100f647b48f084030dc621fc4b2896712da4c0c46993d712c610ec9a090df007e51b448a80170032462c9e280ad067208448ab4339a60601840de810d007622c49ba80cf0d720794902831904a24c8c8ea40ad914614b203dc08d093a12944078453000601ec371887f12ca25a44b69303279a10ec05680f311a2246445580410106005c00c887f12da10ec4b493cd12ca4c0c3718061101e25f419c818728ce02fc09e84bf04a2152c323841709d21ae43128623231e01f445791d8867301847488e8f219e22bc19c90d692fb203c2e4858f25c2464ca3386e7097e1c0435884169157203c371887f12ca4c0c4b6843b01e624644b493cd00c222ac4be93f7115e03648a78ed91dae0ce61fe836d06720dba4bec0f310fe25949818f2d01b242f248cc06100da245447880110056059c9f9831521ce0794360826f26ee4392468c6e300c23c9479190d9122a46142c788af239e0ff403e836d22a20c54a3140ad80c201ec001808d08a621fc4b2930312ce258c9eb88d30922) (q (ReplayFast.packedGroup 6 0x27a488ac1e71e792b460bb817915a22b3c01449e98d32076a190c21510a208dc88a891d13d224a443b832104e5266e32483bb133522ae2c688ab28254bf618181d8a5d702ac0c1471590ba1c54313413982721eec2c052e382ae056c014520d8b7a170429e85fa860f0c1c90652e18812103427452c98f5a1efc35752c78d3e1a4c3e552c58c624b02961c2a700fe042211cc6cd133210cc05c8190846b08e41b88234a5830ea40528182a57712d427852afa54a429422d92b2a533490c924847120d549ce32587b3242148fe2d18510a4230f04435518d8ca24632906c6cf03bd0a363f5866b10d90a2e146838705151e763f5879ca41719941f4931ca413190c982411d8a8a0472900c3b5260947fe14c82150e4a02ac11b51fd8b6a0d028fdc93505d547e636581daa3eb1a7c9fc51f18f1215228f6c059123a08ca8e9c92f04ed47463379358a3871b2c0ec51a98fda21b28c9c851109e3882497c909125d464636786cb1039463e10a8299046d46361e09304889f113c289518b8f6a21aa37bc6f703c20d54915517f8c860efc33283e5260a21b498e872b22fd46263648432a30f0efc8c2c64310d5460e49f8904a2ff1bac0a2517d83d648724c4c8ff1311456612a91578d9607728aac53d0b71454e22586aea2a30784194514b925a2502473c2c903c2239c4968272a28f0e3412b51458c06134a896c9850ab5449e0559126a257159431342df85be0162894c2c900b1449e20981852247448c2685125a246133a0c2c3a30c6602ac0938184a24725dc47d512184aa087439b41d7809a075a88ec6c503b142c605480d5052e06649ae8a6591c2241a4eac55300764bf44d9490d89222752479c115005123263e587c5059623ca45cc52514c91776332886c890715649c8410b8da2124c26f40af821642c491f81eb24222324057810b216207d40fc81f125324b1493986c50506120c9bb85dd03ba0d9416145dd907e4b24873917d10864b0c2aa880f119202bc02892af223a257499085dd0cee22e2464c10b216248fc46481eb121a0134908511d821642c40198843107e4b0c9f992c8a22b016448e8236921b232491f810b216207ac0fa81f924224a6448692c4919348fc08590b1119207d494c402f805e11c446c51118d9e0762887c6d100a2076a75bc04903b5232608590b122fa48fc46481f925892996a1a9374919b1b4475b48c9a47e042c85888c903d64842464c0af0dca042c858802f228a015c3628a6524e6120c9bb880f108620fc96192c90aaa443c04088c9119a4c0c99093f30bba4abc33b84b72581443e08590b101de443c1249322a1cf013448650df8f0e0b5286ec66f10d9436e0239420a1b326342cb50cf809610ba85ac48126cd4056368805108693cde38b82229e6719bc796c3e510d93cae088830102813ca6026830712c53c9618181dc9d6f014421945a38b4616743134eb587fa06ea607c47f09bd30262b8887093bb1af446c49d38d0617ca4e0c6c3092a137a4ccc04f23fd137e02584de9327134c4a4c977129114262818508921b1b1446bc30103b9234e22d939a8dbb1af48e944b7892a1c0a13fc4b70e3102be963810b216202bc60492c50dba09fc887804913811b760068011001e234c36e92ae91a7042c85886c32656120c908820125311b762298707021642c422d847125764b0c37488430e064a643628201242109fe08590b104fe277493943f1893e1c1213fcc09258a00ac08590b1247e07ac36e81f524224a64028804d0d8a4abc8be83f1257609fc91f86c507e24aec36e810b2162016c4e948c79086127c383427f821642c40f5921100a24abc36281f52532016c0158011202a404c07e80ef258245141fe82c3058a098413f8219039e091c1cc88c70d3e0b5418a937f03c9231e08590b100b61c0c380849f107e4b0c96493f312ae24340f2831506cd0fc608590b107e203f407792c109fa45121f8c10b2162016c1f880808a5b1ba4421945487e31ba446488c72606235c1f8914509fa4b04263852d25861a36421870087e3042c858805b012209bc06d40afa58e042c8588993221e02bc60783f12422042c85886c509064a640fa923e8907114c24193452585120e229810b21621194a2492ba87e3042c4cc90b0815f042c858802d0d1a4aec1f8914500ae03bc04088c911a6303c08590b101de02444e086e9021642c401686c503b6089405784bf09064abc26392c11c2712243814483890610c21f8cc0907e24b12604c10b181242c2346c10b21621a348a283f1181f4b14604c1f9247d2fe611d839887e3042c858901520262994939923f03d607d490892990d8a07740ed824704760bcc1cc827f07e20b0a532c10b216227760f8923e8d1b00b4077868c8db71b6c02e802d01fa274e0b4939a9327042c8588993138348444ccc1eb247d1a3602b868c932b19d40dd4993821642c491f81f903e249cc962824912291a363468169a7160202085c10b02d2164c9604169811a042c0b49273094a1ddc962497d8b0e10fa4b1c6cf03b9246630585ba922b1b140ed44398a7a1f82085c439021523662a989b2887305a49398439242222d602188f08873079c91f410b88724aec037810b28da443a21cc8d9258610dc2de808d02d249cc21c88b5258910e622991a90b1e451402f816924e6128c96080f90872) (ReplayFast.packedGroup 6 0xc1e02683069667005435746dd82d200dc36e8b33261f07c47af4b338dca1314387861b07122ccc436930ea6f700540ee530f87260e243ab84ff050d2cce37284c507020e4c12a86cb0e021b94262870f07020e4c12a86cb02f205dc995862502e60e243098175107220cc1ff886b0e6e1c0c98781b693771b944dd46dd806e05a4262838107260954365937b02f205dc99581bf1cc239c437284fb1cca1b747368b330052013472487010aa6203c72a8069271639b473288ab1d012cce27d8e55002a1b747368e650dca1b2c30d86210e0207749c58e810b6e163415981ef16660d9472e538b90724dfe0f78e5c8dbb1b9436586dca6f705e40bb932b08a613ec9bd89a31ce14dee229937b08b6268c7ea537b88a6268c7e04f7b8d923dea9b5c6250c36143a9b3c58702c54d860ff8e509ef71374a144169806e082c0b4477d82ee05cc026813c82d307cc72a4037806e0e040b9838902ea0ffc0d8403782d21df47bd80371e893dee2e181770c2618840bc8f7b26ba3b7c2be855314c6297c014535d82ee05cc3098621027a501409d4037806e3e2c0bb8179265607b478d533f8d92301a3bec0370efa3e2a707c0a719811df67078e5900861df27cbc17702ea16a40b14e9382e605d407e8e931f0505a67c38eb902d1383e0fc8f449b771b242498c0789ba10c23becf1b03da3d120b4cf83006e1dcc7c540379d2e131431281770c2605e40b484c9006e00a42048f7b0efa3e0c27584c7180e3e1c35386bf0702184c39b886b107a1c02603c5c31f06186c30986850cee2d9a3bec17902ee05a401b80290992131435f877d0e061c041c08173071205d460383ff0a6606da603cf8708163dfc2048f7b0c36184c310883f10723e5c2bd8f9b0b6e15442c68b768efb1afc36ec49f0e0500de0b484c9098a1afc1c983810c2606fc3548255006e3e1c36e849f0e724f8443546dd806e3e1c1c08393037e09543548169098a1afc31286130dba13ac39d46dd837e3c6c1c0838f02a6126476f84330ade3e5c18882e7148110f63d9886a806f05a426484c50d7e1df472c80371efe1244381403782d2132426286bf136a170c3be8e591d2e06fc78d80371e8a05a426484c50d7e10f44ab81e91eea301c7bd86dd27e63e0c7cb84a327bd301e26486130c42514424e883f086616142bf443d9e8a01a437181bf1e3605dc0ba93730672504c21e8eff1f36161c0b5833b03d23dd23bec1bf26c113260bb8179267d05a62628e9707260e2401593671ef6301c72c8dbb1f0e11c43be8e0f0dca1ba43738f4505123dfc7cd805b099205a447e4e0f8d7e05cc0ba87030a6606ca4ddc52f0e051df69b38f7b180e39646dd8f870026005426286bf26e24c9c707870f00fa1abc39b880f0efa217c3d28f970d7626ea707cf930ec63e0a6ddcc071cb2004c00a84c50c4a186c7078f8326ba12346dd86e50a1d36ee35f838f0c421d8c7c9870f1b7601f29aecc071cb21314707946b264f189430d86e50dd2143a707c8c71eea07d47a24c07a6ce131435f8041180e3e1c25287030e0e1b949934c079ef6010c0208edf07020e4c12a8e9702e6184c31085c30aa615f47078f8326e2131c62c8d0d014a301a707c5c30d7e186c31084a30e061ba43738f7f1f3616dc22b858d1c1d0fc635f83f0a64f3e4c76f8f7b0702186c1c48613071e188441e883710863e5c2c1931d1f363dd4186855910ea0b946df4ad19e364d7472c44c982f205d407784c8898b13149938ad11ef64d9e0228e5900a24d8678d935d83d63d12568d3271d2e3e3c262802b07020e4c12d862502e6184c31084110d72132c2788ad1045e3c6c021804d1cb23b7c9ae8f870afa11c4017855312c234344679360a6bb010c72c802b26ba4d9c239911d1f154d760218e59009a0e041c781d526d611cc22d8f8b1efe1ba4296935d06194dae0218e5900564d9e9ba8961119e05cc6139361814a020402d8f44a6bb114c23893e11f0d2b463098625082213c49938e971f1e0e041c9825b15a14c9e3b784c5264e39d40218f3d03ce3d8a9a0ceb91fcd4c9e3b78ecf83e23d8a75cc17302ea3a4e34181b29d1f3a3c02880451ca13a3e73080431e452b6e74781e71d252b462658c5893d339040f88e92898b0e041c9825b15ba2b6c26283810726096c1c482891f7209a45688eb913d23ab275cc229045a3cf2134ceb904d209947b34eb98c4a186c30986211d72099c7674fb982f205d40764adb898a0e041c9825b071205e40ba8f8f1d2e3e4c78d822f05123d14568826f099303b475d44c587020e4c12d862502ee184c0bc84c51f1e3a5c7dc8f1b099213bc278840900523d14351869b03da12dc7c544c99e3608bc0bb817915b613242658f831ef61024014869b1e8a10c424b81eb1cb13ee61c0839304b62b724f4ce931d0a3a3c132822b15a113161c0839304b627a42628389050e3ee4116829d15a12b760bb817915b913164f483810726096c312861309fe13bc2628fb99d26079c0f98e8f122a3aa2262c17702f208b456d84c509924cac7ab8e9d83ce000a56ec1db037e1a640144adb82ee05e456d8add005113167dc84c9098a3a727dccea109963ee2992d32503ce07f472a53259e2a07c47285115a22a07fc0f98f14a22b3ce40f38f5e93d305dc0bc8f6313d200a40df911493d30e041c9825b1ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1412e80571fce05cc29b8be30bce11c47fa40879ec6124443f89652606015c7f387071c1639d404385771d7251c401580431f8a3fd477789dd1e79382e0bb817903ea07ac7d58f3d108620fc9958ff5201e507c7e244919ec61244264c08d1ce912460bb817908b63f1499582bb83d63cf202bc6250c36146c26485110922015c756804b057612149ed42bb9cea0aec1bec37d1e79124628d86130c4a13a415d8f3d00ae124475644c985763cf402b8ead0a3618943098e0b099213a4248d3a71ec600fc2484e0b9c163e3c15d8f3d0a363904035837d1ce93906312861b02f205d407682830a1d132602b8ead00960aec79e807309923d8ca278e789c170aec02b8ead0a360e4c1c082911697095c31281730c2605e406280bf009613a215dc0571d5a146c31281770c2605e402482bb265613a49d348cb83e239d215dc2bb0a36189430d851100ae3ab4024817302f2232c7c78249017d232e0358ecf1ce90aee0378e751ec6015c756851b057609240f88f8e8577012431281730c2605e406382bb09d1015e7b180571cea07d40f88fab1f1e175e1fe89e8892307ac73a437d83d63d8a02bc0571d96146c3128613014213bc30d806b1c8213141418f630a1e102c4658fc5098e2d2c79e81ed1ffe0df47fa84690bae3fd44658fc50c2618840208eef092215f47054491892239e60f68ffe969705dc0bc930e80af2d2c28d862500ae39d430d80cb0a2212443b98ffe9697146c3128613014213bc02b8e750c36032c28888cb1f8a131c037840b0a2a3d8c0bb8381071e18840bc8b4b005201040218eef1e7a07b47ff89a30d82403c188858305ce15646da4b4b8d362d2c4d1846b1ffd232e037804527aa121434d843081b73c940ee83010afd015e7b1802d00ae03cc04880cb0a36189430d81f51c8a07c40f58fab1f1e3cf43628e7901b64f5c46585150dca1c0c22980809cf3146c1c0861b0712184c137900b26ee20e442193050d0a21b47fa867707fa4d42734c65f033139167b181f91ffd39060bc817500d603b2709c6ef08a1383e247850e9a633e4c0f88f66980f11cc23d8fbc95ef05cc0ba81b693d305cc0ba81b093c327847a2820b1ebd27860f881f91f1514b60378510821b081c7a54035806e003472c810d07020e4c4f0810d006e00d4722807300e21afc72a8e5907260e240f78e5d136e39e4144826717d614b24ebc8390e0126de00d801d0dca384a4b3c6bf1345043672a810d1cb114b67268e551cca186c1c4838f0c423a041a385c10b2a0c946bc40359cb2395401a810d83e639c201ace59006e259c73280750712032c1c982871caa099408681bd1c9a39040488055001a0e044f486bf136e095401a81dc821b4dfc72a403585ae184c310852d21ce0c0c7368e490afe39f42aa810d006a2bdc4eb812c93d3396401b8393001a0e044f0c25b136f2454992497d82e605d40d94967886e390404880cb1cb209a401b805502ea395403b82650dc6278406d831527ae05944b3897c887f1fac2db426984d226dc21f80f101ea390221fc9b704d227a44db8269006e01541c08173071205d407f80fb1cd2391403980711cca395472686e3036206cc34183ff1cda163c21f896d08760a6c60381e5064a3a0221fce550dc610fa603c9b71caa09a499281f31ce21b145f5c839271926de134803700da01bc0358beb180e3ae44db8e9f01e23afa603cc071d0a03fc7604c0781e203e47504beb9d1a03c475849b784d200dc0358beb0b1e00dc036861b0c4201bc2dc89b697d73a940788ec4936f0e2401b806b07260a1c134829b18e509a601b8393070205cc30d83890c4205d474b82691d7603bc0798e591f0601b40378eb91dfe0a1c7bf8f870b72163c0d989b719d602940538d211a62096c26e9316936f0354639426980d601cc0388e5901fa3e0c77f8f7f02e6186c310817503663a4c7c385b90b1e26dc61585351c1d05a63648045092e301a01bc16917d6010c1349115006d2fae041816884d309a40b484c50c4a0e4c30d83890d7e128c38186e50dd20a247dc851895b7102c287426987260e240bc817504d24e441348beb1eae00dc7e893270eee3f52134c38107264e9412a8169006e131456d8269222a1c3c31283810c36184c35f933726e21ce428885bf087a511256dc03715b60e241c9828717d60e049d2825502d213140b98613278a1a6c3548acf151e08a40558f2715e24dc42df93b522294f160b493c527ab05dc0bc8409008a00a29e2c03707260e049d28255098a189430d861309d6445499b851495b74e9456d8036a76b511421e873897d710dc9d2803726d64c9c88a4be398022f8c0558beaa64f1314387838107264e9412a81690c261afc993933726e21ce4022849d231210f437f53a589e605a2987c1bf008600a27e8c393071205e40ba80ed0a160a227abcf5702d213cc74e803682d305a47e88e69006e07c47ab4fd18ef200da709c6bf071e1884387807d0d5e20fc41c878e8dbb1e944354169806e05a498793a50dba189430d8e130dd21462709d3a50dba131435f8e131fa14e960bc83930dba0e240ba9391851203b29c5c53103653f46312861b0a3126ee4dd881917d30a645f449bb97ca0ab45f646dd898a1b749c586bf137650a27dacfb508ca116c7de4fb59f6a11c47e8538b82d200dc987d30f1ce1) (ReplayFast.packedGroup 6 0x774181857f0712186c37288811a621ba41c0886b10ea0aec8c48fb519790aee37286e90d3a1afc0b981750e6e4dac29a81b280ef04bc25b8037001a245435f81dd003a021c01a81bf0c360e24309838f0c420fc42dd852d21ce26dc181886d0afe1e3c357872d28d61c0480a836106ca34c443a807700e60aec0f883251efe16546eb4077806e186c309807709121a1457b452d825e12dc0438035021b14b40868f448a5b07c40fa8f7487e304bc25b8037001a1afc0ee86250c3614b403e870507e21234287452d8a5a0e041c7883d061a51ac2f7877c8a5b1afc34644b7809214b2097c087005f4c94568402b80ae00ac4f486bf06fa092c02681d9025e00bc25b870106ca0b1225bc6bf0702184c34e886b0e7104be35f824b03b20df40408049025e1a7439c873b0f6a4dc42978706825f1afc12581d906fa0204024946b0e021ed439e852f26e10206028837c805f021c1c0838f13ba0c34125911c8057015c264808702ee05d42eb89d7038a1b2c1be824b009a012497e800d005601440ec82d7005e3a3c7388e6d1c9239f435a846f11b2209c4ae930b272e2764a158e4d0efe12dc740402f8b022b744658b811ebe3bac75490051f82016c2a986bb08e200bc4ae89612616233c0978081014a316a5c0c17702ea07e46038edb1ed63bec7a7941f104e25749909367282d2b767f881f91eb5232e4658eeb200a3f0435d8adc919707e46038edb1ed63d3c465941e95bb00bc465d30d13b11c76465871d15b9232e72e88cb1ce1175e04388d28993021c31283810c260e3c75c85d713d21b2c1be824b009a012402881d909d60c3446984c9107a501a469c8d31ce239540fb8e5c93d3175c04389dd9702394472a81e91cb9275e04389e913ae39c2469c8d313b92f8e24f883d0e0d2e065c0820103ea3c525c0cf4b03d63c7a56ecfa7040a3c7a38ec20d0e3927a64f48f5f03d63ce24f4c1f9040a3c524eecfa703f23d2a4ebce5503da3942469c20d03ea3d7a465c203041a394238ece7104023ce2296c6cb04a6076a043c08702e6186c3098175011a06cc25184a50d09021e043871d1f4e232c2968f3903d23d7a465c0871f4e3e2c0f78f5e8e3b021c38e88cb1e8a07dc7ba48cb841207cc7a5471d810e14b438e820303da3d2a38ecf1f03ee3c52043c6250c36021c2eb871d00d601bc0368efb1dfe07cc78489b70a311c762eb946d006d14b6021837c89931afc39d44c58d7e5122043c087007e00344f483fd006d021e04380830c4a186c0b4c06b0a59021e0b481470c36184c310808d0106114c25084a30916015403585b926ba15f415d84c50d960df40ed825309923f047758fd5010e3fc2264c1bd0db207cc75d8e971f0e3dfc38e8ede898b1884309857d0c36051c2dc84c50992232c0438f3503da3fc2465cfd503da3c9a264cf2303da3f02262ceeb03da3b5a1bec24b23f10aee31086130afa186c0a385b91eb63d4c7a78edb010f163c2a98cca80af015c7f3808705763cf41be8e750946234c7ff44b7867605821bec37d05770aec0218e75001a012456e84c485771324794808708a612dc7ff80571fce127c7fa84891fb2128c73a805d09923bbc15d8fc50aa6232c31086130afa1b141c081dd06063eac40f90130f064c143e2481f903e22aa465c80f106622ac05744c980ae3f9c04384b71ffe128c73a84891fb20aec7e2849f1fea1b142298381071e403ca0f895726e623f480986e7099207744eb830c8993021c02b8fe7093e0aec31086130af61df225bc2bb010e015c7f386130c4212dc73a84a1099215ec3be80571fce021c25b8e7509423fd4264900f104e0aec7e285510c42184c2bd848b1fb21b5c35a81bf08a605dc1c0838f02f205d4777803b11b2255c9b983391e1a01b4014869917020774186836102c1132625b8e7526923eac0fb8f62896f1bcc72242bb80ae3f9c04384971cea1254722408780ae3f9c043800d11963f1425b8f6309923b2c039806b057513267b184b711963f14043800d00ae3f9c2648f0d00da01d415dce751fb2119c2328fff1fea504415d81530d860e041c781dd118e0c32264c4c9028e021c065807900ee232c7e2944b1c8912de26488cb1f8a021c02b8fe70c360e241c7862117c63ffc4e086c313ba3ab407784b71d961ba437380711ec63f6405783470b823c342ca83251b952f8e4658fc5010e003402b8fe702e6184c3108175040a08341058f3d1f563e3c36881dd1e4a0ff42198301036e1a0c2bf49dd91963f14043800d00ae3f9c1c0861b07121b0c21984b70e0e1b94373935b1102300c4428c0491972f8c7c78f6311963d8c5f18f8f13ba021c02b8fe70726186c1c4862100d601bc0368eb91d960a1c7ec8f0d1fea16e4132858f1b0d2f8e4ee808700ae3f9c30d862115ba39d4037806d1d723f647868ff50b724f8a56ecf630bae07d47d549dd93ba39d4239845b1ffe3f647b182bb0dd24cf24eec08700de3f6422b8ff500ae4d02043c0871ffe27747b181f903da39d40218f3c93bb021c7ff8f6303f2021473a48d383da3d8a2bbc393070205cc0bc80c1018a012412b449180ba255c9b988d2810f021c24885671ce912460438f6303e207ac7c78f3d0092092456e4087810e3f6402b8fe709fa3b2c756808d1cea03bc37493310c4a0e4c1c08613289e1c1c38184f11f8a)) (q (ReplayFast.packedGroup 6 0x31d414681e1188e035466a83b710b206cc0b992f5222e29cc0c44cd5829633520c4c173051a3d4c42c866f15a24c747e88505026204dc0c485490c4d040e60292cd02052b463378c0315a24c72198ccdf02ea0cc499e933fa6aa337a99ec2cb06820edc7fa930d1fe24cc49958ea4a66322145d5532b910a2eba198c33118e93ef644b8d949d972184845433199324d3c66f9355035230b41488cdf06624d4c1d68a6f14e607841e686731ea603241b98743019609e449588e325be047c9954331835230b466f814703424d4c5378a7303c20f347a98d870fa23ef41d68fd11fe2047c16392df066224ec47a45ef8bde3b2a995cfd11f7b39f47de8d86a64f0d5466e51d3876e01b48e98082a64b220c6ff51d3839e474a987c3b7039e04cc184530d85961fb41a052fd8e864c72978c06d02cd4bae37591f510094ba607582869fab035479387471faa241a96dc07126c54b46036806b034d484600b80c09173238c0bf46bd87da4d3a01ec6bd007a22e2904c7ed1b0d37366e686f51bb1083e63a8c99196e078403f86f9041d47e69e988f09d9f192c76751eb80d6035a19bc2cb1fe20cda8e9c0410611403e44f900ea28f01fc65b5137802a04f2802d0051bb544ce1c68310a22b1d1c8e950db8606095a74fc1731d3e0e6219bc2cb066e0f8442e8ea89c6739547194e39911e38e285ac7ed278e21aa858c7b51d01113e3a9802901c6113a56ec5250c662b72818c6ef0a3103861cc83730e2e0382813d2ed028937466a68e551ba1404e05392cea01f229471c500b87422762802c1e11b2d3d160e18f449e971d547a54fff870a0c227fac85d043a0e627f8c3b703a21ee4185431f82de4b64494831f00b13c9e32f8f269fcf1fb486e4fd98e4608541194fd5925a09e279cc0bd1e713f460e887b9061d3f1697889069f83041446189249f373e6c6a64f6f81ce3dba7ded34b09c53ee6163805881d30f4c0cc40e381d2038a7d5c8971bfd03961bb833081bf039406f4ec581aa0f4c7624fa7924623ea7cdcead1a013e5e9d7800d2759038607082229f27493443092509d3f0edc1208e9e9f1f1f141864f8b826204cc0144f878f8a0c3a76dc6471db53dfe1dc93b09eeb1c3c12b4f6f81c200a2724c5e91c913dae0f0835124293d9e66a814b188d3d8e1c6837f0615037e06f80289ebf12bc26e84ac9eb70b3c3c74f5786160c3402681da9ea70b3c3d493429e9f13c424984ee9e970fa410c80eb051d1c6625d87189e8b0b340144f3d8f72211a18fc271063e065279cc64f03213a863fe8ea09e6b012448a4f2d859e0e62793c0d503313c960a581949a27344c4ec8e229e471a5c349880895b70b3c188412d881a2b6a004c00902593c5604184aa9e1b4b6c1f74bf9876e0bcc5fc4f09809610d277fc01f02cd3bee3c486ae9ddf032c0a380d69dd701ac1b94edf925209ca76dc42109d13b5e1798398910319cc1f588809d9f04dc0c847518ea21aba750c7f70d5d1c9e3938ea09d97213442486fd09c53b1632e81989d830f8c1cc4ebf913638ea2edc0490bb53aee0a5865d032d3ae61db8137017a0642756c63d25813aa61a08ea58fce1fc43574ea1815208da74fc18706113a5e33485149c9311042de4dd787a642c245cc5291171135e32684d6826b192c09a48ed88e223b211cc6cd0471236625a8e48902b19546eb46db88c21b6a0b8c071102900ee01d88d8821f05c4087478190a61e024afc85312bd3a4e1d48e789cbb198c72e4a658cc62992698c3bb1a6130161d68c04980719bc6014beb8c822faa4b0c06f12c13a3e238941e890700ec2414e8d809e42d21a2c067068939463388e50936f0bec4db40d98d9a0362742c3b524113a0632892109cfb0f7c9ac937910d9135e42b84dd09ae4e3c9824e798c764baa4e5c63b13964baa09ac4b70d96077409a81909ceb19947964e5d896a14c428a4e59873e0aac1f74239885a193c11c4e558c6e4b024ecc63b13b139461f380eb034d392696884ea9c8b18440c84e4182ba4d32532c6410a621a122cdc59b032d041e0cc8a65020d382e15789b89baf17149744d878ce60fac4364d318f6a21a2603c3b7228e0c2a602c63d0305300e3a787e910dd2fae25a853109dd2e06292810495bb041446e88df25b225cc8a2819893af275c28a4569809e15a48c447358e6a21e2568c7490d5d27a633a81b893b3029c0c149d7a75e01cc28744e38fd2510a1b9c3eb23d50c5e18b8270865f13642718626865b0cbc1b9832c831f011c0c793f121b526de08990de92c3122c2b340d9809e0362467c647096a10e2465c8cb119e082c0fc912e919f44dc0f891329197409c81481f320611df688f912f03d640a2244c17702f21222382c0751f2d1a3603585108baf00749cf459587124c72296cbcb024e2f0a244c1bf009200a21f8c61b071221b2097c6b526e9043623f933e80ef11fc01ac4dd0b1100ae02b802b00ee278403b8087006a396473884b726c101de043812f096e00d408680770d7e2faa03bc3f1025e12dc043803500ee3e6c0f88f6e87e3021c09784b7006a00dc08689b7006e01d4312861b00e2146215dc36102c901de043812f096e00d403b8eff03e23bea03bc12f096e021c01a86250c3601dc37486e5021a0aec463850e8577184c310812f010e12dc01a8077021a439c35f8037001a) (ReplayFast.packedGroup 6 0xffc14893a50352311c06a8276a22b035488a53a599be1ea49a983b907be05cc42c92f507be29cc9d29354a22b4454793437992120de27abc30b0d963d5a9edc1e11a59025604a83988f531ea46164fd987fe36361ee81b28f5306ec6c689a507761ea44cd886910d61c6c3268fd895bb035456e4d8d8312350415780a5134a0eec3d4899b10d2363438d8e5511f6248c11a81c506160e149dac2bf07fd3f669e383a9014a0a5c10a93b50fff3e9c11b42778cde0f4c0b783df075e213c1d5821525fa4d6448e87431fb209dc0e2892b0ffe0c2a4d2c9a518594f661f681baa18f01c40b049a598ea4f1c4d28cde9c67012c04b4dff901a16ac33681a695b737fc56d47a98f5206ea6b5d3af001a025a571cead1c651ea657187a912fa215c1d783df25ea29cc9d84d19814e431a571c7a915471ed49bc47a983664d4c3d48d1b154605d41d783dd10b24bd49d28d188f53337c0d98c7526a61ea44d2c0a5042a0a8c75688fb124626923d4c18907ba05d46b6818927b22b8c1d7885925ea1ea46b553d98f7235ae44b8d6aa7ab19b40ae81a6a78f062462f4ddd879a0f546ee53c5923a23d41d480a5276a08dc38d8878a5fb0f4c96c8929033209dc32992fca76b0ea472a8d12a76348448e853a58f721ea63d48ad0a73f221468e5391910a35ba18bc903120e22cc4968316a71f080c90e49e791fe279a9bfcd6d014a346a820d0592082080c831536790961f129aec16d05e94c9e30f86110af94c36052902b91f6248c11a4e3b81fa40aa59ac8fb014a08544918230859b0a6c1538d40831306249868e8103124c343288173059a215c1db93270e562cd40dc83eb25ea2cca59ac189166a1ed46ffc8a5112638ea6cac67325d92cd616681890f6a37fc59a930d0ca205cc1db81b9264e1cac6ca532783124634986c2cd03754b363eb853b0b3719742cd52118e924d9a8bed46d007e4842818d031238e45f483a5031a06207e410291aaa3d71ed474081ba9ddf1d4c147432d9dde0cb256dcadb1bfd373603582869b2b2b6c599c8571b0e032433986eb204d2b6e4458e028aeb0f6c1ff42cd83120b342ba83db12fa0a043d6c1b305720f6c35e4575859a0ff415a8d95059a0d7c1b2818910ae0edc4cd873526c225f497a8281036647ac43d8d87019219cc37585750e56436c81388650f5a0054008800d1cfa0b3c3fa831102ce4dfc027837315b631d23d6c1b31b0e0324375867306ca21ec1af82b5086a43b463a87ad14e639f416787f506224cb41b98adb89fe142c2559147261a373483a47ad8032175c09e8ada8aeb4d841db88690aea4b343d6821d16650a0642b83b70ca23a048c6830505ee0a040c852cd876e1cd48c6886906064ea28f5c2cd226f0d949bc50ed91e247ac04150db876e0bcc9665031a08607b482b4d9587e60b3237bc435202a012c12a4575876e436c43442cd876e0b3417dc3db05720ffa166c1890aea4d844cd83b707be0ffc42b82fb02ea06a46c392f5059a0b2c7fa938f1d420054013813c859b0f7c1668c7526c221ec64c86f719b90b3642b83b707be05d497a81a90ce64d844cd83ff0f6a34c49ae8f5304960b3473e9137061d15d699383dd02ea36540c48857076e06a487682cb26ba0e6411d823f061648043d6860b0c1e0b2c1a08eeb033a05742ba9031100543b68769378a71f0edc1cc823b06114dfea388041003204f29bccce126e3222c66e50ed83124d841db87351336215c0ba92f50f6a34c49ae872b0496094416782cd061e04f400a86af18ea4dc437290eca6e3211c37590ed99c232646618c2d0e8e078405390eca64f365417dc18910ae0edc39a83f5036605cc3288e81231a1cac12889c505f606426ecc7b51d0206ca6cac3b71b2a0f741ff4d95876e0ffc1ec818903663a043da8d951bb237726cacd95056a078499392149b2b36646bd8d951a4d4dae337931d10da1d2475053678e9e4b229b0c3b70f7e1cc44344dd9911637629aec3b70f6a34c4125830a9b2b222c15a83cf1b2a4d6e0f08fd4a6af029c0bf534d875a27629a1c207041607c4915534183de416a0c4c18926a60f7c1f581b8a5bf0eb496f50b783c231d20c4c18926224d4485b83650312337c9889356a67b116484c50b783120ae485b4eeb85960cfa35ec21925d1062635e8189195101b60368eeaa663104c95141898312337c987c36526a94c3614d81e120ad279e4f38862a59b090c1cc41898d7a062465451359ede035a0c4c189216f0edc1ff5029a05242dc07e9134a5773ef472f82091ce5474e30591178c1e14627dece5b1ef208347c64eb9a052407c07990709d3f12d428c4e45a0ae44bc07790e89a6f3de47a381f51cb52fe69b193af04b51ffe16388b28fef07841aa921483131af40c483fd19511f9e1db8bf904920c0472243318c963ae20c4ccdf066206243f38fbd076e0624165833119be1f9c0d981731fea4c3c19f91d3028e0d04148935710b21ff43ff87f707323a7c97a8997042608ec11f8f631d9e0c2499d825f13421f149dd86c100ea12b495d85371a6e03541e98195120e24b413b87430a251f9e1658341067e4c343f387f30fe20b2c7f883b7036605cc7fa85d702c64cc40138ea48313337c0c493549fa301ac66a808290f71c049bb86e710f534de44b8d3699ab003c076418986624d4c14681651932))) (q (q (ReplayFast.packedGroup 6 0xe6c6a682a7074d0e6e081837b059a0ec41fd89e707360d3416482b50f4623e449a8c5f038e1d4443082ea93cf02546a482a7014a279c87793c31e6e46f401f8aa3a0d607ac90a42cd859a06ea4e0c7b710990b36081809507620fec16689399b86376c1a688b0859b040c1d882cd07f6025449c8cfb19ea34040f0834d242924e608183b1059a279c1fd839b138224e46bd8d4d166a3e6a49cc2cd127231d24e0c2cd012a36746bb893983c2485248dc3a50c6e049c0c048b19b864f6c6b6937f038e43bc9e191bc8f473ab462f45ef879e3aea081c10303750ac610c83e725d1040e66f810307b60ffc15c8291074e0ac498885ee8ea302948158eac8bdf4e440e3939f272236340528ead10c240aa158c09505610e9e04a8d9d1a0235347cd8723038e4c32158c88526223712081c1030375083e02888b08207337c64c810313ce0ac417b879905920e9c7ec83f5036605d49a988590192361c97a87d118ea0f340f091511282218448d922d0e1e29cc10793550bde3332195c14b0cba0cac8c18196874f0a447ec42f7812a321a158c10313ce31d40f0922e8207040c3c882b11a9a376c68e8d0085630254081911117461e4449c81b705621d4417b8dc31ada380416481c707460f1c1f792ef05d50bde04a87510f2234e44e087a305ee0e9c1648aa3261d27068de81c7113e356249cc791012a0f6c1ff82911a720b241a68e3d1ada4dfc68d81c707460bac86b8f1f1e4224dc49c80c511c2248c969823504622b8c0be876d0ed2084c08f80032586475c1cc89c11c36127c86f811b262938f63c89311273e363669c83a7069a0b249c88aa3838e2a8c7564d39812a370c67d8d491a3b02943918574974706ec08182bf1fb12cd60e38b34954747ec47c49e7812a268664c834d190d040e08181ba8f531b043e347a387ce4fd433980c921be045c3cfc283034d0bde17b8d1c8ea31d446ce83571b911d461a683511b4d040e17d8d8d07fe0a440d9810304264d4c064874319be3264427809518ea0f340f08c87074e0d347a488e68e974bdc176410382ea0a4404a935310b203246c392f507321bac3c190df022e009c008801906e6258c04184ff0196142c3a489a10d5e1b1c360825d095602848a39041200a040c616468980220064041444f9b2e38f41ea844e8aeb18f41d689e71809113e15a8d97200a38f47ea8d388893008400980c0860f103c204857a84fb0124023830884ef1e8c344879e843f43ec84080ef227505563a58750826314642208536812b04c49f081551d021ed40b983bb10ae02540dc83e725ea09dc56d41898e2214620aac131037504ce838877320e904c604a9311226e02549888aa305964f840c4809502aa1ea432883db12fa0eec2248191026604c40d087b5231a3bac478821f175e222c5d1421f87760f6c165822103421efc39d8eeb060e1ed442b8399043e4bd401492c902be4cec25f844f0a5e4f7c2ea827ba0c2420c0f4904c83430eec7ab881c82ab0f6c4be83bb10ae0b2c1cc822125ea06cc2ba827d04f6266c775834127aa06840aa93b126f21a7c34986ef0a92445c42b92010c4e12d439d53b1a6be4ec22bac3bb0ae94de61dd8015259237fe186804d061511260c38448954702541ed93e107760624a01838d059e2a8c4358e8110d219340d9937901d60a3c38793370ea637fc39d5403a7c20eec0c48aa31eae21a2551caa327c141ee32f83d7032d39a61eb8e68a0ef41dc43a907b0dce40c29fed3b100860c222eaccdd199a175465b53f9a7a64dba9fbc7691ced4fd60ba8859283603229f8ce7f10c239da9f2c5250152042274fc5151d3e14bc2da53e3878e0fba9f0c09526224d4a8d3d08723f2469a9efccc30a5e451a158c2b1054e3562352c6a50d3a20229edc2a71ad93cf625984f09bff3cf46ff884ca78b12ec21c53b186124f1c0ed53298d961ce2992c7d910ed454e16587b91d51088642e8220a0531d343a986aea01f1a7439c4fab875e15d2796c85b1e593cde04b80bf043e0a1a75fc3bb23153ae68078fab1c0138e63239328865b0cb467880a71ac9269606a93da85ef2224684409d813a3cda138cebf1c7102564d2885707760254138817303720bdc1f58d11a5ea09da182ceb9205203bc07b90f085ef0bdc04a8ada85ef2694858827084ef19440b9918d16661c3c0644271837602564d283bb10ae09dc0c483f312fa09c4328918d1d020c1417b8095032109c64d2827713360eec0c482cd06be06cc63a82710192317c3a18d109dbf193443c87291665344610a8c2d19324f141e681e11dbd09c60c4827706920d944d2899b18ea06cc16683f306be0eec138432d814a3442138cddd185a317c6708cdd193208543ea81e1278a24a449d832d04e1269666f9153134a227c0d48ca89c7338f471c8e009d7f3afc4449324a61f35bc4448d58a2a7337c13b930f03713ade2a286268f531f047bf45138a2a144c25d915288934f1c75b830884ef1ea41dc81732762216413b8651231a11241f580c925ea1c3c599427799be227c13b51a987ca46a29e3c3090d9e0c329d8cce1112609de13b8ca89d7f3afc7014ec185963b021bcc3791e4d11260dc82778f520ee40b9827710ae194474093c707be4bd442b844927614f1e13b87a915463a029d2c08d210509de66f8c75278e1ea41dc935307be) (ReplayFast.packedGroup 6 0xb1c1f1935310ae1cd43288e81231a10f436e87b10e560d0c10c83db0dee0ffc98689e70732210441f86af136e437c0c880190236094c143946d0a1240a425682b5228e41da1a1c00b07620f8c0d48939056a326463a935b188d0bbea369030858f002c15c829105b605cc1d8935310ae1cd43288e81231a1e44395825103520fd44e28191058e047c1a18c75188e0f547938fd51a3a240c1b8893303d60bba1a1ccc318ea311c29283d50cbe0c8606a810685b7002c445935305b633741d8843d11620ad404a813f042e26848b181b307e61af415a8c9918ea07848ae42db9116337400582db26a50bae1ea8f2685b70ec421e82b90e6a025409f821705d60b6c1fe82f1993231d40f0915e85b70ec439a82b9087a0bac1ec836305b50bae10b82b5185a31d466183a51a261d1c1ea80a70a4a23d447d88f9125223844608935021208040fa820d04e60c843bd42db92fa10f410b8095027e1cd442b8c2d1986333405390c304a2093443482c704671e443a54217966a30b20bec3fd0205002e449800a82a344448e1886880174dc404a8c8702fa002c654408ba8e2010400c81408017221415a82db07b6002c62f83b302e602541d1808b10ae1944740918d0f221c6c0e389a102a202840c8811f136e0bc41cc89370426248c1194151812a26840e383a3046a248449a91368117221466f400b98be0ecc1b181a9110a0b6c1ed8173056a02541d181c719be215c3288e81231a10f497a87910f621c6c04582c705a2002c05080a90322047c0a082ef002a24c449b92d9124608cc1ba8c471986197c0cb81470685002e0e383a3062a214411a891d1242249448f92d9126a253446189bd05de0bac5368a7114e6311c666816f07ae197c7348197024604a48f680d1019a051c10b88bb00160d0c9e68cc302a214949f2853b09a2083420a87810ef5022e97a822107323aa404593bd003a009c174c7f302c50b6e1d982b5012a0afc0d483e31272113c740918d22221c6c16d8d411a9a4d6c69142db9a5a24e442883a3038e3c648f6821518e905f69b882f702fa221416d8cdf03760ad442883db076a10f43f88cf11a9a359c0b683a505920d341e8812712361d2c47a88fb11f21e4402c88e1118224d4434886b04260ba438d864d065a35946c6852501960424102828f0e861dea3f8cc2d0746071c1da843d07b60ad404a80a519f61c6c11a8921124a24d496981831ba218a4164834d10d61e4417542db85b606ec15a88ee86870ed41b187f1068533ee1da885710f2480443480c50c2644443d887a525ea438c3ad872521ca2d9c81448ef876a10f462f81c7185a33340528e5511f6248c11a871b0e4a21e466142db910a0b6c70043218e360ddc88a42db86c6040a0bed371057e0ad404a888502fa0b6c6bb8d4919f6370c1da88b10e8e0f5447783211b3905f60be81b291630ed41f1c3d91e9105f615a82bf110a05f442883e3127222c46848d591afe37240b683a50e8e085447348b1812a0f741da83ff087a268409f88b123863404435864d065a031486090d505ce43e2680c791107e35b40e3914d238e2cd43af8cf5074634026b6ccf11a9a359c68dc2c90e9534060e382151e3245344738b351a0122c643c8869065a031441f90f70ed243d21f1c3e303760ed47a4417d90a2025468d8d6d1c02365c0b683a5042a1d1c1ea817d11ce22c41b18ddaa73f0ed421e5391819604c29bfc325032d4df60b988cea6f30574a3a53558fca150c2db53518c9610e299dc6ef26f93a5e10a83a3116504c633481311d2d34b61bb82c91a5a445c6bd5325842a445a36ec3bf0db94c3e1a58f0ca61b4bd41df8ba493cf2ea44f392f7877e0e62977c6cb0e6d1d2e1d2874b12354ba6a118ec4a3f7008400d80ec96670fac42c817525ea2ccc9824e798fd639e28c1c5ab1f2544ee1d883df10b205d497a920116671cac5995129879a44a289bc2eb059232623c6c78d0a8a0b52047c60b011d0b4e42d82d30731279e355802705a91e1e3c389e697030a8c5c051178546347288ac86921af1e441774d13874a246c68950058cb64c927f3c8e312353e6e1df873491ef23dc48d4f9389fe035a7a5c3dd06d60ffa7a4c36307fd10f6324843c8e97049c3a54f37807e030275dc6930ead39e62f193ee9c7b138c191c64d064505f6052816d02f9377646488688fe31fc416c4dc58f0620126ccc71b24010486324886a821f04840874d8d812a352467883a5065a35944ec8525259d34e61da886a86471cbc3d8883085b3193443c886b0e521cbc191417d85b205f268ec3d322291e063a288750f021a425d1c6e90d5d08463d9883082fb02941d4816d258205f4300821085b7369c4498dc484230b8416d821104610b661d182d8966b049c6664ae3a31e3e9c73c42f585920bd473c49e78c921f2a49ccddd1af60f446cc4321842a02941d4816d046e0c8449285fd25a64b02477c71b0e4a21e46db47a7929e39621e1c3e51fcd0276142809c844f089c02c42d991ea23ec02c892306ee0b6411841258242049445d439b8d8a077213cc7a711dd040e0d98cdf02064d4c904935484eb09e41ba8274859b321c1ad8cdc8207040c04a82cd073606dc1e18f4b26a10e6e081809507620fec49c810307f60ec404a839b19f63404678834d054e071c8de911123863e4a1cdc1030762)) (q (ReplayFast.packedGroup 6 0x6fc66a4d118ca22072684d03105fa3e3472d8d0183f23d1a5f6cbed1f79143e30c86230a1d09f613e809699f70ee47674cf588e64a8a678c1751d81337e31889b897db4aec103820b1f5127b65f689ec99bb012c2194c9999324aa422d92b699ab070412b4cc399324244654c459213532662338473253d31d6365873e98bf1c6c01549b78dd226da623ccd10b8a3362616d02120d603fc84049b78c1626da5f6d34317da07cc104905897db4d0c83181ef21092fa61dc8f45061a0c2c0df8f8a97cb1a6c354873e801f003c00680ec8ad715ac8954b358d9210b2590c6c91e112c461c2837b062129b653685cd0ba6332a57ec0430af10bf617e8ed682932164165814895c72b8c5888afd03da08148204b1195c608340fb904095fb41140fc91ac95c72b8c57e81e90402410257ed22b03d64212571d1d7236e07d48274ac18f061b343e24a6d99ae171466749ed93da485490e820d20ad27b64f6907503ee41aa4f6c1f903ea492a4f3c4510d3e1522023c6c50d824ea412c8257008e44ca498c6c526710a6e40c829b1a7a0a9c5f64819926220624dbc60f0a1d26961e69150934318bc316862b1c4924e665285d3195524de30e851892670c343c193c71f1d206640c82a517c924c614f82ab189d24ae32a85969243005c77f429b85362fa2477c60d0f1d22ee48d94230bdd09ae1e9816f04d521ee35586990f95202e324866f269620c498287ab06f61d3c98e42118c9208423f8c0ab0e4a40ac74947a3980619bc3d1872926951e8e16c8e3d06f621b23c0c0ab0e4a2b8a35ec2930d790bc60ba82f1034d1d46363873a8d7b085413943d18c26366401543a7a6ee1b949db43278f2e1d2a135d2d9127601640ca826b064d0c4e3a3865f02de0b241e8885105323a5c10a89ed120624ac43b937f04e509360818bd882fb071c6d34103849a06e4005c095001621641ef806d02e60ecc97a824d262219bc15a935910da1d243e8878102060ffc1a4836b051a20e418986bd02fa467c8ca84e30ed2468436581ed2301040e1fe800b07be216403683b302e64bd4337886d26b21d243a785d5267e1e04005806d13420ecc1ef9311057e19bc4369359049a216414683130d7a1f443a891970206269488d410382e6091c27f8103074e469486883990eda03f411f91a68f03002c337885900da0ecc1ef817325ea21b49ac87490e9e1e042eac1730ba91e06005866f23524cfa3a8cd771a4e35ec1ba8d8e8d7b3d9c64c45d58ca2409a19ec3df21b90cee36787c6865712d429784e885ef01ac66a808485e3039c1cc42cd848e431a126c00b00da06a49a7815187d605cc42c83c11a2104ce1f59209051a059a081c50502e60634126862702360e9a073c33d02a103864b181dd0d9621a2036c1bb036604cc070800b2276192408183df076203246c383ff012a0ad4036832b1e96162c19d85f506e63e4c073850b059a12bc8a385d520e50b3604682cd010501b6005885901c20ec41ef817525ea361c099809500da1cd43f1937b15a104ce99f810300160f7c07083b107fe02541b1828d0366361c41d883900da002c3398d8707be0ec44be885926220ad409981a702a20e6412093eb0d7a3912099c00b0192039c27f850b09e612bc8a3813280db040c07083b100160f7c1ff81b31b0e20e441d828d06c6002c06482b5206201b4344808d25e2020c1b982cd808a0bda081c1bb07fa040a123c01f003203b210bd2ed1df6189a081c2f101c2002c10b8247049606ec04a83df02064804434860b0c921b3c405886c842f06cc17881bb00160254070810322761924195813f059a1bdc10b8c868def457c8b581ed229d0bde28584ff094d0bc60dd83fd01c20ec400583df012a216408182f70e6a0bc4125823b03ba480443480110c261e9416a839885e3002c1ef90dd01c20ec400583df02061cd415c82f105ee025442c87d10fc61bdc4ee92f50ea21e04568475180160a3404a817d15a11bde00587e301c20ec40818735012a0bc417b82b91f361d4437b878196220d34590475180161f8c3e880e107620f7c08187351f360a3404a817d0ded1cd639887b110d11bde1d883df10b21bdc56881c125ea021c12e417d95822c4457e8b2117220f4c0be46f788923cdc0118ad085ef0f0c00542f187fa002c90480e105720ec404a8103087a268409f82f7042e0bc235ed0b719310cb688891c31061038607081ba86570f7c1da887b0d821afc4344285879e0d340bec2c90655038607081b282a3045c1d340e182fa0ed40ba800b10b20f7c97a8edf018a0cb46c38095056a0544070828507fe3d2c86a8835087a43e409f8c8705ce4302142c00b26220afa070c0c91b0e05d41ef86bd07fe0a1407046bd8ce603246c382bf05064fd419e81a6874f1e2c16a437585920f3c195417da7b205f47008d091ab202541ba8da682fb002c0d980c90eaa05f2142c859066a0cec1cc828506e505f604a810306920fe400581b30192361c3e8817d12fa0f7c0708c87056a337c42783a705921af41e681e122a23d0c49e88e31d2e1e8c67846bd99ea0dd46a040e190b20cd419d80e0889f19242bd4415877a3ce21bac2b5038e0dd2005c00b19c10dd63918750801702546438893001632a21a1c1911e52095216dc1ed21490b1e1e890048017222c66e82db02e6002c1d88885012a) (q (ReplayFast.packedGroup 6 0x1d6c948929b09f64a220e4cecb1e8905f60e4817d001632b20e4c17d031e1b0c35f8839106e0acc0e482bd083e16bc1a88d4f0fda224c6b945afa486492492685af0eb6115c92784fb2489107e15e82b302fa063c36186bf0d8a20e44198837180e0964347841f2532490c924896108ae491220fc6bf057a20cc3628839180e05f420f468f8566107c2d7d24d0eda491a15ec1c902fa063c36186bf0d8a20e4419883718c60af469188a90b5e3414294851d18223bfc7938e250d1e00c2682cfbd24ee11c4840468f8eda350c7de45af86ae0d443478eff1e4e341444985af0fda1fac6e78dd50a3a171c7de4d059b7a3fc46e9468f9b863fc46ed441f86ae0d446cf88930fda16ba15ec83710721b1435f86c30016063c0be81c918c6348c449841f057a0d446a485ae883f224c20f93110585107e2d7841f00fe305a2d7c35706a2371c7f88dde883f13ec80d42bd857a107c93c845b2105107e7a49022857b4a0c93a847120fd09de0818c1083930acc0c7800b0d861afc3628837044a0af434782c5031e1b0c35f86b1107220cc41b880f039249340f4921e839307240e38725045e107c682876d24d609dc92b441fa5320804836907904ef107c2d782769a0b354420f8d0512ba49bc9cb82769aa3490c0f492169a0b115c20f895d272e09dc931896121f11a3e1598d51058a47248df875b0eda115c8e5800309f6470215ec2250566002c36186c5106620dc15e8d050d1e354616291c49a0b0b148df468f856615446a891cc857b20dc41988390d86002c0c782b31a0a07a410086c5057a0c3c112868f058a486a6a4c7ed19391a3e6a88d490082485c22b85510d1e498a6a4d06d0aa241e2682cd051a92354611282c49a9349442a892429a874a442a892769a0b089468242bd906e20cc41c86c50d86352411282b302fa063c00582bd1126371c3f58dc10b8e34161629248857b0d446cf87ed1126371a0bec18f00161b0c35f86c5107220cc41b918d1a62084439a83231062190c0be82b3057a34144548d431a930d5c6d84d439b6e104c39282c524b9341668288a91b7134161ab81c723b21c944548e22857b0af44548d66857b0af44548d64857b0acc15e83571152352215ec41324f2490c2e88893057a4c446b7417d82fa350c6aa8d591aa6174420992ad24f20b8c8f0417d855205f46d28de91a0a340e0e387f082fb0aa40be87251b4637b40e385d1238a224415e93111be505f60be84131b4637b40e385d1240905f695591e50ba205f20c7c00b0d7e1b1437e8833200a35746f2918d1a62084439a88690646340c6d08de31aa2378409381c701561c948ad818f21c5357641b883310721bf436286bf0d8640146d788a906ae32ec10887351062190c7088d5d1b63071c8154daf915241046d8939d1b5d41066988cbaa057476c8e7855123a936ce7108d311b65401600586fd113e32827f8c2cb1fe13d9e7b391e5040242527ead27f10c249f279ccf3925253e3e83e8551211523de47b83ee80173e3c41986bf00163bec5ee4f8f906e20cc41c86fd0d8a1afc0058fd500fe3e3c80293a4a037421c3ad90889f1f1bf441988390d8a1afc361800b011a3f54294807f1f1e406c840908720461d6c27d90889f1f41440018f8f0eb613ec829501b8dfa20cc41c86c50d7e1b0c005808d1faa07a4294807f20be00c480d875b09f6419a813c1e920bd408e83e845720fd406e82e845720b54016046904d03d241827eacefb19753ef600190a304024a2a7c7d04708ae41227b3c861212e479c100927e9e9311c4232927504024772793c63f0af6185630a86849a471bf40464c01875e348c1ff40319e8a00c410081f5237100c68ec81eb2459002e01888370015149e430908b20aa07a4834400b94ca22740058bd880633c9c36186fd106600c429387211961149e046872117a614a403f88610eb642cc84b90a708ae13ec85040938a4e14ac6004031906620e436286fd0d7e1b0c793880f006202347a2403180624794907889d08e200cc0494031840200c493e929708e222740494f45a0a2421c0f49064812715440494f278d7e1b1437e8839106620dc793808d1e873ce47a182011e313d0e43092069e73218494a4f278d7e1b1441c8837240a4a4c0f4923c9e4b481410092929e3342ac43090ac9e1305fc4c78678917322e44d44eff8c824ffc3424efb876a21a276fc64503213b5e31f85df25b9202e25a867302ea215c40580c91b0e1cbc394874f042d38f61088d870e5238f2767c5e703653b061d281809a5b34b4239846724a93aa631d93568e6b0efc39a4e45879e3c92700c39300561c6c1c0825a91cf0f34473406581e601926e8c669247d272e1d489ca9b9332842e88ca491e707fc0f3923885a705dc16941398b52353206ec7bb060e04e406e88f30b01369e848846b215126661858999061136761d481829b33172c2e88b769b2f41c40f5921899bb1b0c66e4d8f9b1e48940f8907c9b1f081c9a04d8da0da485c0fa92429aff18642884d7b8ade0c32074c0d501d103e618280f501e203e48114d778cd216e26b6c10101fe406a49bc615126d353603a84509a83005c00680be9643139c5904d3d840a07ac91c4d2da4b6116c9304ca99932424465490a89a4f41d4836845920dd348e1c2837b06153476a1e85189a27079c0fe905e99ab) (ReplayFast.packedGroup 6 0x10ee0048fc91ff2403480c80330d7223f44b2930327e600ec80b8f291de9063e0c78d51083a127c362885d10b618440df86fb0d5e175c01180150736037421d885710b22dcc5e08b8d0e423f1c7fb85530aa23bc479490108877215c299888511222ea220ec00910b2215c65e81e5910a32ea02ac1e50d8a01541988d510a5e396c3628009072a0e2c42b8859134639ec72b828904ce362c4428d8880ab079402a8e7683cb1b1421b86230c32128c4d18afd0a31015636284370c32184430f8e630d72015473f81e50e0e1c0424f86e70af639bc2db8e8306fb1544409858d1c59079673f8e630d8a217442d861110ae187c0df81e51d061b9c41b86af0af639bc9f88551170d079673f8e630d8a00243bf81e51c960134873839b05ae1f4442c884927e2127c6d989a310ea39ea0f2c80f1cfe120c2ac895d272e4fc43cd40559cc61b14004885b10ae3ca45f18e4b264e39bc3e2880f10663a0c2c689d48013114c20e80550d8a07944d180091cf60cc43ad8e768663217442b87368013114c0f285890012015436289a310ba215c22d8fc90e6e1d6c7e34009883a114c0f28589001201546828e671f6e11b47e78d23118e0cc20c7c6230c22063a0f2c05508a6188c30881e5119a0df40c7cd51031e13c21bec055083a002422981e5119a341413786830876210c2fd426f8c4618441be41e58c46184413781e506fb13ac25b84e883cb1074004826f1a0a079402a804d07360e448738f291efe1b140ed83830d060df41248fd903750df620e800904de079402a804d21ce188c30884f106fa10ee691843b09be396c0f78e5e89bf116c0f88f7c8877399c198c1f51f4109be0f2805521ce3ca4229896102a61b9c424870683cb0154229870700aa107400486110c3e01dc10791b31a0901de1c186110722187c3dd857f10860c3202ac077083a0024229838307221f7c7398fd7221e083c2c488cd08ca11841988d431fca01542b78571061a07563418eb480ef002420e81e508a6162403b81d504de399c23186831cdd09be233847b0d063f4a0f2cd491cce116473141d58012107403b845307060e440f28e6708c6116473781d51cc50796004841d00ee114c1c1839108e6119c23d8fb71fa60756887820f119a0154198856f0ae206ec1fe830c80ef4e2473584671f9d016e02f858880ab042c887400988a600249ee805a8013015407784530df23f0c10785891ec20724040805f2002002435b8077200d07260778f6103e23e3202fc6230c2202040e484ee80131be407780551f863d8422988cd0b12083c004807700be401a03bc3030059017e30f879112260c04016c1f51f51002637c80ef00aa3f0c368845309be3aac01689610dda400c03b90010e1a06fc7b081bd0c32102c308885d0c460e5c99d9009119a152c369820f05ae30442b78eed200e1dfc02f87a1138e273c45688bd0011017e408900880b7015473189610dda39ec0778e7300b61d84735405b80aa398c22989610dda39ec88786d101de39cc1ca838300ee137c6a9825a80ab06fc42d885d0816015435786ed00b611cc22993dd1cae39ec6a9805e8273395c02fc1f31cb5015602d846b08de11cc229805527ba39aa02ac6cf0d961ad4200838b072213f402f805500ea01bc7278e571cde39dc73f8e470db213ec73d870d04de04e47418d6f067e353a09cc1bd0efe0c9434881258876079202fc69309fa1b3c36586b50802104431183830c22187c22884fb1052010c026804903aa39bc73b8e7f1c8e39ec72585830322390c27881390b4e1b543868559099602447278e831a1a36d45ad805f0efe0494348482989f61b2c0448e77090f1d6473d405b81de016c739845327b903be0df86c51745016e238846d08a63f947f98da300b603bc7858d6f20123d841928395071613ec27e9003051e3b241378c6881df35bc1c58391068d016e6b790090676401c3bf86bb0802104403a84870b52412c36984fd1ec2400c76481bd00b609bc4e9831503ca243c488945727ae1c3480084b71d5603bc41449d38c22187c996858313a5368e7d48da183ea3d826a7c85b10b21bbc6a7412f807204ba6bdc8cd0ae235ea6cfc679012935ce0268f2a9adf216c42c883b0dde169c401410b80a20e541c1810a8677216c42b830310820cea085c10b1b76096a6b3cb5516b322145ac4ba390ba216c2058ba29acb012412493ac9abb07dc7b24d599af623326aac4cb26e9354642e88571aa1354e42e88570eb239dc6a8c24b2651353e2d3880c9a93119c2398fb69a873fcc2338e6e9a47395c7aa845b1ea134166828e6f1fa6116c7df4d059a0a398c2328fb69a0b115c2388e6698231b447464c079f4201a47a649b39eb201a47e7496190ba216c0df84090da21aba3efcfd71f86116c73946e38d6a1acc7e546df919a14d480a468f92f623fc74945b18b1a1b7c3ef426b87960e7416483ef04d6253a2d7c3bb0c86462a293c3df10d913d625a8ed0883f00cc35c89b2857b1fcc0b041c98492443a0c7c2491e6905f637193988017063c36186bf0d8a20e4419883702fa002c6918f67039211c42938f4483933d0c7928f18801705f444f883310721b1435f86c302fa20dc79c818f1faa11c40e4845708d2002c44e8885057a00ac94b92871f5a4a3c2a8890d0fd616b42d884f51bf24fb470142bd90c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc003850e86fb10dc3118d7e81bb001c7dd826f01ba3df41a2876b1f8d0d1642e88570d96092c39f40dd83e63d4202ac6e50a1d00ee01c8d54805b51b47574007805a170c02a8437000e12b401d8fc31ce60374794932711da3bb206ec05500763f0c0038e73005a170c21b84ad0012184442b861f0af6401c2a88e151ec207c47c68d5110c2400201dc0070076398c0fc8f50807700ec01685c3000e216c42b812501ba1b3c794818f86064c9c3e640dd80aa00b400385c3086e12b400486110c3e15ec06e871b1aa2063c20e833983e6395a0c7c85710b2082c7cc85511c2a221470b40dd805a1b5c00380dd2022124473b40dd805a170c30f86110af601540038437095a037400488570aa2218470a41259cbe018e0fc8f4c8077001c019c20d0875001e01685c300aa002402180330d9e3ca426f93490076018c0038ee303ee3b72031c00900aa00b402180331e521b3c2e184df2692063c01d400780120154016804300663ca436785c309be258c16b803b0d2a255c9b9895d26161f6c00388168077203c7e18eed0aa623c4785858f115e1a1c4ea40018b1a000440f4033805a170c02a86110c3e15ec0198fc3200e00ec45a8f0a807715442e184370c32187c0a3858f0b72332a019c02d0b86187c308857b0086002436b86e300c63f2c019833911e23c3a019c00912ca4c0c01d8ef7068a00ca031c6d7005a170c30f86110af610dc0048619104e018c09281470b1e0ce42dc896926420df420f877510ae21647be85511c623214717441f80121b5c016833912d24c842c785c30c3e18442bd8d51068a1da47e385d91de10df601680090dae187c21b86190b86051c2dc882710b60e2c42c8391067e2034375837d03ee07cc7d78f790eb235447d6437d9ea215444574125805a170c30f86110af6010c09288f11dfa07dc7814125808600b40048125116a3bf403483451daa4b9434a412591e23c12031c02d0b86187c308857b024a018c2a885551e0a3b946b9818e80c7049430c8437005a170c30f85b7104e18442bd804300aa0df42c6806286fb23c478941258c3210dc01685c30c3e16dc41386d70c2215ec02a80090b1e0ce44b4897f024a154403141259f9a3d443bf83250b61018e4228e2c805b00b40928063083e1284092802d00aa2fb46a8876906f910ee0fb8e56883f1a0c004885710b205f2051c8571f5a20840514419a60219e20beccbd1976221c65b412580aa00b47f98fa91ec207d42c98e7280cf3684739406380c63e92019cfb103ee3db2016c05508320cec01690071eda07e42c98e7e805b1064016803300aa40247e6833b0c22215c42c861f0d06019c77c85830ab2334c66888871999019e1cd86cb0ed202ba019c41910760154004885d10b62164019841f0dae13a440188050b0e16ac18a806700d210ec0be875712da098409240679ea23b7477e848300ce4c62274c00900aa1064019841f0dd613a43af8f6889d31bac20c800900aa00cc20f843b83e61da43af900d1aa23e5220fcfc31dda120c4ab937310fe3d82019c83b00aa002442d885907360c040eb86b10d261b2c40185870b26107c7e18e7320023d84019817d03e225947c6930304924dd42658eaa883f4fdc0fc843a883301547f987690eea3fdc6a88f88868b010c1808689028109de7d48f8d03de3d820c7cf5103ee3e7a031c1f71eb900b602a80631f863fcc0c79001068a3e347b08419094239cc13b8861200e0cec016427790ae21646738891111609dc2f88ce288334004004885710b2106471088910d06386a20cc0090c46184442c88850e461c846af8e0d049213c21a2c0551f86063c3b79000831f002442e8857096e1b2c6a887371d5612fc01c834526ea063c7b0434580121aec803833b1f52206c3458f0b08322fb20c7cd511f1a00244ab9373068a07c478584191ce5018e0c780630ed240346a8812f8eea3e52031c77509fe018c4b29303025e13a40fc8769083a107c7c8412f8012217442b84b70d96354439b84bf0eea3a6c0978f7c80c700241a2881700ba018c7638e4708323aca274c00910ba215c2748f7d1d7a018c40b896526061da47c884b70d961cdc74d84bf025d13a66a8843b8ed23d9220fcd510b263fda20ece771aa2396a20cc04309424dba0c7c75f031d0e6e02688d686fb3eb41068e76831f01540c78d510eb640020c7c7651f19037673f81f91ed9015620e849f00aa1b140c7843b01ba137c1be86d5083a127c0c7843b00aa037436284df06fa00242c688fd12ca25a49819321040e0e6c4098e8f282e3e7c8738ee48737015421d841d093e1f440c780dd0d8a137c1be820711fa259498180091f963ec41cd90e70aa63bda1cdc033083e106427484bf06610df630f86110af6186421b87d10b6e3df47c4837d1f31037630c84370c3e1f442db86c510ba216c30881bf0df61abc2eb8023002a0e6c06e86911efa3e242c68b770aa615447708f291f311a4630c84370c3e1f442db86910b1a1b560f88f5c8d230ad450d443b831e01543488079087620e469b820703e23d32348c18f00aa1b149c6843b9f3a07c47b8418f883a127c3628d51031e1c0437384df087613a630f86110af6186421b85b720223f1c7fb837d015d10ee20e849f0d8a01546a893770e021b9c3ad843a8923124474744df90b6215c79493270f89) (ReplayFast.packedGroup 6 0x16c24d81f91cd500b600380510c46186428d802d0072126c0b48088807300e401d876d000e036c030808101b901867b281f71f5900e6030802d000e1b44308861f269200e2030c51b000e1b4401685bf0a1e146c003901500be1b440169381007601847c481f31eb9018600386d112c21bac28d901500be00ec030807701620e6c06d80dc80c3001c368802d0b7e2584375851b202a017c01d820f05ae002403093490eee037203bc0070da200b49c0851b202a017c01d86f310b6215c2aa807726924d9a06ecf7903ee3d1a06dc1f304123d32058cee103e63b7203bcf9903e63db2030c0610eee3e62030c6b3104e1ddc7c08f471f3a01a43bf941327461e8201dc02d0eda001c4b086d10c32184430f803b00c2127424d90011fae3fcc25b80811d563e3407f807726920e6c803857f1dda155405886eb201216dc2c68c0c81633e343b3900280ef00b40038061093a1db4800808104ed018628d8007005a00ec02886230c321a34044405580ee1c1a01dc007090a4f72016c76d000e0154058802d007603bc0e48081200100ee0038fdb01020c047c0402d8162001c02a876d005a3f6c0408330805b018428d8007005a016c02f848100764052016c0070de600b4058c00700aa1db473b8e670102036a030c05500c202c473380db81de01ba058c06100aa02c40e48f81040e3e82058c25b00c301543b6800701023f6c7d680ef1aba400202ac76d000e01540408e7700c23eb40fa8f6480c31db400380810a36017c80a805b0076126403040558eda001c4b080b100aa036c7c88f8d096e1b9474d86db1f29036e00389610162015406d86e50921036e3b681f11eca3da425b86db1d29015621b851b00aa39ca016c02d041d02c63798007041e00b409c406f9cb60ce4739406592c203bc02a403b800e1b4402886110c3e036a01cc39b0afd00b603c8395072e0e2c5f6820b1a11001e003876d0075001e00380ef005a00ec28d826f00720d14030c1d7200100e601c800701de00b46808f8c8073001c077802d0076146c137820b08764002003c007007600e43b68fda807300ec28d826f087500b6003802d01de00e2016c007005a00e67338043010600ec28d86230c321a32016c03b0a3609bc058812b005a39dc1a28138805b01bc0c7812f005a063c13380dd025e3fdc0df885b10ba102c80686ed0d5e1b3c80885510076002442c80390eae142c1308ecd1eca0184032412f881600ec28d826f10ba216c0df86cb068a1abc376812e84cf102c42e885b037e3f1c7e486cb0dda1aba0c7c76100750376037804301b904ae058840b0076146c137885d072a216c1c581bf20023f0c25b86cb068a3aac3578f8d098e3d8437690030512099c63740b18162010c09540dd891e0222058c03b0ed639ca01dc00700760df406e818f01623f5a0c7c6c501de399c25189a306763f7206ec37d0076063c003800910ba216c30888570c3e06fc20e8fb71fae100435c86c509be439c06e8ee70b063f7c241855912ae16c420f86ae8b631b4c37286e71fba3f847aa870d0efe06f445644df800e3e8400384de8b1f3e8426fc1f51ea9107601d818f01de0df420e875b200512460f88f60883b13ec01d437d80761da40c740dd90b6215c3678f2901b90cee02187430c4618642bc851884b71bcc5f6418f800e063c7ed825b1fae35447c081f31ea90cc61058f8084b735447c086cb04b6399c180c1f11ea9096e7c084a313461d947ee418f81de063c8008d511f1a3d840f880b1816239ca0c7c18f1aa202c473b81d783f23d920c7c18f1e8e07e4058841c831f07cc1058e570163122c9ee403b800e09bc7e780ef1fca00ec0588fe8807700ec7d180071f9e03bc2c78fe480773d640038fcf031e3fb401d8fbb03ae074c0778fe503f204ac73541d781de3f9436c81bd0d6a1004205800910ba188c42d83970c3218440df933b07361abc7f78ee90dda1dfc24192d51fd5063e0038fcf01de3f9442d88570d9e3ca42c880dd8676063a01dc0071f9e03bc7f2826f0076217442b8c7480771da47f44007800e09bc198837d1fca00ec7518091086e188c30c84de8077001c13780dd06620df47f28491016200ec7f4825b03ae0c042c8cfa30b1f07dc7ac425b89963fb430888570c3e3ba42c185591ac21c8c71240b1868a024201dc331000e0df47f2803b1d460924048cf8503e63d6201dc331000e3fa411280dd06fa3f9435a8009072a0e0c30c838b014200e4265803b04b6256c46a8f5903f207dc7358fa3008616447618091016205ec47881a727cd12467ac81f903ee1242274c20d1cd5124673593491f450df600384370a1e0cc400386c5086e217442d81bf0dca1abc00a837c883f21845c3437d90ba216c37285d70c46186442c87570a220a0c7ac8f8503e2020c7354331800e09bc21b885d0c46216c30c8859037e107c1be86c50dca175c357801506621d5c28882830eda3e447b281f1010639da1bec0dd000e09bc21d84e920020df43b88f8c86fb10ec80086b900123d841be8d6509223aaa274c00704de10ec21b86230c321dac7b281f91cee164428844df809209249d68510892350d401d443b90ba215c97740dd800e09bc42e885701ba3f0c362843b0e6e3f1a21dc0dd1f86001c7dd843710ba188c30c88590eba1dc47e48f7d0dca1d5c1418510883f)) (q (ReplayFast.packedGroup 6 0x1bcc14889ad11821dea03bc051143e05b40938559140e19e43da89a71ff6251a036c65100a201dc0368a1e80ef18a433c8409002a19340118651018243fc753816d0c52269c4d4894711c613048848865221615640bf405180a214cc20584090952007400a808280a30144509869903aa1a8437f8027002a29945a682090d02098442b80770b5e028c5a78b0702e64e9c54e8143014e049c7434261969a1a9c34c8b550e6e1c8402b805b16b108260288a1314ca2d3429286630d4e1a6400a80230d0a190c3228b550e6e2a74060820884b7007400a93a7006d082e32191de84131c840539102840f05cc322805a83af0ae497941d5881610240ea8533094d07560288a568393225c4428bba831f29ec44b8a8082d307fc0f3923a82730f6c9c3405180a2114c00e80150111014622986a10d32102c20480510e060492097c891150d04b63da8142825722a409741259932119423d84712541042e335862681ff115c231909280ef1ecc09c405188a61a8434c840b08120144085406380c64cac5d44063912222745e0405180c604b4028840b08a61a8434c845708de427437f883300ee1ecc092812a80ef102c03186a108a604b422b846f213a1a6437f883300a201dc07f8891113a2f040778b9a81ff102c2078b91175216dc442866b175d01de2e58a7280c704b402886a70d32102c03b858701fe115c2e5812b00c604e45b3873717521c8484f41398812103c227412f91222d22085ccc30e0642a203bc07701ff10242058cc32152114c34c86a10e0501de09680510d4e1a642058409081e115c03b812b00c615ec32487370216427a03bc6990d42114c205812d08ae11bc84e86ff214201443538409081e03fc031857b0c16192403b8737213e21845d48891178103fe205812d08ae1a64350845308de427437f855100a203fc5be412d8812102c22986a10d32423484884630e06424a095cd991722171c5be41258816103c17f410b96c61c845cd40ff8cd201dc4488b8c81df19bc03b40518812102c68280ef00a203fc22b84651cc2028a07fc0ef00a210242058d0501fe399405140ff81de0144204840b1a0a3ed405140ef8812102c68280ef01fe028e206840f014503fe205840901fe424484d8455214503fe205840901fe1184236929e81ff102c20492a308b64ac2077c40b08123ed473640dd8c824b8206dc6630259028e340867d0c4d0146028840b0812028a058c4732679028e051908d08ba423a051c46908ae4262028c47100a10246032934c80ef102c207843e80cb029c89240638c8e0c1a030c11f25bd017e4bb84cc80b7216433292ec80ab363c6c640518816102423b8465253900ee349869d0e7500e66968d26806707fc0168203248d00b694681fb24cd00263878ebb0e6d001e3218d388003001c016800100763e8c004854b202a017c7c2803304123f92004c001005a00ec7d180391fc6001c4b0800900a23f9407786e71f9e26cc40f8fee80a300b40008591007700e40168001000e083c36886110c3e0c0c1cd857f202a017c01980911fc900ce0008065000d0006003820f0da2216c42b803b1e520c0c0288001101e1f14019805500b500ce003803b00020144107830300c50006058800100660182033c7ef0b6d000600380a300c2001c0008067119900060308007041e00ec3dd800100cf125403340018002002442b885900ed01860288007041e00ec1818961001202c472f80611f5203bc37384950b1e3ecc60388cd0a9622aa058c0070147125c04640618076001c1078303024900060288007041e00ec1818f2912c2002436f854b0a62162424b849508fe10ec05180011f5a3ea472f8fa100ba22ac0308fb28003152c16b8067041a392c7338e7700023a0c37584868147001c107803b06060144298858900c7125424b882f00c5016e417882b1f510146003820f00763ca401c805b0146014429a84dd1fee01543b48ff2814700ec003820f00b61eec01c83031f4a258400480a300a300ec01c8007041e0c0c7d280510b11028e42b8859084201dc40d882d1ffa1b9c7f940779c32387c4438e1c80b700e4003820f00760c0c7d288cd00a3125c24a8e6f041a3fca01dc007007200ec368839b0c22187c2bf805125f100ee003803b00a21b4497c403b800e00ec24b849500b6018e72f80631f51018637587591f5d016e003803b092a125c01980668077001c01c8009006a023402d803b00c2001c01a808d041a4fda030c08d00763ec442680a280b7001c01a808d0a9600e44b086d3001203bc37286e700b6397c7d08fad1f4a3ebc7d98f4d08061c3447e81bd12ca3ec435b877f28ad016e1c8838b0dce0d0402d86190c3e16dc72b8e831cce39bc18d858d1b95016e373858f03ea01747ae881f1ee100ee0338fa88073001c1078383072200e401d84931af500ee02d802d00763f9202dc039000e083c1c183910932054c6ac403b805a016c01d8fec80b700e40168fa3000e4fa4274403b8de600e4003820f0da20e0c1c88791061a15c480a938100be2fb201cc02d000e443c01c810b00763f9424c9344807700b4003910f0072042c0484039800e020402d803b0072124c030808d27ed0186003805b007602040eb805b0ed200ea02dc0070932231c02d403b800e083c1cb838b221e1f9c01681d51fc900e6003802d1eb2) (ReplayFast.packedGroup 6 0x5c00680c08d6f052c1a787d7079e26c22e4c5c925991ad6427863512891ace0a2886c8d631f442cd46af8ff61fd421d46ab8cc616f42dd84fb0c1a1a12353c65901d11a8605287ff25891a762208d768d331fac3d285f30d19157e2e2853b0cf2276c2af4695896a3a7a348c6650a4d1a36335886e8d1719448c68e810b221d42343c6430ce314cca3b427784ee0602311c3bb10d5186622085108bff1994321886d028a4c7217fc637024e0bfa2f9c74f0e9210ea2ecc6e70f1610ea18ec92f04e90c6618e831924450c6e8d1831b2329175e009801b0105172e0818a1c8b7f19bc3de45b190d6182c309886d25ea1242127c24f076a0b122cac9eb279516461df86dd0e6a4c14395843a828b1bac982870f0289163e3f68e748b1b1c3c376843a8af70e4442b838300020c243e645598cc2141a2a7c8090292200a2a6c04b164210d4366881c802b005471e4513802a202a287c01517d1143600a8f8a89d300543d142d9802a0b62271c01522a5137e00a902882ab00540aa44cb802a4842263c0150a25130e00a8ad08983005489a4497802a4daa071c01501c5125600a8f6e81bf005406f4337802a0cda249c0151d41124600a84e2891300547524487802a39f2242c01525c5120e00a92c888c700548bf4459802a4e82227c0150f5510fe00a85fe828b00540a2443b802a1aba014c01500510c1e1d78306884319ac3f5886e85cf15c4a1d42e380020b8c7908f4105ca3b62171d38505c60b9c7714229800208a478e8e9b045e3e4202ec05d08ca47a220bc00103fe07cc78b440f83fe079c7b0440d85ce3a2a114c0010452103479f4229845608a4757440d845a3a42205c1e703fa395a204c0011e8e3c740f58e5a872f14f42ef857a86f3215c19cc3d107310c0e1c6837f0611097e38386e700161c0a12dc73d0d9213aa03bc1c7046901b600a8489006d016e00893d080a326144ba4015802a01dc03680510cfe19ec2ca805a80db01b403b42078cca21ba0fdc3e5263907563399358825f0f6c15c870880ef01dc097402793ca009c0fd81ff03ce48aa013c02703d24e3a0e4c16f10a20f5c1bc418f9f720e62099c39504b5036e22f8479211901de00a807701b504ae0018d131b2d03761fe8ae280ef1a0c028406383fa079c0ff9062807b46b48de81f12089009e90a81ed2495008e87581ed2201005601e80150cde081c53981d5004e018a00ec6590cf1005601e8133004600f4539802700ee00f41ef813314e6009c337885900c621b40d9817504be17ec2fa85ab1f261a8434c840b003a0054204833880c722744518bb480471a0c011867f060500f603186a10d4e1d5c207840b081a27d409786630c820374288871b050600ac976812b0ef2000420584091f023c747be803d1e8d04ae0008f591d3a3e12031c40f026604ac031818f072e07245e0888b17690e5e00e80150be2021420b8d670a520e5a20bca13142e14741cb418f8d421a644da818f0be2359a12dc00104ad018e031812b8d4e1a8412d866314e61434305812b0ead0ce63808f14825704ac353869907b6480439d821905720a1a12dc6a10d4e1d5c207840d0816144442b828304b64bb432181d5067206ca207c1330d0604be0978a7284bf1034204840f082e15ac12f441f87521e021cdc001072a0e0c15c82568673102c206867101d61442099c13300a201b60368a7282733f140cc4133950e01444488a7281470ae409c40779152228c59e406d8672009e33a840b004e007400a8409084219cc1f5830300ee0fb49ac828d026606a420f939f0c9a3e4c5358a6314ba28c405186550b8a01b41cd8f150be5028e29080a280ef108433986750376075403b4421884222a45284077913a01da21bc3af0675108651b866f0a4e1f441e183df051a29ac52485ef0296241445f881514c64e7c20fc89d150101de4548b42804719bc205801d081a008c03b40938a42024a1cbc40b08120e5c9578459083b119c847439b906e361a1cbc40b08124a7405892b2860705d4181403387d60a32016c03300590df696c85ee868b240433c433b86ca0ffa19cc8a314f50c861e9832086634b6407443079ffe0ffa181c8591b290c0620990c4854b071c15291bc85ff246c13bc9890abd09be1ef828c84cf0f040c841db83b60c3a0bfc3af02fd09863268ebe84bf19242c14209a39a46ec0f8905483ab215c0b9865125d905fe165835f061904b6165835f01df0f6419f40a38a56285a03bd311270501b63248a6300da01dc05389f480ef005432680230ca203043248629004e102487f8077221615648648143117218a402880a280ef01dc20480150c9a008c32880c121fe3a9c0b686490c52014443d8865221213044a389a70147367c33c8a1e80ef102400a864d0046194406090ff0c52014429d854f0a9a432488580771e122e4203bc0150c16102c207825f0b7101b600a864d004619440608649004e1024036807721fe153c2a690c9025a442a03bc53b00a2029c50f8a1b01de05fa036ca5100da029c03b840900a2287c4488a2b07864c445058a0303c248ca03bc0a7015627fc0288a1f0c52132c2618077014605fe4488a2a8147014450f86510c920ed431486130c22182c01380150d560f7c9ac91a90e86282c051814305aa45841cc81e10432280a051c3b50f6a0d9442683ff0cf2))) (q (q (ReplayFast.packedGroup 6 0xc9488c40c787b628f2057c0c714fa00bc1ef8a83110e02bc0868a6e818f1e440578e8100260084017837b10d619340638025273e050c1ed83d907be0f741e28a3902422c5c5948acb16062dbc5558b8907460b240b78215030a02ac09388f51d120162090c0250026050c52088510746048455c8abd15662abc5448185059208549ae4121874621440b7812115422bd458e8b5d042a0bd2090c16f074621440df812115da2c6454a8215030a02ac09388f505be42f2090c16f074621440df82c902422a3c578891b024e02ac47a90bd044e4302090c2c902de0e8c428821500b223d448d8a2c815f1e4401783df015e001c0908ae915ca22345704121815e00bc1ef83d907b60f740908b13176e2b0c591831315fd04863c8800707be0dec090886b0c92223458b8797171104863c88b0f0f2e04845bc40af8f2200bc1ed83d907be0f741e28341057a02bc5f2816b177a2ec458a8ac7164a2c0442882c902de3a5c49e888d0d6e0ba41148b9682d702bc1ef83d907b60f740b58795067d05ae115816f0766213c15e86ad0d4620143c883c5003600945898bb715fe0b2474b890302760ba4114816b1726052c3ec8e45233209948d142298c8e0e2c1c4853d072e198419740af8d5a0f7c1ec86a3100a0fe439180af045222145db43f9977a222c5d843b396461e54582433b8ac61392115cac30f2a2ac2114c795162e1f5458240318bd619c2017c031045600bc42c822902762e7c117c883175508a6017822b0062215c42c8209977a2ec44468ba4827722644438bb6806300c4104802f045621640098021027606bc05f82290e3608bc19d8a271106288219dc85906762c4c19fc883162d0cee0df833b014a15d42068e90867721645528883155508be42b8a7c806300bc42b822b006108b6574888715c108ae0178209021a215c42c822b177a22445d2422b8daa00ba104c02f07060cec10486a30d361c02104c02f011306fc0448f8d1e3a07b47a34089837e105c2078f3a806321645738ae511062ba2017c0130382006c0e18021005e0ed435c8399005600dc38d8879018d00be01781c10036070c1fc822a805f28e4017822d006206fc01383b30e360824044849d094613b4391872516d50226009801b011108b60e0801b038608ae1cc8173006e08260098021017d00be018802f075e0fe4116822b0d361ab43e381bf06820822116c3f9075e04341158ae7113a2b82115c3b30026008411680bf045508b60df822f045a1122115c1bf067e08ac01e81ef21a50cfe0df90e9203e07ac86a402f8382070c0df802f07310af615e8bb1162a1e5c5c142bd867e2c2c3c98b12806300ac01892f48413082415e922103d641e223fd1b503e6480a018c5d707f206fc354869b0e7200c2224d043007a10c60fa91aa867f1e543cc8b7e860307040e183b119aa317c1cc42e9973e2c3c3ca8ba485c70f741da92f4857b07f40f3906884db1aa434d81c1037e112439b825c84c713e468e410d93e2098c44f810c84c70c0453e410d821a0ad45268013003606fc1f983f907fa020c017840925e9043608686e30277004c01281af0275043652086e3035e06b44f8810d057a29141368263054e0ec451c42bd803600940e183d905d203ba136c1bf148a098c1a683b1237a071c51c410d8dc606b40d78a4106021a6c00d80250d5a0fec1fa833f25ea0b8c3e6810d02c603bc1368a4481df070c077410d8bda18fc330853d057a1a14086857c857b179c330801b004a455415e8558821b1a6c009810d08fe303c5f584308dc70c04367ca7d113e2932135c26b1499137631f85ed0d090c0618085f10026006c04284dd0d46179c22885ed0d3610cc0128141037e1a0c5208a530d9e049c5168e8110821b7e41e8ae28d9f1b3c36f917508da45ba36fc45b08c245c2367d03b2072115481e44dd860217b452f430186021ae4939918d0782190c0098025028206ac0d7819114be293451980a10e360f144f882b714ca296456e8a3d11264c4454143019482004c012813b09ba28b452f84dd0db2049c32189f10d36004c5328671086a296452980a70601137632187b30afe185426e86ce8db714d434244dd84221ecc26e85808db3004c01080bf1f361122367c6a90d3610f410883bf0e7509b635d8a4104c70cfc1368a4d04c64bd442c885704d72a0c4448a7c84c709b452683c7145a0e940b682c90d9e009400986bb0276006c36c8a8307d60fa40b08a33147a1b6c52f843d14fa213c36f8a67029617bc13589031166098c8cb46df8cd639e236dc1271176457c8a48a67064a1fac8b646d984da293451682c90d9e1b6451e83e7111229f421e8a5f0e961e448c281b48db309b452683c7145a0e94367888914fa10f452f89f1053e23da136ca2d074a0b24367802500361b641e283dd07b60f7c0b08a831466197c51e89f123f6072407480d5121244c488d89ef04da0c9443b46d9867e4bd442b8a7d0dab21644428a828da7221c58746cf869a1aec520433f82e61aec19f8087948a29040df89dd010e070400d834d1e3e071c51c946d04b90cfe1c48175003600940e1833e8d77004c01281c3037e0c2c18487bb02791ae60b9885707824bd21a0cae515a61e54573433f867e0ba617483408d1b0d2c1ba43058ff61a3207cc34b1a35030618280f91ada40bc07d90ba802f) (ReplayFast.packedGroup 6 0xec41ff83dd004a0f640b081bf004e335438d802b05ea021c0768121069a20cc6008a4081db050c59240dd80261b3c041801b037e0bbc00986cf005e0ec466a871b00560bd4351869b0e02079c117408781da0822041c013038206fca37802e80430e740c54013802602bc010813a8027004c010d3110041004e2e580af04d61a8c34d801300360ff41fd808280431a8c34d8013003608a41fe83fb0042172c041c1af0106185c06e4021804202bc09d40218452043407782bf015e1a8c35683fd07f606bc17a869104da185c04388090042143e2ef8a64845302bc367410d821a02bc2e5889d11522cfa086c1bf07fa0fec17a85d713b903be00981bf021a0ff41fd80ef0c8e23c44ee8228821b143c08681ba8c8f0434057822e8a1f043415f80af02e60ef4114822f8276172a114c85907ca4bd2086c0af0452163c086826b075e0d943234229815e1a8c34d801304520ff407788f101bb1c0406e422984522cfc44b8b38827722744488bbc81db03b409d822e827b2c04581888711062bec3238afe80431a6c009801b0d5a00843e2850f0279191e0d786178d7604320a4c3b70291079e1b2810c815f02bc4f8403d837e00f40f38aa28bb3192c0db45d5876a0b6208ec2d10239172629f84f48b2b002c4e0457d939226bc2dc457b8cce06c22acc3c11a21059e008800d02cd140644a84ed910e32b2016c02d00050f861b083e083cf0a440f3418d8c2e0632271c85b0af509961e7826481ff119407f40b188d602c2116c63f045900c631f80308387070c2ec42fb87620bea1cbc63f072d04ce1c18132898f000478b44a38002394a24bc0011e390c5e1e68316863f0f3418f444990ae17521a1c3bd06850f861f084e2882f19a4263428182e60a02207c00121b50eae1d58726866f0d8419b42fd80020bf2206c3bf16650fe61f28496876719ac357886c86f319ac1a0c3b507be0ce219fc53d0bc21a7219cc6b326b10c9642b937c86031f4419e42f58382070c42c83df07310ba642b92f685c72c044428b02844f37440fed04b0f91079e0df803d03ce07f482c418b87964c3c2f7414d8696272a057c0af10ae05341df818b25ea2bdc1928300834b029c174418b834a02bc0c582e307ea0bd4081852b0142089c44882a305d22b2a113c3db11222c0a0c5c18b034b05341df8227015e06941ef81b8834b05341df8227015e0d020c6c61d0a0216da0a6c01300420cfc05f86b9029a0fd4017414d8026008419f80bf0d7205341f4818b815e0ce42e5414d815e06e40098021067e030c25a80bf0d7205cc0c6818b10ae1aa43518227034a068c3ab8627029a138443c433f815e0de41d98103067e089c19c43b3815e06e41bcc0af05c60bd41fa83418d7206ca19fc3c103750ce6454889116890c960e081c3076a0fd41bc43138cb2375a0e4c3a513b105ae2208594815f0c9405781af149902be18986a30db20c94057833915322ce41d981c902d60cfc87883410ee6149487a8b2b12f24c5a0b5c313167202bc3219305077e0fe4160931102d50fe6878876d21ed0726192833915320ecc1898b390db202bc0df8683067e0d0412c81c8876702940538ad71f362caa1a0c1c1037e43cc41190f910ce09540e4433f864a0c4c19c8b390db2190c42b86a90382070c0df82c3058a0efc7cd825d10d61c6c01589c511160fa45a243398382215c1da81c30db20bd41fa8338864b0c4c4528a768637035418cc5252026402a189c5af021902be0e081bf05220bd405783bf04a90bd60e081bf076a095401742e382ea215c17142e98d4e03547e242dfa0ba07b484e4181874218ec0c04089876204bc15c83db19aa0c0403e808881bb06fc06e413d8d36004c01286ad037e04f47c342bda5d23ab214ac31110820c22149c53b05fd099e14a83ee844f05d4113426582961722116c6610bbe1a12115c83b1b0d08a644f88a51761089e42c83eb25e907260178a4c82d7222c5a240c78ca2099a057c0af056e0ab44fd40af941a0abc56b402f805e0ad44f8402f805e0f741ec80af02d60dec0e181bf06ca0c2c18481c9018e048441980268393006c98d416b805e0f7c54186ad005e0f7c1ec86a3100a031c1ed816b147a0a4c51c416b82d61f5453b416ba446078451e4121824205ac18d919a82d70c9418c92148243494c18c91a281db2ec409d8b9e818f00bc1ec8a44815f00bc1ed83d90d361ab40df80af018e217c07687c702422b545828aed0526071c8e64121805e0f6c1ef816b162e0484574416b8d361ab4063885f01da1f1c01783df07b21a8c40280af07b606fc0b58acf15d62bfc0e387d5242505ae34d86ad10be1f1c0f0922124820a4c3ea8ae481db031c01783df021a08b40b5802f07b60f7c0768b170243048458140ed818e043401783db01da05ac08680c702421b4a0b5c10d018e00bc1ec83df02872ca44438b1e81db221c57d40c7805e0f7451980c701d904860df829303c2071c8d540ed805e0f7c54140c7805e031c017801b07ba0f6c01080ed002604840418a39037e0a4c0f0877d235603540e38a048243048401783db003600841ee80ed07b2004c01281bf15aa2c945828a09042a0a5c9cf83a301aa072488f814105ba444a090c025005e0f6400d83dd02c20f6c01080ed07be1a8c3568805148a27c406a8121052e28e2090d12f2272)) (q (ReplayFast.packedGroup 6 0x2a6a0ebc9f30466185c0d681d689871004203840502da029c26141d7950a144c742871b145e21440b681d70cbe28d2289c4bf0802101c20285990a262aa45df8ac902da029c428865f0985144e4428091155908ce30b84bf033221cc017826f035e1664119851314fe225c5538091880210140484513800a144c5148a2504de225c51145998b322aa431d8b6c8c2f299452d42399d020f0411c4005914a0012032c04b12a5001603286170c4618d40028a6516d118d60328a6515750016032819914ca0014449889f16e206245b646238c2e0194203840514b629e451a85e70bda05bc5348a610cba18d448186b514fe082431146358bce29a42f78a470b1e188e4498a848c2f019452d861714ca19040cc8893113e188c2f68bb904da2eca311c5f714fe0824542461794ca179c53c45ff94c2171c53445f390e2433c76f45cf8b9e29e22ebc51f13ed132e24890d8882f10b459a86cd10610196449889f14fe2a1426588a500ca064c25f819914f206261e085d50cca463474086c710ae19140b9927318061e9420b82e305ea0fec31385490032045422881911f2e0622265c19914aa147454284cb0afb227c53f44cb945e019431d84bf000a229453c86430cca019475f91a90bce290c52384cb14d1019603285d6846714742928a1080cb15f44f94005913e224c452806516da2a7c5b88b690c8619942d7858f16122c6c1a582c9000a2d84146837b087a21ac1198b5e800b008434682a10fa2001457940659126019454244cb880210142f7802112061dbc2654065914a17fc53f88a50c8617cc0328a232622300c50082f5083e27f22ffc3cb15522a9c32185af0b1e2a4c54b839d069627dc15b931118060fbc54882f512a22a3448f80a90e4a463a2f9c51b28ed17561f482d88333175453f81990d0d15f629280648af715ec34241998baa15f42e185f10bd617cc53c888f0332101c53f8a8514c228d41f582d90776290c3cb82fe8be706642ebca35035628ba2eac89f0afb15f4527458d8c7a1004203855b0f2629e22bec1ad033228d22aac1ad035e2a2a289ca0f005e28a2032c401080a402c31d8064833306643218512899725cc26644c39292133a0ebc407080a18ec0538992832f05bc20384050c12242c0cb4199899629fc0eb8199079605bc203840509861ad44818197113629e42aa8889150915562c7858d148e052c53444c38cbe19745428a690b1a226c53c41d78986066452781af13e628bc0eb86530cbe19745428a69088214cc33893110b1618342be41d7875a18d4427816f080e101435a8947120623d44f180e925be4b046028a3f0aaa28ec05088630e36075a2e5c6410db506660188a60830705bc20384050c12242c47f819901e6060a2ccc63d0c722a7a265c4cb14d229fc2cc859b912e29e22ccc58d150a130c338865f109e05bc20384050c521904322860914b628bc47f8591a69a27ca2c6c4c30fd64f2c30686708997130c2658a7f0b1a18a431e8639145e296c0d78535149e22248ef8a848b1b213c32e816f080e1014304890b0bde291c2c788851509144e26186708997132c53c450d880e100c274c14b0b32264448585ee8997101c26587d7079e052c2cd44cb948e29fc265863d145e06bc44d8a4e899705bc32e884f080e100c2028945131a13a42cb44c382de170c2f885e50bd629a453c8a610cba099452384c314fe18d426544c38cba05bc203840309d2165c4c684c30c6e28bc1e084df11162a12274c7d10fa639d454244df87ca0b62265c401080e10144278793225a252a261c405080e1ad453f8643130610042ad87910f2e188c52144c1875e4e5224ac2af014a1c943f88e9321ee23ec1fe88e121fa0804084447f87761ed485a427184e211fc45088a7112a38fa23fc271092a38144468e0882d305a423f42fd9c8247da120c24105f9125644388991c0d124e05380e901aa0a8c7e24491880a101c4a244898a62277a243c72900510d4e1a9834f18fd12163218841107621ac1bd85dc890732241a58caa875702a410a82971f820eaa19cc3df076a193419c446386ca4e7c09f444f889e420c0f591d4889f07a40fa904c889346d4100922883df07bc82e443f8cc614c46cd443b990230940938cb2882f00a439d87370f4a461a0c4c70f03110fee36387110051004e00985d48673004c19c434180260d021bcc01306f10ece00983b287f3004c2c643e1802617ca19bc0130d5d0516009814485eb004c2c842ef80261a2a171c0130d310b6600985fe802b004c00a426d8026144a135c0131745085e0098216845f004c286422980261122104c01309d1079e00982d88383004c1f041bf8026137a0aac01302a9062e00984ca82c3004c20b41438026130a09ec013098104ee00983f881c7004c07141218026125206fc01301bd0436009833681df004c24940ed8026124206ec013091102be00984868113004c24240878026120a041c01308c500f6009844e805f004c21f4029802610ea012c0130051006e4e6886a802702bc00986cf005e0ec466a871b00560bd411780130d9e00bc1d88cd50e3600ac17a801b004a079c044829d05c5009600d80130d9e00bc1d88cd50e3600ac17a82fb053a04f200dc0130d9e00bc1d886a30d3606fc06e8027003606bc30b87008037037400986cf0106006ca36803d005e) (q (ReplayFast.packedGroup 6 0x3cb42a743ad875a040c5eb43ad913a33621a0c735028719bc43687e302850c9e1b28faa82ff300c17a40af817a2faa02fc749076500160028a7911460d0200ac7bb02fd001600284cf150900161938341000a227400a858704de0a3421087eb00be0e141f48aef18060824596841f15b21cd417a805185c623bc1f04015868222741938005149e0f7c00a805f273e2dd420083ad1d7e34c41b287b51ea6182c32680af0d962d8439a830f0a422b7c08f80ab00a110061938341113a293c00a840100bd00561938341113a293c00a8a7f08034e7c289430187be19bc2df81430b2a21b200ac01508560d04180852108022b2428683c3164d10061e182091576143458d4301949e10ac1808402802b10ac00283410c6210042028d870fa2101c5988b410832100c274864904220054206871b165a2b6434784cc88330d0429082091659101e6c387d1085629a42488a7e880700141a08631080e100c20c892a892321cc00283410c62101c2018199273e146c49588bf135619e42958521142910ae1a080050caa196402f842b157e2cc41f581990b7e4c440a18b6115f21cd420f8ade885709bc0198ab4875b2dd45868341000a246c09388f9130a132a193c8a906810c963f787e5005108ce2a18f5a827b0b241a78326803b10a421583e1046604f434a8880800b001400e8a70832f19b404481a6817314bc76d401d945e007444e8325075a29fc1e08651017228d40d484be817329842e88a550c56144c32b88510b8605bc1eb81970922051c4818e690cd2110406585b9017224da289c51314c1152e373847d0e010eb6542801d113a0c942a583ac85df0f0421081e70e1e0bba05cc1450b7902d605a80b90049152e08a854a88fb1b0435f8558822b19bc328885702e60824740918d18060bd43d287b107f60b8c061c6270a92007c00881150186031a1d6cbbf170a174c2e28bb31152017a192c325113a49cc53f4325913a00741d68325111a2eca192c01d113a15541d6855d0cae21442008407080a0c945b4862d112a19dc8c68b3b0e3606a42668ac508fa25c22aec01d113a22341d6455594f2173453443ad94fe2a1453c85cd075a29a22a5ca610ba629e228dca8514c209bc289c5c514d113a659885c5165d007600e84cf91220d02265c401080e18ac2ae44bf912a293a1a0c00514e100765178341000a00742cd84bf174e2e3c5d680050ca20de459b88a51741130e2f093ca897f28bc00e859b097e228c5d98bb90ca20de44548b3a875b192c1bc83ac897f0d0400e859b173a2e645ca84bf114e2cc225fca2f086b19440c1401d945e0d04002801d150a15f402f889d171e09bc59b405f973209bc5a0401d8782001420084071d0210f43c8805f175a2e2c315855b130626a421a8b47145214ac0d4801d159910d600288a91759017e002805f098622a45c7405f878210f402f800509d212fc3158435171e133c59b44bf9d02463436382e31d021e442038401078210f4274855b130626a40a88005171e132c25f44c39d02130c8c644e996be2dd459784cf8cd60ce2265ce81231a1b1c29582e3143112fe00e8abe80bf0f040028401080e101425f918d1d0210f438d8791086a132c2618b8f00be2dd2265c4bf086a00142008407080a2eb45c5805f8ab6148402f898689871b1c171447d82de251a21ac005086a2dec3198b64886b18ac3168b5e85570aac01043ad9152228c59d4341800a29c451783410c5618bc5308a7f078200141d68a70868300145388655080e100c20283410fa224ac4c6843514fe213c4a2816f146a22840d48a4e886b0f040028a710806101c1a087d1125626344c184011d021e442ad8a61075b10f44518a7886830d0453f800514e20eb44488a84875b00145388655080e100c0a88a3521ba0f942748a468683001444e8a70846713d42a0812083af19241a041998ce60ce20c1c66f068103661e086510a9a031c02780d9086a1b242ac4091908221aa002c233035e00140488a2e800b00142a58183033217fc52a409183ae001431b816d075a08cc0c18401080e10144288609128e23fc4c0891b0aba156c08f879114d2290c0bf809083af075c54243ad83ae060c1d6865f0cba2e721d6c1d7046606b40c18abf0cb62b320ebc233035e06b40eb8a3480a31004203840500a105ee2e3855c812321440b683ad0fb2291a002c005149e05ec0d78a61150a00bc0cc81ad03ae2adc2aa8ac913f218f429480911576299444b85ed15890eb620384030995075e0178a7f030629a4427816f0d221f443328199080e100c202865d14aa28bc31e86090922242c4c685ef0b2e291c8d485ce82f7001452783ad0466222c53c8a61273e17b40bd81ad03ae29942cc41d78c2e05b44288407080a075c32d860911fe164453f41d790a2060c0cc8b51157e075c50c4183830627ca028c633099e01442ae43ad835e28ba0c1c1830bbe29840c185e70b86066423e84c30b1a29e44c3896f0759130e0c185e714f211f4261898712de060c2e18199075b10042018a550a520eb2261c6370466060c2e18401080e156c3c8800714fd11f651781af04650eb637a847c846700145274183800a060c52741d78a3e197c31d84c28307185c3308199046606bc0eb851b0d0a18a432181ad0a2627cc28f8ab716a62d5c8c9865f07ae0eb40c145138bae) (ReplayFast.packedGroup 6 0x12b427785bc8033014420680190ca23a048c68f9b076219d429b8093016e210441e83ff070e0d0c129802c816f014420683b100320f8c74087a50ad246347cd90b1035205cc05b821907b60ba41ac82d50cd2045c2dd40b7811a024c33a8537016e455c0954019881a01448c6872b0ca20bd474087a51f3642c49cf885702e60fd44e28251018e006408985cf028217a431a84470c8d0506028840d21624e7c8c68251018e3e6c740808b03520ae40a0824b07fa15a433a85370dbe05821a2c659068a1a9a0f9d02503e64072237d07120be07cc852440d80a209bc2ae416b9092212c360840c82c32124425816b0d821c0c372869f02c11036334884b0b6e4f2c22587028283091c007814087133734a36436987fa01421acc61f0f1a0e6218fc89d189509e62a1878d034b3fd401440b7816e003c060419f88f611bc8474051833e014445488a317f501460cf81a5115222445ff828d070a10843f58050834b22a444e8bfc833f067c7cd81a504af22a41b4423391520c120d2c19f1f3619d445483590609067e33a819f115206941a983690c9210340dc41a59152067c29e86750bc60c7c182866b00661e743f5828d084216dc1c2837b070e0e243768279034a00a42ec8714834b1edc42286bf0d8a0b0c12b419f9152067c288835306d24c449b085ff04660692288c19f09db22a433a84ed23d60c12276c67506b106964518def1b02342c69782a303490da6451889d1c090c16276889d1c11067e4f488a90a5626540cf830506a722444518e06860b162c0648d8707d605441a9836912721d042e9929123064a520cfc891006619a433a889d1c1219442b482f50896067c30880b70b82392430e85450a6e0484288419f80662274704865105ea112c06c8e81077a19d40c88019033e17a441e85850a6e027c6f3419f80662274704865105ea03646fc8591033e18ba119c2331d024634182872b010d014639a805102fd17fe0648d870fea0f82296c3b725cd10760bb8eb6882b14b45ea425d919a462412e40bd882a05cc32780bd096a10721acc033037108ce32883bd03161d3c2ac8595028a08ca1a9c35906a6323a1acc35319360d6463e45d38ba636a470287991be9174e6fb8dab0f2636922b4c6510fde0bd2277c5ff11e1120e306891888b311645ea435386a6120a1a3c2cb068d13ae399872d005111662e98bda883b13ac2b484ee82b70e1c0e882c304a9027e95780b1083a4a72044c15b0112116404f46118166185a304d1f50c521d5a0cfc19d0c1202dc0cf815702ba19b41de817308824d5416a8ff50c6a191c0c886230c1a184403393688c8f4cbc02084ac8c6b1bec37e80288c5f112c3f785bc8c530b547fa460982b6055c22c86088c4719b41de851923a612f40c88617816e0222304c157077a02240a080b30322183c04f45ff816e175e02080c68b9f050401280b3018d16466f986750b22379a2cdc0b30b35173667285d319a5164629b85908b9322744518c128b7f22744518d3a8b73148460545918ba24cc22c6c891113a305a2aec891113a339a289c5131146335a289c4cb075a1cd4289814c8aab04e42fe82d0803300640068140863715541d6814d0ca22f5c0d781030307060c18d4555829a2f5c0d7810309960eb40a6865124023a04363851387be050a265c89119b50c6e45188911c6d0bf671991f284db441443a9106829b16e40d883ad0b2205342dc826d0636329a136c4b50cc6190c42b81750c4e14c4104826d1b0e0324105840d0f121d3c1f088eb0a92202417e88d90022025a18fc3bf08790536653814d11264c4466d431b9126336a0a6ccc1194e16e40a6889317ae1634653831f114a34546c8831b1a650c7e65383ad0b22190c4528d151c6e364420f840d1ad10536653889317ae329c2c685b90a4a16fc0a68d171b260c6c69a414d994e144c1d685910b5e2f5c2c685b90c86163c0bf82c1018a155474c84cb063e33cc6ba8d3f029a35e218fc55d01aa0c6467c8cef063e33fa265c4cb19d516fe66d83ad0b222f5c2c686431b0e03241f5840d0b1e050c16080c50aaa1ec400590f1273a14cc7c986cb02ce4dbc81845b9994e224c1d68ca70b72229466b45b999b604561e0843d022916ce388851481db1cd4076459b816e00922aec3a1073a33e20e6c71f039a08d20e5c1cb039a15722ccc65102fd05563f181548b2b1cc439580288b232f5c0818591080b22a42024591837206ec0a883ac8b1b0a8c15b8d7c834b148c0d2457d8d2e250a27ac52505a10c7e10a80d507920d2c18f87a6803b216433984f50a8217241f5801c8abb146c00245558aaa02a40538cee8aab358c0528d0e8a9f227408143ad875a33621b8c8dd11be4bf4471837113b10eb644f83ac8a5f02345714005800a256228dc005116d144e1e583c91a490eb61d69311110a336a1d6c3ad194e144c44b8cd68a27144c5eb8c73110a336c3328691235212fc64b8cb5011a078403f86f904be418a289cc7317ae0a8c0d78c2b0c7a330439085250a1a06b4622450d814e0b42274c5b302c5133e5f59189262d132e692841f1a4108de10a8297046d12fe32085350be2477a248d2cf180910ae2f88533096110667e28e68880f17c433842d181aa041446e88df25b225cc8a280e881bf0b4406f4405912237f2201c2c913490c9e15c83268803))))) (q (q (q (ReplayFast.packedGroup 6 0x26bc285802d0bf6150c6bb404182d621a2011c05107620064011807d26ee1b04434842680470da400b84ff004601ac279852b0405008e1b480170a1613fc01184af0956178480a8ae2804719d400b84ff0a1614140288023277225f41fa91f506d200641d88093005a080c000824b0476162404f817d02ae3772016c50b0cd226fc4d7920c80470da400b80510a1613fc02f802309561b44571402380a20ec400c80930406074c0e880e1084d005e020801900a20ec433a81e91fb202dc1b5801700fa011c9bb401783d2005c8be8023011a128427d8675008201441d88fd900320dac016804303a223c402f92eb0b7900b600c8675008201441d881e91fb20dac0118017011a1284334825504b20e341c381b3034e29d418886c700be00b44cd81690b9a223420d40178cea07a4042801700ce021433a804100a20ec40f48fd904d200641b5808907e60902044c041056a40c2042c675008201441d881e91fb200640d983f31c823d2c04481cf119640c407a808e804719d40208051076207a47ec80c1010a06cc1f98089008614ac001802301ae07fc078914281af48640f69266818301040f4867500a20ec47ec80c104d2005c033801903663d2c1f982410502110408e84a70956178406b4281812604aa10dc21d1ee9017e1ef805e810b005c3348f37007e12f430c808483d307a414086e50eae1c3c10d428183d247d49dc8051008219a41348019076219d4192832910ae3a048c6865104a60fe41228145072a0a04013439587b2232429e81610b810a061b583f305010ca60f4855c864b07a48fa93b90cd2010400c805107620c94740918d0ca2031c1fc8343028a0e1c1ff8281133e141c3e540d186ee0ca2066c0d1019a146a020c041066f006411ec8a30835086e8c6855c808319a4020805100320ec433a885907be21b43a4833703d2086c114d361084d086e17881b283d31d24334805107be21b43a78019076208a421341978cea14dc049843a808308ec10d8387071a014400c83b10cea07a41ca93b923ea4ddc02081b300a208ec11f823d071a00641d88cfb231a1f141fe830a8083065c1fe830900822b8a1cac21d070e0ecc9b083258032109a0f4c23f043a014400c83b103d21d5c2ae930510d2192496341e9847608fc10e839507260e1c00c86750b160ecc1b584390366463422781e90b86228c33a852b064a0cfc29b843b8e0e080a192c52b0b7e26841a28c7683d30064028838707260e5411e823b043a0ecc21c86750762162c1b581b3047e4634227866910da1fd41928ae30e0e1b0c3d4833f03d210ea192c08d0d3a0cfc3068324889f19a443687f50b160dac8fc85ab15c6113c36187a909ee07a49a8843b9146227471a443980a200642c58669047a084c14887430352109c0eb88a3027e31dc6178cc5199e326c644816d074a029c0938e8911cd109e451889d19c509a60158269081b1c6c2bb415790ae055a19ac3350349055e3248438821721640854113a58e1c0206bc54d0225022606b8157032e12f404443258116064213cd47109e60c3a0f9c4af09521b0c9bb4071833a01c2089d01502264ccc9d44071801e0ec44d792db00e213045fc93af22b105860af8066823b11044e440679c8206cc2cd818702b2047200cc0510cea00643d680670bd210347cd80510cea0ec429b873502c220f4381886b0dca26da0b0c161081a1cd40f98d310f6a1cac192884683e7019c2f4840d00a219d41d8801902c23f6404683d115c60384125823b1d9e0fd4008886905d24de486f416180ce17a402880190bc610347cd83b106ca2104231884310d20ff404986750a6e0234095825308de01fc658843b1a323092047c0f103e5019e02881610762144400c86750366103402883b1084e05841f1801906ca0d247cd939f04de19d41ee80670a6e09e442287911122023a0b4c169238a486c0f6926c811f30cc64f8c8d1a36334a033c17500ce0bd4047819d0905109e3f28426811f19a40d3808f02ae1822033c6690c5e112c0ce89eb00cd144633a80191fb107d6839924903ea486a0f7c05508ae408c0f7906e82fb19d40be44ef90b613ac09944a7894e12bc02290ec884f1fbc41a8426889f09ec33b84498006112484081eb244d1126100902684f709ec227844883d313bc288827b0aa607a482d855120d1154e82a8551208d144610081f5237646d42a891ae89df40ac277844f03d63e3a277d22f2452154491242f985f213bc13d851103d240d42a9905a8a23411c2a9903289df08040fa91b50aae46ba17cc2f909de113c0f5907d0aa640da277d22909de457a17cc2f9229d09e637e86fb2796188413c44ef8aa6489217cd1d50aa6473a101c00305f2080c0f4923885f34a340f6922682d70be41cc416182c200649fd416180a20ec40ba866d07ba0da40b0816b0819109e2ca886882d711049aa84270df60bd42ca860d10d220cc0b544278e6a212c42687f30fde0c943da8ff504f2039c34e416180a20f741d883690cea10347cd85370e6a109c12f870302c2067431744278e6a215c33681751096213479787f30fde0c943da8595043a3fd413c82f10e32039c2858d76863b13cc12a414183c20c72089c04b084e00b205bce41036500b6890825880330144206939f1f363a0432880d9231a15a43d282f50e5600642f48635088e) (ReplayFast.packedGroup 6 0x1e4239842b1941041e5e7852519561c8431c8193262231ac15180d505a214340508c230c8a101c65081070756329c09a8c54820f149415180d51956163c64783cf0cba01fc0834135877a19140c881730b1e199442c84210bce1fac14682c70d0a06349e984f9026a4ecc9aa815b07c101769a78287195a2294671805d1896163c0d58c31074232741e38cc717ba0adc80588e312a20b8a02eccad050e4d3c4528ce30b1e32741e38cc700ba318c0be82ad17ba1494054931118f205ee06a855480bb064c6568287269e2294671858f193a0f1c6638bdd0a4a0adc9888c7901aa0c646188645077a101c65d805d075a19742f780210272240c64580a11306064467d811f19a218cc29d841302f501766718645080e32ec0b993110b1e331c42c8421058e179c3f582cd27f2477c0c684f9026a33442f98413228240b489f805d22790b8e1a883ee858f179c3f586ab0fd6081a143c279195e0a0644f8ce684f322144498cac83d322a46f540efa29607a2059c859077633c40ea835f1b0e1c5c3fe80ef010e02cc3658f6284cf0e7c1e4826684770f741a04223913a37ea0efc90913de0b1a04ec401013a088c4908372838b0d7c0a741a384760c0a098c3b710b21ed469887350e5616c203bc6eb080101361c6837f061900ce01980770146328c02688950f3a3322026c8a90099028e03b80a304de077a051c03300ee224445193111c5101de03b81310146038645480e0814722a40514131806601dc1f381050cda064c33a800904d209bc13880eb11221c945ef92ff02620abc1d487f1034607140e38213050e0a3c64683fd266e1ed4020c04115c509c64488c6484d34c4411e4131a4023bec30787b10f4a06fc098426391223132082c55d051a109a03bc033262218b433a800911222f7c63285230152157411e8725055e376464681c700ee1fc44928c33129a230c740918d09a604143d8942909664e4212cc0cb050d09066318c1b18a24e7c120425798c23a4c6174255854e01da120c91b18b507fe44881fe845351c49fe420391520d4a0f4c3cd03c21af2019c203006609bc0f4821d914631da101c1e903e7224463d41e9806607cc13781e9006607cc137820306f2194410e841f03a508761378009039d080e01981f304de109a0f9c89119922244019804703e60c4c20f92fe83ff228c6b841f7838e32320f9c00918c907a64518cc483bf224466441d3914630ba0e7c8a318c1068e74980ab0ffd065e05281c7217905f6390872518c505ae3d2802882d332f42e88cd282c332f42098cd282af30a420f8c5a81cf19540734023a3ea008a09ac17326a1017e02f91d0803b05d400e411d87b21302089c2571d7103d6004851281e319a413140e78c56157a060c0e31ddd02de1d486a0815b18c433c4033915200ca028c3bb010e21aa019c0330a42328a019c8a900660144044c89d1959014607080ad1d02463436388a305c632aa019c0510cea00cc138808900a20c14019c03304ad01464548c6b132a463474086c70782194402880c110ae19b40ba867506a60b0439d92731d7e12ec3878713016e04c4313819d03460d643f98e491b9214dc965859d24ca0a5c4dd40e1912232ba06bc8911b5903060a88994816f22446ad40b387761efc43440a38066023e4518caa81132254450803319cd021631688df11c225cc4d684d30c0619e2026c8a31bdd01260ef804d0092031a016c03f0bad008e9dc83f880130144016808501d604bc0288009005a0ec41ed867503664c444be82190ea6008c2c64085805a028c0284071805610347004041a5a209e2016c02d010a19d44be8051076219a40448f9b016614f4324899b260a21ac047803d089601047ec8135004e065c2a584c280830ec432493050e6221ac4cd853d10ae25f41f9836b008216dc2e0857300e2058406380b6816702247cd802d010a01441d8867501820ffc7ec8387231a194474083430e62094c05983f7004e0c1c08940c181120214004805107e6024c334858b263a0dac9b0805e805b01441fe83f5010a19d44be83b10112215c7cd802d032e030429e86490bc20cfc4cd93cb260a21ac04780e7138903060428089047a01441d8800907ea0ff43348f9b0cea25f4016845901ae21b498e83790ff61fd402f86510b2a4d8409f8869082a1b0437b80e10b26030410140e1a2f607dc8b040d7832e09ec571849f0892030645185b88127228c4488c14811f21749e24089810a00242e4408580a20024137804680cf11f437f404791222f7a021c2191b9a08641c4831c8047215c8c68651004500260049311066d0066988855c801300640048f9b084d01063fc8801066900b642b83b1049608ec016920110d20e640e981cf0f0d00b642b824b04760104070402380361652004c0510012474419b40178e1e1b943ab40098046005c27f8019001201aca3684f304b201f4295800311e6035a004c02300320144004802d002e008c28584ff00320e9c0f984ab0bc24054295812a805b0ec41ef858b00be0ffc114836a8013005c01182690a0a13fc00c8051076219d4023800907fe3f641c583d926a2010a004c01709fe142c011804704d219a400c80510cea47d4016806710ae0024099406787e60ec4038920d10024efc10e8756808f006402883b107be162c02f83ff06d6024c0e8812a8087)) (q (ReplayFast.packedGroup 6 0x6c406483eb266e050c87490f50d9607b486a406780ba00144498c7b083e30ca02ec039000a190c42b8173035649cc740918d0f4a00ec1fd805d0cca0bbc061405d880e0ab43928055112603040be8c7b17be18cc05482d0807300e44528c608073001401c805d114a039201cc0050c86215c0b983c10322199426f8e8102a24634363803b0e761c3c38882070c4e1a9429e859f0b5a036416082ad0c86146433882f700ce00e44528cb8800b190c06e8ca318aa1c945e7852501520abc0028c230c763a4c47a88fb131623844bb88c10212134426984110c0618149888caf032216bc2038c7f1942449c239847108b632943bd87b310ea0e5c2cb814c800b037462a8bcf055e328c05485250e4a292c321885702e60f040d585d5187a32bc20c8663032216bc9398e81080e31fc8c68ca50f221ec43d28ca1007618cc209873b07f61344385862712ea25ec4b98539130a239449389bd0ab615840848235039a04a409182dd08f603343bd874510ea257c00240dd81ba224c9888cc881bb037c078889301ba4c4463240dda622224c06e85af01f330cc6818c8c81e3037c2d7864310ae05cc1e081ab24e63a048c685d50f221e9438d803b07f60374449817d018231945ef8c8d079618cc29280a90cc6101c31381610a7213444ba897b130a231449385611cb20b8411a40dfa622064206ec2ad056e2f1a041c86b260a1b1c39d870f0b6500b602b82590b5e461c3d9802d0f2232fc6518c8301ba309c2cc808281bb03e4649858f010503464528cc48107224c6644053a54a4af423890a4805b020c02b864300a6064420383bf032210f406c864303560bd40b9930510d6215c02a8287018218cc209817d005a0944063811f0586092c1438791011a1be407f867d0d061d4c08b883f1066131413d85c7029a18bc2db814701e214e4065856113024b640ca907b079632ba016c3bf087a030414380d90c860bd406f80dd01a21a0c92c85c7029a18bc225925508ca41b4016936e82fb30f44498c4c822f478c84981eb246903fe001908f03d648c206ec3bf087a030406c864305ea4c1443580df01ba0a1c3218683022e061c129808d01fe20fc17c411784320d0a06fc17d0eca1dd495386e5254903763a984fd0515015628e852517a1014e12c80570c860bd40418053077e21ac982843d00aa014c16140558d8e015c321828d01a2015c32180550af617c4143817d0826030202ac0570c861a0c203808d00a90306652889319a5015606882870df2030441f86e903ea015423881ee818341d492d847124d9014e0d881750c861b7417a83bf087a4c14395886b0d8e08641f382e905620944125828d036210f42d7813f0c864c1443586c700a615ec048c0910be220f4297405387ce199c34180c10c6a014c245868905aa037442586f106661e7a029c3e700a612b437686ef10960a3c06f836681830f9c0468e5100a6045c060428d880e10b2143d40b194103fe01c8ca9024a1dd407f909c84b3020c0c8420d933a1f3c1ad8caa83230644655888b195d0646449818d914a33920bed2570ec61dcc92f86e524b504e631d850c8107015c1df85d50586020c02b41358c660b42068c0d118d60adc5e440d185420a8c5e740838c8605fc1df85d5010601741b6829d01a232ac7b58c9a81a30a7445287f7191d017663588a518ed015e126805d026a034402b8c59110a225c6648cc5035e163c1378c27192633045e98ead035a23d41be8c4080af0174068873d026a22140d780c500ae2f7c6328c330a4a125202bc721112e06bc05581ad0c720fb49888057027205f44aa84f5178505f620f817c827306bc0d68bc9027230da0becbc7186a313c292850c80af135434886eb0cca21640d780ab018a1c8402b88970ef21dd4881910d0e921a0427b821700162f6c6308495185d02ae05580a9014e306a0a0c1e118a5039620f8c2e81572f0c0558bc681a304d406880e5020f06b462040e597a6221444b8cc9198a1354988858f04de1d0c6378c9319820a8c06a814081a304d44428897035e039408380d1035a3132068c17d0a4a1a443e884d50e861c841f681ad12aa30dc624934d014e0a8c2c788f511f630ec494893b11c223041e681e102121dec139820d01a105f60d68bc4820f06b49888c4c81cb1c8431c817d01ca056c5ef80a71865039626a83df0e86039409c810705460354617858f04de30841d68141828217ba09ccc1d18ee4d342c7826f11ea31a41be8c7281cb1a443e884d50e86064c5e48bdb07a6163c1378139179a4db44838905053a0784496893f01ca09ca0bec72107620ae49888bdf19ca30cc292934d064e0f8c05388f511f6323464f857525b225dc3cc85ef0f2213446698cdb08220e5a0adcc7b17be0a8c27a41398b1e09bc5e685ef17ad04d60d78bdd026a318c66380a902fa1cf42928c31018a18ec960910311f614cc47092c3197504d65ee815b19ce331c09c8c79026a149432f8493035e30c209cccc717ba14940ad8ce707b60ae410c81ad035e312c618865f07ae029c15a82590271056e6638bdd035e30c41ef931118f2041c09ac1ad1895041e06a82a3014e0dc45c0405d850e4d3c02e889f19461c8444b8cab179e14940838c3d07d603246c381ab0e86308c9a680a711f623844bb88c109a21044988814318d6002c15181090ef6) (q (ReplayFast.packedGroup 6 0x19340c14105820e00cc091866900660f7c19c81048247048c2ae4125852e4f02091c2610479041e0598107115213b420282232162098468381e9083e020c6ab408991520222083c0b3008219d4089899b1152228c6978df50c562fec2958939068902ce6338041043a02cc61b889d112231e463d8ebf273e09bc23f860b18e2041c6398c690a4e14ec1e7814b0d6102ce4548c6a80830104633804103e60104059821d113a31e411d8122816f263c96240b3808222a40598675037605446c140b391223612020c041179602dc02088a9016619d463f80f90476153c64540f99146322205bc041179622a402080b3016e19cc33a8c7f18a2307c96288fb124603342a78c830672322a05bc675035205445f8854f1b5502ce020809d91223232049c89119f9010604e8093008202cc4518bda816703e4051c89d17b9010604e80b7012601040599209084d010602080a3114600241d7867307d605d433a8c9b19c60a8c0eb81d5031621a42fa8a6d1b0e1d3c20081e1047e486a051c04110be109a020c67307d60d9429381430f72002c0e88040813b024c05b8123075e19cc0648d870e9204a41af809d024a028a094c093016e0fac1d793b4824b0ce42134123875e0fac1b293b4823b2f4c08e8bc2813b1bac1f581750139047620f8bc6816f024c4548675037605440444093812602dc0d48111912230ca05bc8a90126308c657850121620d4a049c093008e15744cd852b047a03843da8d3107ba0d9438d8437052202dc44880330c62332466d8c650caa04441258679061e26a408f88e31d51030e1af80c2812715741dd864d1f3621e475f871b012607fc08bc2a3016d04462e28cd282172254646410798e2171463940ff82a206ea01fc03f012d02de10a80b681f30fac09840f18afa1522076c42923e5037e06f80e581ca067c02940e588d211d423b909281bf369c85140dd80ea058a06cc111272503463758028819b0ea48ff40c38c6e0b2c0a7830b023e1e4413b40c187e2042a055c92f278102a630581a680930f0432891910091020e39a83bf18060d040bf838501064d2c0b5886881071834395859510ca03b43c740798fb2326a038c8851116338a02ec5170ade20c202cc7d5192d015ea1180e880ab01fc65d403b86a20d5c63e403983be17ba016c79905fd006e1a88c9a802f220c6574005849a015c00281af005a006c01780390b5e4e7c00b8c6f1992309c5e98c83197e246c47a92d905d6041a00bc039273e06bc2d7802d0036001c3c88e850e3600bc32181ad007614942038059002e0a8c61981391899005e3218e850e36001c3c8802d003606bc01c85af273e06b401d8525005e2cd402c805d0046005c03893131872310c02a8c3e80e30a8c292865f0642124c03c8c25013e1a0c092405d8e8e4e7c2d7813f00ba4c4c61c8c43187e049c209917280bb0a8c292865f0642124c03f8c2480b330746368c6718e2015605384132246072201dcbc3179610545ea863b080e3b0402a8bd111f623e42098977130a13343028560807300bc01c81af005a006c742871b005e06b401d8c3317be313431d80a702b500ee016801b035e06b401d852500b2222c62440598cbe222c617849318ed00ee4458bda8037001c74286c7076a190c42b83db05720864038801b037e04ba016ce85000e1b1c39d87130e1e00bc1da8857005a16bc9cf803b035e04fc02c8c5918de33246138c83197e0a6410a874707aa21440b683a91236049c8b288f51de60fd40c740598b5e4e7c09f802f018a02ac02c8c4f18ca306c6288c5b0e8e049c866405981564e7c2d78e850e36190c203805500b2107c6338c71224e31b202cd39f1d0a1c6c60e8c2926262f0c14c8134807700b49cf85af000e3a1436381d9035e04fc062803b18b2309c6418cbf17a6049c0cb403b9d0a001c363873b0e1e1c4c0168059052206bc06285af03b24e7c017885f00ba00ec07c405d81560a4409f8c1b178e09046288c5b0a4a23ec09388e1217a04241fe8201218501661ed8288807700b40d780ab018a16bc0038e850d8e07649cf873b0e261c3c01d871b0c86016420381ad187e015460c8c39224e310a02cc3db080e51ac02c8e9311ea4b6473480cb051d016660f8c250df2071c870402d805e00b401cccc911163312016c02f005a31844458c64805b190c1da802f035e02ac33182a9005a30cc5ef863b1d2614944dc88fb019623840418533258632f2016ce850076001c363873b0e1e1c4c0d780c5005a222c6818c2e805b001c742871b005e00b401c888b10ae32241e8811c8073222c64d402d81560c546e2888b17b6095c644852511f6266c1368977199e14cc26884131971001602b802d000a00e46518c6b18aa0a6420f872518460f0402c815105b230f41e28bcf0a4a02a40bd4059994631ac20f8c23042a32bc0d58c3d222e2f3a01cc00500723164637839f042a0f2402e85af1906224c664858f19260d2c1648267129e254496c88e30182309c0b680590c024b045e940c18b1e324c0d5918d188200ec17785ef198101760688039800a00e42d7805d189e314415083c9073a030460d80670b1e314c1a583ef12a2238c0c0891b023e055c21e87b3042217b42c0887d1ef6082a060c6430356101c0c480679126319202ec039000a1c94156805d00ce0b0405580c521ee) (ReplayFast.packedGroup 6 0x2a62b680a881670e040b9838f04f902b62988004814f0a0c15c862502e6186c3098175014e02340d985331c1e19c2053d323014d01b601b806d07260e04015871b169502a64ee891511a5029e4ee911d11a5027624e8045086500260048c86812b00246704093801232da042c00917b1020e2f38a64802f021400b80828053216c42e8028800b0024002408f811e0fa42ee408f82aa482a045c5030b45014e06f80e50116014c23692a8811711e467a4089a0d6491c07e90ee810b021444f88851c0d021671f88931c09005e44d80168107222c4528e088093198c313404780120252020c29f07923c3476240338012040a00cc7850a91004e25a87e08013004c0709311006600640098009008202da019c0130111006600c80130012011c08340198026002433a8193003208cc08680330152042a019c0090032004c06b8675021a08cc85889d080330064009800902ae00cc0c980b68067023c009c01900120274041801300120272009d311010a09bc024939f0066004c00480411a52347c695852b014e10d4674404781921d540204013801219640248047010a004c07a808b0b8a14ac31583450cf202cc4d382b925b222c409a408b81160124042939f001222446df408b8026020e02480830109004e004809d2622002404e8049086a011c00480b30d4e240c47180130012024c96288911a95004e023800901661a9c48188e3009202149cf826f0026351c9628cf8802714ac05986a725b2269c32c808b0412004a045cced1a8a17140564085801203e2023c049001222445fb808b008e00244488bf711462fd4042808317cd022e0048049112210d45fb4085801222445fb88a317ea2f8420f820917e501260048162808f4c44059403380122f2a009c29701aa0c4c66f8cf680130214070801301a603fc0778085008e0444089862b00123e6c0d484cb019e04a413180330b8a043c33c82fb134e0d8c96c85ef027100ce3158085006604a413180cd0995004e088862b008e03fc069918d0e363a043c88085002600cc09484cb019e17140738679023e26a4063891f01420952009c1c70222011c16b80d301fe08940248e810f224634077939f002614ac00184e1018e047c04580e70636045437d85e902b504560e382d701a603fc1128049008e14ac00188911d0203bc9cf808502d232f403f86f9209a2f8c827410f810a07ca069c0d301fe021408786310222246c47189a90226002407a8f9b019e1714094867882270214138411181de03fc9cf808502d5034e1d1804701de03fc9cf8085021e029496288fb11f2248c49a82a701a6049c0b5410f810a0442023c085008d03fe042855c81df021411e40d3838e0954118871b06ee435c77d40cf8caa195c66d40cd8b8a0d12062c34b02f5029e32a80a6814735042b3408581460214066867501fe02de33a8115036d028e044808581a603243a180cd1b0e48241ef8675010a0ec411d80a30a9e4c4433988590fa20b5c64e8c7905460f340f0817d128224b4139821304ea032c1784085a622034c06487431b0e1f440669209035209bc1ef80cf273e06640628129021e050c00587b11df61c6c09882d7027e19540778085189e31c4053c5c5016d0216151811718b6316409385c5014e021408490cb03f242fa087c11d1791033e06980c90e86033490481a90cea028c2a78c9d18f230c40678c6281a74fec21a810f01a619d42a780cd04de4fec18d866f0a4e1f4418f82851939043e1e180cc81a74fec44e843517b903360668675022603fc33a81b9019b4c440a88427033219cc0eb81a901a603d40e7803303a631cc66080cd1995034e0a88427033219cc0eb81a90b0e074c0948a6d0caa02b445189a91fce333a067c3cd05920e940b692c5014a085414b88f511f644a449489230c0e214c42a812504e608c406580cf01a606f40f183730396051c08740ef9836308460e80ef02fb0d34201417b873a4f8a0b5c89119a505a64488168826304c466041579152055a0b1c89d19150586619829319a500b629d802c82af22746d541358bde31f2098cc731856332c0668c5c80bb192402e412982520012072c5c301c904361018ada819b06147d380cc820b0d5c15240a9a16206da02cccd700b2336a00cc2d7020a00640ab80a9026903ae1d487ff1b3902e625a80b881530b5c082815701520c9c1f380e102620222054c0a905ae04144cd8018816f02dc05640a982ae0b5c08280a9216206a404440a9a62219d42ae87b50776394407583e702ea06ec1b293111a620584054810d059e058c14786bf037d02a63da837f071a3d5c2ac81a102c202a2086c361059604340dd83af044207040b0812c82c7213442385ab029e059c9af81da82c337fc9d8415b888e3d7a03cd3ab00f233920abc2d704d20412094c5210a562f4a082c041025204140ad81350ab904e64488c9e826b19d46ec4105808202cc09481050cea056c6ec831f07be10dc1b281b3026a1eec67d8137061e092415f41358b0e04e444e8cd117ba04d40ab415b82a208f20abc62b0689054633a81b3086a109a0a7c6970d26203209cc89d188d04d62958bdc825f216433787dc825302240208675036a194475f808f9152023a091c89f1895041e45488a31a5d041607a80b300820414622810718ba0c4c5eb4107820e04141d68cc104c2)))) (q (q (ReplayFast.packedGroup 6 0x27662a8c7f01130aa40e3800880f7038c0248089087d01a6a25896723e500260048045816600ca004c0450012128404e4009801240c400491c7008a123c8e086d70066179403d849b237e000c46890d51e62255c9b991ab00d2056a022c045013b002481840458b2600248e38003028e04a48df9335238100260be91c10012410c2528033008e000c08b91bf013a01142ef857900f5011e3418032801305fc0be91c10302000c24f811f237e002441e86e0801305fc0a980470011054e8e68181000605f48e0849f023e46fc002817f02a6453424b8f1b05ca46f442185fb119e17e20bfc17f030305f48e08131006617c40c086bf0eda47220c0d3770ec6472a0bec48d02fa410c3838843086246f20bfc683000505f6019890d1e36125c2ce8049000905ee85792bf02624ae203cc5ed0be2462202cc07900b105b632080c706561204244416b80b635042744169a21e4f3c25b930882c71bb46a640d18f06034203bc0772639056e229939a802b11c400a41578df200520aac473002901fe03f801482a3147c00a414d8a5200520a4c46d0029051e2358014827b11dc00a413988ce005209ac465002904c623080148253117c00a412588ba005208fc45b0029047622b8014822f115400a409388f2005201bc297006d01460498050813b1b0c04e41118b5e011a086c029042d0416082888f113638aa082ce291112389a080cc4f18ce041463540fb829a00bc1d640cf819e00ca079c46900290336445810c818b08641d883db073102de0bb80488113151c0df405f8112017c616408b8cfe022a04fc08b08a1013610f804d1c7642e2029c0530962005200cc5090116159400c40938c86011a042c6c92701020e0418c171826223c5fe4083810630544448bfa8107220c44d8bfe80bf040407d90fa8037017c00d8caa80bf0d741aa8c8e809b03dc0799020807312ac04f8014806700cc0424015818a328404981ad002900d61d480a5258208dc2fe83311239005600a8c3f0126320401a8cbd005e1a443e88039197203341378c91050a0eb201cc093002a320401a8cbd005e225c65d4035823a3094041891b196607949cf8116802b00540418035023a30940028cb317a23e6c72a8c56806b32ec4428c3f002a00d41b28093101e047461280831976301405092df023e0ebc0b68005197a32cc5e880cd0c82199434883df04de1ef43f48e55192210dc1d68c57034617bc32e853b09d614b412e89031e7a1ad201ac11d184a020c65d92df023e0ebc0498cb9006a3244165835f110624cc3488cbc806b32e465d8883197204746128083197630140508093000a32f46598bd10d22135472a82650dd6315c65a87f5025100564cd8cbb006a0d7c16583af0106047461292df002a047c65c93c7110604ec65e4035823a30940418035023e4b7c4cd8cba806b30fc64880930c7e0ebc02f8111197a266c1d680390e8602dc3dd83650bda21342bf858110920c34187804d000a002c08a81c3006a09fa088c05f01263b5c3e087bb016d01b602487c900ea01b205bc1111971017e04980b7024a3b5c3e1805e816f0d9405b41258d22199442c863f075e201c3d782cf0f120c44186858312620ff42c4910f011a049405484e4825313ac5f541258d2218fc1d787af059e1e2418683fd1c0204ba041c093024a00bc65e8093024a190c0418ebf022d020e0418c80824b049465d88971971049647a92d9012606b461f800514ca179c09a408391ea4b640418125025204c409ac80f196a32ec2f78c91110a0332098c093035a30fa094c12511ea4b6404981ad187e024c0178cbd1cd2032c04983b5000a079c72e86ed091104960498cb9112e32ec017888b1979020e0498661023a30941d288f9126a049464882c9010632e41a7813d000a04a41768cb3023e225c2ef822d0a7a4c5426b8cba8253024c08e8c25027a1e443ca80070a1e3852041c0050106024a092c093019e162c08b8cbc823b024c0d780c51941044644588971c410316a0580c5113e32ea062c0930222024c4528cb90b5e163c6488125090a0f2408e8bef07da00146408f9b018a0d2c16482c118ae25447b98f771d2d0496636811d91264c4465e40ab8a62031c4b580ab1cb9045e4458cb8819b033404941158c1a1852089d18d1df64e740dd4111815a082a087c8cd133101861d781c4802b018400a410d912e339a083c4c7092e07c425140498c8212d402440e790ae039a081c103020e2fea085cdf1110637ca083c8931829040e452888b17fd011e023808481ff1cbc24340fd827e0dbc8b540f981f232b444b8caa81f3229444f8ce281eb03d491b81eb23dd03d610281f9236103be0018d3d05b6417a073c859002d036e24085f681b30c44165836c81a715c406c40b186da05241b7409f81a6027c05880da81cb113422285f681c3169c2408e1281bf168c4f340d786120a541b640d3813e034c23684552139034e84984612541033e0418004819b32f42c78cb8804712d429886630912008c28a40c78a62190417e8bea816f17b418040ab9a82412c24440a78d26403a01bc3d301aa02ac762400d82ee029c071802b0e3605cc0ba800d006e01b49c58576815300ac4f087691ce1029e15c9323057202a405340b394ca0012054c0b30c4a0e04309838f00561c6c054800d0452277488784f10009) (ReplayFast.packedGroup 6 0x6b40d78035001e00bc26a80fb0e86010c01e8897189231dc01b8c60807b312c63c803718c500d64458cd7189230bc5ed8c77199e318432d8637006900a60d681af0081007e0028a650b8606b429881af096a4c44007802d003e222c0388cd7189230bc6308ccf000e0ed40a583a90a761e4464d82ff191205a4061401f90e601c40028a650a62198c0d78641096a00a40038e850e521cbc00f84891cba008c37681bf007a01449b285f7027e3b4c7838eb1091e105407b8e4c803f0014742872f000e215c5328663035e12d402c801f02ee004412380bf0ad601ec06d931680b3001c42b800514ca198c0d78641096a016498b8d6b001a01249b2856b0a9101660028e850e5e0ed4003885714ca1904014856f0bee1204212843f01c605148fa87cb0a9204b402480591e2100a600280330c8206bc0d6802910ae00240038f9b02d6198c25a8a65262e15bc2fb89c3090205dc0b88488805300cc0d681af000a190425a85310052265c0b880690232031c0b580b704b6217439c4029806600142988663035a06bc32084891cba0374376817702320124097871500521d5c46c816b00d300141ed8219057201a403f84ee80d300143318531035a01a4024811901ba05c43e440698a62198c310817702e201b2033c10708161022021c04317b6002c004888517b9010e4458897001e00bc5ee4041805a199442c80050c8206c41ef84d50d220ec437580410b9617ac2f28043096a189c033878909d5019e29a866510b2190431393cf23e21e24211811b0349010e00285350042189400286650b9614d432083fd09923d3c9e782490936126438e4041805a06c426a86910dd621cc33280050c82010c38d872d0e6612d4015810c805b003c0028f9b0c8209e40d78057080e299429885ed0bce00b400783ad0cb622145ee8c791896015415a814d064100b60028f9b075a170c02b800f04f20bec15c832706920d8c421802d0fb201040a68157056a499a02bc071001d010e0078665000a190400580430b1602b434285f701da04ea021c005008602bc0d84043801e0f7c1d8804307fe002c383808d000a2b8c1248bea8087003c26a83b1000a1994320800b07fa010c056868500ae019c96b40578d2219043328685011a0ec41ef893105e602a47fa805680cf086c1c9805789aa1a4437586650c8212d4097810d0b3e3c8a021c00b06d50086015876f0eda3e0a005c00f001600840194041978a2f341ba8bca80434c44010402d9842325464e802d18f900863328005097e190442c802114ca14c405e81b107be1a441d88143011a097c41d88d907fe09245714021800a00841ef81af09aa199425f8641019e050c29888d91ad635040fe4021819e03ec2c7804118a630d462a881900423144088889f18c5010606780fb0b1e010461b8c6b179231a41558c670222227c63c4041819e03ec2c781650cca001425f829b0582015c0218207263a1fa41bd83c503ce01046478c3d02960534298919c808308541cf889f193a312c0a5816f0cba03540208f01062e066a02bcbcf0012227c5ee40438e8600dc61e80090245002e0078033000a12d402183eb097e050c29885dd14ca1ccc00593cf04561b4429740458a1616d41b9404380660fac2ee8005019212fc32080cf0356050c29880ab11b2002c3648d410146412c01c400f801e32bc140800f195e00240c6403580ae4b02007c00f0086001404a81af096a14c43318c6514ca2f7c15780351d0a031c0b68ce70a2a0534391806924d100d60028095035e003c53285c300ce1d4c3a680350bca022466d8045000d00d638d806700d200ac0028095035e31943318bdf055e30cc0528a65096a14c4320814d21e23e1401a8d41044d01a604a80050cc6003c53284b50a6219041fe828302d21f2403c80690a5d019e04a800518ca299425a8531087e019c1fe816900f213142974079891e12345714067812a001429884b50cc6145421f8bdf055e299401a814d0ec61dcc2469270806b003c00680cb000a02540d78bdf055e30cc0528a650a62382c2488f850c6e339c0248cd30aca001a007cc7b17be001404a85310c820a8c01a8c651f3601e40338c4d01aa021c0508beb11b24c5c011800f012a00142988089045a10ca043c095035e30cc67384910112053201acbdf054602540d78c33075202940438ce71d0a06b438d8c4d046e3e9c01a4087842a18f439180ea808b1e44043803d008901e666d8067189a197404a81af186600147cd804319ce2f7c6268095000a31ec074890311c6301406680a114ca33945f593170046003c03c407f8ea64c7c21f404385720f6c00280951f360ec42988bdf0112053415a8bdf008601fc8384089800a025432080cd080e3392033c1ad012901160b08c8c801300140048033076a001c088864d1f360cb40488044807729940194009800a00247cd82c4801300cc00281111f360c8c0ec8009007602741b3858f00ce224c6464067800a3e6c044806680770024002800710822992004c005064604447cd81d900124e7c1da88b1035a00bc0d783ff07b604fc01d8c8d18a22f2c61c932518cd00ee0448bc71836316c62982b5024e0d348b14009800a0c8c0888f9b03b2027415980b30012163c047803b020248540f08141038e31f2059c005064604447cd81d90566002444981f718c9)) (q (ReplayFast.packedGroup 6 0x1a2403380490b46151c01e84810886036c07f800a800f1de48184001800a021c0288001000e0034035803f275e1d4c01b400d800e142c00084e700721b940068009284d00362548014800f000427384b500da021c0288091017a275c006800f012e00fc008801300321afc1358509000e031a00cc06d0002139c05e8051010e024425a89d7001a003c01f80970022004c8e880530012001c42b8056800f022c2848035003200c400380f08027029c3748857000e0064029400f87b601cc1228251263e00da000c4b5010e014404880db0186012c02089d7010e014406180db009601049d7806b0a16000402380db00760024a07800f09321b949e4400f80761884016833d001e0024055806d0166007c00d83fd002500b6043802c8003216442e800102660ff43ab86e515c5011e02880c301b6012c0208091009201340238789067a47d2026c04b00a2031c004805d0bee167c219833d2771011e024808700a2030c06d804b0082091c03680b9003e1522020c00d0736038c062811b009100de1ed8087076202ec9b184eb05a6038a011c0db096e0152009c039119a008c0098ac1061d004e0098741008200dc47440458012150c29f85f6807b00242a2803c808702a403790311c722332017c0f5005d01060bd8041027204a48534041a142024c95a4037802620b4412817a806700cc09880931fad00ce73981291ccd00be16f9048805304c407a402181be0122004c09d0011007e054809500f5006e01081330091004e07480132502024c9424013827204c49464003803a000c46685a5003e00cc04e85a1003605cc038823900a203bc04181510026010200dc0030b4a00cc00e801b0b52057c0ac80290046057446680ef119a053420a8061036100a660480d305ce013c11780b5005d008e014802322ee04c48bc4033803a00242fb402fa31200ca004c0090015008e01480d5012645d200fc01b0b16006c1e180228037000c00e801f0036059c017401b80d201dc00f80030b4a007404e85a90b4216ac01b8045008608e4069801b010e001c9e98952803708e442b81b106da006c0ba819d009a0cbc065841501b101162d5809d003a0cf46c390dd03620db41c2837b015e043c1734043803a000c2d28077013a16ac01b801f00864f4c05f4043810e0674041836d0036013201bc8cd085e105c9e980871b0e0db406e401f803a000c02584330d2e23ac86784db019e007c2d580c1003a000c03285170226007c04e8056803f0074a0a8069009610cc34b88eb219e136c03280cf119a05942fb8175006e021c272814f07220e0c00f8846805f02fc217401381ce004a011c01d0bed000e9a380390b52058c0018005033a02b200fc0d706cd000e00e8039122e23ac2d48d4d0d261c1400f85f700b60aec0ee80050092008c7ac8e6b03d6000a011c0231ce6051c7314023812605247e1401f803a00e448b88eb0b52353434985b50e0a01d42fb93bb108e138c066401d803a0294007401d814602843838047003a028404680a30072027c4cd801f0046006c01783e5002d00be16591fd1dd5007e05080470146023400e809f003e266c00b401f81460db40508047011a007404f803900d2029498883e503f63ccc09d8749008601140d8817319f604dc1dc802f003e074404c401d814a003c00e405d8ac6023c313833b0135007602385630ade028404680a3011e001400e885713360174089886b06de083426c824f0702189c02f808902050076002801d02e6158c051808f025e005a00ec0050146005c00e81b0803f022400f40e9a10241fc094908481bb010404181510891002e007800a81b701b403f91f281b30dbc10680fd22d204a48b34029805240f206ac139025240f2068c36f068e0db2067c08f00da433a066c0490009027e106836f004500f62a085f6806b01cc04f4015802a00f400a80352122045c84d4035802a04c40a4929e806700d401940cba60e00ca064c1690065022e0458032818f04540194049809200ca061c0c7006502fe2678032817b10fc01940b7891200ca059c22d006500c60188032800f001c01940af9dbe00ca056ce5d006502ae74280328153198401940a58bbe00ca051c5ed006502862f58032813b179c01940958bca00ca048c6630065023e31f8032811319940194087835a00ca03fc531006501ee342803280ef19fc01940718c8a00ca036c641006501a633d8032801709e400580f880b300cc29886630f920a0c21f402d805a00ca02ad317006501460d7803280871f0c0684041820a042c6f7403d827a0494079908c806f21643398626806b190425c4015802a4a8c84781352539005601a8015023e4ac201ad099023a428a017c0d906dd00a681f81292075008e01480230292051c8424029a4ee42040aa928c804741f4049927a803f01dc436400f8066003c0058009000a198c0d780290c82101c29884dd110a010c6188c6319a20abc0a680a51caa23ec47080550211003e0d781ad0052003c66b8c49185e2f6c630801f19c60af402b931118ed007e00281af0052190400f80310156299442b8036801f00140d780290c82007c01880ab035a2994007803d000e00bc2b78035004500f60078029035a0eb402b8897008613543a1803c801f4c44445800e806f1c6c33184b5000e00ac2b540359ad64c5a00fc01f0052) (q (ReplayFast.packedGroup 4 0x36c025802501ca02dc00081b0800700ec00e800900fe12d400380bd001617dc001807d001e021436488cd15c603bc0178029006604a4024904f008a018c0df94590085000e01d8009003a002c2fb8007016e01fc25a809100da25ac06d804b11a2000466e88cd00ca000c57180ef06de00cc024841d0b3e048406894011621002e00380b70076002403f806d00160034008896b01b60004211836d06de04ec0658016802300ec003800b001a02f4004807f096a01f40078011041e0324121840f1f360fcc05880168023002c01d8007001202f403e800f093640c403f87790255003e05b807f00da4bec4688038801b02f405b801d0012003403e89ed004e0214011400d80fe01b44b580db11a212644f6400b800e01fc036805928b2002c01186d10102176c4b5400b80b202f405b803b001201fc03682c3010e00047e8896b00fa2b8a003c03b003a002403f84b500da0394003800b01b64bec0118251001a4c8c03c400d80da12d403f803b003a002407280070016036c97d825100461314991852e801700740049445090203842fb8003119a168c297838b07fa0342003c03b003a002407284b500da002c00388db0902019c0104007801600ec00e800901ca01fc25a806d25f6008ca36812b00ce012406f848d000d002e01d84b500da) (ReplayFast.packedGroup 0 0x500fe01b401d8009003a000c0ba817902e605dc015871b12d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33966 : (runProg 6 (evenMask 217) (s33966,get4 s33966 0) p33966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h83 h84 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3045,Z6656,(R u1 Z3 1)⟩,⟨(R u20 Z1003 20),(R Z3995 u72 72),Z7544,(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4859 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2300 45),Z5745,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3263,Z6831,(R Z163 u12 12)⟩,⟨Z1183,(R (R Z4116 u12 12) u76 76),Z7697,Z1183⟩,⟨Z1846,(R (R Z4981 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u80 Z2476 80),Z6022,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z372,Z3460,Z7010,Z372⟩,⟨Z1347,Z4414,Z1347,Z1347⟩,⟨(R u103 Z2015 103),Z5133,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6247,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z3707,Z7308,(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),Z4664,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2186,Z5539,Z2186,Z2186⟩,⟨Z2916,Z6460,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3063 64),Z6720,(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z4038 u72 72),(R Z7575 u83 83),(R u93 Z1083 93)⟩,⟨Z1749,(R (R Z4909 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u109 Z2324 109),Z5788,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,(R u64 Z3280 64),Z6853,Z247⟩,⟨(R u56 Z1210 56),Z4162,Z7735,(R u56 Z1210 56)⟩,⟨Z1862,(R (R Z5002 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u113 Z2513 113),Z6070,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z465,Z3530,Z7084,Z465⟩,⟨Z1375,Z4496,Z1375,Z1375⟩,⟨(R u56 Z2044 56),Z5216,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2748 56),Z6360,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u80 Z757 80),Z3738,Z7338,(R u80 Z757 80)⟩,⟨(R u29 Z1503 29),Z4699,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2219,Z5598,Z2219,Z2219⟩,⟨Z2970,Z6500,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3094,(R Z6793 u83 83),(R u65 Z63 65)⟩,⟨Z1127,(R (R Z4070 u12 12) u76 76),(R Z7630 u83 83),Z1127⟩,⟨(R u103 Z1796 103),(R (R Z4928 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2357 109),Z5954,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3335,Z6905,(R Z295 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4236,Z7810,(R (R Z1251 u72 72) u120 120)⟩,⟨Z1930,(R (R Z5023 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2550 113),Z6138,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3577,Z7135,(R Z509 u76 76)⟩,⟨(R Z1408 u83 83),Z4547,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2116 109),Z5426,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2786 u120 120),Z6392,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3830,Z7503,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),Z4732,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2241,Z5641,Z2241,Z2241⟩,⟨Z2991,Z6546,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3169 64),(R Z6811 u83 83),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z4095 u12 12) u76 76),Z7654,Z1148⟩,⟨Z1825,(R (R Z4963 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u109 Z2409 109),Z5990,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3395,Z6953,(R u103 Z341 103)⟩,⟨Z1321,Z4350,Z1321,Z1321⟩,⟨Z1966,(R (R Z5050 u12 12) u76 76),Z1966,Z1966⟩,⟨(R u49 Z2590 49),Z6188,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3641,(R Z7220 u83 83),(R Z559 u76 76)⟩,⟨Z1443,Z4599,Z1443,Z1443⟩,⟨Z2161,Z5474,Z2161,Z2161⟩,⟨(R u56 Z2846 56),(R Z6428 u83 83),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u20 Z941 20),Z3868,Z7524,(R u20 Z941 20)⟩,⟨(R u93 Z1590 93),(R Z4755 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2270,Z5708,Z2270,Z2270⟩,⟨Z3025,Z6596,Z3025,Z3025⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3049,Z6668,(R u1 Z16 1)⟩,⟨(R u20 Z1007 20),(R Z4002 u72 72),Z7550,(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4870 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2312 45),Z5752,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u64 Z3268 64),Z6835,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1196 u83 83),Z4122,Z7702,(R Z1196 u83 83)⟩,⟨Z1850,(R (R Z4988 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u49 Z2492 49),Z6035,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3465,Z7017,(R Z379 u16 16)⟩,⟨Z1354,Z4435,Z1354,Z1354⟩,⟨(R u103 Z2021 103),Z5143,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6270,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z710 80),Z3715,Z7312,(R u80 Z710 80)⟩,⟨(R u93 Z1491 93),Z4670,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2193,Z5549,Z2193,Z2193⟩,⟨(R u113 Z2933 113),Z6468,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3068,Z6736,(R u65 Z34 65)⟩,⟨Z1107,(R Z4047 u72 72),(R Z7581 u83 83),Z1107⟩,⟨Z1755,(R (R Z4914 u12 12) u76 76),Z1755,Z1755⟩,⟨Z2329,Z5815,Z2329,Z2329⟩⟩,⟨⟨Z263,(R u64 (R u56 Z3284 56) 64),Z6863,Z263⟩,⟨(R u56 (R u20 Z1214 20) 56),Z4183,Z7748,(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1866,(R (R Z5007 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u113 Z2517 113),Z6078,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z479,Z3536,Z7088,Z479⟩,⟨Z1382,Z4510,Z1382,Z1382⟩,⟨(R u56 Z2049 56),Z5240,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2768,Z6368,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z806 80),Z3759,Z7390,(R u80 Z806 80)⟩,⟨(R u29 Z1508 29),Z4704,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2224,Z5605,Z2224,Z2224⟩,⟨Z2976,Z6512,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3101 u128 128),Z6797,(R u65 Z67 65)⟩,⟨Z1133,(R (R Z4076 u12 12) u76 76),Z7636,Z1133⟩,⟨Z1800,(R (R Z4934 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u109 Z2361 109),Z5962,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3352,Z6910,(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),Z4247,Z7846,(R u29 Z1255 29)⟩,⟨Z1940,(R (R Z5028 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2554 113),Z6148,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z525,Z3595,Z7177,Z525⟩,⟨Z1413,Z4552,Z1413,Z1413⟩,⟨Z2133,Z5438,Z2133,Z2133⟩,⟨(R u103 Z2827 103),(R Z6405 u83 83),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u20 Z895 20),Z3843,Z7507,(R u20 Z895 20)⟩,⟨(R u29 Z1555 29),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2245,Z5658,Z2245,Z2245⟩,⟨Z2995,Z6556,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3205 u128 128),(R Z6815 u83 83),(R u1 Z104 1)⟩,⟨Z1158,(R (R Z4099 u12 12) u76 76),Z7662,Z1158⟩,⟨Z1829,(R (R Z4967 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5998,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3413,(R Z6959 u83 83),(R u103 Z345 103)⟩,⟨Z1328,Z4366,Z1328,Z1328⟩,⟨Z1971,Z5060,Z1971,Z1971⟩,⟨(R u113 Z2604 113),Z6204,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3647,Z7240,(R Z563 u76 76)⟩,⟨(R Z1462 u76 76),Z4611,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2171,Z5496,Z2171,Z2171⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6436 u83 83),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u20 Z991 20),Z3880,Z7529,(R u20 Z991 20)⟩,⟨(R u93 Z1594 93),(R Z4802 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2276,Z5718,Z2276,Z2276⟩,⟨Z3030,Z6612,Z3030,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3053 64),Z6680,(R u65 Z21 65)⟩,⟨(R u20 Z1015 20),(R Z4011 u72 72),Z7559,(R u20 Z1015 20)⟩,⟨Z1712,(R Z4896 u72 72),Z1712,Z1712⟩,⟨(R u109 Z2316 109),Z5769,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 (R u56 Z3272 56) 64),Z6841,(R u1 Z195 1)⟩,⟨Z1201,Z4135,Z7709,Z1201⟩,⟨Z1854,(R (R Z4992 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2505 49),Z6048,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3501,Z7039,(R u65 Z434 65)⟩,⟨Z1358,Z4452,Z1358,Z1358⟩,⟨(R u103 Z2025 103),Z5160,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2713 113),Z6286,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z722,Z3724,Z7317,Z722⟩,⟨(R u93 Z1495 93),Z4676,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2199,Z5574,Z2199,Z2199⟩,⟨Z2946,Z6476,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3072,Z6742,(R u1 Z38 1)⟩,⟨Z1116,(R (R Z4052 u12 12) u76 76),(R Z7589 u83 83),Z1116⟩,⟨Z1761,(R (R Z4919 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u45 Z2333 45),Z5842,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z272,Z3320,Z6876,Z272⟩,⟨(R u20 Z1218 20),Z4202,Z7769,(R u20 Z1218 20)⟩,⟨Z1870,(R (R Z5012 u12 12) u76 76),Z1870,Z1870⟩,⟨Z2522,Z6106,Z2522,Z2522⟩⟩,⟨⟨Z491,Z3563,(R Z7096 u83 83),Z491⟩,⟨Z1386,Z4531,Z1386,Z1386⟩,⟨(R u103 Z2058 103),Z5279,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2778,Z6372,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3765,(R Z7492 u83 83),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),Z4722,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2232,Z5615,Z2232,Z2232⟩,⟨Z2983,Z6524,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 (R u29 Z3121 29) 45),Z6801,(R u65 Z71 65)⟩,⟨Z1137,(R (R Z4080 u12 12) u76 76),Z7640,Z1137⟩,⟨Z1815,(R (R Z4953 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u109 Z2365 109),Z5974,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z305,Z3372,Z6921,Z305⟩,⟨(R u93 Z1292 93),Z4316,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1947,(R (R Z5040 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u113 Z2558 113),Z6156,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3615,Z7205,(R Z536 u12 12)⟩,⟨(R u20 Z1418 20),Z4567,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2150,Z5454,Z2150,Z2150⟩,⟨Z2831,(R Z6412 u83 83),Z2831,Z2831⟩⟩,⟨⟨Z927,Z3850,Z7513,Z927⟩,⟨(R u29 Z1566 29),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2253,Z5688,Z2253,Z2253⟩,⟨Z2999,Z6574,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3209,Z6821,(R u65 Z125 65)⟩,⟨Z1169,(R (R Z4103 u12 12) u76 76),Z7674,Z1169⟩,⟨Z1833,(R (R Z4972 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6006,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z356,Z3427,Z6974,Z356⟩,⟨Z1333,Z4386,Z1333,Z1333⟩,⟨Z1975,Z5097,Z1975,Z1975⟩,⟨(R Z2626 u83 83),Z6216,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3671,Z7249,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),Z4619,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2177,Z5507,Z2177,Z2177⟩,⟨(R u56 Z2856 56),(R Z6444 u83 83),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u20 Z995 20),(R (R (R Z3974 u12 12) u72 72) u76 76),Z7534,(R u20 Z995 20)⟩,⟨Z1637,(R Z4827 u72 72),Z1637,Z1637⟩,⟨Z2285,Z5723,Z2285,Z2285⟩,⟨Z3034,Z6630,Z3034,Z3034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3058 64),Z6696,(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R Z4027 u72 72),(R Z7570 u83 83),(R u93 Z1070 93)⟩,⟨Z1734,(R (R Z4904 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u109 Z2320 109),Z5780,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3276 64),Z6848,(R u65 Z226 65)⟩,⟨(R u56 Z1205 56),Z4146,Z7725,(R u56 Z1205 56)⟩,⟨Z1858,(R (R Z4997 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2509 113),Z6055,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3510,Z7056,(R u65 Z447 65)⟩,⟨Z1368,Z4478,Z1368,Z1368⟩,⟨(R u103 Z2029 103),Z5184,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2731,Z6353,Z2731,Z2731⟩⟩,⟨⟨(R Z748 u16 16),Z3730,(R Z7330 u83 83),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),Z4687,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2211,Z5580,Z2211,Z2211⟩,⟨Z2965,Z6484,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3087,Z6754,(R u1 Z42 1)⟩,⟨Z1121,(R (R Z4062 u12 12) u76 76),(R Z7606 u83 83),Z1121⟩,⟨(R Z1787 u39 39),(R (R Z4924 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2337 45),Z5866,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z291,Z3326,Z6890,Z291⟩,⟨Z1229,Z4218,Z7784,Z1229⟩,⟨(R u109 Z1906 109),(R (R Z5018 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2528 49),(R Z6118 u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z505,Z3569,Z7116,Z505⟩,⟨Z1393,Z4542,Z1393,Z1393⟩,⟨Z2083,Z5305,Z2083,Z2083⟩,⟨(R Z2782 u120 120),Z6378,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3774,(R Z7496 u83 83),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),Z4727,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2237,Z5633,Z2237,Z2237⟩,⟨Z2987,Z6538,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u109 (R u93 Z3147 93) 109),(R Z6807 u83 83),(R u1 Z90 1)⟩,⟨Z1144,(R (R Z4086 u12 12) u76 76),Z7645,Z1144⟩,⟨Z1821,(R (R Z4957 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u45 Z2386 45),Z5982,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3384,Z6949,(R Z322 u39 39)⟩,⟨Z1309,Z4327,Z1309,Z1309⟩,⟨Z1956,(R (R Z5045 u12 12) u76 76),Z1956,Z1956⟩,⟨(R u49 Z2579 49),Z6180,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z554,Z3633,Z7209,Z554⟩,⟨Z1426,Z4588,Z1426,Z1426⟩,⟨Z2156,Z5459,Z2156,Z2156⟩,⟨(R u56 Z2841 56),(R Z6420 u83 83),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z931 u84 84),Z3856,Z7517,(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2266 u12 12),Z5699,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3018,Z6582,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z141,(R Z3258 u128 128),Z6826,Z141⟩,⟨Z1173,(R (R Z4111 u12 12) u76 76),Z7690,Z1173⟩,⟨Z1837,(R (R Z4977 u12 12) u76 76),Z1837,Z1837⟩,⟨(R Z2457 u16 16),Z6014,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z363,Z3454,Z6979,Z363⟩,⟨Z1342,Z4399,Z1342,Z1342⟩,⟨(R u103 Z2008 103),Z5121,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6228,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3677,Z7266,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z4654,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2182,Z5526,Z2182,Z2182⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6452,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u20 Z999 20),(R Z3983 u72 72),Z7540,(R u20 Z999 20)⟩,⟨(R u80 Z1644 80),(R Z4843 u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2293 u76 76),Z5737,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3041,Z6640,Z3041,Z3041⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3046,Z6660,(R u1 Z4 1)⟩,⟨(R u20 Z1004 20),(R Z3996 u72 72),Z7546,(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4866 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2303 45),Z5746,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R u64 Z3265 64),Z6832,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1184,(R (R Z4118 u12 12) u76 76),Z7698,Z1184⟩,⟨Z1847,(R (R Z4982 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u80 Z2479 80),Z6024,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z374 u16 16),Z3462,Z7011,(R Z374 u16 16)⟩,⟨Z1348,Z4418,Z1348,Z1348⟩,⟨(R u103 Z2016 103),Z5138,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6252,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z695 u16 16),Z3708,Z7309,(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),Z4666,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2187,Z5540,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z6462,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3064 64),Z6723,(R u65 Z30 65)⟩,⟨Z1091,(R Z4039 u72 72),(R Z7576 u83 83),Z1091⟩,⟨Z1750,(R (R Z4910 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u109 Z2325 109),Z5797,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z256,(R u64 (R u56 Z3281 56) 64),Z6856,Z256⟩,⟨(R u56 Z1211 56),Z4172,Z7741,(R u56 Z1211 56)⟩,⟨Z1863,(R (R Z5003 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u113 Z2514 113),Z6072,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z469,Z3531,Z7085,Z469⟩,⟨Z1377,Z4502,Z1377,Z1377⟩,⟨Z2045,Z5217,Z2045,Z2045⟩,⟨(R u56 Z2749 56),Z6362,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u80 Z758 80),Z3741,Z7341,(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),Z4700,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2220,Z5599,Z2220,Z2220⟩,⟨Z2972,Z6504,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3098,Z6794,(R u65 Z64 65)⟩,⟨Z1128,(R (R Z4071 u12 12) u76 76),Z7633,Z1128⟩,⟨(R u103 Z1797 103),(R (R Z4930 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 Z2358 109),Z5956,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3337,Z6906,(R Z296 u72 72)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4242,Z7825,(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1931,(R (R Z5024 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2551 113),Z6140,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z510,Z3589,Z7146,Z510⟩,⟨(R Z1410 u83 83),Z4548,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2121 109),Z5432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,(R Z6401 u83 83),Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3833,Z7504,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1552,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1552,Z1552⟩,⟨Z2242,Z5645,Z2242,Z2242⟩,⟨Z2992,Z6548,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3183,(R Z6812 u83 83),(R u1 Z101 1)⟩,⟨Z1149,(R (R Z4096 u12 12) u76 76),Z7657,Z1149⟩,⟨Z1826,(R (R Z4964 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5992,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3397,Z6954,(R u103 Z342 103)⟩,⟨Z1322,Z4352,Z1322,Z1322⟩,⟨Z1967,(R (R Z5054 u12 12) u76 76),Z1967,Z1967⟩,⟨(R u49 Z2591 49),Z6192,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z560 u76 76),Z3642,Z7227,(R Z560 u76 76)⟩,⟨Z1446,Z4600,Z1446,Z1446⟩,⟨Z2164,Z5475,Z2164,Z2164⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6430 u83 83),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z954,Z3873,Z7525,Z954⟩,⟨(R u93 Z1591 93),(R Z4758 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2271,Z5710,Z2271,Z2271⟩,⟨Z3026,Z6604,Z3026,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3050,Z6674,(R u1 Z18 1)⟩,⟨(R u20 Z1008 20),(R Z4004 u72 72),Z7552,(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4873 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2313 109),Z5754,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R u64 (R u56 Z3269 56) 64),Z6836,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1197 u83 83),Z4123,Z7705,(R Z1197 u83 83)⟩,⟨Z1851,(R (R Z4989 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u49 Z2493 49),Z6036,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z406,Z3467,Z7019,Z406⟩,⟨Z1355,Z4442,Z1355,Z1355⟩,⟨(R u103 Z2022 103),Z5145,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2681,Z6272,Z2681,Z2681⟩⟩,⟨⟨(R u80 Z711 80),Z3716,Z7313,(R u80 Z711 80)⟩,⟨(R u93 Z1492 93),Z4671,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2196,Z5550,Z2196,Z2196⟩,⟨(R u113 Z2934 113),Z6470,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3069 64),Z6737,Z35⟩,⟨Z1108,(R Z4048 u72 72),(R Z7582 u83 83),Z1108⟩,⟨Z1756,(R (R Z4915 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u45 Z2330 45),Z5816,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z267,Z3317,Z6864,Z267⟩,⟨Z1215,Z4186,Z7749,Z1215⟩,⟨Z1867,(R (R Z5009 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u113 Z2518 113),Z6080,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3538,Z7089,(R Z481 u12 12)⟩,⟨Z1383,Z4518,Z1383,Z1383⟩,⟨(R u56 Z2050 56),Z5241,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2769,Z6369,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z807 80),Z3760,(R Z7489 u83 83),(R u80 Z807 80)⟩,⟨(R u29 Z1509 29),Z4706,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2225,Z5606,Z2225,Z2225⟩,⟨Z2978,Z6514,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3103 u128 128),Z6798,(R u65 Z68 65)⟩,⟨Z1134,(R (R Z4077 u12 12) u76 76),Z7637,Z1134⟩,⟨(R u103 Z1808 103),(R (R Z4935 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u109 Z2362 109),Z5964,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z300,Z3353,Z6911,Z300⟩,⟨(R u93 Z1281 93),Z4250,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,(R (R Z5036 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6150,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z531,Z3596,(R Z7202 u83 83),Z531⟩,⟨Z1414,Z4554,Z1414,Z1414⟩,⟨Z2136,Z5442,Z2136,Z2136⟩,⟨Z2828,(R Z6406 u83 83),Z2828,Z2828⟩⟩,⟨⟨Z900,Z3847,Z7508,Z900⟩,⟨(R u29 Z1556 29),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨Z2996,Z6560,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3206 u128 128),Z6818,(R u65 Z115 65)⟩,⟨Z1160,(R (R Z4100 u12 12) u76 76),Z7664,Z1160⟩,⟨Z1830,(R (R Z4968 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u109 Z2420 109),Z6000,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3417,(R Z6963 u83 83),(R u103 Z346 103)⟩,⟨Z1329,Z4370,Z1329,Z1329⟩,⟨Z1972,Z5067,Z1972,Z1972⟩,⟨(R u113 Z2612 113),Z6210,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z564,Z3649,Z7242,Z564⟩,⟨(R (R Z1463 u76 76) u84 84),Z4614,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2174,Z5500,Z2174,Z2174⟩,⟨(R u56 Z2852 56),(R Z6438 u83 83),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u20 Z992 20),Z3881,Z7531,(R u20 Z992 20)⟩,⟨(R u93 Z1595 93),(R Z4803 u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2279,Z5719,Z2279,Z2279⟩,⟨Z3031,Z6616,Z3031,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3055,Z6682,(R u65 Z22 65)⟩,⟨Z1042,(R Z4012 u72 72),Z7564,Z1042⟩,⟨Z1723,(R Z4901 u72 72),Z1723,Z1723⟩,⟨(R u109 Z2317 109),Z5771,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z206 1),(R u64 (R u56 Z3273 56) 64),Z6842,(R u1 Z206 1)⟩,⟨(R u20 Z1202 20),Z4139,Z7713,(R u20 Z1202 20)⟩,⟨Z1855,(R (R Z4993 u12 12) u76 76),Z1855,Z1855⟩,⟨(R u113 Z2506 113),(R Z6050 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3503,Z7041,(R u65 Z440 65)⟩,⟨Z1359,Z4458,Z1359,Z1359⟩,⟨(R u103 Z2026 103),Z5173,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2714 113),Z6288,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z724,Z3725,Z7318,Z724⟩,⟨(R u93 Z1496 93),Z4682,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2207,Z5576,Z2207,Z2207⟩,⟨Z2958,Z6478,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3080,Z6750,(R u1 Z39 1)⟩,⟨Z1117,(R (R Z4054 u12 12) u76 76),(R Z7590 u83 83),Z1117⟩,⟨Z1762,(R (R Z4920 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u45 Z2334 45),Z5845,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z281,Z3323,Z6878,Z281⟩,⟨(R u56 (R u20 Z1219 20) 56),Z4206,Z7770,(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1871,(R (R Z5014 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z502,Z3564,(R Z7101 u83 83),Z502⟩,⟨Z1389,Z4532,Z1389,Z1389⟩,⟨(R u103 Z2061 103),Z5300,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2779,Z6373,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3767,(R Z7493 u83 83),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),Z4723,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2233,Z5616,Z2233,Z2233⟩,⟨Z2984,Z6528,Z2984,Z2984⟩⟩⟩,⟨⟨⟨Z87,(R u45 (R u29 Z3124 29) 45),Z6802,Z87⟩,⟨Z1140,(R (R Z4082 u12 12) u76 76),Z7641,Z1140⟩,⟨Z1818,(R (R Z4954 u12 12) u76 76),Z1818,Z1818⟩,⟨Z2382,Z5976,Z2382,Z2382⟩⟩,⟨⟨Z306,Z3373,(R Z6946 u83 83),Z306⟩,⟨(R u93 Z1299 93),Z4318,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1948,(R (R Z5041 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2575,Z6170,Z2575,Z2575⟩⟩,⟨⟨(R Z537 u12 12),Z3619,Z7206,(R Z537 u12 12)⟩,⟨Z1420,Z4583,Z1420,Z1420⟩,⟨Z2151,Z5455,Z2151,Z2151⟩,⟨(R u103 Z2832 103),(R Z6414 u83 83),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z928,Z3852,Z7514,Z928⟩,⟨(R u29 Z1567 29),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2254,Z5691,Z2254,Z2254⟩,⟨Z3005,Z6576,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3211,Z6822,(R u65 Z127 65)⟩,⟨Z1170,(R (R Z4104 u12 12) u76 76),Z7680,Z1170⟩,⟨Z1834,(R (R Z4973 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u109 Z2424 109),Z6008,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z357,Z3430,Z6975,Z357⟩,⟨Z1335,Z4387,Z1335,Z1335⟩,⟨Z1976,Z5109,Z1976,Z1976⟩,⟨Z2628,Z6218,Z2628,Z2628⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3672,Z7253,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z4620,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2178,Z5508,Z2178,Z2178⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6449,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u20 Z996 20),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7535,(R u20 Z996 20)⟩,⟨(R u80 Z1638 80),(R Z4829 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2290 u76 76),Z5724,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3035,Z6632,Z3035,Z3035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3059 64),Z6713,(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z4028 u72 72),(R Z7571 u83 83),(R u93 Z1076 93)⟩,⟨Z1735,(R (R Z4906 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2321 109),Z5781,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u64 Z3277 64),Z6849,(R u65 Z227 65)⟩,⟨(R u20 Z1207 20),Z4151,Z7727,(R u20 Z1207 20)⟩,⟨Z1859,(R (R Z4999 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2510 113),Z6056,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3512,Z7057,(R u65 Z452 65)⟩,⟨Z1369,Z4479,Z1369,Z1369⟩,⟨Z2030,Z5185,Z2030,Z2030⟩,⟨Z2734,Z6354,Z2734,Z2734⟩⟩,⟨⟨Z750,Z3733,Z7332,Z750⟩,⟨Z1500,Z4688,Z1500,Z1500⟩,⟨Z2212,Z5591,Z2212,Z2212⟩,⟨Z2967,Z6486,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3088,Z6755,(R u1 Z44 1)⟩,⟨Z1122,(R (R Z4063 u12 12) u76 76),(R Z7612 u83 83),Z1122⟩,⟨(R Z1788 u39 39),(R (R Z4925 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u45 Z2338 45),Z5867,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z292,Z3327,Z6893,Z292⟩,⟨(R (R Z1248 u72 72) u84 84),Z4219,Z7789,(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5019 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2530 49),Z6122,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3572,Z7120,(R Z506 u76 76)⟩,⟨Z1396,Z4543,Z1396,Z1396⟩,⟨(R u45 Z2084 45),Z5310,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2783 u120 120),Z6380,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3823,(R Z7498 u83 83),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),Z4728,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2238,Z5635,Z2238,Z2238⟩,⟨Z2988,Z6540,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 (R u93 Z3150 93) 109),(R Z6808 u83 83),(R u1 Z91 1)⟩,⟨Z1145,(R (R Z4087 u12 12) u76 76),Z7646,Z1145⟩,⟨Z1822,(R (R Z4959 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u45 Z2394 45),Z5984,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3385,Z6950,(R Z323 u39 39)⟩,⟨Z1310,Z4334,Z1310,Z1310⟩,⟨Z1957,(R (R Z5046 u12 12) u76 76),Z1957,Z1957⟩,⟨(R u49 Z2587 49),(R Z6182 u83 83),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z556,Z3635,Z7210,Z556⟩,⟨(R u20 Z1428 20),Z4593,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2157,Z5463,Z2157,Z2157⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6422 u83 83),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z932 u84 84),Z3857,Z7519,(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2267 u12 12),Z5700,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3020,Z6584,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z3259 u128 128),Z6827,(R u20 Z147 20)⟩,⟨Z1177,(R (R Z4112 u12 12) u76 76),Z7691,Z1177⟩,⟨Z1838,(R (R Z4978 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u80 Z2468 80),Z6016,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z365,Z3455,Z6984,Z365⟩,⟨Z1343,Z4402,Z1343,Z1343⟩,⟨(R u103 Z2009 103),Z5122,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2662,(R Z6242 u83 83),Z2662,Z2662⟩⟩,⟨⟨Z671,Z3679,Z7272,Z671⟩,⟨(R u93 Z1484 93),Z4655,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2183,Z5527,Z2183,Z2183⟩,⟨(R u56 Z2863 56),Z6454,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u20 Z1000 20),(R Z3990 u72 72),Z7541,(R u20 Z1000 20)⟩,⟨(R u80 Z1646 80),(R Z4856 u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2294 u76 76),Z5741,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3042,Z6643,Z3042,Z3042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3047,Z6662,(R u1 Z5 1)⟩,⟨(R u20 Z1005 20),(R Z3998 u72 72),Z7547,(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4867 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2306 45),Z5750,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u64 (R u56 Z3266 56) 64),Z6833,(R (R Z189 u72 72) u76 76)⟩,⟨Z1190,(R (R Z4119 u12 12) u76 76),Z7699,Z1190⟩,⟨Z1848,(R (R Z4984 u12 12) u76 76),Z1848,Z1848⟩,⟨(R Z2482 u128 128),Z6030,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z377 u16 16),Z3463,Z7012,(R Z377 u16 16)⟩,⟨Z1349,Z4422,Z1349,Z1349⟩,⟨(R u103 Z2019 103),Z5141,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2678 u84 84),Z6256,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z696,Z3710,Z7310,Z696⟩,⟨(R u93 Z1489 93),Z4667,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2188,Z5541,Z2188,Z2188⟩,⟨(R u113 Z2927 113),Z6464,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3065 64),Z6725,(R u65 Z31 65)⟩,⟨Z1095,(R Z4043 u72 72),(R Z7578 u83 83),Z1095⟩,⟨Z1751,(R (R Z4911 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u109 Z2326 109),Z5800,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z261,(R u64 (R u56 Z3282 56) 64),Z6857,Z261⟩,⟨(R u20 Z1212 20),Z4178,Z7742,(R u20 Z1212 20)⟩,⟨Z1864,(R (R Z5005 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2515 113),Z6074,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z476,Z3533,Z7086,Z476⟩,⟨Z1380,Z4506,Z1380,Z1380⟩,⟨(R u56 Z2046 56),Z5229,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2750 56),Z6364,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u80 Z760 80),Z3756,Z7345,(R u80 Z760 80)⟩,⟨(R u29 Z1506 29),Z4702,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2222,Z5601,Z2222,Z2222⟩,⟨Z2973,Z6508,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3099 u128 128),Z6795,(R u65 Z65 65)⟩,⟨Z1131,(R (R Z4074 u12 12) u76 76),Z7634,Z1131⟩,⟨(R u103 Z1798 103),(R (R Z4931 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2359 109),Z5958,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3339,Z6907,(R Z297 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4243,Z7835,(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1936,(R (R Z5026 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2552 113),Z6142,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3591,Z7165,(R Z511 u76 76)⟩,⟨(R Z1411 u83 83),Z4550,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2122 109),Z5436,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2792 56),(R Z6402 u83 83),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z883,Z3837,Z7505,Z883⟩,⟨Z1553,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1553,Z1553⟩,⟨Z2243,Z5646,Z2243,Z2243⟩,⟨Z2993,Z6550,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3201,(R Z6813 u83 83),(R u1 Z102 1)⟩,⟨Z1154,(R (R Z4097 u12 12) u76 76),Z7660,Z1154⟩,⟨Z1827,(R (R Z4965 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u109 Z2411 109),Z5994,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z343,Z3399,Z6955,Z343⟩,⟨Z1323,Z4358,Z1323,Z1323⟩,⟨Z1968,(R (R Z5055 u12 12) u76 76),Z1968,Z1968⟩,⟨(R u113 Z2602 113),Z6196,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3644,Z7234,(R Z561 u76 76)⟩,⟨Z1452,Z4603,Z1452,Z1452⟩,⟨Z2165,Z5476,Z2165,Z2165⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6432 u83 83),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z962,Z3875,Z7526,Z962⟩,⟨(R u93 Z1592 93),(R Z4799 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2273,Z5715,Z2273,Z2273⟩,⟨Z3028,Z6608,Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3051,Z6676,(R u65 Z19 65)⟩,⟨(R u20 Z1009 20),(R Z4006 u72 72),Z7554,(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4883 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2314 109),Z5760,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R u64 Z3270 64),Z6839,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1199 u83 83),Z4131,Z7706,(R Z1199 u83 83)⟩,⟨Z1852,(R (R Z4990 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2494 49),Z6038,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3498,Z7022,(R u1 Z408 1)⟩,⟨Z1356,Z4447,Z1356,Z1356⟩,⟨(R u103 Z2023 103),Z5158,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2682 49),Z6274,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z712 80),Z3718,Z7314,(R u80 Z712 80)⟩,⟨(R u93 Z1493 93),Z4672,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2197,Z5567,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z6472,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3070 64),Z6738,(R u1 Z36 1)⟩,⟨Z1111,(R (R Z4050 u12 12) u76 76),(R Z7583 u83 83),Z1111⟩,⟨Z1759,(R (R Z4916 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u45 Z2331 45),Z5840,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z269,Z3318,Z6866,Z269⟩,⟨(R u56 Z1216 56),Z4187,Z7751,(R u56 Z1216 56)⟩,⟨Z1868,(R (R Z5010 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u113 Z2519 113),Z6082,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3540,Z7092,(R Z483 u12 12)⟩,⟨Z1384,Z4519,Z1384,Z1384⟩,⟨(R Z2052 u39 39),Z5253,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2770,Z6370,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z813 80),Z3761,(R Z7490 u83 83),(R u80 Z813 80)⟩,⟨(R u29 Z1510 29),Z4707,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2229,Z5607,Z2229,Z2229⟩,⟨Z2979,Z6516,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3104 u128 128),Z6799,(R u65 Z69 65)⟩,⟨Z1135,(R (R Z4078 u12 12) u76 76),Z7638,Z1135⟩,⟨(R u103 Z1809 103),(R (R Z4936 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u109 Z2363 109),Z5966,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z302,Z3355,Z6913,Z302⟩,⟨(R u93 Z1286 93),Z4251,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1945,(R (R Z5037 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2556 113),Z6152,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3613,Z7203,(R Z533 u12 12)⟩,⟨(R u20 Z1415 20),Z4556,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2144,Z5449,Z2144,Z2144⟩,⟨(R u103 Z2829 103),(R Z6408 u83 83),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z901,Z3848,Z7509,Z901⟩,⟨(R u29 Z1564 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2248,Z5667,Z2248,Z2248⟩,⟨Z2997,Z6564,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3207 u128 128),Z6819,(R u65 Z116 65)⟩,⟨Z1161,(R (R Z4101 u12 12) u76 76),Z7667,Z1161⟩,⟨Z1831,(R (R Z4969 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u109 Z2421 109),Z6002,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3420,(R Z6967 u83 83),(R Z347 u72 72)⟩,⟨Z1330,Z4374,Z1330,Z1330⟩,⟨Z1973,Z5089,Z1973,Z1973⟩,⟨(R u113 Z2613 113),Z6212,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3651,Z7246,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4615,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2175,Z5501,Z2175,Z2175⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6440 u83 83),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u20 Z993 20),Z3882,Z7532,(R u20 Z993 20)⟩,⟨Z1606,(R Z4815 u72 72),Z1606,Z1606⟩,⟨Z2280,Z5720,Z2280,Z2280⟩,⟨Z3032,Z6620,Z3032,Z3032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3056,Z6684,(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R Z4015 u72 72),(R Z7567 u83 83),(R u29 Z1044 29)⟩,⟨Z1729,(R Z4902 u72 72),Z1729,Z1729⟩,⟨(R u109 Z2318 109),Z5772,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z207 1),(R u64 Z3274 64),Z6843,(R u1 Z207 1)⟩,⟨Z1203,Z4142,Z7715,Z1203⟩,⟨Z1856,(R (R Z4995 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u113 Z2507 113),(R Z6052 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3505,Z7054,(R u65 Z441 65)⟩,⟨Z1360,Z4462,Z1360,Z1360⟩,⟨(R u103 Z2027 103),Z5180,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2719 113),(R Z6350 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z745 u16 16),Z3726,(R Z7320 u83 83),(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),Z4683,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2209,Z5578,Z2209,Z2209⟩,⟨Z2959,Z6480,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3082,(R Z6751 u83 83),(R u1 Z40 1)⟩,⟨Z1118,(R (R Z4055 u12 12) u76 76),(R Z7591 u83 83),Z1118⟩,⟨Z1763,(R (R Z4922 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u45 Z2335 45),Z5850,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z282,Z3324,Z6887,Z282⟩,⟨(R u56 (R u20 Z1220 20) 56),Z4211,Z7773,(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5015 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2525 49),Z6114,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z503,Z3566,Z7110,Z503⟩,⟨Z1390,Z4534,Z1390,Z1390⟩,⟨Z2067,Z5302,Z2067,Z2067⟩,⟨Z2780,Z6374,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3771,(R Z7494 u83 83),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1530 93),Z4724,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2235,Z5618,Z2235,Z2235⟩,⟨Z2985,Z6534,Z2985,Z2985⟩⟩⟩,⟨⟨⟨Z88,(R u45 (R u29 Z3125 29) 45),Z6803,Z88⟩,⟨Z1142,(R (R Z4083 u12 12) u76 76),Z7643,Z1142⟩,⟨Z1819,(R (R Z4955 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u45 Z2383 45),(R Z5978 u83 83),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z308,Z3375,Z6947,Z308⟩,⟨Z1304,Z4322,Z1304,Z1304⟩,⟨Z1950,(R (R Z5042 u12 12) u76 76),Z1950,Z1950⟩,⟨(R u49 Z2576 49),Z6172,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z550,Z3620,Z7207,Z550⟩,⟨(R u20 Z1422 20),Z4584,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2152,Z5457,Z2152,Z2152⟩,⟨(R u103 Z2833 103),(R Z6416 u83 83),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z929,Z3854,Z7515,Z929⟩,⟨(R u29 Z1568 29),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2256,Z5696,Z2256,Z2256⟩,⟨Z3006,Z6578,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 Z3216 64),Z6823,(R u65 Z129 65)⟩,⟨Z1171,(R (R Z4109 u12 12) u76 76),Z7688,Z1171⟩,⟨Z1835,(R (R Z4974 u12 12) u76 76),Z1835,Z1835⟩,⟨Z2435,Z6010,Z2435,Z2435⟩⟩,⟨⟨Z359,Z3451,Z6976,Z359⟩,⟨Z1336,Z4394,Z1336,Z1336⟩,⟨(R u103 Z2004 103),Z5110,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2645 56),Z6220,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3674,Z7257,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z4651,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2180,Z5515,Z2180,Z2180⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6450,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u20 Z997 20),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7537,(R u20 Z997 20)⟩,⟨(R u80 Z1640 80),(R Z4835 u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2291 u76 76),Z5735,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3037,Z6634,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3060,(R Z6718 u83 83),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R Z4030 u72 72),(R Z7572 u83 83),(R u93 Z1077 93)⟩,⟨Z1736,(R (R Z4907 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u109 Z2322 109),Z5786,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u64 (R u56 Z3278 56) 64),Z6850,(R u65 Z232 65)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z4152,Z7733,(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1860,(R (R Z5000 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2511 113),Z6062,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3527,(R Z7082 u83 83),Z455⟩,⟨Z1370,Z4486,Z1370,Z1370⟩,⟨(R u56 Z2042 56),Z5186,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2742,Z6356,Z2742,Z2742⟩⟩,⟨⟨(R u80 Z755 80),Z3735,Z7335,(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),Z4691,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2217,Z5593,Z2217,Z2217⟩,⟨Z2968,Z6488,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3092,Z6756,(R u1 Z45 1)⟩,⟨Z1124,(R (R Z4066 u12 12) u76 76),(R Z7613 u83 83),Z1124⟩,⟨Z1789,(R (R Z4926 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u45 Z2339 45),Z5868,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z293,Z3328,Z6903,Z293⟩,⟨(R (R Z1249 u84 84) u120 120),Z4226,Z7797,(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5020 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2532 49),Z6124,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3574,Z7128,(R Z507 u76 76)⟩,⟨Z1402,Z4544,Z1402,Z1402⟩,⟨(R u109 Z2110 109),Z5420,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2784 u120 120),Z6382,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3827,Z7501,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z4730,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2239,Z5636,Z2239,Z2239⟩,⟨Z2989,Z6542,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u109 (R u93 Z3151 93) 109),(R Z6809 u83 83),(R u1 Z92 1)⟩,⟨Z1146,(R (R Z4088 u12 12) u76 76),Z7647,Z1146⟩,⟨Z1823,(R (R Z4960 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u45 Z2395 45),Z5986,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z325 u39 39),Z3392,Z6951,(R Z325 u39 39)⟩,⟨Z1315,Z4336,Z1315,Z1315⟩,⟨Z1962,(R (R Z5048 u12 12) u76 76),Z1962,Z1962⟩,⟨(R u49 Z2588 49),(R Z6184 u83 83),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z557,Z3637,(R Z7215 u83 83),Z557⟩,⟨(R u20 Z1431 20),Z4594,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2158,Z5468,Z2158,Z2158⟩,⟨(R u56 Z2843 56),(R Z6424 u83 83),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z933 u84 84),Z3861,Z7522,(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2268 u12 12),Z5701,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3021,Z6588,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z3260 u128 128),Z6829,(R u20 Z153 20)⟩,⟨Z1178,(R (R Z4114 u12 12) u76 76),Z7692,Z1178⟩,⟨Z1839,(R (R Z4979 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u80 Z2470 80),Z6018,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z366,Z3456,Z6987,Z366⟩,⟨Z1344,Z4404,Z1344,Z1344⟩,⟨(R u103 Z2010 103),Z5126,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2668,(R Z6244 u83 83),Z2668,Z2668⟩⟩,⟨⟨(R Z692 u16 16),Z3689,Z7285,(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z4656,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2184,Z5536,Z2184,Z2184⟩,⟨Z2893,Z6456,Z2893,Z2893⟩⟩,⟨⟨(R u20 Z1001 20),(R Z3991 u72 72),Z7542,(R u20 Z1001 20)⟩,⟨(R u80 Z1649 80),(R Z4857 u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2297 45),Z5742,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,Z6648,Z3043,Z3043⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3048,Z6664,(R u1 Z9 1)⟩,⟨(R u20 Z1006 20),(R Z4000 u72 72),Z7549,(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4869 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2307 45),Z5751,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u64 Z3267 64),Z6834,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1195 u83 83),(R (R Z4120 u12 12) u76 76),Z7700,(R Z1195 u83 83)⟩,⟨Z1849,(R (R Z4986 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u49 Z2490 49),Z6034,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3464,Z7014,(R Z378 u16 16)⟩,⟨Z1353,Z4432,Z1353,Z1353⟩,⟨(R u103 Z2020 103),Z5142,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6262,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z708 80),Z3712,Z7311,(R u80 Z708 80)⟩,⟨(R u93 Z1490 93),Z4668,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2189,Z5545,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6466,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3066,(R Z6735 u83 83),(R u65 Z32 65)⟩,⟨Z1096,(R Z4046 u72 72),(R Z7580 u83 83),Z1096⟩,⟨Z1754,(R (R Z4912 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u109 Z2328 109),Z5814,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z262,(R u64 Z3283 64),Z6860,Z262⟩,⟨(R u20 Z1213 20),Z4179,Z7744,(R u20 Z1213 20)⟩,⟨Z1865,(R (R Z5006 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u113 Z2516 113),Z6075,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z478,Z3534,Z7087,Z478⟩,⟨Z1381,Z4507,Z1381,Z1381⟩,⟨(R u56 Z2047 56),Z5230,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2754,Z6366,Z2754,Z2754⟩⟩,⟨⟨Z776,Z3758,Z7348,Z776⟩,⟨(R u29 Z1507 29),Z4703,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2223,Z5603,Z2223,Z2223⟩,⟨Z2975,Z6510,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3100 u128 128),Z6796,(R u65 Z66 65)⟩,⟨Z1132,(R (R Z4075 u12 12) u76 76),Z7635,Z1132⟩,⟨Z1799,(R (R Z4932 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u109 Z2360 109),Z5960,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z298,Z3351,Z6909,Z298⟩,⟨Z1254,Z4246,Z7844,Z1254⟩,⟨Z1937,(R (R Z5027 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2553 113),Z6144,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z3594,Z7174,Z512⟩,⟨(R Z1412 u83 83),Z4551,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2128 109),Z5437,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2796 56),(R Z6404 u83 83),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u20 Z894 20),Z3842,Z7506,(R u20 Z894 20)⟩,⟨(R u29 Z1554 29),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2244,Z5652,Z2244,Z2244⟩,⟨Z2994,Z6552,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3202,(R Z6814 u83 83),(R u1 Z103 1)⟩,⟨Z1155,(R (R Z4098 u12 12) u76 76),Z7661,Z1155⟩,⟨Z1828,(R (R Z4966 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u109 Z2412 109),Z5996,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3401,Z6956,(R u103 Z344 103)⟩,⟨Z1327,Z4362,Z1327,Z1327⟩,⟨Z1969,(R (R Z5056 u12 12) u76 76),Z1969,Z1969⟩,⟨(R u113 Z2603 113),Z6200,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3645,Z7239,(R Z562 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4604,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2166,Z5489,Z2166,Z2166⟩,⟨(R u56 Z2850 56),(R Z6434 u83 83),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u20 Z990 20),Z3879,Z7528,(R u20 Z990 20)⟩,⟨(R u93 Z1593 93),(R Z4800 u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2274,Z5716,Z2274,Z2274⟩,⟨Z3029,Z6610,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3052,Z6678,(R u65 Z20 65)⟩,⟨(R u20 Z1014 20),(R Z4007 u72 72),Z7558,(R u20 Z1014 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4889 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2315 109),Z5768,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,(R u64 Z3271 64),Z6840,Z194⟩,⟨(R Z1200 u83 83),Z4134,Z7707,(R Z1200 u83 83)⟩,⟨Z1853,(R (R Z4991 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2498 49),Z6046,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z429,Z3500,Z7029,Z429⟩,⟨Z1357,Z4450,Z1357,Z1357⟩,⟨(R u103 Z2024 103),Z5159,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2708 113),Z6284,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z714,Z3719,Z7315,Z714⟩,⟨(R u93 Z1494 93),Z4675,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2198,Z5572,Z2198,Z2198⟩,⟨Z2942,Z6474,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3071 64),Z6740,(R u1 Z37 1)⟩,⟨Z1114,(R (R Z4051 u12 12) u76 76),(R Z7585 u83 83),Z1114⟩,⟨Z1760,(R (R Z4918 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u45 Z2332 45),Z5841,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z270,Z3319,Z6871,Z270⟩,⟨(R u56 Z1217 56),Z4198,Z7761,(R u56 Z1217 56)⟩,⟨Z1869,(R (R Z5011 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z6084,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3542,(R Z7095 u83 83),(R Z485 u12 12)⟩,⟨Z1385,Z4527,Z1385,Z1385⟩,⟨(R u103 Z2057 103),Z5265,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2777,Z6371,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z819 80),Z3763,(R Z7491 u83 83),(R u80 Z819 80)⟩,⟨(R u93 Z1527 93),Z4708,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2230,Z5612,Z2230,Z2230⟩,⟨Z2982,Z6520,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u45 (R u29 Z3115 29) 45),Z6800,(R u65 Z70 65)⟩,⟨Z1136,(R (R Z4079 u12 12) u76 76),Z7639,Z1136⟩,⟨(R u103 Z1810 103),(R (R Z4952 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u109 Z2364 109),Z5968,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z303,Z3359,Z6918,Z303⟩,⟨(R u93 Z1287 93),Z4314,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1946,(R (R Z5039 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2557 113),Z6154,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3614,Z7204,(R Z534 u12 12)⟩,⟨Z1417,Z4564,Z1417,Z1417⟩,⟨Z2145,Z5452,Z2145,Z2145⟩,⟨(R u103 Z2830 103),(R Z6410 u83 83),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z926,Z3849,Z7512,Z926⟩,⟨(R u29 Z1565 29),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2250,Z5678,Z2250,Z2250⟩,⟨Z2998,Z6572,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3208 u128 128),Z6820,(R u65 Z118 65)⟩,⟨Z1167,(R (R Z4102 u12 12) u76 76),Z7670,Z1167⟩,⟨Z1832,(R (R Z4970 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6004,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z354,Z3422,Z6971,Z354⟩,⟨Z1332,Z4379,Z1332,Z1332⟩,⟨Z1974,Z5096,Z1974,Z1974⟩,⟨(R u113 Z2615 113),Z6214,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3656,Z7248,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1465 u76 76) u84 84),Z4618,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2176,Z5502,Z2176,Z2176⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z6442 u83 83),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u20 Z994 20),Z3885,Z7533,(R u20 Z994 20)⟩,⟨(R Z1627 u16 16),(R Z4816 u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2282,Z5722,Z2282,Z2282⟩,⟨Z3033,Z6624,Z3033,Z3033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3057 64),Z6692,(R u65 Z24 65)⟩,⟨(R u29 Z1051 29),(R Z4016 u72 72),(R Z7568 u83 83),(R u29 Z1051 29)⟩,⟨Z1733,(R Z4903 u72 72),Z1733,Z1733⟩,⟨(R u109 Z2319 109),Z5773,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u64 (R u56 Z3275 56) 64),Z6845,(R u65 Z221 65)⟩,⟨Z1204,Z4143,Z7724,Z1204⟩,⟨Z1857,(R (R Z4996 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u113 Z2508 113),Z6054,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3506,(R Z7055 u83 83),(R u65 Z446 65)⟩,⟨Z1362,Z4466,Z1362,Z1362⟩,⟨(R u103 Z2028 103),Z5182,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2720 113),(R Z6352 u83 83),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z747 u16 16),Z3729,(R Z7321 u83 83),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),Z4686,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2210,Z5579,Z2210,Z2210⟩,⟨Z2962,Z6482,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3086,Z6753,(R u1 Z41 1)⟩,⟨Z1119,(R (R Z4056 u12 12) u76 76),(R Z7599 u83 83),Z1119⟩,⟨Z1765,(R (R Z4923 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u45 Z2336 45),Z5861,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z290,Z3325,Z6889,Z290⟩,⟨(R u56 Z1221 56),Z4215,Z7776,(R u56 Z1221 56)⟩,⟨(R u109 Z1905 109),(R (R Z5016 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2527 49),Z6116,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z504,Z3568,Z7112,Z504⟩,⟨Z1392,Z4535,Z1392,Z1392⟩,⟨(R (R Z2082 u72 72) u120 120),Z5304,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2781 u120 120),Z6375,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3773,(R Z7495 u83 83),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1531 93),Z4726,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2236,Z5620,Z2236,Z2236⟩,⟨Z2986,Z6536,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 (R u93 Z3141 93) 109),(R Z6806 u83 83),(R u1 Z89 1)⟩,⟨Z1143,(R (R Z4084 u12 12) u76 76),Z7644,Z1143⟩,⟨Z1820,(R (R Z4956 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u45 Z2385 45),(R Z5980 u83 83),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z314,Z3382,Z6948,Z314⟩,⟨Z1307,Z4326,Z1307,Z1307⟩,⟨Z1951,(R (R Z5044 u12 12) u76 76),Z1951,Z1951⟩,⟨(R u49 Z2578 49),Z6178,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z551,Z3632,Z7208,Z551⟩,⟨(R u20 Z1424 20),Z4587,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2154,Z5458,Z2154,Z2154⟩,⟨(R Z2835 u120 120),(R Z6418 u83 83),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z930 u84 84),Z3855,Z7516,(R Z930 u84 84)⟩,⟨(R u29 Z1569 29),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2263,Z5697,Z2263,Z2263⟩,⟨Z3009,Z6580,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3237,Z6825,(R Z139 u83 83)⟩,⟨Z1172,(R (R Z4110 u12 12) u76 76),Z7689,Z1172⟩,⟨Z1836,(R (R Z4976 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u64 Z2452 64),Z6012,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z360,Z3452,Z6977,Z360⟩,⟨Z1337,Z4395,Z1337,Z1337⟩,⟨(R u103 Z2006 103),Z5118,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 (R u20 Z2646 20) 56),Z6224,(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3675,Z7259,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z4652,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2181,Z5516,Z2181,Z2181⟩,⟨(R u56 Z2859 56),Z6451,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u20 Z998 20),(R Z3979 u72 72),Z7539,(R u20 Z998 20)⟩,⟨Z1643,(R Z4837 u72 72),Z1643,Z1643⟩,⟨(R Z2292 u76 76),Z5736,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3038,Z6636,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3062,Z6719,(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R Z4032 u72 72),(R Z7573 u83 83),(R u93 Z1082 93)⟩,⟨Z1737,(R (R Z4908 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u109 Z2323 109),Z5787,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z244,(R u64 (R u56 Z3279 56) 64),Z6851,Z244⟩,⟨Z1209,Z4155,Z7734,Z1209⟩,⟨Z1861,(R (R Z5001 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u113 Z2512 113),Z6066,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3528,Z7083,Z459⟩,⟨Z1374,Z4494,Z1374,Z1374⟩,⟨Z2043,Z5209,Z2043,Z2043⟩,⟨(R u56 Z2747 56),Z6358,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u80 Z756 80),Z3737,Z7337,(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),Z4698,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2218,Z5596,Z2218,Z2218⟩,⟨Z2969,Z6496,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3093,Z6758,(R u65 Z62 65)⟩,⟨Z1125,(R (R Z4067 u12 12) u76 76),(R Z7625 u83 83),Z1125⟩,⟨(R Z1791 u39 39),(R (R Z4927 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 Z2356 109),Z5872,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3333,(R Z6904 u83 83),(R Z294 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4231,Z7805,(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1924,(R (R Z5022 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2549 113),Z6134,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3575,Z7130,(R Z508 u76 76)⟩,⟨(R Z1407 u83 83),Z4546,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2115 109),Z5425,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z6384,Z2785,Z2785⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3829,Z7502,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z4731,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2240,Z5637,Z2240,Z2240⟩,⟨Z2990,Z6544,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3158,(R Z6810 u83 83),(R u1 Z99 1)⟩,⟨Z1147,(R (R Z4094 u12 12) u76 76),Z7648,Z1147⟩,⟨Z1824,(R (R Z4961 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u45 Z2398 45),Z5988,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z340,Z3393,Z6952,Z340⟩,⟨Z1316,Z4347,Z1316,Z1316⟩,⟨Z1963,(R (R Z5049 u12 12) u76 76),Z1963,Z1963⟩,⟨(R u49 Z2589 49),Z6186,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z558,Z3639,(R Z7216 u83 83),Z558⟩,⟨Z1440,Z4595,Z1440,Z1440⟩,⟨Z2159,Z5472,Z2159,Z2159⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6426 u83 83),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z934,Z3866,Z7523,Z934⟩,⟨(R u93 Z1583 93),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2269,Z5707,Z2269,Z2269⟩,⟨Z3023,Z6592,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3261 u128 128),Z6830,(R u20 Z160 20)⟩,⟨Z1182,(R (R Z4115 u12 12) u76 76),Z7694,Z1182⟩,⟨Z1845,(R (R Z4980 u12 12) u76 76),Z1845,Z1845⟩,⟨(R u80 Z2474 80),Z6020,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z369,Z3458,Z6994,Z369⟩,⟨Z1345,Z4410,Z1345,Z1345⟩,⟨(R u103 Z2013 103),Z5132,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2675 u120 120),Z6246,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z693 u16 16),Z3691,(R Z7307 u83 83),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z4662,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2185,Z5537,Z2185,Z2185⟩,⟨(R u49 Z2895 49),Z6458,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u20 Z1002 20),(R Z3992 u72 72),Z7543,(R u20 Z1002 20)⟩,⟨(R Z1654 u128 128),(R Z4858 u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2299 45),Z5744,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,Z6654,Z3044,Z3044⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33966 ok33966)
