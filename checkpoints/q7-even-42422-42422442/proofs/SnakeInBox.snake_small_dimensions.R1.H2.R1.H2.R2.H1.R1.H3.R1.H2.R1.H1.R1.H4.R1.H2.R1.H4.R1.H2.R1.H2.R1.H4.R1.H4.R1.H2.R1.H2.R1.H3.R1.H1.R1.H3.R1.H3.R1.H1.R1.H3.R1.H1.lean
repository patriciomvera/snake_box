import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 8707836055084459556872) (lf 57349)) (node (lf 3154485291) (lf 1135012667535679552) (lf 9076843028238220197958) (lf 3154485291)) (node (lf 1663171) (lf 900814488709169196) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 1130533257969762312) (lf 942147) (lf 942147))) (node (node (lf 109960357789828) (lf 3342661) (lf 9076473702282449567758) (lf 109960357789828)) (node (lf 4362477615) (lf 94568469331996) (lf 4362477615) (lf 4362477615)) (node (lf 119310502109321) (lf 139649654702126) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 1044920335634071572) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087519248516) (lf 3408255) (lf 8781388851895389683734) (lf 954862087519248516)) (node (lf 65424633159703) (lf 8855220868584682405918) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 9298077853035035983936) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192090799) (lf 1130511270421233712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15033680028) (lf 1597480) (lf 7305739406784581795878) (lf 15033680028)) (node (lf 4362575901) (lf 12080021544) (lf 4362575901) (lf 4362575901)) (node (lf 1007711) (lf 1144030862041055310) (lf 1007711) (lf 1007711)) (node (lf 69826975260727) (lf 792708304429219848) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335443) (lf 3440925) (lf 792714901499052044) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 1080976073842098252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 9298113870836938735660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 107762541953036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154370575) (lf 3359067) (lf 8781397854696597929998) (lf 3154370575)) (node (lf 1080969475564880044) (lf 7527172387765978988572) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7315628109) (lf 963869282075787316) (lf 7315628109) (lf 7315628109)) (node (lf 15906726091) (lf 972862741730230294) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870386419851410) (lf 918823944650850332) (lf 7969876227838769135638) (lf 963870386419851410)) (node (lf 135802505322663) (lf 105563719991326) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 138551351017536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 1130512370469748792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88255274378863047984037892) (lf 1080958479508570156) (lf 8707691961886615994416) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 954873077803057192) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 117661971955796) (lf 1663131) (lf 1663131)) (node (lf 1144050111280365750) (lf 8559955857719852957704) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 1071946878649925644) (lf 11074183301)) (node (lf 61026049810471) (lf 1135023665269669972) (lf 61026049810471) (lf 61026049810471)) (node (lf 963880284776317062) (lf 8264961095818015064110) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 1130493675953225742) (lf 16443613413) (lf 16443613413))) (node (node (lf 122889) (lf 3309929) (lf 8560262105793049591822) (lf 122889)) (node (lf 64325255864341) (lf 9298113862040845713436) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583948877) (lf 7822284278442500816950) (lf 7583948877) (lf 7583948877)) (node (lf 132507057873101) (lf 972867689868099620) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1261056277933637640) (lf 864777994370547742) (lf 7305703376888051138596) (lf 1261056277933637640)) (node (lf 4362543157) (lf 9371954882630858309662) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 116561655005256) (lf 135804116164759) (lf 135804116164759)) (node (lf 1085498367919587504) (lf 1130537660042870852) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88859811120685952352403462) (lf 864790095440904244) (lf 8781695110963702595632) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 131948912164904) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 138552827412566) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 8560027915313891016712) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 972886377069330444) (lf 13355786375)) (node (lf 131403384971407) (lf 17046986878) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047028805) (lf 963865983540903982) (lf 7047028805) (lf 7047028805)) (node (lf 7986798631) (lf 1130534357884059662) (lf 7986798631) (lf 7986798631))) (node (node (lf 1946329107) (lf 3162487) (lf 7969786154746709934100) (lf 1946329107)) (node (lf 134702591025301) (lf 918821190502776862) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 8855401025763917086774) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 1130512369261789222) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302559) (lf 1144003926154002462) (lf 8707755005684329529380) (lf 1302559)) (node (lf 1548443) (lf 819750793317302312) (lf 1548443) (lf 1548443)) (node (lf 6510288981) (lf 8855392030659290234956) (lf 6510288981) (lf 6510288981)) (node (lf 13724904574675183108148) (lf 1130537661385048152) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 57727649128487) (lf 1135007172595253302) (lf 8707908139066776682552) (lf 57727649128487)) (node (lf 12953575609) (lf 1135039055815114792) (lf 12953575609) (lf 12953575609)) (node (lf 17114603743) (lf 1130481580922486792) (lf 17114603743) (lf 17114603743)) (node (lf 17114833137) (lf 8781442887394336833544) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 9076842994153359736840) (lf 1106053)) (node (lf 15772000427) (lf 918844288233209928) (lf 9076861052532334362712) (lf 15772000427)) (node (lf 97926681115943860034904130) (lf 9371846803936382615596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 85221680726028) (lf 1990885) (lf 1990885))) (node (node (lf 13422895236) (lf 3260743) (lf 7231862345302922264590) (lf 13422895236)) (node (lf 62126769446957) (lf 7084360458003596869660) (lf 62126769446957) (lf 62126769446957)) (node (lf 972888033719779464) (lf 7527136372163099492404) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960348811304) (lf 1130537656821645332) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5838725143) (lf 3539327) (lf 6789194535126662774806) (lf 5838725143)) (node (lf 93696104703966975552176150) (lf 7527082316872943042590) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510599237829) (lf 1080969471202017344) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203773485231) (lf 1130522265537675312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15033958556) (lf 810742501865848876) (lf 8781478932684030279718) (lf 15033958556)) (node (lf 8389107765) (lf 12214255656) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 1144031961552699470) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 1062924286097981448) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 872488965) (lf 3359007) (lf 747680004065902604) (lf 872488965)) (node (lf 103915728511141) (lf 117660831105102) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 8855446056262632734764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 118757658394636) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 3408225) (lf 8560081961807954444302) (lf 96217938911371)) (node (lf 3691421747) (lf 7896125283639350624284) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 116560312827956) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 1071941933532561430) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675913) (lf 954852741669879836) (lf 8560262110191096102934) (lf 1543675913)) (node (lf 9076653869361651925142) (lf 112160789856286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 7822338331533634011208) (lf 52232775720983) (lf 52232775720983)) (node (lf 7584194609) (lf 1130531062167699512) (lf 7584194609) (lf 7584194609))) (node (node (lf 125906229502117) (lf 1144008874291871788) (lf 7969876242132420296752) (lf 125906229502117)) (node (lf 4362592311) (lf 13422362664) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 6493929528659879837704) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1105927) (lf 3391789) (lf 972868784883023884) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 15033172003) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1646665) (lf 105564793733166) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1130500273023090702) (lf 16443547813) (lf 16443547813))) (node (node (lf 401421) (lf 3244397) (lf 9076861011850404134926) (lf 401421)) (node (lf 93091568007182266614972436) (lf 9371909845535072895004) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 794703) (lf 9371810780636921724982) (lf 794703) (lf 794703)) (node (lf 130307900154029) (lf 1062939682415673380) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286299) (lf 86866653634590) (lf 8781442902787499622436) (lf 1286299)) (node (lf 105565532897460) (lf 9372080983420424912926) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 123158724870216) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896947) (lf 1130531063107223622) (lf 7986896947) (lf 7986896947))) (node (node (lf 127005875298439) (lf 954870335466537012) (lf 7969876246530466807864) (lf 127005875298439)) (node (lf 17114325175) (lf 1008922871206674472) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 9372026976508780085344) (lf 14832738461) (lf 14832738461)) (node (lf 16980484285) (lf 6789149491433807593480) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 1062968266563715084) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 86871887822876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57729259970569) (lf 1135002771931119662) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 738675560972320788) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801187861) (lf 3449251) (lf 7969822183543728963604) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 10603528222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 123157516910646) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 1130531060959739942) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399822) (lf 109955995164712) (lf 9002983975657512042532) (lf 10551960982613777399822)) (node (lf 1564827) (lf 95662746484776) (lf 1564827) (lf 1564827)) (node (lf 119311441764553) (lf 9371909871923351961676) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461525) (lf 1130538761970434152) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31339370061861) (lf 918839882200670272) (lf 9076861034940148318264) (lf 31339370061861)) (node (lf 12953559217) (lf 1144052852273938472) (lf 12953559217) (lf 12953559217)) (node (lf 17114587295) (lf 1130494775062216712) (lf 17114587295) (lf 17114587295)) (node (lf 17114734785) (lf 8560117987306438590472) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 675618010907656204) (lf 1597573)) (node (lf 8633859947400709554314) (lf 13423370312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 9298077842039919706156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 90170355646476) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3244369) (lf 8707601871202370748430) (lf 13624500363)) (node (lf 7583703081) (lf 7822239228152575868956) (lf 7583703081) (lf 7583703081)) (node (lf 1044953874296242312) (lf 105565196386356) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 792718756635082774) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118208171532435) (lf 89620666974236) (lf 8781442895090918227990) (lf 118208171532435)) (node (lf 135802505339063) (lf 7527091324072197799966) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307415701) (lf 116561118134336) (lf 119311307415701) (lf 119311307415701)) (node (lf 1080995317913796782) (lf 1130533260654116912) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 352291) (lf 918828892922937388) (lf 8781541983078813581350) (lf 352291)) (node (lf 12953559221) (lf 954868679756480552) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1144037459110920270) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 6789041405042750504968) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 1044917583901540364) (lf 2483134469)) (node (lf 1062946280693907620) (lf 1335374) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 98531217785703672605851654) (lf 131952938975276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 129752774836236) (lf 7315693605) (lf 7315693605))) (node (node (lf 95667109314694) (lf 3539297) (lf 7305739393590442262542) (lf 95667109314694)) (node (lf 12282388627) (lf 963856087936253980) (lf 12282388627) (lf 12282388627)) (node (lf 129757137707210) (lf 8855446060660679245876) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792478765) (lf 1130494776941264932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5972877321) (lf 10469531676) (lf 6789149506826970382372) (lf 5972877321)) (node (lf 1515577) (lf 1080950779504345118) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 954873077803106376) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107185) (lf 1130538758749208632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1026915284114751620) (lf 1008901984982138926) (lf 8560181059691454447664) (lf 1026915284114751620)) (node (lf 4228309039) (lf 954875276826345512) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 138552693194836) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 8559964864919107715080) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 1071953475719790604) (lf 2617368583)) (node (lf 105015240155303) (lf 1135030262339436640) (lf 105015240155303) (lf 105015240155303)) (node (lf 40136939708425) (lf 7822320302841473335342) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1130511268139532302) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3244399) (lf 7969669061156398088212) (lf 10134659219)) (node (lf 99517816152213) (lf 9371954881531346681884) (lf 99517816152213) (lf 99517816152213)) (node (lf 925773) (lf 9371846809433940754486) (lf 925773) (lf 925773)) (node (lf 139104396091565) (lf 1130537657895387172) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1286173) (lf 1008913529518686238) (lf 7969822192339821985828) (lf 1286173)) (node (lf 516157) (lf 900814488306286632) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 139651399532616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275))) (node (node (lf 1035927981061849222) (lf 12080144436) (lf 7969885253729721565240) (lf 1035927981061849222)) (node (lf 9371810785588483047582) (lf 1080981565829988392) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523620447) (lf 138554572243056) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 8707610875103090622472) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1122313) (lf 3506497) (lf 6051198666989325418510) (lf 1122313)) (node (lf 8781505959233624260750) (lf 918820090991149084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57730333745161) (lf 117659421818926) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 792718756500865044) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 3391869) (lf 9076861015148939018260) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 8264916051025648255006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 138550679928886) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438324303) (lf 1130534359494672422) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12819095695) (lf 5234819107) (lf 8781713118765142343716) (lf 12819095695)) (node (lf 2056371) (lf 11677319208) (lf 2056371) (lf 2056371)) (node (lf 119311374647496) (lf 9371954907919625748556) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041812513980628) (lf 1130537662861443182) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 57728185999397) (lf 963875879145463872) (lf 8560262135479863541828) (lf 57728185999397)) (node (lf 1581241) (lf 95669054717996) (lf 1581241) (lf 1581241)) (node (lf 1843421) (lf 1130504670667014152) (lf 1843421) (lf 1843421)) (node (lf 16980385985) (lf 9076626821371245559816) (lf 16980385985) (lf 16980385985))))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 891790796242665484) (lf 1597575)) (node (lf 59926672416805) (lf 954875284275494988) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377215173) (lf 11543363628) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 96767425511436) (lf 1925315) (lf 1925315))) (node (node (lf 5167620109) (lf 3424599) (lf 6494001589552452780046) (lf 5167620109)) (node (lf 132504104607919) (lf 7822284264148849655836) (lf 132504104607919) (lf 132504104607919)) (node (lf 1053954476615417994) (lf 109963242962996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957033582792) (lf 882790749182656534) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 118209782210711) (lf 810737553593761820) (lf 7969822184643240591382) (lf 118209782210711)) (node (lf 100617327796375) (lf 100066161770526) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 9298167925027583557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 1130537658700693552) (lf 1974385) (lf 1974385))) (node (node (lf 1400995) (lf 954857689941966892) (lf 7231952435987167510576) (lf 1400995)) (node (lf 12685058221) (lf 1135012667535654952) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 16912449614) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 5534689829625983565832) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 882795691481792524) (lf 4630814725)) (node (lf 1433647) (lf 139648916504654) (lf 1433647) (lf 1433647)) (node (lf 118210990497927) (lf 8264952088618760306734) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 138005219033100) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739465) (lf 3260771) (lf 8707745986390446866446) (lf 1006739465)) (node (lf 1482805) (lf 1134992876326469660) (lf 1482805) (lf 1482805)) (node (lf 5302181903) (lf 131953475846196) (lf 5302181903) (lf 5302181903)) (node (lf 68726792429645) (lf 1130504672546062372) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5973155861) (lf 878296495940796446) (lf 8560036937906308562980) (lf 5973155861)) (node (lf 35737953558569) (lf 117658348077086) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 13422411848) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 1130531062973005892) (lf 16175177961) (lf 16175177961))) (node (node (lf 30239724216359) (lf 11677491246) (lf 8707836077074692112432) (lf 30239724216359)) (node (lf 8523341871) (lf 1144026463994478632) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 123159664394326) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 6789140484234552836104) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 1044936275599491084) (lf 4765048839)) (node (lf 131404458762415) (lf 16107462768) (lf 131404458762415) (lf 131404458762415)) (node (lf 57730333745223) (lf 7822338317239982850094) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 1130531059349127182) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3195253) (lf 8560027921910960783380) (lf 14161207443)) (node (lf 103916265447573) (lf 9372080982320913285148) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473472877428808) (lf 1008906378532208694) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 130307497500845) (lf 828753601303609382) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606860) (lf 10940039198) (lf 9002839860469435924516) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 1080958476085461032) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 1080976068271784012) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 1130531064315183192) (lf 2007157) (lf 2007157))) (node (node (lf 22542605918217) (lf 1008906383028650038) (lf 8560262128882793775160) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 15033172008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604047) (lf 138004682096667) (lf 8523604047) (lf 8523604047)) (node (lf 17114783983) (lf 7231916385199915925512) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 598025) (lf 3195205) (lf 6789077437138304417806) (lf 598025)) (node (lf 3288719405) (lf 1080949679992406044) (lf 3288719405) (lf 3288719405)) (node (lf 128107668906183) (lf 9298167915131978907694) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 1130511268542185492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810733704834072708) (lf 3506557) (lf 7231862349700968775702) (lf 810733704834072708)) (node (lf 65424767508503) (lf 7379481342685233922078) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 109964048269376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438094895) (lf 828759098861748272) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15100797085) (lf 123156241842216) (lf 7305703377987562766374) (lf 15100797085)) (node (lf 9224227824150015983770) (lf 98961281417256) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761939) (lf 963886874261880910) (lf 761939) (lf 761939)) (node (lf 9298262528114529304756) (lf 666607512983797768) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 57727649128457) (lf 1080969471201927232) (lf 8781695121958818873412) (lf 57727649128457)) (node (lf 614467) (lf 105564659515436) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1130522262853320712) (lf 942181) (lf 942181)) (node (lf 139654889996480) (lf 8707745983091911983112) (lf 139654889996480) (lf 139654889996480)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 9076770936559321677832) (lf 548869)) (node (lf 7181033515) (lf 1144019869408149568) (lf 9076861042636729712710) (lf 7181033515)) (node (lf 1728707) (lf 7822320301741961707564) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1130534357481406472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 3162439) (lf 6125057700878335901710) (lf 109960357789828)) (node (lf 7583703087) (lf 7895990175650529263644) (lf 7583703087) (lf 7583703087)) (node (lf 128106595131529) (lf 7896026217641687826484) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 1130531059751780372) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1237015) (lf 3441023) (lf 9076536757075279380502) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 95668115193886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307530389) (lf 9371864829330008408128) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735783) (lf 891809493645049904) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 123158188507292) (lf 138549404860456) (lf 7969822193439333613606) (lf 123158188507292)) (node (lf 8389140541) (lf 900819985864507432) (lf 8389140541) (lf 8389140541)) (node (lf 778267) (lf 1008923970718318670) (lf 778267) (lf 778267)) (node (lf 65428660084791) (lf 828737101985054728) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1597587) (lf 3473693) (lf 828743699054886924) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 13690830915) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7822338331541218279556) (lf 8855401020266358947884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 138001863180300) (lf 1876069) (lf 1876069))) (node (node (lf 5301854223) (lf 3391835) (lf 6789194530728616263694) (lf 5301854223)) (node (lf 131954281685166) (lf 900805692616146972) (lf 131954281685166) (lf 131954281685166)) (node (lf 7315496973) (lf 1008905279020580916) (lf 7315496973) (lf 7315496973)) (node (lf 15906726059) (lf 1044920335768289302) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870385950048390) (lf 918841536836894748) (lf 9076680872263355498518) (lf 963870385950048390)) (node (lf 135801968320663) (lf 900806792127774750) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 139650862661696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584210993) (lf 972878684984377400) (lf 7584210993) (lf 7584210993))) (node (node (lf 88255274414891845003001860) (lf 11544059948) (lf 8781478938181588418608) (lf 88255274414891845003001860)) (node (lf 16980091037) (lf 963880277192015912) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 9371909876321398472788) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280234678) (lf 9002677715489687502856) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 1098968476816801804) (lf 13221666949)) (node (lf 61026049777679) (lf 1080981569252753494) (lf 61026049777679) (lf 61026049777679)) (node (lf 1035937878814244998) (lf 100067235512366) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 747682759824424974) (lf 15906676933) (lf 15906676933))) (node (node (lf 401423) (lf 3342697) (lf 8781623034677966864398) (lf 401423)) (node (lf 64324987297813) (lf 9371900838335818137628) (lf 64324987297813) (lf 64324987297813)) (node (lf 647245) (lf 8265006136212335362102) (lf 647245) (lf 647245)) (node (lf 132507057873069) (lf 1130522264732368932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1261056277933621256) (lf 900809546275553310) (lf 7969786163542802956324) (lf 1261056277933621256)) (node (lf 3825639465) (lf 131951999451166) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068487) (lf 8265105225299742343240) (lf 135804653068487) (lf 135804653068487)) (node (lf 1990771) (lf 1130538759554515012) (lf 1990771) (lf 1990771))) (node (node (lf 100617059360903) (lf 918833290969448500) (lf 8781713125362212110384) (lf 100617059360903)) (node (lf 17114341567) (lf 639016) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 139652339056726) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 8707601867903835865096) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 1044943972181000204) (lf 10134610055)) (node (lf 131404458746023) (lf 17046683715) (lf 131404458746023) (lf 131404458746023)) (node (lf 4899512329) (lf 1008901980485697582) (lf 4899512329) (lf 4899512329)) (node (lf 6912794663) (lf 1130537656418992142) (lf 6912794663) (lf 6912794663))) (node (node (lf 3557007381) (lf 3252619) (lf 8781442893991406600212) (lf 3557007381)) (node (lf 103915996881045) (lf 86866653413406) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 117659958689846) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 972868789379727398) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10551816850382935736334) (lf 94568939094056) (lf 9076689887159191650340) (lf 10551816850382935736334)) (node (lf 2056381) (lf 864786790262095912) (lf 2056381) (lf 2056381)) (node (lf 6510288969) (lf 116561923440716) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 1130533264412213352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31338833174537) (lf 1144014371850010678) (lf 8781695115361749106744) (lf 31338833174537)) (node (lf 12953575609) (lf 1144046255204073512) (lf 12953575609) (lf 12953575609)) (node (lf 15101321375) (lf 738675560167014408) (lf 15101321375) (lf 15101321375)) (node (lf 17114833121) (lf 7231952413996934955016) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8781713103371979554824) (lf 1138821)) (node (lf 11745452171) (lf 109964249645128) (lf 8781713156148537688168) (lf 11745452171)) (node (lf 97926090784102505085681668) (lf 8265060173910305767468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 137998238859276) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3293511) (lf 7305649321597894688782) (lf 1006739467)) (node (lf 7583703085) (lf 7527082315773431414812) (lf 7583703085) (lf 7583703085)) (node (lf 1044945627757707400) (lf 864790089736650804) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960214593576) (lf 1130538756333289492) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5838921751) (lf 109962102112323) (lf 7305703369191469744150) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 98966650126366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007239381) (lf 12885540928) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773452463) (lf 1044931880975925296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1335331) (lf 819749701120606252) (lf 9002839861568947552294) (lf 1335331)) (node (lf 4094009373) (lf 900825483422728232) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1080987063388209230) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386258998) (lf 6051171642093026263048) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 792716001010696204) (lf 2483101701)) (node (lf 130304007577765) (lf 123156241842254) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630279) (lf 123156845821996) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 138003205521420) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3440993) (lf 8781442890692871716878) (lf 96217938911367)) (node (lf 12282405043) (lf 8265060165114212745244) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097464516) (lf 8855401024664405458996) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234301610) (lf 1107970730551590934) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825393685) (lf 954848888547205148) (lf 8707908120375079010326) (lf 3825393685)) (node (lf 9076626847213796245654) (lf 9371864810638310735902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 8265060189303468556360) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161841) (lf 1130533261190987832) (lf 7584161841) (lf 7584161841))) (node (node (lf 125906229436549) (lf 864786796906020910) (lf 8560172052492199690288) (lf 125906229436549)) (node (lf 4362592303) (lf 1135017065582231592) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 131955623329876) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 6789077433839769534472) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 828759092217905164) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 15033720928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4899528773) (lf 9371810776238875213870) (lf 4899528773) (lf 4899528773)) (node (lf 15369543845) (lf 828747553117241358) (lf 15369543845) (lf 15369543845))) (node (node (lf 401417) (lf 3342701) (lf 6051207677487115059220) (lf 401417)) (node (lf 93091568025198314593222676) (lf 8855446047466539712540) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 925775) (lf 900819986267308086) (lf 925775) (lf 925775)) (node (lf 132507057823949) (lf 1130533259848810532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1302683) (lf 954849988058832926) (lf 9002803831672416895012) (lf 1302683)) (node (lf 105565532897460) (lf 783720896249823272) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 9371954905720602493000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 1062958374113345606) (lf 16577896691) (lf 16577896691))) (node (node (lf 819750800901554310) (lf 963869287243235380) (lf 8560172056890246201400) (lf 819750800901554310)) (node (lf 12819226783) (lf 1080980466318344232) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 138553498501216) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 7231871349203642138632) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 1062977062656868364) (lf 13355901063)) (node (lf 8781442908838841073806) (lf 810733698323644444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7047159881) (lf 116559910174766) (lf 7047159881) (lf 7047159881)) (node (lf 15638257831) (lf 1130493676355878932) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 3187075) (lf 8560117993903508357140) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 6420241643651337650206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 9298167919530025418806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574799) (lf 1062940781927301158) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546511) (lf 109964249595944) (lf 9076770951952484466724) (lf 10671546511)) (node (lf 2056383) (lf 963865983540641832) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 8855446073854818779212) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664461493) (lf 1071986464089030764) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26940786647049) (lf 105564055650368) (lf 7969885260326791331908) (lf 26940786647049)) (node (lf 1581245) (lf 7084333445201925619756) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 792718755695558664) (lf 1843297) (lf 1843297)) (node (lf 17114603713) (lf 8707691939896383438856) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 738668406630367244) (lf 1138823)) (node (lf 1417261) (lf 112155421147171) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 954857684640317484) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 137999715434508) (lf 1892547) (lf 1892547))) (node (node (lf 909820593553129611) (lf 3391829) (lf 8781388847497343172622) (lf 909820593553129611)) (node (lf 7583834161) (lf 7896026204447548293148) (lf 7583834161) (lf 7583834161)) (node (lf 15772262603) (lf 7527172400960118521908) (lf 15772262603) (lf 15772262603)) (node (lf 131957033582820) (lf 1130500273559961622) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 118209782145171) (lf 774708756574732316) (lf 9076590800270807924758) (lf 118209782145171)) (node (lf 101717107859607) (lf 7896026205547059920926) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771093) (lf 8855401031261475225664) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788374702) (lf 1071953478740197424) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 417827) (lf 918841537910636588) (lf 8560262118987189125158) (lf 417827)) (node (lf 12953559213) (lf 1008911876090232872) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 16107044942) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 7969633025762309292040) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 747687700647411724) (lf 4630618117)) (node (lf 1062952877965025450) (lf 639043) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 98531217821732469624815622) (lf 138550008840236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 138004547862540) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115988618) (lf 3162467) (lf 7969822180245194080270) (lf 95668115988618)) (node (lf 16308953267) (lf 1008892084881047580) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464516) (lf 123157382692916) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 792723704772952100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5973155863) (lf 1134992876326379548) (lf 7231871364596804927524) (lf 5973155863)) (node (lf 35737953558581) (lf 10603839518) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 963880277192065096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194345) (lf 891820488761327684) (lf 16175194345) (lf 16175194345))) (node (node (lf 1026919682161262724) (lf 1008913530592428078) (lf 8707755012281399296048) (lf 1026919682161262724)) (node (lf 4228309023) (lf 1008918473160097832) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 139652204838996) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 8707538817509052563464) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 882806686598234124) (lf 4764852231)) (node (lf 97318524477583) (lf 1144037461594194016) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973286983) (lf 7896107279136445759534) (lf 5973286983) (lf 5973286983)) (node (lf 7986815079) (lf 891797947900542990) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3285391) (lf 6493992585651732906004) (lf 12013707411)) (node (lf 134702322573477) (lf 131951865233436) (lf 134702322573477) (lf 134702322573477)) (node (lf 794697) (lf 7896125297933001785398) (lf 794697) (lf 794697)) (node (lf 132507057627309) (lf 1130538757407031332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10478020865789331144716) (lf 1080953531370700830) (lf 8560118002699601379364) (lf 10478020865789331144716)) (node (lf 499755) (lf 94563234840616) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 9372081006510169096264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 1130537660177088582) (lf 16577880243) (lf 16577880243))) (node (node (lf 8486322024707295297670) (lf 1144013269854871604) (lf 8560181064089500958776) (lf 8486322024707295297670)) (node (lf 1581121) (lf 14362001448) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 139654083887216) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 8781397851398063046664) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2751537159) (lf 3522881) (lf 6789068429939049660430) (lf 2751537159)) (node (lf 1450033) (lf 954848888546983964) (lf 1450033) (lf 1450033)) (node (lf 119310502125765) (lf 9371909855430677545006) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 1130500273425743892) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 3416479) (lf 6125057705276382412822) (lf 117108525670533)) (node (lf 1499191) (lf 94568603549726) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 9372080996614564446262) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 1130537658029604902) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14966579343) (lf 10939383848) (lf 9076861023945032040484) (lf 14966579343)) (node (lf 1400987) (lf 1135002771930857512) (lf 1400987) (lf 1400987)) (node (lf 123159866687688) (lf 131955086458956) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980596) (lf 1130538762373087342) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 57727112224777) (lf 1008911880586788928) (lf 8707836088069808390212) (lf 57727112224777)) (node (lf 1581233) (lf 8264952087519248678956) (lf 1581233) (lf 1581233)) (node (lf 1843417) (lf 1130511267736879112) (lf 1843417) (lf 1843417)) (node (lf 16175079617) (lf 7305793433487435923464) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 972855590743293964) (lf 1204363)) (node (lf 59926672416781) (lf 1008918477656555596) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111478853765) (lf 1135001672419491884) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 138000520839180) (lf 1925283) (lf 1925283))) (node (node (lf 5167751181) (lf 3490135) (lf 6789149494732342476814) (lf 5167751181)) (node (lf 132504104607917) (lf 8855301932278463594524) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 131957033566408) (lf 1130511268676403222) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 118209782145159) (lf 864780749122306076) (lf 8560117995003019984918) (lf 118209782145159)) (node (lf 135801968418983) (lf 7527136360068471586846) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 9371954901322555981888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 1107982275759226928) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1466531) (lf 963864889196724268) (lf 7305739412282139934768) (lf 1466531)) (node (lf 12685058205) (lf 1144019866924613672) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 17046683726) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 6493920521460625080328) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 891802890870751244) (lf 10000343173)) (node (lf 26941189316623) (lf 139646433083459) (lf 26941189316623) (lf 26941189316623)) (node (lf 127007083520135) (lf 98967723868206) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 698140415144149006) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288457229) (lf 3309923) (lf 7969885230639977381902) (lf 3288457229)) (node (lf 64324987412517) (lf 8265096193911231774748) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449731087) (lf 138550545711156) (lf 7449731087) (lf 7449731087)) (node (lf 68726792233005) (lf 1130511269615927332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5973155849) (lf 783715955963707422) (lf 8707610890496253411364) (lf 5973155849)) (node (lf 4362543159) (lf 9371909846634584522782) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 1135017065582280776) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856689) (lf 1062957274601717828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88859811120685952419553314) (lf 1135002774548742190) (lf 9002983982254581809200) (lf 88859811120685952419553314)) (node (lf 8523341855) (lf 116553870327848) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 9298167937122211463254) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347548) (lf 7231862342004387381256) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 1062950674377408524) (lf 9597689991)) (node (lf 131403519221903) (lf 16107044931) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933166964745) (lf 7896125293534955274286) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 1062934733740933134) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161436819) (lf 3228021) (lf 9002749779680795328532) (lf 14161436819)) (node (lf 134702859493557) (lf 783713199668396062) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 1080963973643878454) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 1130504672680280102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12684861589) (lf 10603749406) (lf 7969876235535350530084) (lf 12684861589)) (node (lf 1564861) (lf 11543085096) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 13690847308) (lf 5973401685) (lf 5973401685)) (node (lf 68727329415253) (lf 1130533263338471512) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 57727112241189) (lf 1080963977066709046) (lf 8781623057767711047736) (lf 57727112241189)) (node (lf 1441187619047702576) (lf 1135030259721961512) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6375989279) (lf 85221278056456) (lf 6375989279) (lf 6375989279)) (node (lf 17114783967) (lf 7305703361494888349704) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 4899282953) (lf 3227973) (lf 7305586271203111387150) (lf 4899282953)) (node (lf 62125695688749) (lf 10469310492) (lf 62125695688749) (lf 62125695688749)) (node (lf 119310502125705) (lf 9371954891426951331886) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 891797948303196180) (lf 1908841) (lf 1908841))) (node (node (lf 954848892909928580) (lf 3539325) (lf 7305649325995941199894) (lf 954848892909928580)) (node (lf 30239992635415) (lf 783713201815928862) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 918839882334961728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110621361578709332567834702) (lf 828759096714264624) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 15101075615) (lf 123158389325864) (lf 7969786164642314584102) (lf 15101075615)) (node (lf 1548349) (lf 954862082686615592) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 1080980466318344270) (lf 1007709) (lf 1007709)) (node (lf 1135041811574325428) (lf 675614712372756488) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 57728185999369) (lf 12886237248) (lf 9076861041537218084932) (lf 57728185999369)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 876647) (lf 1044920334828765192) (lf 876647) (lf 876647)) (node (lf 1144052859925168320) (lf 7969885227341442498568) (lf 1144052859925168320) (lf 1144052859925168320)))))) (node (node (node (node (node (lf 548871) (lf 3195139) (lf 8707908112678497615880) (lf 548871)) (node (lf 11745468587) (lf 1144019866924638272) (lf 8707908156658962727000) (lf 11745468587)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130537656016338952) (lf 1892581) (lf 1892581))) (node (node (lf 109960357789828) (lf 3211591) (lf 6493992582353198022670) (lf 109960357789828)) (node (lf 3288703017) (lf 8264925057125391384604) (lf 3288703017) (lf 3288703017)) (node (lf 128107668906121) (lf 8264961099116549947444) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 1130533258775068692) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2080563219) (lf 3473791) (lf 6789149499130388987926) (lf 2080563219)) (node (lf 93696104730989123407855654) (lf 9297942726354516951070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 954868679756595264) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192058031) (lf 1130512369932877872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 123158188507292) (lf 783720904101576748) (lf 8560118003799113007142) (lf 123158188507292)) (node (lf 4094074925) (lf 1008906378532012072) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 1080981565829988430) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162455) (lf 972852292208394248) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 972858889278226444) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 13691805772) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 117659287601196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 108862053597196) (lf 7315726437) (lf 7315726437))) (node (node (lf 5301985295) (lf 3318163) (lf 7305703364793423233038) (lf 5301985295)) (node (lf 131954281685164) (lf 109961632350236) (lf 131954281685164) (lf 131954281685164)) (node (lf 59928551661581) (lf 12080234548) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1130531059885998102) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419851398) (lf 89620667285532) (lf 7969885235038023893014) (lf 963870386419851398)) (node (lf 7010591510958326464662) (lf 109961766567966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 9372081002112122585152) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194665) (lf 1130522266074546232) (lf 7584194665) (lf 7584194665))) (node (node (lf 88255274414894044026257412) (lf 11543273516) (lf 9002839867066505691184) (lf 88255274414894044026257412)) (node (lf 9298023808193998979228) (lf 1008916274136809512) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810525) (lf 8855446078252865290324) (lf 1810525) (lf 1810525)) (node (lf 1112522164304265398) (lf 6051207670890045292552) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 792724797103849484) (lf 13221798021)) (node (lf 91276186993368266130636814) (lf 14362632278) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8486466154191170060422) (lf 8265006131814288850990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1130494775464869902) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288440841) (lf 3178861) (lf 9076770939857856561166) (lf 3288440841)) (node (lf 93089501971846011145191444) (lf 8855401011470265925660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 647241) (lf 8855301946572114755638) (lf 647241) (lf 647241)) (node (lf 139104127639757) (lf 1044925283906158628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 237595) (lf 918823944785068062) (lf 8560081973902582349860) (lf 237595)) (node (lf 4362543145) (lf 138549069316126) (lf 4362543145) (lf 4362543145)) (node (lf 122609976533143) (lf 117661166649416) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 972886381565771846) (lf 7986913395) (lf 7986913395))) (node (node (lf 127005875364007) (lf 107214463942708) (lf 9076861030542101807152) (lf 127005875364007)) (node (lf 12819292335) (lf 139646433083432) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 131956428636256) (lf 14832803997) (lf 14832803997)) (node (lf 16980549869) (lf 8781388844198808289288) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 1062958370958917644) (lf 11208351879)) (node (lf 131403384938639) (lf 1144052854756982908) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333745221) (lf 1080959575597367342) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1130538755930636302) (lf 16040927463) (lf 16040927463))) (node (node (lf 5704491029) (lf 3277175) (lf 9002803822876323872788) (lf 5704491029)) (node (lf 134702322458773) (lf 1008893184392364062) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 9371909859828724056118) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1130522264866586662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551960965571011592206) (lf 105564055535656) (lf 8560262117887677497380) (lf 10551960965571011592206)) (node (lf 1564851) (lf 900815587817930792) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 8855401037858544992332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576181) (lf 1130534363923857512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 57728185999399) (lf 1144014369366499382) (lf 9003056044246666379320) (lf 57728185999399)) (node (lf 12953575601) (lf 16912449576) (lf 12953575601) (lf 12953575601)) (node (lf 17114587351) (lf 1130493675550572552) (lf 17114587351) (lf 17114587351)) (node (lf 17114833089) (lf 7305739390291907379208) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 9003074032256896827400) (lf 1204357)) (node (lf 15772016811) (lf 13422362659) (lf 9076861061328427384936) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 8855355984270085161004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 137998641561612) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3342663) (lf 7969732108252646506510) (lf 11476787339)) (node (lf 4362477609) (lf 8264952078723155656732) (lf 4362477609) (lf 4362477609)) (node (lf 8560262138234951729288) (lf 7822284277342989189172) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 738675561106538518) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47832447049751) (lf 112161125400643) (lf 7969786155846221561878) (lf 47832447049751)) (node (lf 101717107957927) (lf 7084369466302363254814) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 1135012667535769664) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788374758) (lf 1130531061630828592) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 303139) (lf 864785697394393132) (lf 9076626837863919976486) (lf 303139)) (node (lf 8389107757) (lf 918839882200645672) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 15033172046) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 6124958618387998687240) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 828744798566531084) (lf 4630585349)) (node (lf 846773498580123812) (lf 131948912164931) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 47834058006599) (lf 9298167914032467279916) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 127553751547916) (lf 7852630117) (lf 7852630117))) (node (node (lf 783713206178758790) (lf 3490145) (lf 9002803819577788989454) (lf 783713206178758790)) (node (lf 12148170899) (lf 112160655638556) (lf 12148170899) (lf 12148170899)) (node (lf 120960038027460) (lf 117659824472116) (lf 120960038027460) (lf 120960038027460)) (node (lf 1941613) (lf 1130538756467507222) (lf 1941613) (lf 1941613))) (node (node (lf 5972877333) (lf 1080949679992627228) (lf 9076843001849941131286) (lf 5972877333)) (node (lf 9076653869361651826838) (lf 963857187447881758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 8855355999663247949896) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 1130534360702631992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810742502000967812) (lf 918829992434565166) (lf 8781532981377116962864) (lf 810742502000967812)) (node (lf 4362592287) (lf 1144024264971190312) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 9298239993616737894484) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 7305586267904576503816) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 891809487940616204) (lf 4764803079)) (node (lf 97318524510375) (lf 15033172035) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933166964805) (lf 7527172397661583638574) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 1130504671069667342) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225005487863463944) (lf 3162479) (lf 6493929535256949604372) (lf 1225005487863463944)) (node (lf 101716973740197) (lf 123155772080156) (lf 101716973740197) (lf 101716973740197)) (node (lf 7584096333) (lf 8265042165009354391606) (lf 7584096333) (lf 7584096333)) (node (lf 132507057823917) (lf 1071946881670430756) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269907) (lf 963877533244899358) (lf 9076590807967389319204) (lf 1269907)) (node (lf 12886417590) (lf 810742494416699432) (lf 12886417590) (lf 12886417590)) (node (lf 8191327264458147414166) (lf 131954818023496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 1130533262130511942) (lf 16443662547) (lf 16443662547))) (node (node (lf 1035927981531652258) (lf 1008905283517022260) (lf 8707746009480191049784) (lf 1035927981531652258)) (node (lf 17114325167) (lf 14227767336) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 139653010145376) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 7969741112153366380552) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 1071986461069115404) (lf 13356032135)) (node (lf 8781505959783715651726) (lf 864776894657396764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973286921) (lf 8265105211006091182126) (lf 5973286921) (lf 5973286921)) (node (lf 16577847527) (lf 747682760227078164) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 3219847) (lf 9002839851673342902292) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 7084324430306089467934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 1130533259983028262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12819095703) (lf 112161125400616) (lf 8707908128071660404772) (lf 12819095703)) (node (lf 1466539) (lf 1008901980485435432) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 123158993305676) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664330421) (lf 1130534364192292972) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 57727649128485) (lf 105558351306816) (lf 8560181070686570725444) (lf 57727649128485)) (node (lf 12953526449) (lf 7895990184446622285868) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348696) (lf 1130500272620437512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980517089) (lf 8781478916191355863048) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 792711602964119564) (lf 1204359)) (node (lf 59926403964965) (lf 112155421147203) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 963864884029276204) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 91269867290636) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888523) (lf 3424597) (lf 9002749776382260445198) (lf 24740957888523)) (node (lf 106114751783085) (lf 7527136358968959959068) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980235) (lf 7822320306140008218676) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 828747553654112278) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615985488007) (lf 878296495806578716) (lf 7231952421693516349462) (lf 100615985488007)) (node (lf 135802102669479) (lf 8264961087021922041886) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 117660629778496) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788341934) (lf 1130534360165761072) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1351843) (lf 94568939372588) (lf 8707908129171172032550) (lf 1351843)) (node (lf 12953559197) (lf 1080969471201902632) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 1135039055815114830) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 8559928836122088685576) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 792723697592205324) (lf 2483200005)) (node (lf 1062952877763674276) (lf 1597518) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 98531217821735768159698950) (lf 139649520484396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 138004682096652) (lf 7852564517) (lf 7852564517))) (node (node (lf 95668115988614) (lf 3195235) (lf 8560117990604973473806) (lf 95668115988614)) (node (lf 16308920467) (lf 1080949679992717340) (lf 16308920467) (lf 16308920467)) (node (lf 129757137707204) (lf 9298167918430513791028) (lf 129757137707204) (lf 129757137707204)) (node (lf 68727060930605) (lf 1130500274499485732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3825377289) (lf 89620801191966) (lf 7305658340891777351716) (lf 3825377289)) (node (lf 31339772813353) (lf 116558836432926) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151126) (lf 1008916274136858696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 1130512371275055172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8412526040113556504708) (lf 1080959579020197934) (lf 9076689893756261417008) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 1080976068271767592) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 9372081013107238862932) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 6125057697579801018376) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 891813885987192844) (lf 2617434119)) (node (lf 131403519221927) (lf 1144037463741677664) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047028807) (lf 109962840309806) (lf 7047028807) (lf 7047028807)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3482023) (lf 6789140490831622602772) (lf 14161191059)) (node (lf 134702322573461) (lf 138548935098396) (lf 134702322573461) (lf 134702322573461)) (node (lf 925769) (lf 954863182198456374) (lf 925769) (lf 925769)) (node (lf 139104127590605) (lf 792724804284579878) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164980977407000588) (lf 1080950779504255006) (lf 8707691955289546227748) (lf 10478164980977407000588)) (node (lf 516147) (lf 963864884028997672) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 963882476215320652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 1130538759688732742) (lf 16309182643) (lf 16309182643))) (node (node (lf 26940786663461) (lf 864791194952532022) (lf 8781541992974418231352) (lf 26940786663461)) (node (lf 11806208975238779568176) (lf 1144031961552699432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523604055) (lf 139654889193596) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 9076545756577952743432) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 40134925950981) (lf 3547567) (lf 6051207674188580175886) (lf 40134925950981)) (node (lf 26941189365801) (lf 963856087935942684) (lf 26941189365801) (lf 26941189365801)) (node (lf 128106595147973) (lf 8855446057362144362542) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 828747553519894548) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 3441021) (lf 6493992586751244533782) (lf 117110136348821)) (node (lf 31339772698647) (lf 9297933719155262193694) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 900825483825446976) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291535) (lf 1130538757541249062) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 8191210140077751713934) (lf 13086867496) (lf 6789194543922755797030) (lf 8191210140077751713934)) (node (lf 2056363) (lf 1144009971319816232) (lf 2056363) (lf 2056363)) (node (lf 123159866671304) (lf 138552156323916) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513849524) (lf 1130538762775740532) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31339370061833) (lf 1008913531800387648) (lf 9076770969544670511172) (lf 31339370061833)) (node (lf 565315) (lf 98967589650476) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1130512367248523272) (lf 843877) (lf 843877)) (node (lf 139654890127584) (lf 7969876220142187741192) (lf 139654890127584) (lf 139654890127584))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 675621309442588684) (lf 1335435)) (node (lf 59926403915789) (lf 1008918479804039244) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 8855392013067104190508) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 101165472088076) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 3211609) (lf 7305658328797149446158) (lf 42334217805837)) (node (lf 105564995961004) (lf 105563585773596) (lf 105564995961004) (lf 105564995961004)) (node (lf 7315497029) (lf 7896125296833490157620) (lf 7315497029) (lf 7315497029)) (node (lf 7449976939) (lf 891797948437413910) (lf 7449976939) (lf 7449976939))) (node (node (lf 819742003734659206) (lf 864776894858919964) (lf 9076626829067826954262) (lf 819742003734659206)) (node (lf 135801968418967) (lf 864777995108745246) (lf 135801968418967) (lf 135801968418967)) (node (lf 8117540287063797563540) (lf 131954281152576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211053) (lf 1130538758212337712) (lf 7584211053) (lf 7584211053))) (node (node (lf 1351717) (lf 1008900885470511148) (lf 7969822198936891752496) (lf 1351717)) (node (lf 16980091061) (lf 918844280247222312) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 1144052852273938510) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 6789068426640514777096) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 972867685371379724) (lf 11074084997)) (node (lf 61026184060967) (lf 14228414548) (lf 61026184060967) (lf 61026184060967)) (node (lf 127008023044231) (lf 819750794927980590) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 1130485979371716622) (lf 15638241477) (lf 15638241477))) (node (node (lf 122893) (lf 3178857) (lf 8560181040999756775438) (lf 122893)) (node (lf 31339638464533) (lf 8855392004271011168284) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 139650057355316) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623630630988) (lf 891802896575283236) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1261038683465875464) (lf 819744752982736926) (lf 6789194542823244169252) (lf 1261038683465875464)) (node (lf 3825655849) (lf 123155906297886) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 1144024264971239496) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177905) (lf 1130533261996294212) (lf 16175177905) (lf 16175177905))) (node (node (lf 88859811084653856798556166) (lf 1144009973803499566) (lf 9076770958549554233392) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 117653516173352) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 131955757547606) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347516) (lf 7305649318299359805448) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 1071957873766367244) (lf 10134560903)) (node (lf 96218744414351) (lf 16912769148) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259986953) (lf 112161863598126) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1130533258372415502) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 6789149498030877360148) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 864777994169024542) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 12214452278) (lf 7718232147) (lf 7718232147)) (node (lf 9298240007368016167116) (lf 1130511269750145062) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832345237) (lf 1134996726899245086) (lf 7969885242734605287460) (lf 14832345237)) (node (lf 1548467) (lf 1135001672419213352) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 1135019264605536332) (lf 6510288983) (lf 6510288983)) (node (lf 68727329300565) (lf 1071975468972752984) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 31339370061863) (lf 12215148598) (lf 9002983986652628320312) (lf 31339370061863)) (node (lf 1441187619047669808) (lf 1144037459110920232) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8523603999) (lf 137997836189704) (lf 8523603999) (lf 8523603999)) (node (lf 17114718431) (lf 7969786148149640167432) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 4899282953) (lf 3260741) (lf 7969669057857863204878) (lf 4899282953)) (node (lf 35737416622121) (lf 7527046286976412385308) (lf 35737416622121) (lf 35737416622121)) (node (lf 128106595147913) (lf 131953073193006) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454227529) (lf 1130512368053829652) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954862087519248530) (lf 3359103) (lf 7969732112650693017622) (lf 954862087519248530)) (node (lf 65424633258023) (lf 7895990176750040891422) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726246480931749908) (lf 8265060184905422045248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 110620845065368920025317422) (lf 1130504673351368752) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15101075613) (lf 1335336) (lf 8560081975002093977638) (lf 15101075613)) (node (lf 4362575925) (lf 963869282075574312) (lf 4362575925) (lf 4362575925)) (node (lf 761883) (lf 14227767374) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 738665108095467528) (lf 2023543) (lf 2023543))) (node (node (lf 89464347826477860678582280) (lf 12885450816) (lf 8560262136579375169606) (lf 89464347826477860678582280)) (node (lf 1614019) (lf 9371810775139363586092) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1130531058946473992) (lf 942183) (lf 942183)) (node (lf 139654084690112) (lf 8560181037701221892104) (lf 139654084690112) (lf 139654084690112)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 8781695088973470040072) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 918844280247222307) (lf 9076843038133824847960) (lf 11611234443)) (node (lf 46734412128261) (lf 9298059827641410191404) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1130538755527983112) (lf 1925349) (lf 1925349))) (node (node (lf 13422895238) (lf 3227975) (lf 6789140487533087719438) (lf 13422895238)) (node (lf 4362477613) (lf 95667980976156) (lf 4362477613) (lf 4362477613)) (node (lf 1044953874296258756) (lf 100067638165556) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282128667113555558440) (lf 1130534358286712852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3691241495) (lf 3506559) (lf 8560036930209727168534) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 9371729702649489375262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 1008911876090347584) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735727) (lf 972874286937866288) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15033958558) (lf 878297596391964716) (lf 8707691956389057855526) (lf 15033958558)) (node (lf 4094074909) (lf 1080963973643681832) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 14362001486) (lf 1827037) (lf 1827037)) (node (lf 69826975162423) (lf 1044909887320064008) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1089541) (lf 3522845) (lf 738672804676943884) (lf 1089541)) (node (lf 130303739125925) (lf 116561319460942) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 9371909854331165917228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 138001997414412) (lf 7852597349) (lf 7852597349))) (node (node (lf 43433863667727) (lf 3375457) (lf 7969786151448175050766) (lf 43433863667727)) (node (lf 1466419) (lf 7822338307344378200092) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 8265096207105371308084) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1130533258909286422) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551422750854) (lf 85767142006812) (lf 8560181045397803286550) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 7896125284738862252062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 918844280381472840) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 1044936279022436408) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99517413499013) (lf 1135001675037114412) (lf 9076626843361478115376) (lf 99517413499013)) (node (lf 1564735) (lf 1080973869248479272) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 123159530176596) (lf 6510321749) (lf 6510321749)) (node (lf 1144050110474928310) (lf 6124994647185017716744) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 882795696851320965) (lf 3375405) (lf 891803990382395404) (lf 882795696851320965)) (node (lf 91277957880799342247591950) (lf 14362001475) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1035945575395639430) (lf 8855301942174068244526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 792718756098211854) (lf 16443547845) (lf 16443547845))) (node (node (lf 106505) (lf 3195245) (lf 8707908115977032499214) (lf 106505)) (node (lf 93091568025198314593337364) (lf 117658213859356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7584096335) (lf 105565330604086) (lf 7584096335) (lf 7584096335)) (node (lf 139104127639725) (lf 1130531060825522212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 253979) (lf 89620801503262) (lf 8707655926492527198244) (lf 253979)) (node (lf 106115288719541) (lf 139648580960286) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 9371909869724328706120) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852679219) (lf 1130522267014070342) (lf 7852679219) (lf 7852679219))) (node (node (lf 127005338427527) (lf 954862087988478004) (lf 7305793459875714990136) (lf 127005338427527)) (node (lf 12819292319) (lf 963886874261880872) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 9298240000213807661152) (lf 16980353229) (lf 16980353229)) (node (lf 16980484317) (lf 6494001586253917896712) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 1044953867785797644) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 7895918118056491204636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933166948361) (lf 11677581358) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 698140415546802196) (lf 16577798375) (lf 16577798375))) (node (node (lf 5704687637) (lf 3342711) (lf 7231952420594004721684) (lf 5704687637)) (node (lf 6936804533563976614036) (lf 1080950779504033822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 8855446061760190873654) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 1044926383417786406) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960982613777399830) (lf 109962102112296) (lf 8707836070477622345764) (lf 10551960982613777399830)) (node (lf 1564843) (lf 918829986595848232) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 117661435084876) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706483601589) (lf 1130537662458789992) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 57727112241161) (lf 918839888039215168) (lf 9076843020541638803512) (lf 57727112241161)) (node (lf 1581247) (lf 17046683688) (lf 1581247) (lf 1581247)) (node (lf 14967038111) (lf 747682759421771784) (lf 14967038111) (lf 14967038111)) (node (lf 17114734817) (lf 7969822176946659196936) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 9076861008551869251592) (lf 1335429)) (node (lf 15771984011) (lf 13422362691) (lf 9076870070726705397868) (lf 15771984011)) (node (lf 97926681115941660810297348) (lf 112161729380396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 137998775795724) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3178833) (lf 8560027918612425900046) (lf 13624270987)) (node (lf 62126769446953) (lf 98966515908636) (lf 62126769446953) (lf 62126769446953)) (node (lf 1044953874296258696) (lf 8265006135112823734324) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 747682760361295894) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 100615985488019) (lf 1335363) (lf 8560081966206000955414) (lf 100615985488019)) (node (lf 105015777091751) (lf 7379517371482252951582) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771141) (lf 8855392024062220468288) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372026984762366017710) (lf 1062946279485440048) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 319523) (lf 900814494413422636) (lf 8560181054193896308774) (lf 319523)) (node (lf 8389107741) (lf 105558351282216) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 1135030259721961550) (lf 1810587) (lf 1810587)) (node (lf 13798732086115580952630) (lf 6493893499862860808200) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 972859988789870604) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 639011) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821735768226848834) (lf 9371954890327439704108) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 138004279394316) (lf 7315693637) (lf 7315693637))) (node (node (lf 86871016292486) (lf 3514795) (lf 9076590795872761413646) (lf 86871016292486)) (node (lf 16308936883) (lf 9298077833243826683932) (lf 16308936883) (lf 16308936883)) (node (lf 129756131049668) (lf 9371909858729212428340) (lf 129756131049668) (lf 129756131049668)) (node (lf 68726792478797) (lf 747687708499165220) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3825393673) (lf 10940022812) (lf 6494001601647080685604) (lf 3825393673)) (node (lf 9076653868811560468630) (lf 1008893184392675358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 112163608428616) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194349) (lf 1130537659237564472) (lf 16175194349) (lf 16175194349))) (node (node (lf 1026919682631049378) (lf 95668451000366) (lf 7969885249331675054128) (lf 1026919682631049378)) (node (lf 8523358271) (lf 112155421147176) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 9372026969911710318676) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 7969669054559328321544) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 972874282441244684) (lf 1543626759)) (node (lf 97318524510351) (lf 15033983072) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259987013) (lf 900815588220796974) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 882790748645785614) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3211631) (lf 6789077440436839301140) (lf 1543675923)) (node (lf 101716973740181) (lf 9298167905236374257692) (lf 101716973740181) (lf 101716973740181)) (node (lf 794701) (lf 109963377180726) (lf 794701) (lf 794701)) (node (lf 139104396091597) (lf 1130534359360454692) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269899) (lf 1008895937332641822) (lf 7305739405685070168100) (lf 1269899)) (node (lf 12886417588) (lf 864785690750451752) (lf 12886417588) (lf 12886417588)) (node (lf 9076798002144061571222) (lf 138551887888456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 1071965573368102982) (lf 16443662515) (lf 16443662515))) (node (node (lf 1035923583015338118) (lf 12080930868) (lf 9002893914660080746552) (lf 1035923583015338118)) (node (lf 17114325151) (lf 1008923970718318632) (lf 17114325151) (lf 17114325151)) (node (lf 6510338127) (lf 9372081019704308629600) (lf 6510338127) (lf 6510338127)) (node (lf 69826975227967) (lf 8560036922513145774088) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 1108015258624950284) (lf 7305658333200028598407)) (node (lf 8781505959783715618958) (lf 900805692213231644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7047028745) (lf 8855401021365870575662) (lf 7047028745) (lf 7047028745)) (node (lf 16040911047) (lf 1130494775867523092) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3375485) (lf 8707908119275567382548) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133264076821) (lf 131953610063926) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856700463) (lf 1071947981182058534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14966579351) (lf 112163272884264) (lf 8781695104366632828964) (lf 14966579351)) (node (lf 1466523) (lf 1080959575597105192) (lf 1466523) (lf 1466523)) (node (lf 123159866687700) (lf 9298167931624653324364) (lf 123159866687700) (lf 123159866687700)) (node (lf 134705544077493) (lf 1130537662727225452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31338833158153) (lf 954868679756505152) (lf 9076689904751377694788) (lf 31338833158153)) (node (lf 12953526449) (lf 8264925065921484406828) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 828747552714588168) (lf 1843423) (lf 1843423)) (node (lf 16980517057) (lf 9002839845076273135624) (lf 16980517057) (lf 16980517057))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 828740400519954444) (lf 1335431)) (node (lf 26941055082509) (lf 112163272900684) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713432342661) (lf 1008900880974069804) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 137999849668620) (lf 1990891) (lf 1990891))) (node (node (lf 3020136461) (lf 3539285) (lf 9076536752677232869390) (lf 3020136461)) (node (lf 132503030849709) (lf 864776895597117468) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772246155) (lf 8265042163909842763828) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542600) (lf 1130504671606538262) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171532423) (lf 783715955829489692) (lf 7305739397988488773654) (lf 118208171532423)) (node (lf 135802102669463) (lf 8855256897381701435422) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 123158187999296) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144045712696983726) (lf 1098975076504469552) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1368227) (lf 107213927071788) (lf 9076861025044543668262) (lf 1368227)) (node (lf 16980123837) (lf 12885426216) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 1144046255204073550) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 8707502788712033533960) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 828752495148040204) (lf 4630683653)) (node (lf 1062952877965025444) (lf 138549404860494) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 127008023060679) (lf 9372080991117006307372) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 138005084798988) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3228003) (lf 8781478919489890746382) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 10469621788) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449731143) (lf 9371954894725486215220) (lf 7449731143) (lf 7449731143)) (node (lf 62129722466349) (lf 828752501791981604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5972860937) (lf 774708756708950046) (lf 7969741127546529169444) (lf 5972860937)) (node (lf 3825655861) (lf 8855401012569777553438) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 1080973869248528456) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194289) (lf 1130522266879852612) (lf 16175194289) (lf 16175194289))) (node (node (lf 1368103) (lf 11678277678) (lf 8560262124484747264048) (lf 1368103)) (node (lf 4228243487) (lf 13690830888) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 8855446079352376918102) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 6493992579054663139336) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 972878680487821324) (lf 4764917767)) (node (lf 105015240155279) (lf 16107044899) (lf 105015240155279) (lf 105015240155279)) (node (lf 4899528713) (lf 9371846805035894243374) (lf 4899528713) (lf 4899528713)) (node (lf 7047274535) (lf 972862741193359374) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3178869) (lf 7231862348601457147924) (lf 12013723795)) (node (lf 103916265447589) (lf 139648446742556) (lf 103916265447589) (lf 103916265447589)) (node (lf 925793) (lf 963870381587415094) (lf 925793) (lf 925793)) (node (lf 139104127590573) (lf 1130500274633703462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606868) (lf 10603487262) (lf 8781478931584518651940) (lf 10478164998020038606868)) (node (lf 516139) (lf 1008900880973791272) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 1008918473160114252) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 1044953871208480856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338833174565) (lf 100066497511478) (lf 9076689898154307928120) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 1080987063388209192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054815) (lf 137997836312584) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 6789194527430081380360) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335881) (lf 3178821) (lf 6493929531958414721038) (lf 335881)) (node (lf 35737416622125) (lf 1008892084880736284) (lf 35737416622125) (lf 35737416622125)) (node (lf 110514274869385) (lf 123156980039726) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1130504671472320532) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 3473789) (lf 6789140491931134230550) (lf 117110136283269)) (node (lf 65424767508519) (lf 7084333437505344225310) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 8265042170506912530496) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 828759092217905179) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12953313437) (lf 116561319460904) (lf 7231916401692590342182) (lf 12953313437)) (node (lf 2056347) (lf 900818886352863272) (lf 2056347) (lf 2056347)) (node (lf 778333) (lf 139651667968076) (lf 778333) (lf 778333)) (node (lf 1103514964915290292) (lf 639585914816921608) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 57728186064937) (lf 1080969474624847936) (lf 8707908145663846449220) (lf 57728186064937)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 876645) (lf 972862740790706184) (lf 876645) (lf 876645)) (node (lf 139654890127552) (lf 8560172030501967134728) (lf 139654890127552) (lf 139654890127552))))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 738671705165299724) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 1080976068271767619) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 116559775957036) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 138001057775628) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3277145) (lf 8560036925811680657422) (lf 1171471)) (node (lf 131953275027628) (lf 9298023790048298139676) (lf 131953275027628) (lf 131953275027628)) (node (lf 5167947789) (lf 8265060178308352278580) (lf 5167947789) (lf 5167947789)) (node (lf 16040960235) (lf 1130512368188047382) (lf 16040960235) (lf 16040960235))) (node (node (lf 963857191810515078) (lf 900809546141335580) (lf 7305793441184017317910) (lf 963857191810515078)) (node (lf 105015642742935) (lf 8265006123018195828766) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 9298239982621621616704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211049) (lf 1130511270958104632) (lf 7584211049) (lf 7584211049))) (node (node (lf 29140078370853) (lf 1008913530458210348) (lf 8560118009296671146032) (lf 29140078370853)) (node (lf 12684992669) (lf 109956397858856) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 8855401042256591503444) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365782) (lf 7969660047360073564168) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 1044925280483049484) (lf 13221568645)) (node (lf 61026184060943) (lf 14227767363) (lf 61026184060943) (lf 61026184060943)) (node (lf 1035945575462789314) (lf 7896026214343152943150) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 738675560569667598) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288457225) (lf 3211625) (lf 9076689875064563744782) (lf 3288457225)) (node (lf 64325255864357) (lf 116558702215196) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510207053) (lf 864791189248278582) (lf 6510207053) (lf 6510207053)) (node (lf 110016382146554406048989228) (lf 1130512369127571492) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1261056277933637652) (lf 864780749256523806) (lf 7231916400593078714404) (lf 1261056277933637652)) (node (lf 35737953542185) (lf 9298167906335885885470) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 8265096218100487585864) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175145137) (lf 1130534361507938372) (lf 16175145137) (lf 16175145137))) (node (node (lf 88859811120682653817520134) (lf 819754099167117364) (lf 8707908134668730171440) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 123151745400872) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 9372026971011221946454) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675216444) (lf 7969732104954111623176) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 972885277557686284) (lf 11208302727)) (node (lf 131403384971431) (lf 16912449603) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973286981) (lf 954858784151945262) (lf 5973286981) (lf 5973286981)) (node (lf 7986798663) (lf 1071941932995690510) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3309941) (lf 6789194534027151147028) (lf 1220629)) (node (lf 134702591025317) (lf 900806791724859422) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 9371900852629469298742) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 891803996086911014) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 990895282651873428) (lf 1134993975838007326) (lf 8560181053094384680996) (lf 990895282651873428)) (node (lf 1548459) (lf 810743593928343592) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 1144026463994495052) (lf 5973401673) (lf 5973401673)) (node (lf 68727329169461) (lf 1130534362850115672) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26940786663433) (lf 12214362166) (lf 9076770962947600744504) (lf 26940786663433)) (node (lf 1441187618913452080) (lf 16107044904) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101321431) (lf 698136016694919176) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 8560081958509419560968) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9195012228) (lf 3293509) (lf 8559964868217642598414) (lf 9195012228)) (node (lf 3288719401) (lf 8264916049926136627228) (lf 3288719401) (lf 3288719401)) (node (lf 128107668906181) (lf 138550143057966) (lf 128107668906181) (lf 128107668906181)) (node (lf 57731139051561) (lf 972862741596012564) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 954862087049461892) (lf 3383707) (lf 8560027923010472411158) (lf 954862087049461892)) (node (lf 65424633258007) (lf 8264925058224903012382) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 112163071557696) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735787) (lf 882802294390292528) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12886196380) (lf 548904) (lf 8781442903887011250214) (lf 12886196380)) (node (lf 4362575917) (lf 1008905279020367912) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 1135023662652096590) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 747672307484426248) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400875) (lf 1135012670153392192) (lf 8781623065464292442182) (lf 1400875)) (node (lf 1630403) (lf 7527172396562072010796) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 1062934733338279944) (lf 876611) (lf 876611)) (node (lf 138554573062336) (lf 8560262102494514708488) (lf 138554573062336) (lf 138554573062336)))))))
set_option maxRecDepth 524288 in
private def p35974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c219538390f222129c0c2e101fd4dfe3f587a2a6fb2294420537591164dd4340537b8d0208e438c82a2a6f3185c3875377a6e61a1a9bac8a511814dce98388bca6271b7c30b87708b230fd431984f1081d154e1ff8477262515462a885910aa54dc60369296a6df137c2a7536d8e96191c310536b89e6103a9b4c6470a1e4c5291ac3fd24694d76180935ca6cf0fb40bf432d8cbe14c4219432b86560d9419653658c761a5a97cc18d25f14d760c7935ca6c7063c17b81e5037e4c7c3445361801a002408e535f8012047a9aec65700aa06fa21fc3ff087d4d6e242808685e3019c22142ed85e20d74176528180da4a02092c537087d0486092801502412b6e19f877b868a32423bac0a3014a2b6a373c77b0c121dd2371c6e70c0e1b8a9acc5bb09694d5e3d685b301364ba435d822311ef23dc425c8d510954d5632a8686a6a7192c0da45078a0e168a9a8c74b0ee54d3e3a586470ee54d361e28324a697187c012534981a2047a6abc4cb09ae13446ab523384921ebc91941a1831a00c410e81a0a68f034407f534581ea0baa3d3c7b30f621fe23d1c7a30c221e9a0e9c67503a54b8e1df92e2a68702c41038234a6830c1c481885b91d2216a99fc66d0fb21e8299ec7a10f3e0c8c2a644e189c21d5a99dc88511b323b446c53398332081c012533785ee06fa99ac0170c414cce331843187ee10c2998c3f700b210ca46ec8d311b94cbe1558378a65b0bbc1a7532b808603ea994c1970ce21882993c67100be073a992c7dd0e254c8e3429321837a4c7e38a88bc911f4c1c4474509802a142298ec46f08aa37d298dc20504cd4c662648d36a62f3cbc15e8e88912b23a444a531587fa1204989c03f084d4c4631087b50ea2168a987c6650d254c361ac886911fe2172478c3ab07ad203e478880f115217b2985c5ab0f7510361fa840ca6130fdc217530791d6220a982c58f0b4212b2981c2f717054c060c681a08f7b1eb43de52ff80ba02023a6c7b50e994bf61fa862908c2103297dc711040a0de23a6c74d0b454be615e862b006a068a97bc62908ca1a1a97ac205011a02b2979c0d101f54b9e97385eca5e3170420984aca5df051c1d9810702cd4bb60a383b7014e05a2963c3ab258d4bae3b487630c414ba61c686bb0f814b9e1ed92e5915a22bc43852e3840a0a5413641018a6a204441640fd81fa00340804089832a00f432482df0365021e0448009010d201e0218422900b001c4038804888f01ac22352e191fa229a40dc8e91035111e1ff85490ce6111a96fc3cd0fbd4b7631e8420a5b71c843288688a5b318ac0d04515832e0c4c0e845058a0a14542d152d7832e19ac0e752d5811a097405652d38f1a17e434352d182d6047c284c01b015d13fe27f85090b454b3e1598378a59b170425852cb85560c9a964c04301fd4b1e1c183da87bf0f7c55692c581362a02961c0d102451f7e3d987dea5830ff40ca80450049237e26f85a2919b23ac466480b9016237a72fce611cbe168a95fc835117d4af6325804508494aee452887e906b23b441a52b982d602ca95bc2b906954ad633492aea567034c1bc52ab80820b9407f483982d64aaa406c80d1071024e0a78092913f234c44f52b1811e02ba220c3ff08814abe1ff8442a54319bc33b8268a52f0ffc9504829a52e20a2956c6e904d91eee3d687baa55702bc954c01b02394a9e34f870ca54b0fc488452a38f66074c33886750fbd4a8633b8442a53f19d40e8529d832e074a94dc0d702394a66068811ca52f23fc453529581e603b40125293840a09b2948c5c10a394a3e339928d87fe111a945c3ff0cee111a944c1970cee074a943c179164d232647188c8a50b1d2c3b852838b7612b243cc8ed10f14a0633b81d09137207c454484991e6212244cc8af113520464088898a4ff21fc4528836a4fb171c259527b8726497244ec87911da227293cc68724ef21e447688bea4eb052c0a780aea433180c90c88c4a4e7215c47488f4a4e319b4386469b840a09a234cc6990c0a1a6a937c6110c2e1c32936c6050c0e1c32935c81311f149a6356925ca4cf19b43d052438716490a932c8fd11dd1f463d785d90dd61f42931c32f24c30db4138525f8332066c1bc525d840a08ca90bc7af0dd6485a92dc4950b4549663d883a10db61f2a91bc7ad246d495e00580aea4ab018c0575253a4720f62928c86b103f23cc40f524fa4720f5a603c38306fe301a926c86b10ab23cc42a524b8802100c2d15249834e08d2923c0df0eb2147a922c6b50445490e2db86b50f814906155923ca47f028c2ed9224a47b08141cc8378a47705142db8156a473489c43552378b6e1efa91ac647084d21ce419871591d620ea389c7130c1e1c5205ac0a3243d02ce05980130169205640a887291671ebc2ec87d49007200c4598602a46748bc3ea5231849248be482884f91aa213a916c3cd077e1fda426c8ff109948ae0688024a453137c28f522791e623c290fc7af243d48960a38293075a0f6c0b4922390d2488647f8828a43f176c0a386eb07761f540b4921d920e20c6457883091fb23fc47e521b873208ba90cc8eb1165485e1d785d90faa0f6c90ac8fd11fe21a2409c8131049205e40f88f3102d0f7e04b8099181d0f761ef835107b9484e24984aa899b13346b984bf1b25484619d83a907b9133626384cd1ab5) (ReplayFast.packedGroup 6 0x190c2125391884a148a9b6c7330d31425e1919096a6d749bc9695279893e00cc314927925f94d8e25c84b721254d5e99e914503ba44e299ec1e503ee44ba991c25525d319c40e744458cee111296dc66d27214b6633a933ca547016c95752458cae4d8a921c65726452b6e32b92da91ff196c9e748f3871a4d5a41cc063107123ae0cb92a291d30e3492248e580ca020a471c05b00fd1a56332869491ab18e49dc48d387fa4db245dc05927810cb61fb832c91730f4c56d48b7831a4b62457c7ad25d1055e0a2815682c7051c0b14169828e05a23e1c7ad0f8506960c681a4834706340d14159828a05620a9c14502a505560a2815488130fd4204440b87ea102a208c3f50821059e0a3816682cb051c0b241c1831e0702219c3f7086506f60c781bc8377063c0dd47d78f5e1f5a3e9c7af0fa522b63d692428f7f1eb43df443587ee10d23e0c7ad0f811f563d787d490eb11949b5482790ea209a452c8af11592026452880891172294445484591aa211242bc8e910ad21864798860900323cc400458591fe161242cc8ff10b1228e46988e49123238c448400791d6001a301c8bb0c05228645c860290c722dc301458591421612430c8a30b090d66430835890bf218c1ac480190be0d62003c801000d20264048006a6271f143209312a7d3198c02c84b908614e6e337843ea6a7014c9f4533380b24e6a178c3ff05e14be60ca935289c31ed427041a18c620682976c05926654b762ed92eca5ab07c497c480787fa201a3abc3fd25b9145603485148d57019496a40dd829a037224cc7b50ead08460cc8210839f065c0e741cd832e0732200c4010931057e0a4815e836b06540da41b3832a06ca0d7c195035d06c60ca81b08397065c0e5442387fa108a214c3fd085113ae3db86aa888b0ffc22242b783360ada201c40309d506b60ca81ac82eb052c0ba47cb8f621f2a91bc38f246d10961fe842488430ff4210432380d20c8a9fec67327f94e660349398a78b01949e2528980da4a2295ec3fd257949662e39258a883014c02c9082a87f0db41b38326885f19541fb9377085d506626f854aa7031194a0c45f78bee1bf294fc4ed270106fe32b818f253e06fa11bc05f032e094c0e7423184620d7c11b543d8e361a02a1dc673255d50e603092aea6d700dc9b5543788f6021a991c1e1264550d633792aea8671a7c36e543180fe00fc243538580764902993c449010d220e151923d054920ee0c7865507ee4d5445e88eb1076220c9c281bea483017403f4865878a4902412c4810101098e4128359115e21920e8c05f032e4c9c338825f04c60742a17c05f00fd50b615c80fea85700fc03f486780be4ea2421c86710854f460f293d0a8530f2c0c3542780764bfa990c495096107460e8830d861a0de296dc1e1031e4b6c11e9320a84b0fc40c3542380b60202a10c07f283f002c05852d38cda4b4a991c18f047a1c84991531fa63e1a1228bc66d0fb2145aa0ec03f09024bfaa0dc123001a01faa0cc03725ee49dc9b5529fa63e1a1a191c19706464a7a968c05d25a1495e92b807ea6e74dcc3425417862a0d329d4c19727514e1e29c9386824b19cc092540f9152224e4798892a6d70fd4314936aa6f30fdca074517a6f21e7a283c5170a0d230e32988c2881f0fd42075415831e06fa9e8c18f0cae4f42a09c39d06f14b4e3ec879e83a701a40cb832303a51e3e320878e9187230c47392d2a82317dc3425281832e4a02a07c52d086515c62888570a81b0fc41a7528186264a02a05c0672519502631486510e421a12a03c62726a94ea633a93a8a80b1a7c3ec870ca8071a842d15401882615ba9ffc06d25154efe93b93548a87150c9df45038a06168a9fec3ff00d6152422253fb8b82147a34ac7350d2923b61e9817e918f23b446353f98c6613dc3b048d191c623429cac63d27294fde0b5811ea7eb00fc04053958a224e5242ec8ff10ba0d629f9c3ed05494eae33493aaa7e30fc41a653ef8c1e1a4a9f6c39905dd4fae3a5879ea7d3196c25e8430a7cf185c38853e580760202221c3ff0cd211f422153e3832e4a0245ac78d116a210a292c5130ae9148629085890a494cde02c9336a7c30e4c116442787fa109a9efc03b00fd4f763038710a7b7199c34953d98b32164c2a553d786da099a9eac35f04cd4f4e24193b4a7a30bd40df53cf897a1bf29e6c2e1069d4f2e18b834ca7930b641678378a66f4e3c9be818f266d4f1e34e86bea78b094c96b53c38c26185401253c187ee0c04196939b26fb4df444553ab8c7a4eaa9dfc53d0b454ef611c80b0a7771f143fb432186360c841bc53b98e761a4a45ac86711cd21fe47688b50c05202e405887e91c323ac47053b78cd211d49dac63d0d2d4ece39f8698a7630fcc0c353af8c721a4a9d6c18f00964cde3309336a75711d434853a9862a07429d3c3f5005a103a9d2c69f0e214e8e39686650e214e8631c93a0a72b0ff49ca53a18e721a4a3c7c74b0f8a1dc23c5c20d06f117f63c785fd0f154e7e0c78661060206fa9cac04327294e76335873f0d254e6e0c78663037d4e663358514a72f065c0e8539588fe109a9c9c239016d4e463ec8663031e0fdc99f87a30c2e149c38784330472222c9be81bca71f0fdc32f852b08654e363a2878ca717002400c86470a1e109a9c4c5f30add4e1e2f98572a70b)) (q (ReplayFast.packedGroup 6 0x40e613286712539407e13292e8a027440c296916a8bef513c9e0450d8caa22fc45e8879260e4bf426184308a071434281402f805e017c2fb90132516422a809c5f7005e017c043844900fe009c01f803b2112404c838849f01924214991909326c6196c80f908f090a4234279840b10ee4c1c98488830a56425c83a501f8cb61c7c3148e412781220e02b937890fb1d142c8878d114621f22fbc02f00be021c2248883090a11f43358483039e08e405e945127be01fc81d9039207a435c80f80270972196c9a984f3110a221c43c88d10816103c26885f6a74b14b487b4883a90a00bc02f888300a612e4215808708921954218888510f202f403f8027007e121c81c862928a94e2606892c8a6f71cac38f9148a587121c94fc03f285d432e33a81ce9107021c865847b1105458e15984e0a2b7083431050cb805e017c04390cb286144ce1898120a1f74dd421850f98a3210a2879c60f0db9435e02f93232081432e017805f251542568b190faa08721d4720d2770d0100be0178e41210a032480950278bd6061a720c02f28a120fe2ae8dbc8e5b49b498743e98cca18e43968692853f14b4879404f893a4bf2017c0870892013c242847d090600bc841908d21164224a208663053e41d42968433110a21e40969071007601fc00a8133210e404c019849f0b22102c94f9094853f198c02e924120260034013803b093e048c83882f309e6102c43b8715260e0704976823926c6199439a8711274a0a8c14f86a707d208d2017d37b010e013c242883f22b6021c22484851c824fa4444889f0cc6432c05e802f007601fc00a902728c204cc81b90d70aca13b427880ff05c2410a017c08708924fa444288791c82198c86580bd005d435e26b873f1b7900be961802ea1972234421888510f2014402e9241001a009c091859105e6070412180bd2086410431d8735261d00be813802f219539060438483290520fe043804f08fa220a027c0870892435c027883f2106423c846908b28ee120484486291c8243e281fc3c906f139067208e3f10ee21e498388bf25da1a049aa93630e32079484383ef059e0d3c152903390ca0d3241fc04f21ae021c224883f090e220c05e903f0972014c81993e9260e22f44428879017a51dc81c86290d0213449c48408a06744e489986550862221443c93c120654f462f58180a1230fcc1524883817a40ea41fc48122b50b3e1f787370545013e86b80870892155c243803f009e420c847908b28ee510492090750a5a10cc4469307108622f49e8948d210e424403f8015059e4d8c26584c30e621a046b28627082604b484a907105c24b22167d08b0a5a361a027d37b010e435c2ab848728ee013ca42803f010e01fc00a805d07da112405e883f204e04b481d93e90a5a2224983889f117a1594276901f01f64b240a482cf05c2384c82186270d021c6438f82a31106096482050d98c4a1c949ba483f817a0fb426b903b27d24c1c45e86810c4e409c096901f279a410a027d0d7010e155c243803f009e454c03f805d290d013e04390d70aae121c01f844900fe017441f84b9229e013c87d483f810e435c2ab8487007e01fc02e883f21b1523631287250d01522e3218428907f51dc22481e5009e20faa44c05d2691435e86b908326f702f481950d7810e11dc030844921ae423c84486570c52404c9e08879117e1a0438f909325ef19bc94650f9a782404a86bc08708f6435c87c915b817a40f287cc08700c2112487c915b27be02f481392c3825a407a8adc06127be456a93cc2e10a35456e0308051290a195c31480bd00fe407c1f6800d10ea048c43b887905e61c5445f937b038143e604384772905435e86b948503ca436605e9036a1af021c23b847b0892435c8b2915b24f240f286bc06100a2063c96190d721f243fc81f808b0066127c97b93df21b14bde1fa80cf09e6001c43b840aa1f3018432b92f7270222fc43c93c127be407a86bd3df21ae43e2961c06100a2520c9619485817a40fa961c6570c524bdc9c081bf117e0bcc43c92c32909521e09990fea90b4f0480f547387e20622a2ac40f271313b49c452db86da4d32027c04f27a2210444593e928e520fe41f844921f64fa498388bd09725114a2a82f300a243fc96d85f4a6ef1954218862926ed4b6e38c92daa4f3195c93c5483817a40e286bd0d7025a456aa40c0ef01b94f0601993c0a8ff18cc2074b0f8216042458754118a22109a880c23b037920fe87f90f322020144121871f037a20fc38a88d1117a504437e547d86b60cbaa3dc03f28f318f421254778cae198c8af54758cce1a5aa39c13322b951c60308080a2d714c48b55103a1fa14ac881546f855a037261ecc61021a30f2a36c05f010551ae33393eaa6af4d5c8a9913103c244f2a34c5c128cf14742cc84aca8cb017c9915463897214b469951638a5a14bc8b1468b8512485a344c8bd0beb1a2c2fa8688a8c3409c296903ca8bf22f434052358a3248d2a2ec0610881516e2f48174a8b3125404954579d7a3afc2d15263878a498aa2ac2f505ee440a404d41510122102a29c49f0819514606180bd2069513e93b9446a89b511c3148037117e21e4207544ba442059aa24c6550861511e3148684a2df1cac391916ea88b4bb4a21d37d26654f3e31c8690a783127c97e402f805e13cc24f840aa773) (q (ReplayFast.packedGroup 6 0xd841b982331c5a20cc79d858f0b4212cc93a89969e970eb41ec4e4f829a053c4c8899300493886251849d1c41265e1b9814d06d2053c0a58267130e24e40128995126e393c4c849398296265c4c989391c9f029c72784a51c113cee1b08373046616840a6858f029e0ff401289950962130c4c84eeb9dd6120c79d81d503d6379a79dceaf03be378a775ceeb03da07847574eeb9d8a0754773483386c20dcc1198e2d029a053c7188eeb106600940ca8ec9042e07544b1483386c20dcc1198e2d1dd638c40a7814b07fa0ffc79d8f4b0066198c02c94a51d92085c31b81d52602440441954a58c1606c2880c715220206f49c98e5a9c5b16840a6858f029e065c01283fd0c1612cc7168e31294a06c476454a58292085cab04e2d8b1e16841fe84b307fe557c10c86311326128c7108e250072529471687270caa113c904c1ed241222daa52c60b2949557e30581492abe086cab0c99301322452aafc1b11c21261e0a6814f130e2614012555d84323842aadd2751c1155660848164aaaf19dc0369172aaab1b043658620aaa7190c320851aaaa31edc35285a2aa9f06640cb8266aa9b16b4a60554b882e1242aa4c111022e0092a99c6cf0b8e137c2b484132a66146c90992eaaa8f15442aa84df0ae9551626f85690a3909be172826eaa87082c13655418eca1dac310553b84020294a9d553f8c2218143bb553d89221224334928caa7709e41dc86f9246554e62d6952caa6f16b4a96889b0bd954d60af9235095d54ce3468437090d54c62cc85930a9d54be0b48829905217b2a96c38b012e0562a95c3c1079e1ff2a94c44b08c63f92a93c6a10801549626d855b09f544ee7e1916d03ce44eaa91c0670aa909be32481b484d709bc1b3826aaa4350fc134551f8df20922a8ed2150fa5546e8d294bb2279546633a81ccaa2f139c06e54f980ca072a47ad4f911e954561dd85dd0fa9544e8d087c52349544632281b0a9a3037ca68550f8b661f02a86c75329514ab604f92acaa17214412455098c8a06ba428c83110a1541e3ec8326aa0b06bca81c6490c8a1f2aa80c20104f6088aa7fc6bb0b661f0a457c5b3115d53f62d787bea9f717843ef54f9912a13eaa7bc1c3269953d63c9879929e71b343618620a9e30ebc3e954d98bb2536244cc3890ebe1efa29ac8990a6953be37687d4a9db0aac17554eb8b2612c2a74c643084d493e92787bea9cf48e43e054e58b3212c2939c38924e61efaa71c6470849538633881cca9bf1c1c1e6826900ca09b2a6ec8fd0fa9536e0ec917c912f209c44b54d98dd61f52a6bc22d0c8a06caa6ac38f0b6e1ab43e054d389be1532a68c75905d5533e06f82eca99b0eec3e994cba43a05a2a64c66d0f3d531e339843ea98b1be43ea54c38f1236f2a60c0e302ad49ce93982c6a97f0efc13645018a02168aa5ec7890fa5226644c8906a97719240d754b98c821dcc30b86dca96f01040d654b582061df419454b38c7e06baa58c06b08814ef631b93bca95f07a4a4154ad8c7e52ae01e81b0a90700e4a41927f0b2148ae031922aa8271ddc3b882ab282552a606982b6a073019481c53f780c64fda42fc657009612d4a0a82a907620924427885ea94f195c315872b0d09529633287330d25528e0339434a8ff13dca3f501f80ca407a9f3c61127cd528631f930ea56f4adc0d15383a7064bb2807c64b201d52460209490a12718dc849474f8e9e0ada8b9c64b008a45caa4fc1cf10ca4e5aa4ec0410c920b940d9541188e65042a4dc62b27795266325804508511a9e3538210a92f185c3038776a92b18ac328872124124ef2837c2df0365403e0228426859f0b3c837900ea6e7194438f84b726e5524e0229196a46b010c91a54918c7e523e16e81b2a9070afca41548780d64ad2a42c6370819520e31a81a2a8a718dca29506f818e41baa3bc49309d551861558328a8ab19a423c8696a89f19dc0e75441844a0de2a16c72b08aa1a129b9d37308614efe20692770d094ef6018821726014de6242803d25fd4d4e02f93e4a5d319240d9529d8072113c0d192bf26a94a2e30281b0a41f0e6492e520d8c7e06c2904c835117e1a12901c0390c6e480c15e8881101a068a901c4f3081d0b3e167906ea3f714b42298432a3d300f404051c5807a08c2167c2cf019247128cbc66b0c7e45ce9cb81cf036621940d850c98c9606ca167c2cf219202f4837516b8c9606c2821c6292085440e0308442a1e300f40d650d780c24ad2844c2f5037d0b3e02d82cf285647ea167c05b00fe42248cb808708920b3c02d800b004e00f401d917321e218dc0ed920d090a11f4904920309e6103c43b930725da12dc058825b241d422602d82532841209602d908c859f016c84482cf23f600fc41242cfa112238c043844908f61214901920d0caa0b3a844c05b2412440c87890d7241a4f148cb916b23f600dc27988e3001600f48b98637010e016c224847d081e4224901516b807e120c04150d7a1ae482488190f1270247ec02d942aa207016c9ef50d78c9e195c11b9196a113422443b5097803603fa167c03d007645cc878906f278217dc440871f0e56203490791c525aa096c16791e8a12700e420781a309da50b2846c03d00fd12d632b81e7037912be257858b0969422e3ec936aa113198c02c8715277a06f283ac6d30e8141c631493bf2781) (ReplayFast.packedGroup 6 0x256003814d029e3a44420810507fa025401281971da904162ab8915029a05242c7859d01f649e407c40959d2201540398f0b0cae001c420846b1c320dcc0a68361029e0ff49608025045a3acc018862b03b602540988deb08ee20ec781409580aa063c0a4814b1216247c4c78943012a04140838808908321040034a0988e211946f5803f1dfd281e0ed81e71d6600f46f548419d22210401d8915825a39c2420ce91026237aa0d7c03f00763bfc43a8e70800f01cc7858e190296001c4208a071e0619540d78deb007e00f477f8eb3089e07c40ed8ef91daa219c9e089151e3621dc748930700ae14c421941af83e607ec0f38eb31df23b540208e71029624540d74a079082001c0398f0b141237ac0f98a071d6601047384a099082001c78380731e1600f423d8eb303b64a5c76a4a0783f6079c77c8ed5250206ba420c0731e16001c4c980271c3216840a4858f108200fc01e803b1dfe3acc73884ad2782127c440880d0346038c53849938c5218ac77f80451d6520de3298686800f001c78340e1829a053c30e934a800f01cc7858e19000e0dcc0a68361029e03840128195032e183430d822d1d663b54018862b0cae076c41b8993140e1a1445f88350346282498a8986941314442878e7105863c5a503c1951d6618341b0836f0892109c288850f1ce20bbc5038f169327001c0398f0b029e053407080250c1a186c1b08373032a08b40cb8ed50cae3acc0ed883706de1c6436f87c51e2e264c22484270a2239c41778a078586273a4c9ce19130e3c2c0ca8eb3032e3b540ed848112cd20de70c85a10b1e3bfc25684610bee1c6437040e19c3216842c783fd1dfe12b424f8a2480e7386400385a1029a163c0a7807301c200941fe83ff1dfe3c0c256849f0896282441b8f07090a261a41bc3fd1dfe186431c858f0b3a155c39c86dd0f8a3c5c28d84f11431110e09d8dea81c30384783836106e60654116861b00e6001c31c8e190b42163c22184ad0e721b82221c1951d660d840a4836f272a11fc73884270a1e3c5c17782c31232025c4c440e181c237ac41b84431e0520de22980e11bd638640ca8eb3006201cc0938877106e514c77f4837815a4f4a093c1971daa016433181951d6605340a58715260e220c9c784331d223c6c2938127062e0bcc77c81d72665038670c81951d66065c76a836106e608b40a481d912c6025c48840ad829a053c9e140739082001c03980ad01c23c1c2428eff007a3acc31b803b1ce20d841b9822d0c7238640a49305093e20dc0cf94551e06112c55080e50c72163c2ce8d291926148c3b693651247183c37240e19dfe00f47598637007639c41b08373045a38640a4858f0b3a155c279851d260a127c41b8097154d02b670c898700e63bfc0568f07007639c4279859d0b1e147470c9305093e2ec2056c0731dfe38641b98369015a1994335866904d23c0c4c98deb090a4c1424f844b173902b670c80ad0076261a056ce19015a00f44c340ad80e6001c31c8047090a1a4439c800680e7001c31c8045007e010c7598deb1ce202b4039847f01c21ce434848419bd6031c70c40e19ce237ac1b98369029e052c32786650cd619a47898ed504d23c0c02581291d220384293936105e64ccc420888b086a12f44914993829e052c05c892281c305340a5811e815b07bc0ec8ef91daa4e643358e91015a04b478340ad88fe1a5a003c0ad01c238640038eff007e261e0638dea92731c6c34141af82523a42039c03f1bd6010c0398e70800f038470c8f0f015a0d841b982330b42163c202862f094a12cc49c821d1d6600f40208deb1ce2001c039c1371e0d001e0208e71080a05242c7859d000e06bc3248f170a4613dc64d80e3154d001e01e8deb0356001c23484511e1651547814007808239c401e8deb07ea009c0a4840d10ee261c5038b9d154201cc04a8006930f0104738803d1bd605340a4814b025204d47488ef926c2047c1a3856b030524e62c785a1080a12cc0708e191e1e12941b083730466303a41bceb3029229f4013803b1ce2038c0a481a5106e4aec49c841081c3038471880bb24ea396a49cc0e514f903861b08373046602b407080c90b42163c6ed803f007a12cc70a8e21181d03860629275017e3822003c0e1000d245618993609067174ca9740ad86c20dcc119899710660d841b98233029a0da40a789931c22385472780ad04d2065c01283fd1c4238540a48915013238c2056ce15029e052c4c389391ed608fc0568e5a9273261c0a7814b016e05340a78e2d032e00941fe89389c2b3b24aae8e309c23264c419836106e608cc2d0814d06d2163c0a784b307fa00940cb82691c2a38b44c38ec91c2238c2764c21704363b22716ce2d047e08ec7774e2d8b42165c2c7859d1c86389611e8e5e9c2b053c0a580b6932720cc1b08373046616840a683690b1e053c0a58f0f1c323c4c7598993043a12cc1fe8025032e09a476a89870486248e05b8e4690670d841b982330b42163c4198f0f1c32248c25889939d6608742518e4e92473864787836106e608cc2d0814d0292163c0a78195258200942598eff094a264c04b89229c2338547048e11047608644c34997829a053c7164833906616840a6858f029e265c10c821b1c220654960802509660ffc7128e21142e12e4aad4e2d836206543058024932f)))) (q (q (ReplayFast.packedGroup 6 0x16c1354e6d8b9a16b42f64e299c5638a42d141018202059a734c33907b9399e2eb810902cd396e2f692e10fa5395e29a87d29ca716dc0ac4e4f8a5641f2725c0430a0e53a2723c09902b112a61e7945a8617129c25485a2812b19543149355005a22fc45e8879260e103c2ad809486130c2c1aa83088e9f034c3a744b5809612d2721c879106a424a71fc04321f138ee312943c9c6304240858b189c5b2dc41408b969c3b14dc3d14e198cde1c3270ac2c3034537fe02c93729bcf1dfc43f4de380124aba61ed31f03792bee3148465248528a601c86372601282600c93349393012c92149c58cda1a7c3ec872f0e1d02de05b890a84df09bc0fd81f91df109be1378f0a93271f144c7c3ef0fed253625b8ca08e7701ac2a5458f896e361a1b4c0451c2102de05b8c9286c30da41b0894c86d337bc1b48dfa816f0af42d0858f1c2a263c3228e1104560114256873b06de02dc4c9473b8e764fbc70c436f86de37ec6f381e51bdd264e15e8992931f385415e898f138a37bc1b488d51bf5271615e8e15131e271446a894c938b0af470a898f11aa0d824c7c98f1bc6379c0eb8dee923f1cf49f94911923e24446fd49158f360cba405c80b27f10dbe1b78914931f263c0f781e31d5d263e76c81d91d6d253679381f31d6d0d860fd8360923f247c77381d91d89247e0f381f31d5d245679381e71db124466f381db1bc50dbe0fd81e31dcd0da60f881fb1bc50d866fd81ef1d890af615e805d0292052c4888006857b230c15e803b187a0af448a8e2d26b6021c0a4814d007603ec461858f0b3a120c23e851b1bfe0fa42cb837306d209a42ce854d06de0c940a4814b02fe0604059937f005e247c50481e906c124560a4814b12230fcc0bf42bd9c3a4d6c15e46958cce4f4a1b0cef903aa3b6215ece31118605342cb859d029e393c34a848308fa1534488819700be009448a894d00be16742c7851d1186399c7508e9909e6001c1b0836f0579245602f859d0b1e1474461836106de39ec7a28f3309e6001c15ece21122a0b9c15e89c8929b053c0a6805f032e0094461894d000e39fc1b0836f1c4251949e2891505ce3d7472b82bd097a27124a6c14f029a017c0cb8025029614b44a6800728ca4f1451480a3131d245671093c5005d2446729891503ba075c0998f071c423b0234ac8c31c62393c31c83610b2e0dbc2ce946d0106016c030854d1ca624447368ee31c863b7c296890b1c421a541738eaf1dde0af425e8ca09223394c2cb859d0a9a230c1b78369064a0dcc0ee81d715f6099c7258e3b1c8e14b44884afb8c720dcc1b4814b1c421a5475e8e3f04e22bec7664e539d1e07740eb8e911c423a32725cf0703ba3b8a71dcedf03ba3c0a718c8c31c62392c71d8e4f9d2a39d40968f229c97002400388d58cd6235271dc03d1c763b040998e8c9c77075c48a8e8e9c630024003873b090a1a6270ec8c31c6238ec7278e1d14fa02f47254e4f807a07c4746812b1cd138ee7518e8102563c9a718c8c3187b30f47938e311c423b140eb942f1dcd38c64618f271c5a3c2c0ee8ee6987b230c61e8e2d1c623b540f28ef89c6307dc0f08ed89c5b017c0034c3d9186388461e81f103b650bc76c4c3d9d6e0794a178eae95f7090c25e8c3d15f5247e2cb837306d209c42ce854d1d4238ec7478e9d1d523aac2958243123d388601e8e109c331cec31c86e09c2b05240a593669413165c081859d0aaa0da41b982671c8e3c0c76a8f131e362824121853118c11c4633687109c2308aca884915922a3b8a704c03b01f537fe0a6814905ca03e26efc64920dd21ce43993009927324c7184ddb829a053c0cb806d0049324e64980c71bfd02de12980b6992702f453e8e5a8cbb197438f846103b617da61fd06f03660b7428f4b138bba05a24cbc041132d2a8631281e70d0902de0a7814b00ca02da53ec05b24e928962db838f0f81286691183d8941312ec25c8f4e940f01b4a274993932602f40608dda9327377c0638e08931f16842cb858f0b3a397c25b8e52930f05240a5817e92cf209c47d87c0928708ec5a5491f897a3182485c91f1216250c0658dda92870324485491f9216001c02d80c301923822461c1490296230a48ac12d1cd9242e0038e19121602f472349119daa3a441b4836f02963be419282f51626028461f490b80b6261a420c0390c6e21049de48c387e205fa420d27f0819202634f93a2800f001c93a88090186382241dc2bf169920260648006830705240a58182888708b4371426f83ea3c9a0dfc149029606020ddc66b0d2506be020826e824f199438641058e5e19b4a02409d83da526a04ac04d086501ce0a68149008203ea028c69f2651001e00380511df2110c0398f0b000e014477c8e1906e60d842358105032a065c1168eb31daa00c431581f10cae02544b3868712c622fc45e809d10f2049c2068f0308ee3bfa082c0731e16001c0288ef908d604142ab814d029e00941fe83ff090e01cc785800700a23be42358081020b00fc01e803b1dfe3acc73881f1240502560a481951222076c7594051800e01cc785814d0296025408f811d05e60c4c18b8ed51e3601445048a07132606fc41b804b117e37ac43c81ae80a316742ab85970a960ffc78d86570a4e05340a7814b08d600940ca8eb30c56076c0df88c300a2210c72393930375) (ReplayFast.packedGroup 6 0x55faac3cc2b29bf0a5c383936702960f343d982050d36537c33a949ea8ff1ffc3fc947f1965561692883daa77b17049de5583a4460f6aa68c0f103560b9aa3fc18729a251faac0c413095d55fe3478740a9a30a1c94b8d6d0e0e4d9c3cc87932aba2f64527834507ba21ac40f906f159a5344abec415095d51fea3f8c2aaaf71d649a2c39b268951fe1558707079a1ecc14b8205247a51fca6f9274aaf3488c0b4557789ee5132abac39906da0b44116557387320ba417581a902ba492c31048eb83a623acab8c06509514f7630293dca07340e4475806902e901ce17582e900e60de2ab7c1ff06f155b620a93c4aad70db41af837322b555a61b6835f05d13af605480249017202c75e556785d20bac02081b0aacb26744cf8620aac70ab4012550b85a2057aa2dc399247a497c157862089ff13fc68b53d38b82104c8fd851a9ce34b741db950a85f7091417d816292cf017c7384597871a16dc4b3906e89ff1fe465987ff0b2e13fc39e93d311861ab41c1833128b61b04365872f07ba21ac91387c10b4a0624485818707361ecc2f483cf26ce492c92f8f27069955862e4815eaabf0e6c2e4925f24961884157875106f254bc2d1545ba7a6230c1c1833107ba21ac424945aa7a7533439e93d2aabb292c5279554a7a71c1c36593d30311556e3ac82ee9e4f1e6479353d38b92242c3d9834d27a61f6c92594d0a7a74f4c96f5559a78a002401f928d091d54ee146828716ad54d613494a704d953461cd8149055653ba27fc7f919661ffc2cb84ff29a20a72a97c493092a0842a88c3cf030d534638394d10699543e3d992df0b4619cc3a8853d0f4953fe1058270a9a3062415583cd0f665342a77c3cd0f661e643c9915aa9a305241cd8379049e061c2f4817527964b7a8add25f22b60de2182c2a706da0c140db8270a94b33640518b1489ff1fe465987ff0b2e529427f54c184220244258545b98ee30ac6b682010d75230e140828717dd13fe27f834d0f660aac1e488c3030e06242f4839b0fbe497c1bc879b062e1e4c254808d28b602c43548015298217242d184ab0826100aa60d3f92982302c2618c1689ff13fc1a6549599b2029462054418756525227fc7030dfe1ecc15583c90e661f643ee818711860624a20839b09520de408a811904224a34005809100fe123c24584ff0add5336615828729834a5c6b654a58ff232cc3ff8597294a061aa5ec1b703f9529e0329396a94b1c1c1e6814b0bd24b7c9e5817501564ea41348199041a516c1a6549ba4a20f72a2dc7b30f321e4c0c487410d1e18844bd924b133e0a342e492971439165e68b85970e7a516aa4ac3a91881516e39781870bd20f3c3ef945b279612a2a2dc90b079e17a43ef86cd292a0d343cc945aa92b1a6c05593a8a8ff0f34949543d855e0de22cbc597287950b60508168a82310643b7864ca80b182430287a48b2f1cfc2cb53438b8a057a2cbc737030e165c1cc87b3029617a41e794050fbe4f2c0ba942d26865044033834d09161e6c3cc945b083215baa1ec597287a1d04347868d28fd52161bc925f04121882a3fc187029617a41e787df279605d4a2d834ca6ef0e649bb547b9b1a130c6b6545b87321ecc155879306f2081c1048a090161514ea298c6301462bfaa2acbb31c8e29daa29c0a1014a2cbaa1ec3830b2e1ba4a1e544fa4964ce2960c1a7258201fc2455441a03e4ae419747758eea2efaa1ec39906621ecc63b8d8d05020eac05283d510d2488442692dd04922cf40ff814b079e4dda2cbc3990f660f343838297040a1a6ca6f822f059a4ea491e85970fbd50b69a1941100ce123aa08c05b268550161cc82cd28814fe6146828116d94fce3a88620a7df016c25453d38bd2061a9e2c491090e018494653c380be072a9dec41309554e8e0468210a727028c2ed8168a6ef08bc9b9c2cd06f14d9e2f483cf0fbd4d2e3b088dd11414cf63858620a66b0a049634f278f26188235dc6bb1e4d4c7e1049476a6030ea492952f9902a0f62970c5d702d14a761cf8232a52f0e0c45788f311f60d5c40a83daa4f30f1c1bc51fb8b3212aa8b5c399220303d40af50f98d66543a849c28d1e9d41f605480ab004a41c6078815ea0df16dca964f6b840a486a7aec8ad0b6e49aca964f4f868a0f727a2c2d104693cee3ad887e9e6708c411a820505453c9e04d82229e470e6414b81a91e3708141174f178e021c143104f138b9254d2286c44b0a193a662e28e98812b113c04a4dff88aa37fa4c9c73d13252a8632b8aa09e1f07b4a534f0b88aa4dca783c63725393c0e22a90709dff1954a1645f788c217da777c44f26ed3b9e1dc94ee9c77194471d4e158c4e20da31ac6351c293b8e2ec953a9dbf175caac4ed98bba533276ac38729813b360f694949d93015c8fd4ec583e24cf2748c5dd1d213a061da8e809ca70e3c7294ec18072521244cc5af11313af601b947e9d6f0e34a7f4eaf80865042755c63f036504961ff8124865b015c196474f85aa1d3a71fc6471c7d376e1ff8dda9d5301148b54ea3890651ea222c06d08893a8602292f89d3b0eec91088fd0bba3a440b3877d0206153a74cc64503663a56079815e9d230eec3e94e8f871e16dc40f922702ae534491b4e8d8b5e03941c781569d031754a5e4e7f86fe0a1c1ea4e7b8b6254b2723c5b51c8d39d62e885ec9ce3)) (q (ReplayFast.packedGroup 6 0x4202b0ad099214642a48529077215e079445d561387324f7c03f81a705ce0db41165611876258028b5c5c522d5583e7c58f9103e23e52b06c1a90c760ba2b05c3790b3e024ab04c6670f41581eb038c40902f100c2d140cd9ca6205c06655918372581a086c5d707763a040869590ac0f339c58a8ced2c0b0edcaef56038c121a4aafbc6f91b1556263778d90a8ab0e3c0a8945524d65622ae5c2d106f157161f995f6a45f0e6402e95c500fd1f5e37c85d92b9648bc3eb56019a0e57feae5922f298957f608a95fb821e57ec0c455c5834e5712afdc14b073257e499c802506f2167c0b58092abf30e640d380f105cd508602d9420abef085468b55f580ba05d2af9c05d02450c2642d8308abe3242c4324ef99df2428c3558378a5eb3be4851837900c64bd2aeec20504ce1a6c04f86e92bba2c4aa0dc05d283557be0e28268abcf0aac7eb8efd2bce0c94194805f2195579e155814b022a043caf355ed84da099c33895eb80be4e5aaf4c2a72479579679187010e0a579478b55e7a7be53d2af2c7b528b5578e8278fdd0172429aaf0c4490d0d577e376942d2bbb4874a8a421587a60852ad7c3cd2b5d576e2ea8ee6abb34d8492055d7879648f2791c6cd1e4557561e587072b4a54d2ae5c6f92b95085610a8dcaa2031714880421585720854ae8d5d11a91574e3998fdeaba313146c655cf8bba4bbaa2fc7810f0e200ca2f55cda98a2efa5d2c07700f22e92ae5c0a5049557261d4833b07b1556e06f955aab8f042c3c48308ab8b00ec17355c3855a034417355c187061efaadfc79b0fbd56f61a28bd8ab7721a41ee55b994fe56de7718ab2ab6b07149a655b38bb21f4a3d4c66d0f5156c638592deab5f1c2c384945aab0b0e0414083ab0b6256140ab55ad8da608c2ad5c4cb1b1d56a62618d8a8b03488405082fb0b0205a2ad3d5851c8d0c1663b8b3d060a36e2ad2c3cd0e1609a433a9366a9c30f342f4924b0c42202c38582709b4b30a473d8da491d70f3c2f494e111d64d9aad1c367046956863f08dcaab3f1b4c117559d8702391aacdccd9298b1764a625599aabe057aacbc3ad2725565697c8908ab273a44ac8d21d02cd52d674894b502cd47ee2c491faaabb207c143955cab1f0674176558d8336558aac4cbd721f22eca956d515255a2c4aac3d2270b6e1f04356920ea9d7161ca75557f8f6e08241bc42fb828e488442682fb10b9557e2e48d6ca85b1774a16555d90d60f6aa7ac39906f20b9ca60c1a726712fbe5f7906f15094fe6153885ca6870edc0b452e1a44e1f0281cc0a51a0d3af60a682ad247926ce2db838f05fa055a405c0ab1d791d463cd83288e07085468b46ff8e7e09aa281d0a329f245d2182c0a1076e4b8217ed26b246d09064258822842b061c0c487f9196613fc3ff830526860bf41e785e902961ecc1cd821526ce09041bc85030c1e1e5c108801300360234abf45038ff20f3c3d98cb309fe1ffc182934305fa085412085e926ce052ca7a86090c2e557ca664241879e17a49b388eb054e537c1c188c328820f5443487ad18ee0a748d18ef722ea090442e42158a060e6c1e785e902961ecc37f8703042a0de410880130036023404881750246168c27294cd2aba5302281c5c92999085638186ff0706230ca2094df07aa21a41e7814b0f660e6c92f87ad08920a9c15787370fb21cbc77b91a710ba140c10a82d10ea2437a10ad1a1227a085461547518c92192c8d291990d2b1d144054503aaca188410089b285fb0624a6f83cf02961ecc1cc925f0bd251041c1850306f2082417e936707b221ac91386950ea21814346903905ce0ba407a8770a073089411387408ea30e0cab992c10eb2234c36687bf0b6612bc6b646958412081c1cc874b0ea20bac17493f902ba0894113904b0b46100483a84af0d2a031c7eb42fd879e1ecc0a5839906f207fc2f4944107061eb437490390e6e1f641ec93f910d2469c77b91752096213442e80bd05fa092462052c1aae618843b885c52495140ea6f83cf02961ecc1cc925f0bd251041c1836d055e0ab4ac3936707b221ac913950f2b12562c168815f0b4a1f0435682330e7e4b0433987970a054b063108a09003e0ffc960558b846a1cf4116450386da543c1cc81a705a2057c2c585c90b8a140c2148486ab130db41cc86c309d608d42c5950aab0f0db41cc87370e5e08caabfc12302e9543e1cc86cd035208d29a1d50f2686061aa7ec55b1b4d4d0e9b387930f320f2415587b326860624a7ac14b0736497c1bc88c3149e30ac94b8d6d2aaa54bc2e484b0a8231dc41755343a6ce1e4c3cc85e902960f2415587b30732497c1bc820903124fe4ab9875926ce0f240a587b30732497c155837904120e0c63b8a4f258e3c9ca7a886b0d1e06a4a08922729fa369a281c56f0a064d0aa87c7d90e060f241558327065201a40e7547f81d603c40124305a8fe1ffc3fc84ff19660c140c354df867633a283ed22302c50c16ac381890e0e0a1c94b94df26ce17a41e687b3073635b42e4950f0e7e052c925839b24be1df46748bd90752484419d807710d221b442c881b060a0de412781750206111c0a0813d0aae037c2438ea905cd0c161cd82ad20fa0c12a87c3cd02961ecc92f87b30bd2052c925870726ce33a46c6833b234612dc25d919b214619cca8780ab251a124c3c886212aba) (q (ReplayFast.packedGroup 6 0x43c0a58a4f292a01dcaf34503963e31dc674833d0372145c28146ab8bce045c0ba41cb803e1ec41cc83e70fde060458f814903960aac1bc8d912ae61aac6f596209b2337346c88b3c83972c7cb03833d18ee56448ba93c3039537ae33596229b2317741dd82ab064e25ec3be81032b2531b633396030f41055604c8154963f09fc1488c7494fb0e3c723485b83ea07e40ef9184842b1ba4a8a401f803e08541e195108faf0e3c91d42f58372580468d42158ff20f9c00fc2f5003e085442d8a7d0fae061a53ec01f0ff129561919366842b085400f82f510b61a6c53e8a550e0e1ffa52aca55163d29f617a885b0d36085400f89f313ea052caf287fe94ab4b0468d485b803e0bd414b87fe803f0fc452a82f5052a007c0cb81810292216c0e288650f661fd47918a4f18d9216e17a8a550302052414a801f2ae60e640db8b3d14fa181430786710cd64b8c04f925d1bd61fa43698bd910b636442618d7090b7216c6744deb873249740a487f50dba1eccab09575247929f60a48197040a0e649cb9535003257943fa87b314f9216e1d98b13105a216c1dd833d020e01dc18187752bd131b6af887b50f6e1882137c26f1bf637ac0fb8dee94ab0bd40a58399052a007c0cb87d70fea3c8c52a82ab038a2194abf87b5149e188252ac2f5052a007c3eb814b040a51541368c6d14a951565ec9573032e529c309866b040a0e6403b87751d7a4bd64058951834e08b23ebc14b040a1eccad28865293e529c03484a8803f0fc417a82950fae0814133869b12a2007c00c801700b64bd43f487332bca0dbc5ee52f585ea1a6c102826712a2007c00c8dcb07321fd43d987090e164bd40a48a7ca5eb0814133806312f6016c00c869b25ea4fbc987836f28b54fbe1cc81a904594bd65728b8514ee2efc1d9838f2726561c415401f803e49d452a401f840a0e643d980af24ea007c53ec22d035256ba4a8c20504ce1a6c3e692c10fea253c4a88ae50e66579453e836ea5830eecaee47d787e21f5a81cc38f2b0d1f5e17a8205052a099c0b587d712f70aac19247d785ea0a5410282670156584c0b5817702961a6c6e58c6d14aa57544bd87d70fb20cf403b8ff11f560c047e4497b8f6608141cc897b14ee56bca2a81a90db208ba52ac7f514aa294caf24c6d840a0e643e687f50e5e08bc0ca8a4f2bc91f5e66c84cb19cd1e6602e93ee85eb085468b83f105e90be6113837885eb571410a82f505f255cc3cc8187055631145c9827f036e31b4032806909520ca46838d1b0efa0ee43eb4c6d855627cc4fa81cf0cea57ec1944799988a2e4c13f81cd29f219ac81c92c085f3085417a82f91986061c155832513e627d4afe42f9842a0bd462295c5172606e413f961a85eb0bd40cb83992b8a31b4ab981810292072c155957f05f219acb0681cf0032019403483290efa1e647939453202a09fc57f8ed918f540567c780c720290be663695c505ea0be463b4775a15e37c40fb8dfc85f30604ab981cb05560be4032806906521e6413f962085f306041cc957303960aac0a481cf0cea0ca417c827f215e0de4355962085f3040c0c08149036e1dd457283b702c620bc418884f120e02cc17c96170fd257345ee42f99c9255bc12241cb836e0734a8c81cb29f219ac03482f916da310457f8077067a041c7d542f9ac2a0be497a80a12c322c52b11c6932c1b0e64b065621a8a64b067c792c1214542be6f68efd03f63c3217ccb850eea41dc28182f9215d31b663b95c505ea55cc636866b2c4153d67c780bd1f0131b6ae282f52ae631b415594f5065219d4b10c1cf00ca2f6413f80770a2e3e3aa7ad5c505ea55cc1cc8c6d0556052c034816b021e073c30886130c0a2f6413f962129ea0de499c81a701ee1dc417456219bda3bf47248f0d014a07ec5e15617850609fc5eb557380be584a636c1b72a324f0c0e594f911d601a40ba85e72ae62db46208c7b18da01dc19e87891fe155ceb0b85172ae5574e03b8fd6aae73e3c83b812f0a05530603b86ed1fc14bd67c78503258307ec854454780ba047228bc0a51b190bd663b82f505560c94917832707325714b1081810f3209fc3ed854700c6046ca6085171fae588c97a4517ac524b0428b54c19f8e426405c9044a583078c0f295d32c511f6eb138efc8a8f0e6415581492afe57e492f837922021f6c3ca879d0226151c99c860b25811f6e1cc811f2692570c17581a925091e661cc82ab029255fc3be897b12f21dd45728ed917ba1ecc79387990f261f6c0d494c12ae558a60f18f8f04863f82b13ced703c637b2b10c2ab064a052c0b5810f022a48bc5ec827f2c4258967eb90a32c4702e4825562185565252a60c641046152561cc8a4f00ee3f1c6f681d706f253047db42f5ab8a0bd4a4a561fa61e1a4cb0ec6670fbd5256a4a961518ed5256a4a8b6d1882586603b833d1fad5256674961d17b10bd6ae28dcb292a584c02e805b05ea2db46208aff067a041c83c80c322110bd6b0a945319d2428c83b82f52131585613f8bd8a92b05dcb09805d00b6018425481750bce52545b68c4118f631b4542833d02163a0483c9109120202ec40f8e52a92b021c22496172c3252543d19614ac33585c04384852c325256a4a80a5177e58760dc961b867a45d2b0cd0a320ee04cc853561784fe2e145ee8bbf179e042c3c480a50f46) (ReplayFast.packedGroup 6 0xf3c568801f0fc20a8435b85cb18564e8c3e586ad1a2e0dfca20885129be21ac77b8efb109208841538801040231da9d1c01f0a2e0c1456886b725ea1f841508c2b2746537c57853a395a2345a5a0c4e70b452bc63ac85cb0736544c0af904b035e087489e4ad1a7de1d463a8818690a30dfc1ed47518ea2007c18287ef0fca2bc410093a310a1058e910884d02c6091408181b7064921465a0885116791d4618287e518f62bfc3f794e118e90c16a6d83050ffd1606416881b027d0c1600f94db18ee4e8c28b8177060a2b4461643058a2e05dc75b838d18ee08043d692f50786007ca6d93a30a2e0e6c6e286b5060a23bc3e085af2202369a182cb3d076e051ca2992210b0221740b1830519d20a9c0818750a9b74bd4ad092f50fd21c0e15c87032ba1287650d8a1d004952d60a4924b0b9228729f7c1770a2d4bd600f8c77185637347718d8ca4f317741dd922111fa52d2738c2e70c920baa6e3c3c7064d35c6035812291870aac93c46b791861adc6224ab3840239c2428c0a11b9a2acc428942c84430ba41bc819d03fe0882568cb3f1b8e08040508e711b1d29fe17486452acd23a603b8bda908f54bc1bc45178312145c542801f14fe23a43f28ad08af7171c2bd46b7850209e45fb45178a2e06222bdc6cf0f95145e0a288e9073a145c00f94db18ee4e8c3f28eb70716025c100884725ea0a9c15593ef10ba1ebc2bd8dc92a5a208c42595010d5a1adc3e585c71ae1542eab792f4a9c302d463154db8fde23a2120c241044523a64748acca98304644bd4ad1ab6e2b42a4fc3d30311339e1d783da91d306246e5801f18ee339c9d183910a2e3adc04b820111d20aac97a53f980c60472673cce71b95211e1c5881d108e054ca4f821ea5eb0e2c17482eb033a037c97a4ce798ee0e440a285170f5a0e3c75b809704f20804837881d1046212c10f819d05d20a9c155885d0fd24fba474c201012e0e2c00f93a3028a1eb4837881d1046212c10f88e9033a339c17483b127f14bd697a8152a93f037cac754958bce05d2918c33d1b5301dc09e45178a2e06226d2d23907b52fbe91c923691ef0ee4052951e8a2f23dc3f28acd11ee1db400f8c770a2e30ac13c82010fde2fbc73d952d1b4a36a42bb86ed077248c47734bef840209e440e884d15652b2e24e8ec0956737346e283b90dda092247bc8f717de2b2c2658ab297df23dc5f795ab1b8d504e2e084aa97df2fbc75bc01f185523de3f488f697df1d6417e48f797de504c568801f2b711aee1c68eb711ee1aeaa2ac5e7023205d2a09cbef28261d6417e8dcf1dc6363aa27c6730f41504e00f8c2d185e0ee400f8759246e23bc47e94c5182d4fbe1d883b919d939c63778e7095e330bc578960518514e8e141827918510bf617e906ea5eb090410f4bef8eb2007c5f74c7983e245f2066c09701992fbe63c8a8505fa2fba5a0c3b707722d0291dd3a306f148be7e48fb503e23f3a819c59b0b1a14726c8c0c71f210bd6332961c839749441ec41018bae04020dcc5b105e9007e0dc81cb003e1ec40df9033003e072c0c485cb03720e646c882a30da21f2c170815e9b23007c0e581890b96061c0df81b90f620e646c886d70da21b1c1a682ab078e0de492f82f90f8a1ff417785e901e203ac9258c411e4e4ce4ab8832e85a70b4c8a294db1fbd36460e5801f0312172c1cc922f0f950b4e16981e703e644ba620c16f022a043ca2745878b620e0417ac0e502ad06e62c381cb003e1ec41cc81bf0312061c2e582f524be06e410282971d7a48f415787fd0bd2492c62087cb0dae1b1c11595af0c420bb49b3867501e25382620c7b10b9648f41cc82d502bd06e600f87b1073206fc17a925f039606242e581870b0e0a8c36887cb0eda1d943b581b90556504c6c8957f2bf2081c07581c90032184c92581cf02de25ea0e4d541004a072408a897a8373007c0e5858705461f84139923b29be51041ee886911fa31045ec8c771b9a06e4aff8d8ca4772e4c6618c451a3606e4b0842f58396061c2c38273074e0f1c1e583cf05ea537c1ee886911fa48ea620cc412b3633b291dcc771b9a53146c642f59726330c17a8c44a43f016c02f82668b0f161c0e5801f037e06242e5921f0f8a48be1cc823105ca057a90fc5cb0f620e643e5921f06da08b41cc950aa43f0e641bc822705d1391eade8d168b0f0d9c0e581870b0e54aa6f7c0b91fad161e0e5801f03121b4494e41cb87e2072a17cc399059a0be2169cfb703b63f1a0e5c01f0f62072c0df8865003e0e640e583bf052a1f943f782050f6237bc0cd82af1c8e487c91782650ce24e5c00c806927de05d4028858705a608ba917c399077e0a543d88ebd040a4b8ca9a861325e9487e0e583bf052a007c1cc87ef0fca391c3d88def055e08140c085cb243e19c49cb801905a608bc36b805085a70abc1cc81a905a601443e54e47803e1ec46f7819b1d7a08141cc869b04ce391c97a86198c261864386521f967a4b8c04f8dcd1b8a487c6c6495187322542723cdcd25822cf26f7c205073237ae48583788397007c3f281ca8047004401180fa83972f641f981ca9b230e641bc822505cd2c7e9ef803b002a03ea281c33d19d1072e00f83990396052c1e087ef163e140c155957f18ee3644ab9870f1b9a53046e2470f8ce21c3a6c8cb1f0a060aac4bd922f022a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec492f899f00460e740089541174b0bac02082e8933f0aac0e2897b064e05ac336826a80470e741559453004629fc3e585c72689008e155839d0f621db43b2876b00464bccada915a8d6f05cc925880a85ff01cc17f8177073a267a17fc2ff003e3bec5d283f30d6e412a9a2cd572b5235aa94bc5dd0776059a918c39d0eda170c3e54b1387762c4a77dc7ef00e53ade20f80f72521373e2e084b30b32148a344c71508921a226ddc03f095d35bea29803d05cd34ae2248ec099fb18443494af187b2488cae74a49a9be330c19e8b9280e701cc6e547038c2619b4a7f802480e701cc3814517886e123a27fc20b28b112f63ac94ce80e70fcc15c807309fe0d1c28b84bc89ff01cc524834c897b372c6b78a49030e1fe411087ff0e0e4d9c2f483cb03120e6c0df87a724be01cc15c84ff1a2e3adc94b94b52abe2bc47f08d8d1a562b4467e84a91f1e111c25e8fda9a5713146954d6f803e29244fa4cfd8736202c075815e94930fc4039499f99d22cf45ec8d8d020e41c4416881b28f648c42e480df02bd1aee2b484df0607104c94840739b963bec039830319fa08841e282ab0736052400f818714921d643fc87b30bd20de40ff8d6f133e1aeca5a4d6f830e30ac3ff83c5149235bc1cd8149055634643839367042a53bca6894a4949335bc1558d19078a0e6c0a482eb01e203ac5248d8f804a202c105960a9adf0f140cb954f02d625ea68cc11529ed33f600f89f5aa76187667e8bf686070c0c03987fe8c17190436f43038c3a01cc77d8221003e182c153836d13ea30b46758d190752061c19d8d8f1cfe21a442c8d6f04da099c38381b71b9e571c1818dbb020652526b7c22102e64f2c6b749f58c160db430e80731df608840c393450e0e17a413682212796007ca6689f4a7970ab41b8819b09362b44a5a880a99fb0a145c941ab83560bb24fac2ad033627d4683880b15a2130c67e460b8c3a01cc77d839b029208849a287b30e0e497c1bc820b030e17a430582eb01e203ac0ae924b1016009425487a580d209aa305c2210e0e4d9c2f4839b02921ecc1bc820b24be1d2c9e5860b0c0a39c43d280f101d655244058174a7971d2ca65534580e61fe2880d5950fa94056a7080f101d6202caa1826b038e009230ec073285208820d7c7d9202901ce1108efb07360efc0a481af0556187417582e901e203ac0ca80730fea1ecc1bc820b149e00940e19507234d01ce1cd82ab05d6057407580f1268a08841df8149003e440475b80730e662f6414293cb27be4904a7b53cb9dee42bc130837880e70aac1748195234e009403f8a7f1d5248341059543011e517c039461d835e0aac11083bf1df60e6c0a4861d2796088477d814907360efc0d7861d28821ccca658eb705560e6c738864901e208845ec828529ea070c132807f1ded53d64bd924105a55106155874b202a391a30ec221077e538477d861d288153860cc819704d1187630e860b299708543b854419df6085477d817704420efc1cd81af1d6e0aac8d3801f294a002c0788ad1015e0b9ca20803d050a3bdaa52c39b0292514c03f80eb02ba00941059543011e391c1bc87710c8218ec323945f8966510414290aea8832efc2618bb2a34f070ca7b806304d544061558a498c16559a0d7cdcb035e37142658d8c8a07468489e821d209508561cd9100835f088477d8177003e1c643f48c2b149e06bca5286e90e5e1ccca20821503360abc99f8f170c462f641428503234e467c8d086b11b9a29245268d8d098a517aa52c177003e30ac11083bf042a0db4136826900ca4a6c5ec82850a0644246748107167908560bb839b0fd208841df82eb01be007c615838d04422f642818dcd19d2085459e544199da2c54a52951507761774a6541af9df60e6c00f8c2b035e0b54a208bd9050a140c82554db83e63f5a0d7c1af1df551ce057954e9df3191c25941af803e05dc1cd8c2b04420efc0a48bd9050a140c77e837903fe23cc6b68ad128a606bc825913d043a468439c919f017a076c77c9174a8a70b9c73881b0a883026cacc421580ee041c10a8819027950f632286de9df7062477d8dca8f171edc3c553cb8fea1ecc3ec8379202b097c1934efb8302052c9e582ab1d6e08841df8391202a3bec56680971c36542aa12c25d26994f2e75b901527962b329f7c4df0ad21704209851aa797025c82582ff8a062f6210ac8fd042a1ebc1d98147244223f458982ff013e21740ff826ca74704540878024a5eb23a40348266a0e30ecc9c942ff876a177474882ff02cd405675b828517b13bee3ac82fd1599391e3da943c974b2e945ab828b17ad2e961428291185123a6136826711bf19c49cb46b79856025c56646a78b82237a28bc8e909fe2e92182c08d0d4d0886110801f0a2e1ec41ce8e470d6e0c140a485cb030e4bd42f483cf0fc20a8477d82ab06f2057c17082dd0f961a8c1088013011a4f7c25493cb06261f7c1f482d317b13bee1108e4706993bdea7a80c12029391e1f882208a2f372c182851702ee088415c84ff2ba135be2618d6e95e30e6c838879901012b462e4839b20e11d469ef815e8a2f50941104305a8e60886568801f060a4bd43f082a10ea20f3c35b85170b961ec41cd81491dee0aac6158e471a2e0dfc1ee886b10922bc43e586ad04413bde28b875102920e6c18287b125ea) (ReplayFast.packedGroup 6 0x53e48659460ac7f58fc0fa81f71ffd58fe7f381f923b158f631d863f05d158ee0ef81f9232558e631e8426ac6f3e0c0648fd6ac6b258c1438964ac670e74aa087ca9cb7174472d563185ee2e22b17d14322f607647ee485b90b658bc0f081f71f9158be42d8fcf03ba3fa2b16c39b2b1a0bac174819528fd58aeb158fcd03aa3efab15c1eb03be44dab14c5c90955589e14382811309588e15583c9064952061569480ac431914a5549238c0a248a557c3ad07b516a62d585ad0b522aba270c76709c158762ae85631a89586e07b807e8a17554c37245018a161402a42c39929092b062d585ad0b4e2b02b0cc3c90fbd09f613e82d2ac2f00ec177561587921e4caaf557980c247a2414c5d31052059a9b9c3ad2af10b5e16b9372a07f1ecc155903eac2705ac06e522fac26585cb0a81db03e648bab0bd61303f6079491756159f72079c8985613ac2658540eb81ef245d58568c281d91fd1584e8a9913903c63f02b08d6112c26076c0f98fccac273efc0f39136ac2345947ff81d92325583e323877095db19443424aeb95d62bb2af4c36d06be0bba8bed5e922ea45f40fd8fc6abd357a47ef81e51fad57a60f381e3233d56ee91095baaac717ac0c4497b80c601944bd523986fe0e0c4d34b4fabd22d3a5f5c39b0292497cab1837895ef48e41ee4aed95da09e457b4b4f97d609fc13c8b4e97d72fac1428b62ac1b184430287709b4b0e0c6d295c0915f489c4574aeb850e0a045755607a09e08748a15603a30647640ed81e722a200f47f35601876e20caaffc3a9188557f60af80250b120372afdd0b31fba04d487054119ce25042afcd10d1fba04a487055f78aba15846d055e9850e0a041468b4aa16746747eb813721bd02e68598fe70172415aaf3cea92a1212baaf2c4df1d39566e3ac959aa44b0e0c91255dd8c921dca5c2c52d21491c263848b8516fe0ccc5c955a9862e0d2aa5ac31d2bb9495e02d9256a7e7002ca5a53cb80160024057524b80f656a286ed24b27e6168a85ad60f03f64f2a843d087216a07ccb0750d5a1ba43ac0ed90d4a137426c84381db2169577606b95d18ea60adaae6c19f172555861cf9560ab8f487c03f55c58b6e564aa20c5c5073e3a52a16c06925354dbe1dc942c9577038c55d4ea18bce4dba614c3c528812f5e5eb819f1851373ea5d95091d4252dc6e755bfa7be00ec00a80fe858f0df416355bd87a6061aadcc041045956de1be837f17e556d61c187c0ab5713942d155a99fba3f7c22c8fdaa62319cc988552581ce5492ad3c201070a2002ad0c6d32539566e06f82c6ab330cdc16350978016425aac9c34129363b52a39c01d002e51caac8c3a106f1563e32286dcab13023c2005587803600540584711aaa21c42ab9c33307a90c1e19b830693eb0e1c07189f51da929f61c78a7caae31d5427382b6aadf0e8436d823286af0a541df839306ad2bc61dd8af0aabf0acc193554f878a1a6aa8fc3af220113a62748498aa330a4c90b55138c2a186c3864defa44223f46f755118ebe16bc0739272aa170a04a83c3812b4d2aee0738aba9b934ab4935889898f70d040e58ed498eb31d46e48c7aaa030fc48d14c75aa0231d43758c62aa031bb4afb534182164d02a7ac2b1065151eea3d8868a9bf488447e8b132a2a027c3748270a9b31ab43ac87caa9a30fc482554cf8e961e82a66c3c92b7d532e33486209b9356246e454b5801202c2a2ac3c728a90d663a5953f0f410c1642b8358835f0db40d7426184c20c129a0c3b50f124d0474054a58632099aa1fc24d287d51ee9108b12a8bf07cc8cf5441a44223f493c836d1bdd0d5e1028d8f120220ac6f7424b850a0332123c24b06ae091a9e5c1ef211d0c0e181859925e1058e1db8162933f267c86f53458b6e3b5299ec66b294d4ab61c385b101d2055a934c3a907b1363e1c785b7244e363a6f7c3bb255929f653e926b21f1363e93487c0990b0ed4a6c4a49808a43224fac82110ae0b124cfd3df0076005407c48138c761dca384c709190a0cfc6614709866a0ce464746b791f2204c76a4221801a005403f41c983da07ac7f44073875e5362011c7092679007e4cf814900e60e743d882210046061c1e5925f0b96072400f82ab0ffa17a4925815f01e203ac35b8d8f022a12a200fc023003e072415289f5133e0524039839d0f6208840c383cb24be172c524815f01e203ac35b87fd069a12a482590a3248237ba80ac6710e19072600f802313ea267c0a48073073a1ec411081870796497c2e5901503921f2c39e872f02be03c407586b704d63bdc0e193de8393088401181870796267c0a48073073a1ec480a82ab06f2082c3c5925f0b96057c17080f101d6293c0e4501580e6007c0118221030e0f2c4cf85cb073a0d3452793450f964bcc39e872f06da54d480a815ea68b008c03987e1149e267c0a4839d0f6208840c383cb24be172c3b2876b0f8a3c5c0af82d501e203ac8ad8d8f0d6e40540e3873f28f612c47898593087605d433c81170f453bee1bf8222933f0624011c3f100450bfe00480fa80470bfc1558073003e088477d8023077e06fc1ce87b106f2082c3c5925f07e601cc00f82ab0b964bcc11083bf133d4bce1ce8a7f0f95267e039839d0b96057c07580f10556088452780252a82070c8d3866d064d008e1f982ab03020e741df81bf0f16)) (q (ReplayFast.packedGroup 6 0x2c3e5d4896f8ada2f62227c3f30fed101eb618407093e2eda203d6d5293a166c2c684070a365b0c2278469893a2eda227c44f291e1914719444fa93a38dc227896f09da01042ff84692482382a234c5ff1bba11a4717496f8c5218cc7b3444f808210ac4b7844f292218fc2ff859506d61ecc1b8859b090a4de45d693e528ea155402d8329174605d45c18b0f0f123ab24b7c63f0bfe1edc3da87b10f66065424e8b9d12de15b4310868d0fe911a623494069e1718fc3db87b10a193bbe34689810c41129601984a4880f5b54b6187b70f625b4c24e849f080e18fc719850d8e721b72227cddd1c6638440658e1a880f127c2ff8eef1742101c0438e2f1bba0134286844e9c17387c7178e0b1c1d3bbe2158eef0915382e02b90891e16382c70b901f1c693bbe24f804100fe012402d8e0b9c5e382c25c8eeeadaf12dc5d756d5ada25b4eb618bb6ada3127c70656cf8a365b367b384f11a815b2e9208e9aad9314ac77a53278c924c9ab63c7b50f6619d418a87a0a6070c9c0f19302a1f7397479e80530c5243ea387c7b70f660954387548f8082523ab5ec59b0b1a146c2ca842b0a963dbc79e8f5b2d7a0b3a9d6c1e327594c9e3da87b1293a4c9ab62c23d16c95af6278852b1b414c9e81987708bff112499396bd257a17fc22b844b1be517fe99384492d7a4af42ff8df508c63cd2b61c59f0b1a12b2b60d6c31bea11b47a356bdad7a1124b608698ad87115c2298df8ad83167c2c696c11d5212b2b60c59f0b1a1b4c25856bdad7a4c9c2ff96bf9bfa115c7a456bd8bfe4c9c98e56bb8c024af246dcf4908963ce246cc46b08a63d2246bc8d708be112c7a348d79e6a114c79b45ff889201e4abc85fe8cff0dd41b181ad03661914119467dad725aa2300c59f0b1a0da425845ffad765ae42248dfd1be63aa495e85ff0cfe189433e8e010da62f7a2ffd6bb1be65a2c3378e03032a192cb298de90892403c27692bd0936193c52482b91d52084cb5c8dfd11ae17fc300846b0e3e37e42878e050ec2236c46c88c9117e1afcb5e48d7832a5aec6f9864b2ca637a4b45866f1c0616541ff858d0f6e167c1bb93111c0e5ae46fe818f0892403c276968b0c9e292415c846b0e3e37e42878e050e8a1d8446b88d9100622fc34e96bd8d0638040f083691bd92d867018de906ea0dac1348ded03c22d82b5dc4612d72118c6fe84492af15ae60ca863f29952d8611e8b60aaef3ca478f8f2f1cee1c94abb56b7805a013ab29c7b70f6a0ffcb294f3b918e3cec35e56b58e565a4293bc53b2d6911a693b8468ad6b1ed43d986750f3d4e9e3da87b3274d5ace0628e16a89f1ed43d9944ead6311ac6fc53a78ce614dc3cf44698c5211a49d356af8f6a1ec416f95dcad5b0fc43d356ab8cde3d22b54c0cb1e1950f60628f0c8e631cc4a1e54438f6a1ecc3cf87a10a4e0bcca2156a78a124fdaa21d4432661532e3db87b507fe532ab52c6290c4a3cf439e943c8c331ecc30c44a5894a1032b51c50f0ee15a8639b8ef0a87b1edc3d8822b287924e63128938ad3f1ec43d985f30fe91146b4f8df91e8e114479b569fad3e37cc22d8f34ad3f11342338df4ac131ed43d99608ad3b11ac2308f36ad3715343d156998a261dc2b4bc33b1a395a5622a84611e695a4e3db87b30cde1c5ab48c71f1e295a3e302879ead1b19b438b568b8f6e1ed40ca83fd0c961882b44c6290c4e3d0281ec219207947a602f91e88f1b191c914444f8c52113c9aa465f8a56197c3c642d185a252a2b43c6570d0d5a16225849d0c5e10c4000840cad071c7434e821d0d7d30f632b8c3ca94b32640cf8c0495670db4a5240a7814e2acaad7c7b32b5d5a0624984b0a663198c99851a5807206928ccd1a509e24662a8ec3af0baa5474b215595903e1f5a658d59529e12f5e5eb8cb0acff067c1a1913c8b1716642c5851aacfb177ca69567b8b82146a17fc01505fd59e608383b3105159de2df815ea45316e42b39228a807554c36e87b728054d061549340a8f751ec1ee567585122142b39c38305121ad4a738850ace30f4cab1566f8d8a51dab36c6d50ed21f2a47ac8990ebe23d285ac06525ad421e85a9086a98b0ee472d41558b6a055231ac3b9298900d601a8634aa9b0e1caa644e9856a13a242fc1e710bd59ae1cd947f2b1a0bbab30c41b09c60092b17c3812cc158aeb15962ea9bb1744a6e85eca9f30ffc0cb94f8acd33fd42308ffeaccf0e343df415987160562b32c1f703ea07a47e0566386b60ca2b30c1cb02b1597e2889412acbb191c214560181425802b2dc0690cf159661d68e66acaf01a49a4534381424d0ab2ac0c31ded3dde06580c91eed594e33b8620abc73e4caf1420f841e13aa7c9c0c301963e4ab1fd63f236e3f740fd919cac8f11747fa96471ffd58eeb1d8fff03c23f32b28c5990b16147aa6ed4dd114d593e2e894f0ac9b0d941ad82e8a48b012c9225649832a5922857c5cb0f950b5e16982d71e1a37b40f38ed68eeb1dd485750cb80ca432ab25c36d055654d2a40c00d055a03bca294ecd88de3b32271c4e32901138615784e09187052c461517d8da248c23bac77503ea07e4794485b90b645f222ec45d23e211448fe5649833208bab23c44f1ff5117622e846923d559168ce8fdd03de450ab21c38319cd590632286e4abfb0e6ca3f958d2bf953e633b9554a197) (q (ReplayFast.packedGroup 6 0x3b8472a827100ba090c627817501462be2093c1271ea10cb69d382ce846f1edc3d89640809b1edc3d98237085e0134215849f1c5e08dc026842b093a127c234872f046e1434026842b093e1a5432a849d08d21c6420385ff065a12e487d450d846e0134215849d093e1cdc234d6c309ba38ca215c237009a5b0c21585ff08d213744b58f63110a143478687291a5a2094245488589ba3d8c3d9888504b61c4a442c70f1dd218bc2ff8e5927d222147178879094925ae21585ff08d25b0c4b88d2d091600f411b896b0f621ecc389926d03620a543fb4971846e11a44b5870f2d86137420387b10f661c9477681e5131e3caa4b5c469046e1a54286c7b706ea0dac3d9870d0e2619c41334469846e1cbc11b84070e6e11a478680c31cb2407c77481df104a37f2234c2370e6e1c6402684070bfe19543148695065a4dd4234432d8caa17fc72e850d1c9219c40fc81f71bc2393443385151cca38f486c832c8d2b101c80f86951dae07e44128de88d2b101c0f381e1104a37b2319c2550ce21c5a286ce591c9207847224237846e38d428680c71c05143671a859f0b2a16342cd8825017a397a11bc04d2d8612dc286823712d613747b1871f1ab25b0c02684b7046e25ac26e8613893e38ca26ec7b70f62563a11bd6c3009a10ac28684b7080e17fc3db87b50b1a1ec42cd8195046e19143728619118e1374a798a0b142e122c24f8e1b03ee387ca4780890a465b4471b84f7144d137602696c30c32191446384070bfe184c26e849f1c3607dc0fc81e11c3e377470b948f011200f433a96d11c6e06cc71c82b90d29137602684b72d8618644638629080e10ac2ff8d27091618cc206887909b9231e71780c91e1918ce30c8645006e00cc7068ba31c36523c0fb8e1e89bb12dc32d85ff110a10c4024908c846f1c64b61804d0856143425b85ff0f621ecc3a082370c0a13747b18e33093e4f04693887b0916224401e84d9036217ac14d87f889bb12dc02696c3085617fc3d9862f093a357c6938a13090e122c2ab803d09ba06c44428213118e4f1a11bc719096e196c02696c308560fdc2ff87b70f6a1ec43d98195046e18bc24e869d1abe349c5098d5d142e121c31085570c9218cc26e888510f2102479d8e3689bb1a7431784b70cb60fdcb428431261221dc02b85d5119a200c37e877f09ba0ee472b46338d3a127431784b70cb60fdc252887710f64c1c466880311224c2437e877f09b20ee42d58e5a846f12dc02696c3085617fc7b18e33093e4f04693887709164c1c23492ed1cba08dc776450d896e1edc3da81950c7e143451a86208a1b18fc25b85ff0f6e1ed43d8866b0a1a1b744b58eed25da221443c8e330066127c205840d09da18cc3b88f6e92d7127438e8d588a1b18fc2ff87b70f6a065438c8731093a127c39c8e32809b5b0c3db87b1009a3ce431f896b0a1a3cf24b5c04d1e721edc3d9896b0e321c740938f3e92d725c479f84b712d525c6356804d1e7218fcb6187b706ea1ed41b181950cca188400881b11c4608cc2518735144125ae0268f390c7e5b0c2ff87b70f6a065437d87319ab2349c50b868d0c4110be33287330e19013620396c30bfe19540268e5108d2222c460842f1e021864a468f3c8c331edc3d8864504561b92217c5ff03ee07e43958f1f1be60224b448680809b195420385ff009a3c040fb81f903c21cac78f8df31dba00f402d808927525a247a18681117a4c1c19696ca809b10bc32a867b080e10ac2ff87b3104a37cc245804d03ce512476e888b203e094c4608f3f189e34f437696a50d0110be20384b709723cfc728901f1dba079c4128df2880f101c2178e2288d3014c25c9448885f101c2348f39085e39e402096c301923c047088f3d09461c945da87372dae3cfa234c4072d8617fc3db87b1032a18fc23486191e7a1cc436e442f880e5b0c3db87b1085e3cf432286e51c4608ac3c1c0c91e0110be20396c30bfe10bc5ce86fb8946388a217c40708d23ce432a85ff0856121c24587830c0a19242178f430df6510c76e46fb81be219c93b957702563a6a217c4070c923d0430284691e72189432a85ff0e4a1a1445e930701be5b0c1b187b10f660dc419686fb085e3a6c76e901f0a2a3944738957709720b045bc478388d2101c79c86250caa17fc3928685117a5b0c3db87b50f621ecc4b58f43085e1bec76e898126511bee983871507ee063c99993310f061e244018be90d5e2ee2217c6250caa1c9434288bd119a22fc1fb8f3f096e1a7437d842f12e2379a4b5c40708d23ce431287b70f6a06544c086210cea19b476e8dff1e7d11a620385ff032a18fc23486198f6e1ed44b586210cca3cfc25b8b9e88d318fc20387b70f6a065439884690e3a3cfc33286190c411cc63db87b50d1a18843998f3f096e25d2234ceef17bd101eb6184690e624c9c20380df0e6240cc21585ff12ee19ec2438ba109e613dc7b04977880e037c39890332d8617fc4bb4731880e5b0c2ff8b0f17061cc44bbca711c6e13dc5d089771c662e8e3db87b50f6206543228e2f0c421a3436e4a7181be0d8c2c6849f02be2ec40728a708e635b0c5878b83080e19545d1849f0bee2ec4395871f09ee3c647b887311edd2e8e20396c3161e2e0c32a85ff1c6e13dc5d884d128992e0e3da87b10c921dc2587d6c3176e17fc58784bf1785) (ReplayFast.packedGroup 6 0x167c1bb85950b1a0654038802d009a1c6419696bb0c021a34a4c848f046e594c98880c71c5e385c71c92451c3d0cb60008ea905af0dd41b18232809b00b403886ad00025a2c02682dd0cfa0cb4203848f05ad101e2ca859b0cca199c335854b080e032c7848f051e3a12dc2958d84880f16542cd854b1e2a3d447b98f5f1de2077c2958bd0865b1ca438e8f0d0cca3c5216ec7b10f66113a026c02d00e21ab4000968b1492192c3d887b3032a19ec39282d7091e594c227866f0cf60dd41b587b3009a09a45f18bc116de1be40658f1485af00042cf858d09624af211bc0010c9601142c6859b187d0136038837506ee0dac3ba81f905ad00b62f98001009a00b4a00800114920d8c1b894990a1e1444b5682ea824f1ecc3d887f4809b17cc2b9802d8d5a00042cf858d09624af42b49498800317fc0ca96c3000201c402696b9024e08dc503867727c601b4b2982f30c46192416e932304a64dc494684910a4e14dc016832d01823942196c49d2d6e21dc43c88e1117e0cb42038f710976398a203c40709763dcc329938c880f38ec730432d80ee2eba016cf391ece3d9472c8f6907ea00b424e840d0d3a196425d87452576284c30142dd809a08dc9f1806d0cee5ae4000807106d60dc41969371251a124429c85371d4a0ca40948e8300820b7433f432d832a013411b96530c92188c9f181272d72000403896c30bfe1c94196849d2d6e21e445f84071e3216443ba83151e3a194c3404591973a385424893a71e39101eb5b8879117e1c940fc85f4865b00040658f00846f049c02696b9000217fc11b96a90e4a18941968f011dba012c203924304725a4c79f432d824e17fc000804d2d7208dcb5487252d6e21e445f8aa12d663b5a11bc237009a5ae400082df818e38ba11bc127000208dc76e81e70df65b4a11bc1270e4a013400096c30bfe1274b5b8879117e2a8411b81fb1db65abca4686530ca23bd477893a70d2908de2ff8001024e1c94b5b8879117e2a8424e96c3176a511c32896a0824f049c11b86131e7908de093804d2d720ffc00096c30bfe1ed40ca86450c32137411b94f32ca619bc16f849f1c5e38d470d8e170c52272216fc195009a1914b2996c30c325ae400085ff1e7216447808edd00962b6a093c04d2d860dd41b5819505be3cf42c886450c321ba4b298f01024e09a476e823d16cd0b7e16f804d2d720ffc00096c3065a3d8c30c943d17450cb6000802d00e20134b5c82df09225b0c2ff862925fa21e445f85fb065a13743c1871915d90cb631485fb0bfe0cb4b438eec865b18a42fd804d0bfe0654b2986491ede385419645fb809a0004b6185ff024e079c30c8eed274e01b499182cf1eda194c234c71f0d010b7e02696b900025b0c2ff8b9d024e18647b181e726e23bb2093c127009a5ae400081951e1a3c440f386452ca63b5a093c04d2d720ffc00096c30f6a06540fc81df1ec63ba426e82370cee53ca026c00100e25b0c02685ff1e6a049c7a4848b05be3d3430c8e271e0a127c0fc8b9c85bf013479a81271e920004038848b2d8617fc3db87b3093a5adc5ce887903f2079c45f8f051dc218cc71d8f50824f00040268f35005a5b0c2ff81950c7e17ec7a6862f093a103443d88c9024e084c16f8f510e6a1c6498742df8e3a4f1a093c04d1e6a17ec7a6849d000200b42ff862f081a21dc38a863f07ea1edc3da81952966483400886210cce19ac2348f551dc23d4c9d682df1e410006b61804d0bfe1edc3da8195000218fcb5c8f351bea049c2fd8f4d093a1cd47a88731104a021239ac7b70f6a19943108733144117eeb618f0a824f013400096b9024e3c14b6187190e5213747a6412780020134b5c8df5295a084c79a863f2d8617fc3db87b3032a18647a68e270c5e1274252887b119217ec38c871d024d17ee3db87b5278e3d44332873514421882000c04d000237d401e8e2700fe013402d80bd1ca917de4718e54810b12ec72a4001ad8606542fd8885000238046f986450c3213743c18ddd2ca637b438c86510bee37a2000c0010b221e0c71980010b2202143c18f5b032a1ed43db83ff1eda19bc31086491ede13c44b596c3093e358a3c1c3ff2d861edc3da81950c8a186426e96530c421c64327866f1c6a3c5477885f783c217da2c8c3ff0f6e1ed40ca8f3d1e7e1914337862080035b0c0008f3d0c321e0c71140018ca21c7c2ff8629010a1a0445f88792782164443a80011c6e527470645918b3e16542c6859b1c5100062ff86510e3e18a434088bf10f24f04b6181950b22000471986450c32594c70d8afb1c2d25ae2c6859b2066527428d408580c200f404248858bf60ffcb6185ff0f6e0dd43da836b0b1a166c0ca8f631e7237f432286191c5e594c3108f0d093e3ba43378f6504d208f46268b6708f610dc0ee8f5918b63ca42ad96af0a3631622fdc50d0bf51afe78481f71e49021623d80848d2b3bcc2c6859b0a363b9427887371ac117ee34a85ff1bfa380c6f98ddd093a1c9431293c110f621e446488bf0d0217ec32b86bf1bd2086c03693231bd91a562ff850d1bfa37cc3288ddd278221e445f948c8a1b018484644698c9e1994333866b1ea23d54770869d0e8a063c401442f9e420dac1b886670cd63d549818ee08857490474f440783ce012c61e4083807a1ba42ff83750b2a0dac8f494230106)))) (q (q (ReplayFast.packedGroup 6 0xa148104a278c5200e40f693be94431f5490a9642942f0eb4b3a4a138bd61ffa508c29507f9282e09a90d093eb0e0c97349c9acb2488c7a549818bd656f2414c55d021220a24bbd2e507b1226e44d954c92eb132451a4971855227d244bd2ad112e13ea4b5c34107b10c1693988fb06aa4be2162c305058923863688f1a918f0e8c0af484187222102442c383249d21ee8cc919c90ef49440ab484185560d1c175482587065722324c2ab068e0ef419240118c920042400c4b7097242823c1c381242d1cd614a927a8e6305f43fb40118022284235fc5df0a9518660f681d5232517fe2ff91ae88e3177c2a64467a366450410e904c87fb0efc98d401180220ff222ec21720d1116e22e845b08e2119c8f644598bca168a1ffc44d08b23fda1fec61907fe0ff435f8ff508963fea35fc3ff07fa115c23191ea8c3311b41ff83fd08be114c7f940198c321f5a008c4490032004404046958322064c400467f852e483a33ec0a3162519261ff801900220ff403f848889f3208444a84f88c670ebc1ec4619a4d62892309c75901be26ca196c4b7065918062648a36882313dc20845ffa37a14c4886458fa7821184720430f8ca61194821430d861e0c322a9c0e701c629ca287cb7b01ca29aa27ac62b0d09137624f8840880f1474a71851e865b112c9c18aca846f18ac0f68efe817700e42074089808a00046ed9556805b220c74b40018002143c0168481010d00b611b80012d1600b433a86730a1e0114203402d80025a2c2ff85950b3602240168bd31752020e21b854a805b022404180010c2608dc287802d2d1617fc2ca859b01760cb4b5d836908ee3d347b6854b0b1d0cb62ca859b065a19dc2a58d451b0e104c227c4c31acd10ae1c7925314490cb633e8ed703ca3bf205dc2370c2600b4000968b0bfe19bc338867d01760da41968f0881773bb40f28f2a811308dc309802d00025a2c27a844f011219bc26e836908550226044844f046e184c01680010c9606547b683690aa5022627a8527017602222a9c6331e2a594c33e44dd8cde19c433e84ee889f13d404180010a1e00b42ff8ba9089e11dc209863308561cbc26e44f58002184c11b802d1eb60da478486bf0e56113c5ef872f1ebd08de11b8082889f149c05d80891e8e12dc5e140bb8a1e000423b945c8113149c287802d00020224215836909de02ec7aa852f1d3e4b44374837506d609b472a823f18cd02ee293852d0a563ab471c80bb25a23992215cf4d0a560b3a044c5270a1e12dc25d8f551caa14bc9688e9e8107184c33d850f00023aa4b45864b07fa1edc3da85950b36154ca4c93150c02113c99486752d6a41d42a5808917822f44041863281131654000864b0a1e154c98a859b2d16113c33a854b1d52184c33d94990c021edc1fe87b5265241d4b5a80450c3210ac6cf86491e2a3d7c0fb8f2d0112523c7b884f51d0d19262878619010712dc041442b8c6612dc7a38f550a5e10aa319cf511ee614ac7af46198c260004325850f0aa64c54a4c86012d16113c33a87b707fa1ed499485950b36152cb5a8ea90cf641d46c284ef0f66365c30c81c519b61e240648e388c3309fc63244ef9e0a3c742958f08889f0004a4c86010c96143c98a85530c2619ec75484ef2d6a41d45ef844f1e0a3b5c78a8f0903ca12dc77e8d7b0112523c78c84f51ce5113e0008ea90c2619eca4c860109de41d4b5a864b0a1e154c98a81e10cfa3b847728ef10112523c25b8ef3089e39ba277c00129321804325850f262a184c0168ea909de3d6c7848ee50da61cac0f08bde89df1654000864b0a1e154c98a859b2d1619b42a594990c02184c0168ea90bfe0dac3d983710c3213bc319948f064e0cb4395867d17be2f4c5c48be70da61e2416746198b2a0004325850f0aa64c542cd968b0cda152ca4c86010c2600b43278a4905723aa42ff87b50f621dc430c44ef8b2a0004325850f0aa64c542cd854b29321804309802d1d5217fc1b5837109de13d43248089064e0cb433e867f0da63d347958eed266e0b3a196cf051dfa3b5c1968f1c8cff1ec43d9872b0cfa2f445c38be317c23a0493287ba8cfb07840fb8eda8c6739f47398e851d1618cc73746499ea63dbc78c8f751de618ce369872b0a5607845e846198c663dbc78c86d30c3118ce31386330e56186434086d3117a3d3477682cf260e01649c746339e0a3b5c78e80590e8a4e3c99d87608c331cac5e58d9f03c25b2477046138a1e00b4000861309063d8c1b488c68c27021c28745fb9c0e0bdc5b0450f805a000428783691c02031c71945f78be65ab22fac78917cd143e28780cb0b23031c70d450f9bda03246ee402d80023aa4356837506c600b4119444f89ea35ea041c001010611dc02284bb0bed020eabc8082881b120c0434377897212dc730404d9a6634f4665810d164500b601680012d16192c2ff87b70f6a0654b5d8601009a120cb5c86651bea377470184a30e3a12dc398404d85ba0004524860129320854b5d8ea9053601342b68188809b000402696bb008a123ca1780012d7601342478601293208dc0228377080f16541b587b306e2166c92083252d350dde000804d2d161cdc33c432d83ca4cda026c0010c025264b5d802d0c960654b29847308ee37a411b8ddd1bfa37c425181e5176d00b635680012d16192c1fe85ff0f6e) (ReplayFast.packedGroup 6 0x8f47014409800207361ba8363045900de0e68036861f032c6fe41cd86ea09cc1b18a70806f06340e68f39081206340e680370bee000476381eb1bfa075477493531d063ce42c6859b1eb214742798c03042e38ba01bc18d039a3ce40008ec70c6e00e401b87b70f6a16343d8859b0bee3d6418786e509363b04440880d03460ae43b996ce861f06347ac858d0b361904aa996cc839b00dc139800106ea167c1b1858d0f62180c31781cd0e5e12b422141cd88c200040e68ecf03da194a0e6c72b0002073426e81e11d624d4c4338e6b1da60c3c2fb8ec289bb1944230872b0b1a166c26e85f7161e146c5d044dd80021ed43d886410ee21dcc27682e1289a39aa0e6c65108c21cac3db87b103da137451384f5093622fc41a8a2904261b9432086290f62073471b465380023b3c26e8e348c5f00dc30184610e561edc3d9862f0196194c701872f2029194e0008de503da18a43db87b10ca2502451388bf093620d451482130dca19040e68e048c5f18bc0658de88c5f1184395827306ea0dac0f08ba70e5e09a45b2823d0196380a301c0011d76180c10b8e228c070dd41398363000208b40008ebb03da180c5a8403784e60634000837506c608bc01b8ebb1e7a08646028f390c0717dcb4e40378b1a167c255818d0002180c01b864d0c5e12742308d2e8c5f0044000837504e60d8c11787b70f6a3b1c10c849d0e522ffc606899108961d04b558620806f0634301858d0b3e12ac000837504e60d8c117862f006e194c32b8461093a2ffc10c8ed32d8e3ac2317c00106ea09cc1b1822f031a3b1c10c849d17fe102622f85f71eb100de2c6859f095600041ba827306c608bc23087270c5e21f424e8bff050a00043d88685277e22fc01b88791cd6102417088d789da1b9a43ec7270c5e00e410c92088c0700043d88ecb1ec61cac01c863703da1184301887d288e22fc43c88350176068c27682b90dcd21f63298657059e5b1c776460380223d8c00087b70f6a19347b786030c9e195c31081971dd9180e0008ecb0c6e1ec4a2388bf039b357c6a7418d802200043db83750b3e1ed41b1858d16d6065c33593992d8e188434c93a126ca188c31e87330e7e08bc25581cd294e0bcc0c6860311ae2b2c7b68ecb1ede0b3c75386590bee3d6c297887c9597127469748d780023aec79e86fb84323012301c58d0b3e12ac46b8f3d0df6180a46bc58d0b3e12ac225846311ae38049518f4c91af1274301c001181e0864208c21b1c2506360008eb51e2a3c447808f191e3a063401c869d093a0fd432c87450c064aec565841108c639cc9a98dec839b00445b5866b27421a642c6859f0f6a1edc0cb86210c7a12ac39f873326e2073478a8f051b3e3c4478084b7093a349a0e6c01116d619ac34c873f06ea1ccc1b5826d039a0bcc96b805f26e24e642ca817527421ed43db81970c4218f49b296c70bee0dd41b5826d0f66235c5c38f9318a234a40f58df51c0a381c32d852b1be621f601c887c9a53235c2cd858d0a3600042cf859528ae2c3c9b18d3098a32b7c5d68b6517d22e7a5b5cb6b26da19a42cf858d0b3617dc9db869927424d9428d84ab0e7e31447848f111e023c6424e845f09e234a2628d3b721ae2fb61ba836b04d200041b1822f1bce2e1c5f6845f08c637e25f6cbed18a2086469996c51dd931462cd858d0a3600047588b0f047a31425f6c59b0b1a146c5a88c031a662c3a5c3c00106ea0d8c1178ecf170e380c7af8bed08da2d426f3c0cb1be52dae2fb8b6a865b3b5c7888f15065a3c026b0d41d065d34ce0ea81eb1bd1314e0008ed71d6a07646f64b6b9ac209d46f34b5396a62dac63786eb18e52dae37c86ef1b7d2d4e6c48c610dda361213ac59b0b2a152c000837506c60dac34c87330e721cfc134822f09de09d47728ef51de2114c25b852b1a6513be2cd85950a963c242778f1508a612dc699427596a609d45f6823d16ca2da42168b6a97db000476782191ed909d600081d504ea3b0c769852b08a6314a5a9c00116a607547618ecf1da614ac11e8bec96a72d4c5a8842d16a9379e000837506c60dac75f8ee10d321ccc39c873f04d23d441178f4d1e0a08f410c81d5169535862ca859b2c12358418b85f70a99367e2258f009ac31ed43d986670f3d357e01c8879106a02ec3af81a294d700043da83630f620dc431d8a6b102535761a089c89ab3137c2b3851a9a5b4cd4911936e99b70db41af82e699970114754920f21911b8e371864309592f3e7f284551fd1154e5c08341172d143e2a9850e978f2f3c5e4855d178d2f3e2b0855b179d31e6008864500a13166006935e989b1d2caaf4c3f802258540114c3d987a128c24e905e987b41a424f91f297d318d490e92dc97730a341ee4bb5850e21425d8c5eb0ff12ebe2f587fc93eb0ebc2e885ab13e925ae1be896a974718a42c74633870218ca5c3cf1503d6380a5c1c3f321552d9e1de8b6696f70d1c9654b798ba23b9a5b7c3bf052a1a6a5b3c34728c12d861f983f1228a3f7c0f7919e92eb4d5c4ba81e903da07548c2497592ea075c63c4b238ba254da587c0011d863aec2788ed095f7203c3e04aed88aa11bc7f94085810a3d4256dc5af09b6039c47a4a7383d607540f68fce94e300041164a4fa26244f40ef8fb892eb45d40ed919e802325d452785f3002129aeb4c82e6946b)) (q (ReplayFast.packedGroup 6 0x3ad415f8f18858713bc78242c180020b0c75c8ed1058239aa161d317057e0b0c73b40858c72021211ec00108223ad470d821d1e21080e1968f04831b19acaf540858e721b7a01ac087006900de91a864705ce1dca01ac2df1bf9001600081ed03c23ac2001c0010f6600dc00280030c5618943388eb513263b2a001c23d006e02140c6870f000600140d080350ae20bcc000820307ae22fc45e8835260e0fc425a84a11da512d600087b3289e1e8c29393311d7e128601592b687af195c3d887b30d0a1c643fb83ef2d21080e0028085000608f40d08571040622fcb43420389420f5c0028085047a15c432b818f106a080c43f44a1810a000c002823d034225a21ebc0850006001411e81a1094200d21c2d30d07ad080e01b8085031a1c3c0018005047a06842b887b3175a195c00087ab0d0e22f438a84b50de6080c7678dd90056068c45b80c1070a217a250c7b30f0235420d0c00103ce07cc7584035847a0014001818d006e021438780010f621ecc01a8f151d9e3bc41f786570096505438a87f7117a1c6427a4035847a0014001803700021ec43d98651006a012ca0a84a10e2a3ad445e83ef0e3e2a843fb873d1d9500d60028651047a000c042803700021edc2cf858d0f623ac476b802b0e3e13d445f8835116e084c70b81a1006a3bb22b8c0c71c2d128632894150e2a22f438f84f4847b021c0028003031a00dc042870f000237b46f48e031bca195c38f81db09ea22fc41a80011bca1edc2cf858d0f62377401881a1116e380410980358e7a1b8c36f4005831a00140438dfc800b063401b8f0d010a00047638ee903b2000c06083ef06621e9c3d887b317162eac5d6964328f6031c4358adf103e05e47298a6e8007063400185f71eb2194c46c4003810a00dc0c6803507de000c38b860308de11849d38de91dba0aec0024003831a110c00193a7010e08f2001c18d006e021401a83ef08861184237845500063d0c7038f55057615c2221c0870c5d000e0c68037010a00d43d983ef0f621fdc39e846108de0cc4000859f0b1a000c3ac82bb09563cf475d81db172e2f9c5f28bb7075e128444242bb8f6a1ec432396a28007063401b8085006a1ecc1f787b10fee1cf438783310ce200140018e04800b0dac1b88571069a358422140038e8a195c0c780010f561ec43d98e031bca375c70081db0d3a24e445f88bd106a21fc38a8003000a298c4fe8a5f116e068c0de87cf07060f5c15d95a710d515c6000836306e201849f2932c806b1c3c0008ed71d6a027432b81db2d6a11bc23584610c561a0c6f68f091e0222fc45e93a726d220d438a8f1d1e3200d49ae8e731d2614e42b8470f8e1e3c3443e846b115d21f6387887c915f17dc784487d9e1a000475a8ed703b62ea2387c7b10f660fbc39b87f68ce3000431586271da1194e3298f5908be11b479c830f1bf9194eb4e830f0c5f11bcb58430f80c250aa042c037031a021418787370e1d0c3e78685f70ce218bc784846b0b2a166c72486530a2a3c14749854d28c5021601b818d010a0c3c1bbd6911e190c3e04287190f621ecc4c74085831a00dc187833110fa0fbc9b880851eca3d2425b88ae810b063401b887d26e20fbc1878331010a22ec1bb48db80023b3c0f98e02917722bc25b8e03018e38d21bbc0010b3e16542c687b30b3637d4a2b8f5103e62eb45cf86f909762d941298e54810b22bc45d8377010922ee02f88e504a6507a457c00106ea167c1b1858d0f621ecc69e8d3b1a6e33d439e958b180e0ebc2588c0107ae349c440c8af10d521f618780011e1a3ad478a86531e0a12dc5cf81f31bda219c2fb84ee8ca701b422285950b364a049d48652861f0c3c9b88443ad2a236a187d371253e08f698e96be813b3c3422a8f04806f06343db87b104e600dc204830f007e110c32194e90dbe1cbc04e946d04e600041ba859f06c616541b5858d06e2166c13480c91c5e384c70b8e35047a11ac71493690a220bbc71b8e0d058630ea04ec4430f6e09cc01b84090f62190c36f872f061e00fc0c683750f6a16541b587b328da09a404e887d00c2017402d8a090cf205d4440877d15f2315c62784bb1db1220611f84dd1c8902760008f651d9e38d4778809d257e3c3a221c037061e4fd4440818d006e0c3c221827308120dd42ca836b0f66017c030805d00b605d41338943144e030c72e8e551c7a0fc410c88bb15d63b646044a27818639124a1c1ed03aa3ba2440c18d061e21f4030805b01861c9c72c487d806e4fd4187472788aa395238bcee908aa3b82301c46b1dc913762cf85950b1a166c11d8e24888700fc13984090b36167c00085950b1a3b1c221947128ad110e22a841100023b2c2cf858d0962384c2518bfe861f09cc204818d0002110c26e8603061e4c740f68b5089bb000426e462f8f6e1ecc33882650e2d110e01b818d088618bc06586e58002379410c8e008ca717dc2a7462f861e000413984090886032c6f281ed0e5618bca51874116b118be187800104e610240658de503da4dc46f0827306ea0dac13389431bd11046000862f08223b2a317c219042e38ca221c27308121edc3da87b10c861b7c372872f29f20c3c139837506d609a431781e1088518be0008de91d623bc47668e168887000422184dd89ba180e6f280c51c25137610b80cb1bb9110e5a88b4b08de) (q (ReplayFast.packedGroup 6 0x236613694e1096922ee1df839106e2000417483752c7a190411e95c71175235e11e8b5a919b01fc45dc77516b50aee00087b70f6a0aec208873312ea258a45bc0032d3e2c7c24848af9432059a44bc2ab29ed223e2dc8413250615b42cc851c8b6b16d404c962e910b1eb42d7886091070eb41409583268521fe106966e90fb488c96e487780f2050a43ac55d0bd921ce2e6862e90bf139c088854e8bf7006c00a85fa90771e5c3c8823a906f15747364813a42a18ca407d5f3001a4bfa405c5d32685090604b82412a711f3e1c194e707b505661c080972aba05623d5c3a30b963a523bcc5d10b4e203c44c44fba81e13ea393c3af12d51c5e102826724ba31e41164715870221dc319470f81be565237dc3af0de30df42db8c7a8b0316040b346e5903e489c3eb92470f7d072e0e581b881d316c40748896805700ac0ec804b10e65052371c49501611b7e22a84d9111e5122343cea92c4212ba342c287293654b2341c0e30682526c0a9467180ce1102329c69f0cde08ea317c5a70bd9189620b84ac8c43177ca0c4011802248aa301c0112cc117ee008962c8bef0044b354595802252122c7c0112c651636008958c8ae30044afe44f580222faa277c01128fd137600893a28047004401144b58022202a255c0112b5d1296008945a894300448ad4469802255aa228c0111e4d110e00894ee80a30044028442f802253ca208c0111e2d0f5e0089548866b0044a9942f78022555216fc0112a810b060089294857f004499c42bb80224ca211fc01125d508ee0088620804b00440124203a55e183c20040bb8176430c25c91fe817712dc25d90ba813b01048cb4095807a06ca01ac511271100b628892c880070dc43d9836b000600b41018095013a02ec1608034813b4ff41928e1c812b027405d8003006a080c01680950476021c98e94a308de0dc41b583270bf637c211dc46f010e37a204ec02d012a02ec101802d006a19ec00183750f6a0dac13382bb057e027476b8e45047e3bc496985370e2d027633d87b5047639241218f1525a614dc04e423b8f6a08ec26e92d30a6e1c9a15fc003006a080c1618b7085770dd41b5826705860dc419382bf05760b7c19a8efd05ee2dc219acb7105ee58c478e42f78476118472842df86ea0dac13382c30aae1ec43d98ed71c8a17cc5b88be517ce2f641dc8334857f0dc41b5832706ea099c00082c306c60ba45b88b8117120b7c17b8edb1d620afc77942f780020dc41b182e904760bdc7264335847e16aca6e42f780020bdc78e8ed31eea399415f823b16bd0b762d585d115f50b06043931c840700d49b88087263a02ee0018035005a025433d80870eea2ea204ac5f307e61e9a01cc5af11e900de01f8422805b00b400180010f6a0d8c3d88371006e0f5c3d98d5100720b7401a800300021ed41b1859506d60dc42cd82e90ce2326416093711a724b642a58d4501760ca404a40bb8f66354433d80010b3e16542c6859b00d2509c3ba932311b6194437586f90de21a046a68c55117a0a5c12988cd294a421c47f9456812b333c3c483351e61013e47e863480730f5c5d4402d87ae0b7401a8003005a3cdc9b880011d8600e479281f10c561ed43d88f471e0e4d5415c8203117e21e405d84ed0ef219040278f5a805b0f5c16e803500061044217862b005a3c7c79a81f10caa4d5445f88bd106a4c1c96a8883027639e474d8df3007601a4040402d8c5611447908655005a07b40f98efd1be2519479684690caa22fc45e8879260e21d44418e77284e3a5a016c6550c5602549aa93811be222fc45e8e7708864c1c01644518c561ed42ca87b30b3607c4a418451094202547a984a5007218ac3da87b110f220d405d81a309da0ae43bc8641009e3d32250c62b0f6237d47028f0726aa0ae445f887911ae02ea228c1f10c561ed42ca87b30b36114425084a5917e20dc96c8f548943480c73e844302663a7a228c05f03e2480ca41862b1e0e4d5415c88bf10f202ec27693e50f6a1ec47448e0d0ef212943208e848887034401d8e42885f00042cf85950b1a166c75c8ebb28ae19542218de5085e3ad40fb8f031c25110e0fd8094885f18a400094651c263b3c38f858e88234dc416e43d7888600d216ec035010e18bc001803517520b0e00082dd05863ae216ec00103e2079475842c383e2076c76d42039e4a0afc7b04035806a080c39f82dc840700d4001800106ea167c3da83630b1a1ec404383d71026080cb4f8739045e104413a82c3085e0b049ca84ab08a22ea42318f1f057e3d02228c0011d763b2c231849d173910be000837506c608bc5bb8b4d08c6115c21782191d764edc75f442f9e7a4edc7a6441180023bf475a82df1bda07bc5bb846308ae3c049db8f04858709d40008df11bca1b9441d8e0484eb000413a8df103d2379213ac00103d607d475c42038006166c3d887b507ae204c2c682750c7a146c31c86990e66080c7848f1905be3c046f684f108da3252101c20326e22fb2101c00106ea0d8c11787b50b2a1ecc2cd845104064b6416184111e423d1c75f8f35295e3d4a208c0012d7a1bec75c8de502763b0a101c00117da080c75a427580221edc3da827487af004400087b70f6a0d8c1b882e92c7a29ac13ac3d72996188433586672d8209d42178df487af185434b432d86762bc216fc0011dfa) (ReplayFast.packedGroup 6 0x1fda3e3c5b102b11ad61cc82e68b2f24bc4878a5d0b2e1ad44ea87e70b6e29645b589a30732273c14995928d6b27541a089cf0732268c3f38f5d14b1165e3f38021002e047c1e986b5115a0cc43e38596915b16dc1c08959075a272463d89ca8d6b06640ca86b50fae037c47f8759246e23ec40a899b115a0f741cc82730459266e0108017023e065c1989623104a277235ac021002e047c1e98197104e23ec512899b0662588c17383990d69266e41388fb144a1ab440f886b0332065445683dd04e6486a47fc19505da291419888ad91fe0eb44a9893705130a2457b88ac91ff16dc1c083d910d6489c4cd89c912a659cc49b47c38f8623fc4d94a45833606549f64a43812e2b7a074c4db01d11c3e3ac886b0e1e0bb2173c19b032a0ba430982e69337266c4568a42897b0ebc1c085b7097927061d78381033606542db8b4b2ab61c5225ecb4b097a1c52487c92f070218540c5861f0f3e2d8453083af121e297452285d51382072c37d863308562d2c434862d11fa1f54a78869d0f0a1dfc9a549c1832e0cc44e0832a96d716dc3424b61925e29845b2863310d223f45b04b65867627725b0ca451d0227725afc1db1bd12d66199894387064c043df46b592860cec35a491992320d54a884b518ba64bba5a6c5ab2b812d2e5f783d893ab052c4ea41cb8702072a587c8b7031124561e381970336046448a493d875a0ea449e4afba42e28c257cc5ab0bd92bd606f922895e317443ea4153812e054a317c5610c5d2baeb1388cd07961fb40c34929850e526c4948e7b125d24a6494906f148128661cd967693ab1ecc1e7925e938f4ab473d898891ff23fc50c89c6937f062445b87f8934314ec2b948c78b96231a466c9a113ee0a2c4c64597919a165a4a1c98d0676262a2cbc9bf0682275211ec3e7128629bc4d18aeb047a1ab42cb892e95d729bc3d9817714c22564a398a3117d226da4a1ca6f0f622972002c197032a00147868eb503b63b5a002c197032a00144a18ec694df0fac53746b593c21ad44ed4adf832e06548228f8103b240d2537c199033629bc1bc47c38f86273a0f0c1e11f812b2e89b81e122c92a868aa91a1042e416a538ca4f147b3f5c0ec91748f871d7c51e46b78b6e1adc3e14a6f802e001a535c19903360e4c6f54a2987820e5c92f4a27872606640ca829b0459286607189289383065c00b80210336047c6e3812291e318d490a88f091c323844b049a1850e0a4c4d0499382c205fa183c789060d263e31a894692d30eb41d7896092730ebc48cc8d7113123fe07280e7123123d6147921691cb404c84a915c91c34e4c51c48db870e31ea46bc8fb102a25aa466c3370676270245dc29711c122de0a487b10746497a3e3c615032e187c0cd832506560f243cf477590d215dca2547178bba220a305d37307b916a61ad8324897f0f14138430785520c1a252c3c5040a09b40a4839f06f20acc38b445b8e0e1f7a1fec66928150ece77b96551eed0136485804c86a313245e142bb84da014413341558cfa3662026c15510ca0efc102839124be1dd475e920f045a1ab40d382bb11d2027c25a83fd009a155c2f9845b0fd21fbc369801f094a174c25f88330bda0d441dd83b311524b8467944bf8b4a057c2d444a5965212fc599445b82aa219410283bf057623a422d94a70c1e483c1c8822d0c8a497c1fe804d0be6069c75e84b50eea12940c044ab8db61fd2252d56102be172c36e445b877e0e44102822d0576069c0aa886511d2497c90783fd009a3af425a8b6f0d3e1cbc3e343fd834e19141df919716de1a7c33284a4809b0e44102822d057642340aa83bf0722497c102822d034e3af443282bb11d212d490786450eea0ff4a5393e30c1e19d4255848f08b601343f986d3084a0ffc00f807b899234e2026c48f10721544026963f00f6492c5e781f702663ec2026c04d1aa22c9405a8d4c89571fa43f287eb119a1b7222dcba908b610941ff445b8db655845f28be715d20d5c53d43fd82aa0efc1c8925f040a08b40d38ebd10ca0aec47484b5241e19145b7885b0956182a15dc391040a08b40d383bf02aa483c3228e4724be3af490f845b11761c5c34f872f18f212ac25a84a50cca216c3e383fd091e0aec45b83ff15bd1f1e1c88775241e081411686450be6235c36e87c702be060246bc5f3119b55840c048bba5c601945b748b7877e081422d921f241e0e441168645257a123c39c81bb261e2dba1fec3bf040a487c1c8822d034e0554907864524be3af436484a5038e0ff45b784b50956199442d860a8eeb08140aa8391077e55d46f5445b80ce01b413343ff88b6591c22f83ff1fe507260e48b610eea07c4a6d47759f6e07ec89e41c983921dd40fb81f51f811dd60e4915303f23ee20e4c1e90391182e1df8ae905774b045f34155872200041ba822d07220dc400082e701be0ba43ac87b706ea167c3da87b10f660efc15d817d02f61fcc30587750ee21464a09823d150226cc61b8af5182237bc40e81548eeb0dc41c8800105d20aec3f9817d05ce191cb1e876f116d0aee3d887b30fea0e441b8800105ce0ba43da87b1057600ec07b87712c7a19043ba88d685770e441b8800105ce0ba43da87b10576005407787712c7a190411e88cc85770efc1c8837100020ba41ba87b50f6222ec3b8821503022364397823d0575)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e0b182e707e60a844c689ab13e627ac77187e714050dee5018ee313d50b9e0b1824987e623fa0b1c37b03060b9c139896113624b1c434884d133a08041d5801f07a60a8400b801d016228ac1f28ee314a60f3c4ea84a904920e9437481632b524d9a4b0c17901f10b9e173817914a124de49f83d30542060c91c8961128e13243f3894e85f72614696893682c71eb40c1923904e6066c5598995137a25849638201014221a40b182fb13c5265600b81970042066c4ca8adf864e0c943cd811e932b24f44ca494f9362253c51585db11052ace0bc8a3786f6292a4cad23907b621a41e88ab3146e26bc4eb8947132a1eb410082fa956748e41ed886924424e4c26487e7129d29ae2ed80a3244929661968946949f13244b94a45873240fa520c6b30b660ebc3e74a3d833206541cf82349473137c2b3854e94530f2c3e14685832e065452786851479289e75480410a4128762e387ca863f0c7c18c837893cf192ca4749db852e49724ecc3a3215d1dd61d696750eea59ca4e6c5d1075e0d148804289851255324e5c231149212ba4e4d0e902523f9a4e3c3c506da0acc15d41af879206ba342c2730d0918962e4862493870df46ae409d800202724e0c14b2bad09ee1b28ab2814f09ec05349bf866e4d023edc09f2ca909d613a87da936b0004a4946218ace188242fc5e710bd116e1e6845a8bf700342fd4999877a2dea4c8c5b91ab1262e2e3966c931318dc8d2446986ce11a204ac63f012925de364931e92c70004758495380023792497c0011d8d24960008eb485b30b640ad80fc85f70ec417d47038cea1c0a490c3731881245e1b2964a85f3000417c4915ad1645ca234c37508d1244e159849892130e8c92c86db2ac2527479948cd8992135c5e048bb875a2ed245bc5ab17c920de10295a08e3725dc2f641858e3606141c98273033206541164185830a27ec14089b68f871ec4ac841858f861c6c4fd819716de061451387b32a251f0e38d81950f860e8445d88368f871f0c0a883d310ab03e40c447c383320654139892f073e08b2390c3cd06f11c6e139823d11991c3e390871b0f9d1ad630a860d0d251a160cb81950c67293c0ea81eb1f910b1e19982a9058d0f9e319895313550f964d880a514550f461e880a5014624ea1e8c9af0142251a0c2c3bf052a29aa0c1c3d10f6206141d083e524be060c1f98a6a87cb0f9c34283cb078e0e9c1f286b507a21ff21f2c3e50d6a06141d086d12c9209cc53089b70e1e242440a84c913d625cc73489d68e1f18d451843e587a2276435a8a53003e27344f9837d13620ccc14083d510d223f41f246b5830a0e844ea83d10d6a0f0c42a46b5830a0e844ea868487cb28ac31a89b086f713245184185830a1ad41e8952b07ca0f44587418587a2292c1f287e107a226fc1f286b50fc20614367837b06b60e9c1e5857b0f86231c28c84ae86f70f944fd81850d9e171c1f287e106f60f4400f81990f62060c0cd839d06f20e9c35a83cb0f86231c0b888c315d62d9414e870e8f871f0c47f88b7122624947718916916f16b40ac84c913290dee1e8860d0c3e1ddc3e5837b074622dc4f988ff899227aa45bc91514961f0c1d783db10d6207c4979539138e26623e1c4c914711ad634283e587a21ad43e183e510ab22dc0c0418591fe0fcc0c2468587a2061a0c2c85511fe0f443d882a5053a262c0c2814b07961f8492f839d0d0a26244898963132226344d4833f075e16d2342c4cf12da279c4e18921067e16b4342498b91fe0a741e89429116d215647f83d1001e005c010801d133a287404d827307a21ec40df8855072e0f9492f485587a2007c4e6818913e6061c2e588b70746231c1a083c707960e9c06f8e7f13b226c443582a90402212442a82c729b23bea47fc00f002e01fc11e83d10312061c45b817107652336b1a828d050a26321e8c7ed07a11c3e00b93df11fd0f464c588cd116e0f4452c83cb078a0f345b283a705260f74434922111fa23843878a3087a3233445b83d1078e1f8c1d389b514c22964aef8958936b24ec4de89b5016a26ba1e8c8cd0fc6262c1e988b702f20f424c5c7f113f5254e1db893e92530e744614915850e268a487c3af075626f247fc34d2c4923b61e2832e919b1fc44fd87ed106e24bc1c088cd15f62962466c7e314c11a0e1c08682897f065c0cc84be906f06640ca82730f8623341d0822c8f8706640ca8397045a08f2387d39300e6254a35ac14b0f6228a2319c9ab13ee24fcaef8a028b2f028430544bd8b561f3a173c0f914a10a2640f88a9106d03e62cb892f01f2297431986b5032e066c0ca87c3097a0b9c144835b064e1e6c4e44289832a12f4387898b13c60a243f389da8e1f0e041d492690e1e2d2a3e1c34512f91dce1e394c08d6b29742cb892f0c1a003c010861f121d18ce52e8597125e183400780210c3e243c52e80f90d6a24ba07cc3310b2e24bc306800f0042187c319877301f248a43e188fe8c6718cc47648ff922a072c5204633925e165c198814b0c2a18340cc861f033618cc53087b3079e27543f393c90b2a0b6c47f89a7245224a2319c331075e18cc0e5886b103e297419889c120de0e6416c82db245226624e4cb6b186924561d683af07522574532891513c1266e3ac8af4921f1dcc07c92290f8523fe198839914b20a244d148ad87a6) (ReplayFast.packedGroup 6 0xfec1fc85b7071e1614430881d10d223bc41587d703723b543df92ef01be1d6449f8945021204ac7a589ef245227c24a2d29702ce0eb4502493f81be24fc94b89d31082279249fc12d025204ac1f883f507ee47448e484771fcd24f649e85db1465033614980cc927b1f9c3f5893d13f2132c4f6493d8fce24f40518a32927b489452d493b9276130c2658a1e927728542688a2c926f176c2ee8a3a926b1d649f7491b8bce534a0a1c0770686050a487c391265d243648680a501422cc2486cc6501462c0247fd5b901fd186630c8aca91f31d64b3348e18cd60082469c2c102e922e60bb88838992342a43ec4c91b310e161d787af04020dfc1c2485586ba276a41dc5c50306148a398c8b90aa51c5e18983152a611c0e1028399052e08b4000895102923c8c75e923d1c8e55d411d967711b2061a362c3f907f6218235ac5c11366037ca3346b38d8a0082342c561113200e447c857f114a18ba329c3370676324230fc5bd0f95186e6598da70ebe372a30ac4730aa91836297852b222d182e00f8c968c0704e47cd46018c023f9c0ec91508c03075c0f18fbe8bef44dc0f791828b1f01047554577840a09c22b8c36524c113be47e8072819b1acc06644dda22e44742959118897f19043508020896b07b40d14005800a194a228c005107510be0028c3e802300140084411800a532a1f3c0050c050f9600285f687c700142c743d7800a15c219ac00521b90bde00284ee85cf001426e42df800a1c0a011c00500450b0600284b4847f0014228423d800a10ba11dc0050821066600283d6832f001419a4195800a0bda0c2c00505bd060e00282c081f300144694025800a08fa010c005047500760028024802f01549cf400f808a377a002c183032a06140cb8021001e005c03f82d30d6a28dc3f68a37003a18540c1823d032a06140cb8021001e005c03f82d327420664002834f243603e41f1401d801e005c0c1807f146e185411e8195030a065c01082d327420664002834f24361ad462983e5003a05e427a83c505ce268a1f2c23d000a0d3211ec6150c1a00840cb8183032a25d43498739001e005c11e807f0d0908f60c18021033206541a2834313f6273c90d823c87c7060c010898d12360a1452140058306008430a823d07260f8cb2493a100090f8e01083e314dd0f460ee81e91f690e9e096813922110ce609681371f510bee2ef928c85430ee4919418383060bec150896512c2293c4bc42fb8306260c49a82a112ca0eb41c1818507b621a4910939312e50a860108199032a4f8411e4249a27609248ca81d9200909260f981db1fa1066e43e92c683174bbc9119210819b16cc3e74021819a0ce40c1824912c228c401084c914a5008600780170042062c03f818312c20f2c17d829904e6065c0cc819b2c860ebc2ec886911fa53c43ea84c90efa1ba44bc801f04e205ac150832f0691092617d80cd07060ce40108273032e066400b801d12d202bc1ed886924422384124894729be0f1452c89d684930bec1c18273067225a41ed886911fa4884010818b0532003c00b85d927261f5449a86e9097e01fc1a682a0819b00840c582990672280c4f58297131a259417d8273032e0664124891b20de2074910867d127e0f2c03b83a701990926010818b053209244f989eb12ca065c0078017032a00740bc80af127e01fc05180771f163e340ed873f1f290e9e04f837b8e6e09c219cc02103161f9c14c81890332065c010818b079a007400b873f0f660a64007819509ea01fc1a7922f12f90bee0c18a5c83170fcc0c581830ffd062e1f981830fee00843d983cd21220fcc0c182fb01f227ea0b1c0a30bb6182a010c3f30306062c3fb82730306058c0c5802106720dec1f989f7099627aa1bdc961127a0dec4dd895d13c20284908810720f90dee4b0893d07060f6c434922106f615dc4ac92ef13b90dee1e880f88673058c1f993b113aa0e7c0c4402187e60ce4010818886730fcc0b1818b02920e7c1bd802103061fea010c18b02c6060c01083ed067205fc0a4839f0fee0dee3d983c924bd00860c1802102f60ce64b089fa8043065c00b802103360ce41e48ade8673062c0c187310316060c07c83f307cd062e0b1829b031627ea17dc149073e497a0c5c2730306058c0c5837b073e27543d9814924be0f2419c87e70f6605241cf925f074e0e0c1ed88692442275417d894f09920f9426789ac87cb202c4a343399376260c4ae89e101420ce430585d30fce29421bdc1630536060c42a418b94c2058c0c5829b13f5062e0c18273031626ec4c1837b0c0229421bdc96112ba02841a2947a8317060c0b1890f04e6062c4b080f905f60dec2d983d18f9e1ab451e437b928a34b44d6418b82c60a6c0c48163121e062c17dc6d31479062e139964310d6489c43488fd0706058c38c821303160bec4d68a1b12da24342d5964f169a27343e786590e8a18b43799219278d0bee2678a4a8543065c0ca873f245d058e1f982a111fe060c91c827302c60a841e883e50f9a24dc2e984c9110626ba150c2a102c6060c1bd82fa87cb25a41ed8869244223f44708b13131e24ea17dc61b0c2a183430f898d134e0becab287e713510dee150816303060b9c52889f3071a253a173c7e7136e0b9c4ff895d14ca48e438b42e786f625a499a8869244223847718d2d128d)) (q (ReplayFast.packedGroup 6 0x256c65649b7a4424e4c4d38d89078a37ba4a0c9b1133625024d8c3af075a2cea4d7c7e7133625044d5c3ad167125061c183db10d221ac910922709de43e46aa9393164d13be6c29393166d113e027897312ca13bc0bc8941051a113c5de4941852e1f9c56385b72b2625044d2c3af1b8525061c1950707b6327481c886a89df2594027817912e626ac4cd8941134a0ebcb21950710d235942778d54935705e44cd87b30296081456385b72b2626ac1d489ad07ba21ac40f959d193a291466949ad9346219465649abaa0e359a4cdc293051a2f424a0caa9158a2904564404f928225cc4b2899b18e226ac3f389ad05024cd40cd8869009e2cea4d5c9ab18e12326464886293571f9c0bc933510d221ac47e881f1356161c4d7899d1b0e18d42628d46935f368c31a8d7893572b2431a8ab0933725044b9838312ca266c4d58c6f18c248fc57e49ad9b1234b459649ab93360a046c3819b1671266e4cd8c70935335e490b8da2933705e4563933510d6207c3eb80df0b6e161c14083ab1b4a1d643e786ad0b7612c46d085f32ca125064b989651282266a181c3031e75218e181886291430c0c45048038606200a402c303100925064d483831282316c6aa83ab05020f6c43488fd0c6a1f9c6b44941928231c24d4c9ab18e24cd44349221167202843f389a8935726ac0bc84c31561268e19d8ce2933725cc4b2899b134636f44d6838305260f6c435922721f2359a4d6c3ad07562bf24cdc99b14fa359a4d1c9a302f22b124d1c9a307060a4c1ed886b244e43e44d5c1791551268e1d581791505266e6b2894118dd25ce4b2899b1a2a1fcc4b94995984e19f460a497392ca268c4ca8dbd0fd605ec7ae89ab12e62bba4d5cb3906ae370a4b9cf5d12e602d46134995934625940bd80b30fd61c4c5a98b39132a26a441583f10be6207c85b90c302721f5a4d4cb1318e64b746c449a7934e573c33e8cd6934f33948388d88934b36fc53e8d68934725943f98ac512ca26945338ab1016a268a4d2c17b12c9268e3f58ac88cff1b4c33f499d8ada0fe24cdc96502fa34524cac0a1014631824c9c6d329d5263e3699580906f0a5c41b498d85620b024a8c34506822df246cc00105dd0ab614b8205073e0f2c0a58f231c8e254411d826d11b203ac75e82ad0b36584a4c2c23f26cd260e1d588da92e725cc558497f850a59fa4becc251eba36f24bcc4130ae659424b9cd851eba3052430c8610f7d25b61558e8e92d3132426b8d8492cb36e42648d8692bb2d9cb2b899890ab08f442a40d781ae25724b0c34f0655257e06b8295142209ec4aec069024506b60d694bb144d256e10283c510ca4b0472382d7038a08f24acc161030125561028234929719cc4a5494f88a224724a5d28d088e252603384a89027204ca78494787921e4c3ef4895a6ce137c2f484a9112a153a4a2c79b08b525061d5950a92330d0448c493d8a5e47ba49dc5e7033205d246bc8d72b690b1e92682c6904b59d44128868926f199c499c693126318ec31c89d8925b162c256492b8952246c033808f058202c2182c3830b560c145a6451f8b8a137c28f49278fde061a48ec5e509be0f3c0cc936702ea3a8444ac5550ad2528a28fc5690a3d223e22d87fe910b139c08880eb28dd20961528c2886070c0c2648a328fb7231c0218e3f0852190c4ec43038606293238ad51509762c4a362c49300411ad6913881f0fae266c91b45858bbe28e227ec76d24b10c0e1818a0f098a28ca27cc43f08821814004842487f710944c843f78ce60bc21fac2932a0d0c0e1fb830307ea13e41fd894909961fb44aa43fb87ee0c0c1fa84f902f21fb41fd44f992be05e449943fb925a132c49343f586060fd452f87e314c50fd61818a5f0fb60e043f68a5b0526485c5194303860624742b6855709f228fa181c3f7110a16143ed85b70d6a177c18183f707ea0fec4ad8a63147e03942c38821103e225443584fd0ebe27441e79335104a26e44ef879b299a0aaca2a811904ca0cba35ac3f7110a291c2c28a3f0ab613e22c2c30307f2288c261893b0fce28ea1fcc4130d6a1d642c592f086071c542ea8303111e247451f814502a21b12181c7150fb60fdc44285d50f5a0fec1fc81450b6e161440e959d0fae288c06f83028e2b291c38a888f123a05140a88a3f0d8a1764519491d87ee2212447c3f70b6e16bc495817912951c561fb87150b6e221238ac7db07ee1c54442c95b02f224c238ac947075e0e0c38a899b16951f6e3ed87eb13f921863ac87c10d5a4f4a27cc5b707ea0fec07284f91d191f6e3ed817b07ee256a3edc86107ee2804502894113da1f6c2ec8885098627a2442c5b707f60fe43d681450b0a207424d838f0b6e055c06f80e5111d21863f889fc8fb705e448e47bda42600821fbc3f70fda28cc2658a5a8d8b1eb41fd83f90b0a2074746893087ef297c49e8937127a0fdc0be886112610fde49e8993028e27f41fb83f907f622141d683830d8a25144579221068221a41ed8287147e27448b589a48d8b04240a387ad07ee1b142d983f907f622149138383144628fc3de8a4687ef0eb41c185f3105621ac0b4816707b624fc09983f507ee1f6c05e905e87ef0fdc05e90608fb709cc23b87da8f7b104c4c887590f7a1ab49ac4947868a25fa447c9ef111e27a249fc3831e9521863d685f3028e) (q (ReplayFast.packedGroup 6 0x275cb1e922f0eb222dc5c4894317c927b61e785e5299a1e6ca2a8119203e27520d3c2330462081c0d481a70042066415f893b09ca548a4f4c6c905a124fe49f89e893d71cdc11949e9992234843428d1093c33244690875f1a2124fe4f0893e93cb1b0c36684510e5e4d9a4f0c88501e20f3c2f2839f029217ac2e4956115a21b8c25482e10ffe1b4c4ee957f13c1278ea72855493c3179426484d319ea12c42578599082a11442aa49df856e18449cb49dd86da3d124ebc1a92ad2543a4eac2ab065d1b2636c86c90041185630a801c93a31e743ca8a0886b33aac524848c85c355840758ad1073e052417040f1873e17ac0c385e706b22214481956122d62b4437180f102ea0d9c3fc87fd8db64964955823481e30d644818ad10bd6061c44285e7073e05240b880f105c3019c4e882bf1c8d03c62f5818706b222140b882e101e21fe2170c5eb030e0d64442890315a205c42f386e311a645acab0839f0292016c0328bb10db649643fe82d525561d943b582e12b5a1cfcabf8a090e6e48bc7898679091e1df42ab84c917762da45e285a72989274e23f84ae93a32b44ab085c9073e052403382f7057e12544a882350db21b2401084370006273e2568e4b09612736146827f1895254600095ca81e3052446380f112a20afc16a87c2937b134c2648d3c93774b2401d848c91a70f2c46949b9873e057c07f8041007625344cd83b28d0b039c34249b789ae13246cb49b1873e0524088811702da05ac0cc94b5057e582a28dca4925d2146a4d7c4c91b3526b610185a293372344ac3899a86b3240c2f583590ff126a6aa8897690df1074b3d46e3822e05ac0cc8615857e51621acd5610b92061c2f386db24b226a446889ad0ffa21bc1ac89af0aea12c42cc8615095d0d66a9f949706b203e4a2a86e324f926be2f3885f0a9e4b248fd49adaac2061c4d486db022226ae96484ae935349643d895610b92179c0a484df2882144c2d18495092606640c18025087a246a4d2d37129461a6a31bc6370055267601d88c69337507c07f499585620c924bec837121125ce2b08d7c92db0ac43e149698802185c30787a092a3276436887fc929b081414b822c927f13242678cfa920713242678d5a91eb132465248ed8ebe2c2a46ec0670039236e2f588c9030121163c1804f0fde1fc442248d9847609aa468c015001203fa464c78302fa2592459d5f71b7121164b488451b6d1e0e02789650fda1e0a456c1c511d91e0e6de87831a2a22cc1498ac70702370c90b8d869143526c2c34863882615b424447839a2a0a4c45088b30f0626c44318909009d1e0e6de8d150526232445988ad155235543c18d68915b2b1c1c08dc3075e22b2464c965116623246aa8d69016a4a1a464c4c31b0d22ce02787e312c922b6149921707ea2ac206bc0d704cd22860bc896490c7218c612486f87421b3c4ed45978502165a422c4cb1b05050603b834302811b1e36b86c700411ae635c8b5505162f4235cc291050a308a357c62d0d5d0c2618489028d5f23249e345b3844a08a41bc404f809e37020fec087245d03362ee83ad019a16cc1c187cf1b4a0f6c35c86af10d2488447e867d29e2545432c8745089d013e027897312ca21bc0fe89b1108a0a1c431c8ad10a12116613886310d2488442241fd8706228414381fd115b21a49108b39075a2ce49c98d8691431f9c1c18aef18460eb414983db10d248849c98c1490df2594027897310de30940bc88a1050e590c6e1486f8fce05e443748a190d6207c8378ac690df25f45634863ac860a1c1468b54908b2654577444f8dfa234443141fd93560f6a027c96512e6013c227893f03fa0f4c450817f03fa0e0c0a588450dd22b1c437827305260a3445686d305ae370c37d8bbd0bb226b4a8f48ad870636146df83af0bb21bec3ea951f19562404198839912d921be2db814b2b2621bc33f8ca1195e0ebc2ec8a20908b052c1e281fd040a0e0c1e988450b6e22b414b867f20ea09b44a883fd069e22cc1468b7d0df62f52459d593234625348cd48ad933621be4d285b72b260e0c1ed8da510d61d6440f85870fae037c4378cab0732219415588d890df0e0c4d4899d000621946509217195d21165648ab114ea0a3403b834511ea2ee4562886f052e41d4422869b0cf652f2450c8dd0dd225cc4b2804f089e24fc45681fd0706228414989b70cfe22cc2db88db194232bc4d78c8291672b2455889af152522864b2804f089e23743748973127e22b40fe838307b621a447e88a10cfe26e42db88db194222cc65749b9959222cc55849b79b0a33846df89af8676269e2ec951e91bb25cc4b2804f089e24fc0fe83d302fe013c22783cb040a228414b90750d364cf413648ad875e0ea467248a192ca25cc49f88ac8ec318b4387c76111ba2282277c7b5259d07f60bc89b1070620dc4cd83db10de211443488fd2442269c1e29561040a13bc4d79393136e36245de94df2a2a01dc0db8253038613fc0c1834503fa35e42d7870e934f05e44d888370706266c1ed886911fa48844d884ef134e26be59d80731659268e1e687b3040a55841cf814905a208d43048e47128301040d942d182920e7cab0837905a208d249fc7e71b0e132c6de444f92e6113c4b2804f135e0f4c4a0817f052e26bc4d8820502920e7c59c89b710d224fc4b589a31b86) (ReplayFast.packedGroup 6 0x19a42444ab382920e7c3904aa7821604245884a8b95662a2c0738aa69567038c0728c9a8a6b15742e883b50f1214d42bc8e5a95630fcc9524095812a08c229ace81021614d2554c20b00392a4e17b815e95071d7ca924a5d852e0f1c1cf814b040a297253ac2e711a521d62e6887494df469c17b4a678732230a532c28b17f1298e0058009142501361f8804c827f037c07980ed027e040c4694a618416291a52eca5d09de1b3411e823b2bdd297e4f980fe94bb0e7c4ed45358f1214d2414c3bb10511e163c2870e94b723f46248d230c6a342a52cc3b71051294e58186f9166529461d783ad165525164a287fe949f02d46ad4a4d87e65342525c90f04ba1922520c2d114821002370c6a10dc1291e1e2932e94874f7c6b74a41841a09a207dc00101f527a668686851a091dee3d8814907460f1415583790416070c50945538aa60d0c3bd48ed868e01323b7c8ed0039098e0a282632a591aa6354840083571dbc07b81aa83a7074c2a546a98d520de20e4c3f1039125461c389e885c70b8c4a849dd87322772439c55910e512d631584b4921f0ef4487468b86fe1a2a51fc55b15b50c1e1da83069467128c5194a3d863250b251dc0b91089013614a804c860718b41814a3987022d2a0e4c3f3039122be1d688ae92430dd44904a3785ae4dda183c10b060d09061c58240946718c4b414a3187421b443e54a2187560ebc1d68b068e3716ac1c1871a851f0a3c7a74a1b875609dc428449781ca3232107c497041d284e17b88c6836b06d402088c681f7081407d43518bca53343cd8350912b04643cd8894885300fc214451d9412147403f469192621a42300c205038a180418646ef8dde374a503d017018a3e424f5c417091526966c98c7d0df2374a42ad34f2a891e8611e82d68e17158c62a459b8f421542266c9eb18ce028c58144a594461a4a21ac66308690ca684290a903b6426213ac3bd09dd03ee0e18275000e0de205cc903017203ec2f5832905d61cd222cc29509490f060e28a12865302e407d85eb0bca0ca422c94cd0f361c2c1df8295040a0e4c1f881bf078213bc0c086c92539116619480b90f6603ec1df8295040a0e4c2f583f1009a11640c089a32ac227cc47f8e990459116605c83930bd606fc07d8205077e0a541f8804d0b361fa42f295a508b205aca9a85e50fb209942aa854f134a11ec23c84ab90b6233222cc3bf052a08140ba811711d10f06a2a811906a30994195432981721fa426642eb8da612aa13ac2b3038a2152104c7b308b1069e148827f18f903ee50d80b9016650841e093f32b0e280c1c983f307e24ae40bb8351140e216c13a8a010fd21a3c34687390bce052c119823106da082419482bf036616540d394cf00ce1394175854d0ad203ea503c3f1140e42d48658a20944710dc3338550943702e450087e907e6280c1c98a3112061b4c51184af090211dc2418a1b0aa128c605c83f3076528b636d9259293a08c2515d3df211a0bb2514c5e52999289e24784890c7a4c3a511d1c5248128861f883f3091629240e44a1f89ca0c2a50dc2330e820824b464a158992134c5cf4a138f3a0caa3d0c4e50f41283e26f851d1412020228ec03f00761472504c05d00c2534a194c36d04120ca4502c7950041244e272891283a7074c2a64a0389a601ea500c4c909ae364a489c7951225186630c914322f6076c8db49ef86f2166cae8854e927f24fc8dd46018f6a1b2416b45f793de18042fb49ff807e59724fec295040a0e4ca6b87348c0757ec859813b0c0527ee30290f293f33f740998fa893ef05ac0c049f3829a4aca0f0c07705a629cc0f08fb493e343848ce812b221927be3008fcc8b37166cab8837893d702940508b3293d30aa4071959893cb121c01f848e93c70e6492446158236044c30a49d78ce6199c24744518fb21142437c76f10dd26e62e383e29363485499a445192ee11424cdc79b0655184e9f786130d7525162f28944928716b42d38a98927f438427b91a892570814514491daba21c82476c14d168102e605c95628f23123c244863d08511c863d982050e41194e36d84ae8a3f18143048607056e4bea15ac4d709a64c62078c2b52a2d02e607880b90fc213343f0890885a31a94ac440b98bd602e40c3420785a2194a05cc39f01e2179405c83cf042a05243d984df0b8a168ca2085eb0ffe1e44103808f123a10043cd86072afe4d44a86851f2721081e4f283cf073e12a449d89b1040e27ac9b3479181e2279405c821502921ecc2f284df0b8a168ca209561092a03b40cc892b005a12ba329c653198d1cc62b08c6a817302e4371c4c912e514ee4768b3485c30a4c1408c7c85a3194c16841a98236044c00e40b98bd6061c49f81a90e6202e2168c341190d02e60d480f10bd61ffc05c879b05a102e62f580f103521ffc05c82d185a2240a05cc0f103520d2c2f587ff0172240a168d3670e6e179422d85c92ac226e44cd8111095102e63cb8791079e1eccab0883713d2266c10384a9127614ec01d80b8835306a407889ed127e284c15682d107560a0417085ab07064b9c2e7833b19b90b8619d8cf085a30cec62141a9927e03c44f68885079e179450989e51206172456886e309520d340d482e113c506a61cf89e52ac2277456882ad13da23ac44283cf0f6605243c8879705a20afc2ca87990352)))) (q (q (ReplayFast.packedGroup 6 0x20c05480ab01de131c50080b902ee1fa40b584e3058216042ab84d3099226f46008b231545020e48187d3098e280415c80a707220a64041808707651f4e26380b902ee28043f484c90fa51f56b1f86870c311f4e37187ef15821dfc2f685d11b350b7e1f8885b03924f8c754848a8413137c0a585c10412124c4a740ef8ad21aec2c080ee856b0fcc42d408389be0f2ca4a8111022e179c0a58569056a4fbc2c0886f0f161d9c01082df010503be077801c8b37166c2a6477f9152207c6be8ab71cf630623aac26724de49b433784688d2b0d34a2945a580d6148a263c2b9014e17ac3c18903098e06222c0c4df1d6d131e1e5888515a20b0427f893a8203282c7d740a7814e1a5435e80eb0aba0e443c08a590b5616b42c083bd068e0404a7684c70eda085456a44c7872216943f287ef098d16962d2815f158116063c08a590b5616043f787e90a6a37522c0ca590b56240c3aa877f0fca1f4c27e85808fa70edc7338831120e29642d6852713ba2b5a3bfc4d71ba11d561db8e671062241c52c85a70b5636c43f28dab2bb636ca2c0cad101ea0e443b6898b07e206c41764245a88a0912080c0df076e17342938a59021215e42c0810106621df4a30965725951c3e3f7804e814f03ac05388da899f1f5c5ae40a7814e1f4a16ac6131a71029e34a86bd01d6029c07586bd0fd20b5448187ef0172174c9a1882b103e1c3c2d584d3099e2fa46a987550e8d133e2678d3b0eab03d435d470f8ba64d0c415922712061fbc05c85eb2c02132426985570efe137c35d93fb1a7623e460042d58d7a1fbc3f4875505a9029e2f58181042a029c263c2d50b4e1c3c26396051b010b563719600856b1aec16a93ee814f240c2f58181056a1f9405385ab076e135c48686e31065029e05c83b70ba602840b49221114e18bc6d68d7f014e30823e9c0eb0f031324599477f81ea060215ac0f50d760ad20e9d28903a51d263a48d7e8eab16ac2d386f70e932fa46da473197d2348a387cd7b17d236ba385c5ad0b4e2af237bc5ab0b4e35fa379c7810e1d1af661d80eb0d2a240c2f581810faa1fbc5818c7f0b561af45f88a3b0fd220a464046bd8fde31fc2d585d3071a1af462182ab068e1bcc45388ef0c5e599cabd8c6a8de70ef493c87e919011af62d58b512cf220ac2ab870b13ea1cc2357c0b518cd1a5681380eb81d6165215bc755056d03ae07588f48ac325d4878885a8a47252c97b936687631ab44f142fd8d1e55b20c9c59905f903ae0c9826301d50bf62e089790a45098e3f48a0081d703ac4414193832603ac45c824189922ada10fc59f108d064e264890301d61ff40c987ef1a15064e6cd849b0bd61a542ae8a3b12ca1584100838b077217443d787190b5a54e404b827904c62074411881f0482064c47e884b11521f4c578821f0cb21d2437986311006231435e83b105f9158660d85610ac6298c609469587721c642d694dd298a1bcc37b86af147617442d685ed1152489c40f81512a6e133c1c787bf0e8a1a52357c5ad0772537437b86f3298a1dfc2e887192a6e366434ac5d10b5a17b4454922729ba1ebc0a2838f05ba1efc34a86ae8ffb366c51687fd0ac215742b18ac50eda21149f78d38945b366c2f58a2d164615842ae856312ca2ad4562c4d71af52ad626b8d950c2634da516cd9b0bd61ff42b0855d0ac628ec4b28a2d1836298e3098c008ffb0ee42d694dd0dda1ff2516c4d71839253e20f841d129d286e08784e293bb2de46778e8115891bbe3778d9a8ffb1be46c947d589ae31f2075c0eb0b2b132463340eb81d623d21e7c4d709922ad2075c7d5079e0f4cb3880eb1212240a075d671017217ac8be856f1206172c518876b0eca45f43688a63073a1ec40a5956101d628b44ee87fd0e7e0d9c15f89931e26165421d848f284257d23eac3cf2ce208542c18a1b10e222943ea85a7107f13246be47d5899225cc26b8e751b261f846cd458389923062267cc1b2a722ae225ecc332a722b521e7d671079e28ec2e680b905020eac43e85ab0706135c97384c9099e20fcafb961d131e356a1e7c7d505020eac481887d0f5a0e0c99a84bd10d221c435688a5099208544b98af90b0617241cd814b1b3630643d983cf0402217415383792a5e12c24fad22710c114d629a8cf08fab1324140821512e627d46cc474795b254e461b43b18e8e064c2e887d50c5e1bdc38742c585520ec416241e783ce420a589c6ad25991b1625792cd083a1b12587cb112cd129561ae947c83f7095452a41e3961e078c0f281fb1fa1078e8ca81e320092c4622f846b08da3fda587d1e11fd6079c8c34b0780861092580c06b023d197632e911495eb2bd46dc4afd81a24caa19cd5f9067243340988f9a916753f445949d98dae1da44ec42cb86fa0b2c1ec4afb804a15ea2d4c35d0b5126661a382ab2c7a1a4c0dd8667133124c6498930e95ef08349384af58abe3522259c5050965059e0b3922110d259d212fc37904be0cba577d3d7065d06d61d185cb2a0606d215dc36d055e0aea575c7c514fd12962528698832306440c9885c9597159ca69495b8732256a372c38f0dc91f7e565843e866709dc19982a907090b2e92682ca847f08fc3ef4adf874208ca3e5c3a10dae18ec3e54adb869e291c1a64acb8ce22b2a4b6c205078a25b2565c66f15934dc41354ac78922) (ReplayFast.packedGroup 6 0x85402f87e901062d1c02f82b9014e0a640d78347055606145688149035616ac1c880830bd617442f688a9244e2bccb338759108214d42fd83750416007425594f7035252242b795e2835f017c04181c7035e13b40d585ab0572020c2e885ed1152489c579895716320e34b3383b505ba2ccca6e8e5b0c5a1ac437a86f2835f017c04181af038f1fa45a341af835616ac02f82b9014e126c38c8083047217442f688a9244e2cd4579895716320e34b3383b505ba537472d86b10cb20c0c46784c90df906ae02f87ef10f9048e2f58083030d017e02f890282374f8caf586750aa1035e909870c81732f0c5f380b515d1017e02f85eb010608540c0405f810617ac9d885eb01060604568818707220fc40df805f0572029c06b86e30171035e155903f28a6082c0d78a6e8173046c2f5808303022b440c383f1119a02e4471963f241a048a05cc08300be17ac0c383f102360aec42288cd0242060456882b9014e0f3405c80d727c650bc0e3963f241a1a4cb229405035612f206bc08300be17ac0c383f1023623341c882b9014e0f3413582670fba0db406b87d4857717ac041818115a2061c1f883910572029c1e685e5119a0aec471963f05ea4834a53962a85770b9456884ff05be0aea172c0870d3258fa16fc5e5079a4f8c2c0942f01721544b1f81c70fb2245c06b42bb8bca0f3413582670fb20db4a2980d705ee58fc21c95d90aa1046e02f82b9014e0f342f580830302061c1f885750ade179415d8ad1119a046c471885b0886072215dc2bb2c3d046e02f85eb0106061c0c0856f119a15d4568811b285e0b7c0dd82bb88fe049e31c84ae823717ac04182b9014e17940c383f107220f34133836d01ae233442d868712e9017e04185eb030e0fcc15c80a700be17ac09381bf121e082c15583bf07221e2c041818115a21fd42e383470236514c15d82e512ba422c135405f87e60fc42f5811b108a1e8c04181212bee15bc15c80a7077e060456882e5098e17fc2fb805f1f2517de15c80a704d61cb493681b10c3223322c0c069147a4a64a29411b87e6046c0c282e58572029c2f5812702922b44041850909561b8c17244ab877e0e441a3897b1552291a172cad111c60b94a5386050cd606c42c042e595a2238c2f587f50b8e0ae405383bf07220fc4255826906da2bac979945305ca233491785f713a61a62255c72d09550aee575945307c6071c17b418581064f4208dc5eb0fea0ae405383bf0722046c50e86d505760fc453f411b8bd61fd409382b9014e0efc1c880830ed61d940c282ab068e06040df84ff0942284c08d83c0830b0fc42f587f50eca1dac3e282b9014e0efc041818115a206c40c280b90d2a4cfc9878581010e01842a88481095d1a56a5f826b038e11a20c2c5eb0fea1dac04182b9014e0efc0c08ad103621d941c892f52bb2570c2348185038e07ec2c0c1c9119914d61558a4700020ba227ac45723f912f68018faf0a623fea22dc58929c9110e94594a687af00f4b0b41fb84d6099c3328468835707ac4724185955223a2041c083120505be106826c82474cf4b1540b991d2082c1eb40838bd602e450082b9014e020c14c82150311020e05c82150bd6062405c816f14360aac50082b9014e19fc04185270796052c2f5839107e21e2c68c8a43030a15cc091841302d60b0452580f70002011a0c2c2b9014e0614001890f0416007407b841f28d1048e15585730246514c00e84952a861cbcb2f4123855606ac5d28767004207140914185882654f4b0d946882df02e410a85eb031202e42e08a010572029c33f80830a4e0f2c1c887e907e21e8ca4084e1030a02ac16080f7083e06aca3485270bd615cc0fd873902dd07ee29385eb0ae6155c15c80a704760fc43f785cd0e821ab40ca81fb27fe122c5158759088639b42f685ab09922ae2221c8a9103e489c98585350e8d07ee2ab85270f460fc41c885cd0cf209a423d836d05be559c45b87590bda22a440f92270f7612f20c2c7a309c20fc415c80a70bd606142b98087088658740fd444387221ccca5f826b06da0834335963d004107eeb1f8a14830b1704209812327fe017c24587390d1e05be34687bc80bf017c84688e927be336a091c26b0e5e560205cca010572029c1e585eb017202a405581230532093c3d385810311048e15c80a7017202ac05480830a4e17ac50083cb029605ac3aa839b15a20bdc0bb82c10b1a03743d3878b0b3213d43bf825d024627540b787f908861b2c3a0863d2c5105be3f086cf0af651ac3a041238572029c05c80ab01521d54568817714020e6c2c682f70cfe1a5205cc75501060ae40538a010bd602e439e84ff15a20e6c29383cb024653ac0ba41238e6e1cfc14c867f079605bc173834d02461f8422d81fb280a09c4942836d2acd048e1a687f90f4615ec43f876b030a06c4ae181231ae2596a05cc2b9014e020c29385eb140213fc568839b0cfe0f2c0bb80b909521fe42bd876b0eca08ec136826b06da11a43bd81c7069a0bdca2940b982ee13fc56885c907360f2c0a582e701721e2c3bf826b00d22a4a3bfc7070e0a1cbc4dc87f88eab280415c80a70cfe020c2e685272bee17ac0c487ef158217b4264877e8b032b4427a44c7a7fe1d5413540efa3ea14c489040d7ac7a587a05cc36d01ad020e2638a010e1e240c3e982b9014e)) (q (ReplayFast.packedGroup 6 0x1cd2100c2010ba208240da87ef01d60f3a0e3c08301d62b5a0a1c0eb02862b040e385d10bda22a440f954d01d62afc0a180eb038e1de456a41c78286091404182090b9e071c6ce424581d6020c561868515b1050e10085d101d617ac104949f028508262d681ab913617b20a1c2010ba203ac10489430fde050c0d54209840217442f681439156206c0758abf01d6039c0a18a7a8403020c0da87ef136d06d6ab180eb81d6017c47a40eb920603ac122834105ea0a9c16a82010ba20ebc393886910d621c447e9227114a53c43be81b50b561c6cae088750aae1d644648ea109be045c0c193fa836b06d443e41c78d0a0b7a0dac0eb1206082441b824506fa0d041e9805f0bd606d410085d10e4e547c43486e911fa21fca78877d05ea1eac13b81c71192065c15383cb05aa179c49d8199066602acaa3834b01024dc495a922f1429071e481820901d6091410085d106820df4a8f86e910fe0bd413b87ab0e4e21a447e94f10efa0f4c2f589bf030e0b540e3833387960b9c0e29263131a0cba17ac245040217443938871114a18bc41f42d5815213fa153c9810489082612283d304110a661498be284ef0e8c57d424581d6240c5008883053220dc1ca85c900be1bd42c184c917860fc44bf422f8d76566c9f7413f92fa1b6c39a4123840a0f14277823b01f70a5c10283c509de0f540e280fb047a08ba086c29712b503ae2ca84c9024628043f7813f01d61574027856312061b8c55b82d51b3103ae09f810d0402132407581938ba22adc14495371476306209fc10d02ee048e264810d01d6048c0c98d0a8247082410084c9120604340758123027e155c2ae856311920914685837d0e4e21ac9138d991a7216ac4304245832e34e209fc201021a03ac09f84c90ba2220c2c08d98827f048c104890307461b3c2bd813f1192065c789413f920608241d186cf0246080426483b90ba21ebc08680eb137e091426985ed0afa342c69c8cdd0e4e263c9de83c710d604fc60c4245916220543938d0a824713244b982010992174408680eb02461bdc12285ec8247082410084c91206174408680eb0572052c3d883a30af61d64a4b8123119228ec17a862f0bda3064682857d06660d0466a8277078e5154153923a85eb043407582010992048c51d88b1102a1c9c17a4123824635f213cc8432829091645388b111fa205431a872713d1087e30989bc8413020c5d7412381ce0822086c78127a216540868a3b1192202c41592271206048c10f820117d2134c12285ab0b06599c49a8d38848b08045f48d988403020c4d7414181063752086c4d700be048c122810d197616ac2ba410d901609140868be909a620b4408881b105e213c05083b70ba6157452c81090af216ac2998141040230ca122c08314b216ac6ea420184f2080412244d7843e135c26984fb17d2240c4c78d3889f7087c26b80831206263c4de421f8246087c2648c5f0d7a1a14634421f8246132410f84fb0b5625ccb0044fb81061d2210fc80b2442229c10f444f8cb2113a091c12309ad136e1f9950089af1e0426b8c7d09b6135c35744db89ae020c64044d789ae1324b028d9289af26dc041c05f010623d2182c1a90a9d098e1cf925c843f174c31742098b4e21cc26d855909f5064e55b8c670b5a260a041c0830fc2280209fd5a7054e087a041c73110fa1a143a3813f04c617ac0c98083128a20fc48181930ece0d042f485ab02921ecc2f584df0d4e12541828569134212a4055858b0eb22d640e341938d0a1d9c0a4883f0bd216ac48187b3112a1a9c3aa849511ae082435684ae827f1d1c2f4887d0d0a0e242d587311206098c2f587830b9a157443a88a9115622c4913881b102a1f043df86ad0eb21d9c1a0858107ba1dac09f84d7050e36ac41b8c1e827f172409f819309611dae63582e1050e2fc44c7956118aa037c43b476784c6220a2c5c4df041220ea182c14b0bca1ecc35382090b160c149484755875657fa182c0df0eb20c123a3c263204d1cc613195628e2b0ac453a4351a8aa04641f883508e17316492046fd832a12c237ad4b702bd1bce410881b02851a560849076823f017408f43d5852e1a6a19fc37d067e0a341ea45fb8f5e1eb46ea42d185a2168a2fbc35d2cc5125e24b85b381c6039c54c458186820eac38d457580be20a458544f78e62342a275c6d115bd0aee3c482ba898f0f14a90439187222662119c36d0465102614b8408895757dc459447f800216ca22ec5af150505360a6896c8887052c49542b78d7a30e206dc0db056d0e164dd80fe84ef09dc1c24347868e581c10d903c868f459c22e91b8861347248ee84f721d10b1e16383a92ae50c0e65288991af906be0d7959685fb488447e871485ef19cca0542f59a1631247718bf885cb181417e42df8992360216ec46909d50aee1848e80843f168410f41afa44622ea0d5c5ed09ae1c2a0c2c0630f49029e0a78a60810717a4447405f810617ac0c3805f05720134053405f80be240a091c5eb124d03d61e281c313a901ee0e289d480bf048c0c2805f0aba158c46486e301ea1aec03d405f830a2b440d585ab00be0ae40538299035e174c2f688a71152489c15d834718520a641a387e9055605241c88c352cce1d6429a85fb06ea082c00e84ab29ee01741d942bb835606bc2d59679038f132466e41af830a) (q (ReplayFast.packedGroup 6 0x3ae40881888107200c40885a70312026c0c3808301d60ab43bf40eb803e1e22041c5cf0b9628c43ac882f0da209cc06f80830462067444087d301d6173415482c910a623f431a85ea8b9f558414443b7871613142c1428990621f72048c09106f1026e1db82888133026404d87548143028405185ce9023169c2e3c7ef1005018e03193488b570f1c195832702d615c22b0c2e7132a00721f5c3970fde20cc1f983c513ee0fc439684ef07d61cd436383c1038a223c13443eb8f620e5c41989f707e21cb452388d70fde0fac3f789f707e20e5c41987b10e5a291c2d588d707e6171c132832b0ac204141dc87268e5b0db4a1245c7872e1ec41f983c5148e13bc13481c50e5916ae1cb95050b8e16aa396c7ef07e21d2446b83f30e5a18bc1dc472d91ae1d2404d903720ba416438f881087d70fcc1e2872d296609a40dd863907721d2213ac3510fd20fcc3d9814b13ee0fc41f5888f26ce240c96d827492070974190488f84ca422c19544f5852e4a4a22ac88f09ea11547fd48f99ba6530c67748cd919a2f9247ad2a1255d21ce4398aa719a523a6304968e91cb4dec8a248db84ce2bdc1354275877e09a413a92d28943134c25048d78efe0d0c12041df92c624940ef8952919f46fc38e91c0919b2f343af8b808a070e241c68bf487730ee428148c583860aac17489970a6922ee1e28aee917321f40ba46bd94ba062204dc09b012e1af245bd057205a04c47c145b3983e067c65441378b6604dc0968f7a8b6740740988f7887f722dc1fd43a793e20e9c866813321bd125e24b85b3151122de4c88043245122ce7d8812d1f4122c645888b321ee04c47dc48b3826604ec7d248b1a1fa45440978fbe915722ac89291d1025e3fea455c8ab222e04c47f248ab826604ec7d648a98ca2195432b9190914f159c31094b529a5220614085ac8f130adc14087808dab03943c4409981324b12359c37f11020f62317c6d50d65187631780990c392296a01823491371a4c563869889ef2c8427b8c48912b0d1468e41f38db222520f3c1e71f2a427c0ec908e83cf079c7c681db1f15079e0f981e688ab223c22a8ffe912b10549ac488f89ea11ac2298ffc89eb11bc23684f4910b478c0ed918891072b745b18b8f17d22e6a438c871172d18364ea896085df0bbc155834c879318348eb423f879208fa43fc52b0a5a44b243ec35b2b45212e425846115d921de1a2833d198d21d68e6849f20b521ce5538107164d21c61a2833b171121be9db806b2a79187e323861e90c3319c3758c809097212c231844b1ff9212e7fb845723d900960128020908f0ebc65847d789be139c07f462d85ce53d400e45418a8225a42d145d587060ebc2ea8345051a072c215951f147218b4a8e46f381c61bcc3eb48418e92067c3bf483f840205dc3574101907e040409d81391f3120fe7d59119026e433a06bd2a701ad20ee084810b162d20ce1f9890a9063130c2c146138c3a130c2e945ab9aae184c26185aa8aff0e4c14d959e82d348842bf8168905f0b7c1a0882d803e1dfa414c1090e351ca639487230e56482a3c2d13903be3f0203dc3c50f3a01ea316c69d0e8a18b43c2405f80be2aea412c05f15e9208e02f8c748c37017c30d460b80be182a36fc05f0dbd205602f896e9023017c5eb470980be1c22405c05f15fd200e02f8dca8ffb017c56747dd80be35b22b2c05f0ac91f5602f8ccc8fa7017c66147c180be33aa3dfc05f19d91ef602f8d3e8f77017c6d347b780be350a3d7c05f16291e9e02f8cf68f4b017c5f9479780be327a3c4c05f194d1e0602f8c8e8eff017c659477b80be32d23bcc05f196d1dae02f8c2c8ecf017c60b475580be302a3a4c05f18551d1e02f8b7e8e63017c5b6472780be2d5a38dc05f15c91bde02f8b928dc7017c5ed46bd80be2aaa35dc05f15191abe02f8acc8d0b017c5ee465980be2f22317c05f14ed187602f8bb289b3017c26c461380be362a2f6c05f19b117ae02f8d068ba7017c5df45d180be2a122e7c05f18c5173602f8c448b5b017c63b45ab80be35aa2d3c05f1b89165602f8b2e8b17017c651458380be36322c0c05f167d15f602f8c2e8ac7017c6a5455d80be34d21c5c05f1a91054e1c581528ab315642ae856303b6446c29691d28af33a947ac852d1e9114862b685208aeb4f1421c84868ac7460429691048abb47640ed91828ab345449d2914e82471b3448581228a771534a1d854e860b1e6c18245338f2e56c227dc23b09af11a413644d38f6a1edc01044c98c7e1a4a1e7c05f1b990ee61398aa10432086c81b4303875a0f6c434886b2442489cacb83031b31050e0a18a651a390ede02f953a85eb2c3c588846f08c647c216fc05f1a2d0b567eb80c720950b1e02f8bf72b9a323a15fc2f115910a9e02f95b68513017c30e42778186281a122c39f057e08b2120c05f17b1087e29d8b448403017c59e41c786fa0b1a0dac05f19d106ae2d7967283272c6c2618b1c82870a4c1438c3082830ebc412401f80be007a075c05f0fda1f8468d40838b9628c452e874f0885017e02f88f50282020c07589030aba013c371887d0c26280a075c0eb048105060da87ef1401009601291628107050c10081930b5a05040d580830512013c10f8902828316b40a081ab8ba206aa0c9c1c701d613240c94209840a0e4c13a81c50d92) (ReplayFast.packedGroup 6 0x187e24788650aa5182ea9f92ae8bd7218437686ee8ba304044e4812d02623e72248c89b05e904be4fc813b025e443217ac2f5092203322e0c72b0b81173e7f081d922fd17366d580e515a504ae0958133025e3e7a2e5ccb9068234722e0c71f234516569dc861f0849162e2de801e8af74ffca058266885b10b4066428b85160a443934573850a1daa14dc7ef105a0a6c2d68803268a207447e85830c6a1fa41e7429b85360e4c09187348ac72a0439387a50de61daa2aec3cb254223d43ef82f10d5514962ad8d108a33506c47181748a1f1b9c28788cd21d9144e146828716b5119e2338513207608648324513842e086c8b04501943e0652259c84104810cde0da83370efd12766658230891f21dc438448b818202f47c14455aa523f8c22b91c688571cbc13643ff8186032480b43a38e6609aa1c5c739095d01f603e80cc865f123c22a80cc832f01ac97b406f90ea12748294025803e009403788d1118d0206245884b019901be00f83a30af60094a9f87b90e32020c1e387e10f6201bc2c98495032e4fac463808113e603441588175065e09740584197804a01bc24a87b90e32020c1e3801f28aa046405883a30f721c6404187b1118e02044f9834f0e59020646386cf135501be36783a30af6172c0a5801f00de179c3a68ef90eed01be1d1857b0b96052c3d8806f0b461d3420180d5118d01be36794ea804b1b3c3dc87190106172c3d5802526420b9a012c1970f560e8c2bd87630d9e1ee438c80830fc21ec4012879f28d619cc037808100b61b3c1d1857b118e1464289958104eb0ffc0664081829605cc13a8599011e02c40c1801d0e2a0372037c7e1074615ec3b181970f3e19cca3587ab0d9e1ee438c8083078e05d42c993bd019a15cc037808108a901be3398675010e01ba012c19711921b3c3dc871901060f1c417801f004a05d42c993bd019a20942b98079071651741a78fe68717021c25e4025874615ec3b487ab0ec61b3c2e5814b0f620e2c0b980250856023c259442b816208ec1994275a77a140428280cd088202041ff40258ed21d8c012849304e90e2e0328960832f0e8c2bd87b90e32020c0cb838b0a4a231a20fc08f11b90fde1cd8a92878717042db92270dca28942cc8b1287170464a2a891b07ee3a8219fc0a7212d0c0e1d7896b10d223f41a083d30bba270c7488303115d0cee20f8198838f0cec1d783830de2072c2158a39108e071ca8f430382061df42c28782819b0f0c6a8855d19f20334552838106063534a8c8d388607033455283c31aa2157467c83af07160c0c60281590b6e0cfa181c3030aba33e40668aa5078635441c587ed1a9e158c62a82bb1a71158e1c587ed1a9e157467c83c31aa219fc37d8c988607033455283c31aa2157467c83af1a5e0c0ca8340cd9a720f0c6a8838b019a353405a8562819b0e2c2b183c31aa2157467c80cd17d206bc62a8837180915761c5855d0fe635322aec38b0aba1fc46a7455d871615740bd8b248abb0f0c6a8838b2c0a31542c583570ab9162e1c58c051eba15721e1c3c31a9a132c69c456382f22c922aec17d154914ce7ea852f1f4d0fae09b902487774064808852d20350df61be834506861e021bec6f706821d1a02fc05f0daa1aea066cd2f019a13446a640cd871603343f38d50819b34bc1c580cd067f1fb46a740cd941a34b40668303851a2ea215dc9b10c6904761898069023a4e5a0e9c3af0d6505be20086a502dd06de212878d0845047615d81d3036e4e6418980690662145c33b867508aa04742f3854b09be0fc4181817919f22a9419f81cb1a810cfe1d483af19a10c0e2ae87a70f7a158c305893906fa5464041411d823a03642a585df07150aee043928127324b0a0e9c1b706260aec2f2806911d6074c06c811c857706dc2f2831300d214cc9cb41b7a7fe4e6418981b702060cc4181833f091e0fac1dd913306064e6419f848f07d60c4c0db81030662333c6a8817b05761e0a1f5c31300d2237c191936722650f0e3f3838a87771edc3ea82bb0ac50d461e694fa867f0c4ca0d4303a7320c4c224880f08a90b2603f808700c2121a15bc1e51d8a3aa48bb42758b82134c01081950a0a484a104c3c312b21d241c98201029617a410485d104ea0d44390895f02e908260a585a714fa0b2415b82090f2d0b2607185ad00321ab439a420984ea0824508428f87d651520e3c7450d3a1e1c3b041418e3205020dcc5d30b16067c3b3418b80ce4bda0aac18b0c360a3c0e3875f02fa2b541c381b9103a48843f381551ba9071e147861b038e05f455f428f93c20eb40c5828f12d621a491082c8851f062c3af89e1075a0a3c9108869067e2f92147d3931b31071e6d8818b0c3616dc76a881d24420a3c4f081c71b6605ec10f83bb05934e4c6be428f8df61f9c6d941c78fce186a0c5c18b051e186c0e38179151d0a3e10f8cbb13c20e0c181828d1199062e0c587f30c35062e30d8cb903160b2410f8ca5016a1fac65e418b93c2062c10f8cbb07060a3c65c418b8c3605e40c58a8e859305ec30d428f85260c0a0e3c9e11952161c40f886b212623320c5cca913c2161c40f886b19720a3c46640eb997237443af8daa814b17740c540a18142202c05285948107200c4088083038e03aa156c0770481071e16f882d0b4e06d414483a30af61d640e380df118d))))) (q (q (q (ReplayFast.packedGroup 6 0xa4414683c70af6162c04a84d907f2130c6b940958ada08141e381230812154c2f385f90836279404a84888bf3571c09545e78e721cbc19789e5285e0f52298c3630a6110260a5840910c9048e10283c702960d3c51b83990245162e1468d0a8a670a1c142828d17f107461438285051a07440a187ed17f50746143828d03a23482275c49d095d0a6636984c31a010746241820500b60f1c0a582730f6207443f684430fc60e8456f886505662b6c36b86c7138e0714950816b0d36162c9b5832a850f120c139828709d60a645cc8533040a1fb4ab78b95171a130418f45338fda050a14cc28709d60a643f68be485330a4c27582870906052c139814317c208140bc87b10fc62b7c53c861f05321b6c1d785b51ae513ae143848304e6026c37b86e3040a0a4c27585a68a1f16e442a9228822703f428740f7823201eca2a80a90156179c2dc856729a6044c17883e7058203dcaa24287972e120c02d8293050e026c25ec6bd0b4d0a1e143848300b609cc25e814b0bf22d6c0bc8a7b0df614cc5c045f98fce2f9a299c865073214c609182d689b305e425aca6d05222a6a207c0c307ff0ffc207852f0a6242ea207ce4f20f5016e1a6805a87ff42fc862852d210108de4e0817e80b7123c139805b025603241ff88e30076408c096902d02d6576202dc0c909b214cc82b80c9090a120423d83ff20a6415482c88e300b642343148027007640dc8118237117e21e441a840f01ce12d22fac83902011596688828d179914ce139812a89bb17cc19744d984e6123c043834d025512f625e8bdf051a347225ec29305222e5a24fc48f04ed120e716828d04fe3122219cf8508d63e1a20fc1dd0a6612f218fcb8f052234220e8c7ed03a10c5e3a9879e85d316e426f94d3083e168a15bc2e10d0109162fa8b8883a30744149828d1795074668782911721062e098902a826711b422f8fd8811b1f6470c405180663edc0639034806713748a187a7031600cc2418477228a450432a805102660bcc04681d121ea047418b912f229a01642198889113e228c2b2865f09da1d144ff914a83a302343d3803308ee450424191450caa062c26e91431d9204b4444888b21a6227c4608e3f0aca452c2768627085211243218725228d023604687a70066104c24d813305e6014423b91410906451432a803f09ba450c4928eb321ea015c764812d0f1a2234869884305b2074489781c10472091436f84b90f55091626e87a70066120c8a2847703161c948a389c50aa22112099d3f100a10236019803f248101463d3803308ee450424191450caa00fc0c584dd228644f4099813921ea434c24f805d01a2222444f856509da4cac9a38051253205e400f4051a27a023426e91430272434c09990f501a200cc3d38483228a062c23b91410caa127c444889f0aca13b4995815d02b6017401f8245268e222c46088a3003a101417982ab05d2191c71f849b26421e3434f8755229a197c2fc87432bc2014415b408d89ba450c09c90d3026643d406880330f4e120c8a2818b08ee450432a849f1112227c2b284ed2656056c01f805d003a2494759805900a644bc842816b011a0c7c94c449f83161e9c26c8433097212dc02c9085229244bc13292b8806740d489f818b0f4e13748a18033093e5144842805b081613cc9ef90d28817159444e840a8317149c01787a70f4a450423e84770316451489f91490e5219445d190348f4b149c01784dd0f4a450a3d5c8e321091e9e26e91430f4e114c8a046a78bbe1a9a3d3d43900c213748a18669228a03349fa913e8f4b14b496890f48f2f05ec059478da6f645243c4c4b70dbd1e1e00b8301116913762f9801f11ae503489e44278012109a1e4c4dd0792474429891de879314b41e44781a4ae57b23bbc2f500860402164c2c905e91dae0808e3f05e91da67f4846b08c23f9c2888fe28ecf117c7f34761922618ba1c6c38f071a2a023aac66d01f11cd61d086c71e651bb681890630a5a419a203c5b9080d1aa68e1821d20a11a76827902b0a5a4132077c0ef23d51a06340869d05062d8a340c69d172911262248680881f1124207440b8892102a2b2c4490ac910ce22484328863112421844d988924c22232c44909b1033623280cc80eb01d406644c5898a033226ac4d50199118e23180cc88c31184066446d88da03322afc55f0199115e22b80cc88a7114c066444d889a0332225c44b019911be23780cc88d711ac066467f8dda1aa2171c14905c517062e0867e8af74a842bd4729a2de2392316c3451b5115861e385608bcb0f1c31643058bca0c122c5c5df114d08ce1ae8232899319ac26443e38b160f8a38ac7e3003d097e1e2825e811f023c520433589a60cd2377d0a7170a41da22fc45f019917fe2ff852d0a56444a376c87f225214c490346e5a21617fc29791b48d53449c8fe852f2401138e35485a280f301e406641138226138a36ac9130f2a1d34a98849503511b4688d91d902623fa217dc72905f6233a2e8c45b29d612c42a784931409151629f85450615040608085d085c70e6c171815e85f71c7c39291c285ab19dc03682fa84ef09dcb12412b85aa032cb1b410182560402245c48b1b22405a35dce311f551a76146869c88ab03342a9834f010e1152359d073025a41e2355c88522ad1a76148827f188d19fe8f18723233d) (ReplayFast.packedGroup 6 0x1c414795e28317031c065818b209d0a6e1f980712bc60fc41f9828f827601c4b1280bf140d0a2e1ca805107e21bd4a8d85c50c3505463f887ef0b4e1f940a8883f0b0602d41e742618c8610a210fc3df1ca62ab2107cb8117ca29ec6e48bcc8413137c0ca823d2aa6142c26986a10a85075634787390e66083c19a41d19fbe11b48db41b988da117c7dd81d51f9506b61a38c3d181d067e9898760831317ac4d2418788da114c22f8ff282ab055410f417382e611b42358dfa82e714c46fb4167875a059a074c129205d02662e98be90d09017e2f68be90f7d006600c81730fd205cc1f9817302ee02642d685a705060fc400f88d708360ab402f4099803205cc0bb86af003e1f9411c87e907e6169c1f881871eba0822012c0a929fd006600f8173004a02642d387f5072e170c00c828b2a0a12cc1f980508033026400f817311ae062400f81730132169c3fa882d003205dc1f98adf040a0fc407441898b4e08e414188230e26136a04cc17302ee1abc14d801f013205cc1f984b300a209041428748813305cc1f98177004a52dc0d68dcf0fde155c04c8563083628d41204019803e05cc0bb86af0d5a067ca8481890fde0fcc259805103a2106c00c4189833e169c145801f02e605dc35788d70372025c393807707e2106c0c441b9803e235c2d3828b1499067e00f817302ee1abc46b829b0b4e0bac0cf8a4d0522184a0cfc5a702e605dc20d801f11ae187403b829107e206261f9805e830f1b8c3bd841b00ee0d0c02f829103a2169a074c41b0e620a4403b834300bf267c7eb4025808e06241f981770d5e007c416805f033e06e40128845095603a43dd4025804a05dc07e805f030e200a0dcc025003e186c0bb80fd00be061c255856f07e2235c87441878b4e1f940bb828f10461c4c87182830b5900960c380250d5e007c02f819f8f72186c4d941878b8e060e0c48047030d05ce023818881230244271404782f2009600f817702f20254023802506fa0d3c0b8d04b017a428a012c1770afa17240bc85e70bf200940af835d06b605cc0b8404782ee15f42e481790bce17e4012815f06ba0d6c0b881730afa179c0c18625092605e42e48417004a17e4af38047284205dc463815f06ba0d6c0b8835f0ffe1fe43658707130a57520c1c57d02f2238c0bb85c90bce17e4012815f06ba0d6c0b885fd02e71cf41524171a64253ac22d84af082e05c414e817302d60374160417382ea0b9c92085fe82e312bc20b94eb02e20ecc920817482e312bc20b88e30bf900962be85f92bce179c0bb8179012a05240ad8183082e105420980ff2b7e035401285a7054a01441d98591058e05c40b982a713e60c2c130857303724f6c90b9367033d00962be81790bce060c20995bf082e4d1c07f815b0bf217240bb8149004a17a4a7584b10b3e17f414e83cb13e6093c0ba45e98826105c07f80d5094e17a43fc45ff8e120d2424545918b2237b20c1c1790afa05dc25785ff030656fc39e85fc830705dc2be81790bfe00942e484ad092a12bc0c1882f069e1fe439e8799025517fe2be85f92bce05dc0bc80950b4e0a9402884cb037117f61be834f025517e60bc857d02ee17e425786530da61ffa2fcc57d0bce5584524841708264d1c96480d50bf220dc36989932b0e22e22fcc57d073e05e42e481770292242479987fb094e17a63d985e90b45179e0bc83b68b4b17fc372457d8afa05e43ee457d82f220c20cfc57d0d0a067c3bc441b88361aba2c5d37d086115ce3a082fb0b4d1596ab4890e8abb08746074547963233c46638cdd14d633ba299c6610f0d10d602c84348a0f2c1c283841d8c0a107400992ae8a470bd429184ae85df0bbc1a7453188de3d5a230c53108c611847f445319fc611bc8e54523a5061a8404242798bfa198413c88e68a2717cc17a450f870623c2276d659244221a41ee8851068a2d6a26cc44727fe0c9a260d3cf087e0cba25ecae715c6130457044b5a98e4e6ca589262812302442d14497848a2f4a037c875094601ba20ec607083a10021bfc38106fe2a020e9cbb717ca2f9c5ad81d3172d110e0ee81f7213d04ce09991a908c63f7220dc0e31059102630b94a92afd0c7e2d289490a45077e0ef8d3318a50b7e249808485af08141e2886514bd0a6623d8479245d0a1e1ad93d4846712dc25c90b683a31c6404187fd0dc60a6c2b940fb873e03ea091c0d90a8d03de1e28205243d026e289809b050a2fe204dc513172d0256143828d050a2fe41438077051a026c04a84ed0906016c1e3814b04e605e407b84b50fda14c454b8a9f10ca03f454484970ebe048c36984c31529048e3f684ed0dce08147d1921f238a01fa07bc28705220a3404d848304e603dc09181d11a3e08cc22141d18fda3482091c0f701360a1c14681230fda0a64686412381ee0a1c148828d1a3e1b6c6b984c3063d03de24180950296016c1398e8d104e23ec09180f710c9048e04a8287051a372464840f7a9aa0b5a04dc09b0906016c07b86f7052612f207bc28d05bd0256143828d05be15942418533040a07442f1828700b609cc04a855d01ee046456540f780b6120c07b8179051a1e0c2af84c5152e1bcc64540f78296000c4324095890607443dc805b04e60254a2a81190b0a03dc055850f0aa60d3c9ef812a812b09cc02d848303a214cc2b68287040a)) (q (ReplayFast.packedGroup 6 0x484a5a873b253505de00c80990b7e00ac07d8011073e08140a487f7245a1c8420489f30e9e1b7407f8413125905a600c85df0b7e052423882a70b450596a86872082bf1f5c2a7403581f600640088099073e05e42df8149006a057c3c1834904421d440308207079224740b0c349040e039a0afc019002200d41cf85bf0bbe04ec01d87d70a9a0576030875082a34ac41354035803205e4aec402b803200440bc813f0fc600ac01a80190bbe267404395d900fe15ac030859b1412288c3ed82c8806b00644ce80990696081c3f1817900fe01842f980e6805703ec00c802b002202641a58207027e1f8c0bc803501cf1e0c09087a3079100d600c87ed0b7e00d43e58c6d02a100d600c85df0f6216fc0a480e70fb61884b3e854100264aa2015c019002202641a58207027e1f8c3f687b102f2084c2df8149006a05743ed93ab08e61064524922f0056177c21c84df0b464ac4245402b8696081c3c181210f46125c01586d10cae46320aec019006a004404c834b040e1f8c0bc821302ba193c30286690ce610dc3c181210be600ae08089410da248bc45882450c5644747f8918d021600aa0aec0190fda24cc0a3c513003100d600c801101320d2c103813f0fda00d40a3869108c1051e01a834b040e19a4230403580320e7c3ed94410b29004600c839f2cee00641e28149040a00443e18147063a053409f87ed0b7e4e1401a89330f9624c4334827127ee17cc0a8c6210fb6124201ac019028e4e14008813f0132154c1a7814d029208141e2839f09de05e40a8944113b206cc00c93850fda1cd40ae80350ada11820aec01905ea0cbc2ca85171601054600c87db0a25051e00c8099069e00443f6832b126e051c4ce85f30eed051e00c80110fda02641a7832b126e04fc2a9839f0f62052410283c509de0bcc0bc821302760b5c4ec81b30e6a193c33683c104e21e0c471922f097a0424882911b1f5643dc315802a827700641cf9676802300641cf80112ced03ee2f9801881cf123413a40c58ab207c40eb91068143254c5af8dfc802300640a48205078a0e7c27782f3013205e4109834f0022002c00480f3008200ec02180c5046a028436c80af04e210bc3fb40a18dce0d3c4fd8553275e48bc466918b22b2473c7f791e50cae18da008c099069e0f141cf814900220b5c9a383710649004600c8099069e02840a4839f106e004405f825b01ce05e407680fb06564e1458080cb0d3204d626e801881f7052410283c5073e13bc33686c90d89039e00c88370b7e05242ef87d72aa218541e0899b0e1902fe10294d724b9004600c834f078a081413888e3017e03449a3801127ee125435392f1000502fe00c83c506560c941b882b105ae02fc17b80cb0d321372065c863003102fe00c85df0ace0ba2050c01901320d3c0a48205078a0e7c27780c501420cac192837105ae032c13880e70ace02fa073c8e30aa60d3c102878305ee039c00c85f3116e031c7f340e78aae157c1ac823513f64ebc19740cb803202641cf80e71e662924aee80ca81cf0064a5c94330c86032e4c892d2818b0f5411d86cd13b502869a393850132154c1a780a10d3203142888460818b00649a380d1270a05e410280bf16020cba050c019268e03449c283c5040a15b405f93f7014209c205fc019073e16fc0a485df0fae146c45240a1803205e45808a26813305f400c4083813201440418a70813318cc0fa83d08107075c0f78fc680c70bd475482d280bf29242c782f4807312dc25c91a3203e428a00fc00928f100660c180630032017c01c801f07e61d2446b84b304820a141454063830200660c181770d5e20b40b080830b6e3b544108857103a21643dc801900c61fa401c838d003e0cdc2c181b5079e130c1548951060e1f7430d8965045e0eda041c0630e32020c1798019017e017e0c18151030100e603181830fd2017c00c806303060fcc0df8181018a032c050801f0b5a00e404c827f1f1e0a240439561131e56fa04cc0990e35032e1de839301f6081422c870509de1e82062c18300be006400f80b3279627f202fc06303061fa414480630e32020c0c1801f018a1dfc1c48181066e1eb41f995612b5a20dcad080df033a16b40ff805f058a051c100405f80be1eba062c183003e0cdc031871901061eb40bb882d0d5e0e1c9a281450b6e0f3c0da881d12e20ed4154819d10ba07fc2bf8288817f160400c87c080c7169c265858280730fcc0be803900ee032c00f806302ee316405f80c50e8e2f1c32c934701ce4382062c03900c601c41ca80c4817f00e40bb806302a2013c0be80770e36175c371801f0e8e0a6c0388395017e0594415889308ba1964062c5c502d2057a031c3f1055a04d409d829b019601c4147815d00c604bc062902e851f01c430180c52049018e0658039072a05dc147806302bd0ab614d80cb00e22ac406288b6853705f401c807702a2013c0bb8828819705f401c807900ee0544027801f0e8e1b8c40a80ca82d303b49fb83b2819728fc32c4039807205f40a8801f055a186c37383f301960304856403985360ab40be817702a2155c04f801f11ae01dc38d87470dc619640739511113200e41aa816911dd0ab614d856900f10a6e0be8077003e01e414d8071072a05dc9e585090c26172415680ff02bd0ab620992f109120a9e03392b0851f) (q (ReplayFast.packedGroup 6 0x21a4af2878282170594685817d1b36011c59981811b3234b46338383065a33742ee8149075e28bc38c85af123232940868bc31832026c1a28da50f9e211ca8f875d0eb61ac422740d188a21fda02bd11923b247448ed80570e3e1e22066c55b0aae037c09e881924423b7c59a80470199010e2ab8042819b2c7c0218fab018e22da021c55b0a4e14a4297852d0212042c59a813b008e0bfc02193df1155010e17f928f27fe0c7c1958a911982204c66f4037806e010c08082b3066e11b43b486692769010e01b8101056611b423580432c723fa201bc0cd061e0d7415685990b1200fc0da94e9096200da066c29b019a1134068812d0406440c88b40d185360334068806127ca440c875429ba22a04b487393e500c20342091c1bf03660a6c23e854b0aa204ec091429b85360eca18ed3af095d0c0e27282d6860309b41af8206806f00dc0dac1b50605007e17a801f065d00a611883b900510ba625d90b0859f06cc9ff40fda79203f2121c0bd217a090c83f42898c5611240ed88bd260e0a2405e909c8513200421842498dda076c82490470a5a40a2061c3b3049211dc06480c3077509261d984770d3a02f4377413782ee05fa074c13701d1090e02b852d01761b7c8604203a3b204b488d40e987d603a47c241e787020e0c56a41e388da0d54235852f1f61030606081e6837306fc29d40c1817a030421941b796662c0c5a382810a1d068eac4874c831f1e8c336879f0ea60c92094c17702e9049641d8ce1020e2cda06bc493092a008421e801c809b0e4c0598295040a4f2c116804d1d55033e695927f1311022e069866f01ad01e61528577054501d6533817e80970ae41a7402980de303a00bc4a30ab9003e03c824326e206dc1019195031e012c00b80750492078c807800f13ce08bc877906b087e52c4338939b298e193c89590c705d20b3c18080cf011606e200bd371232a0a249c3812522560b3c00b883d106a0c740da8129201e43bc835916d1d5e00a4311860503464abc15c88d0863b0a249c3912b06d6144409490ee851311b49024203a76e06de2578079063a090c64981b723ee19a417880c1217106de27c81bf06fa06dc0058009255e080c30284210a0a0a2218ecf631e7a18f4208424380f23fe49db900480f301e47fc824308d64002121c243036a403c7e1862b0a723ecc29b82cf0a4e19ec7c4937100623f441248017107a20d40d182b9063a40349c5860a848711147e886711f2e4e1c092939b1f660b3c8058301048612ec66e84b518cd0df6283880686d7110421f8605084d0d762af884486ab11ac236900886a30f1446d434b869e27541a6427d97a2344c13e8c6e868711ac23688b2866f114c455431d8e8a14ca183c64914910aa638f872b235905ce8d5872323f103be07781730a5614b48914173927a447a00fc173003e4ad20b9c30709f2000c26f81bf030605cc2d1841d084a2c1c00482a8860f1d5c2108037084618146f1832e860706fc0c18a0e85d7059434c4187830e0bac7fa844b1ff50bae22b846323d50ba68ca90c70486482a16ecd1d1ae6541c56942d7804208ec16e41b9900a20f40e0408d837e1664a9886a5011a15320d6c231035904ce09981b92c550aa60c182a902e6002c4d642d59ab636646c98a7d156d0b1e1bf8ce6858b35f460c8ab70f8e342a0a7c0d3029e496a160cb2909862cca15fc64125090ace15984630ecd0ace7f1846d23910ac60f380bd01823e1c7be81db1efd034622980d08033148c00c42ad88e20062154c40700310a6e3cb8018851f0b5400c428b860600620dbc1b700310a261fd801883e707cc00c42858a42006213fc6b5003109d62c280188483286400c423593220062117d2290031081eb3b801884034dfc00c41c5a50600620dfc5df003106d62b38018836715ac00c41838b7200620c0c7ed003105f63f3801882f7178400c41798fc600620bbc5e3003105963f9801882bf1fc400c414d8fd6006209dc17b003103fe2f8801881e717bc00c40ed8b7e006206dc5bd0031034e2dd801881a3117c8e340bf86a2006202fc0190bc228a4ab6823e8083502c9ff826a806b19a415f402d803216ec33280d680231afc00c400d80320e7cb3b8019005a00340088099073e05e40a49349069e03ec02093e3040e00d2020c019073e0814020802d0292004419080fb01320d3c0bc800d26921e0c9ff85530791010604c839f02920dc43d9836b00bd00b600c813b11a2026400881c3040e0d24034806d002a00341cf8179029200d4016856d08a900d63c180e702ca0f22006c019073e59dc00c8011001a0024036806911a21f5c2b38470801b006400685df002202641cf8179029200d405f9323052e094496f8019006a017c4ef82b3147a07142c280ff00821cd43fb40bf873e081405f80f311fd017e10287c300be0de201ac2050cea4e5c1e2832106361e6c3e1805e801b004404c839f0292003400a84e701a603b40688ab3006a4e5c16b814d00bf00044a687f6806b00642ef86750cee1552015c0190bbe4a640af40118032004404c834b01f600d41cf820502f200ac14b805f26c202fa02fc39f0202017cac5402b8032004404c834b01f600d4015839f040a05e40a487f7245a1ecc2f0872101b6040402f89f32a1a52a44f792df0c2208d428f930f0eee05dc26040db81b6) (ReplayFast.packedGroup 6 0x23401f8005010e50bc03f88e3090210540b2826b00ba008c46d85510b4a2112056d179096e45fa046c087000a0214045c0fb090d0216206808b024e00b4042826b031a19ac1e284d6810b12bc0e28599092600843338087090a1a340088085108a4b440af81430b49022e045808d0c723dac4e5408d811600b44bb88e1011900b611d802300590236102869b06b608b2045c03d0c7e023401086650cd6238c1354031856e1692013d3db0aa1006e13583c504d20db410592551159003e2ac800f03e2079489b829f2269003e00780c503ae464c296918e801f45948af852d21fd00160078027082a001400d803101a6022c0108075092612c4351830f082611cc0e482a503de034c25886ad016e105426980ad27c60c3428a82d9019102b618781d88117003c013830f000a006c0188677245e0684013830f001e001400d80310cee48bc337860f082a022c0bd80328117003c013800500360c3c0188677245e028421d8417015a10dc339866f011602fc079841306161f1406a8402817f034c99080bf003a076491780a1046221f4151817f06663af41a440bf83b20e7c799408b800a1fda013c00f000a006c01884af004e19bc3398677087603ec045897507e60a8c84880bf025b1b6c3fb40eb8272080c09686ab220a43dc32e902c811707142c984930c0a0bd41f88033095e1fdc3e487c527be0bba019c23f0699009e00781c5095e001400d80310c5e1b2425f8027006611ec14c81a103b100ce0e2849501a64f142ba909112ea0fc43fb834d069e27b41fb817e804f071424a859927fe01b49f181b327de0bd438b80272646022c0a683050076050c17680330aa621ec2d94027838a06cc38b82f527de12bc29386ad0b3e4c1424d8a290fee02642b283f32b7e50bc0138173028e04dc6e88ad3197203ac28186b682e705cc6d88ca90de62afa0b9c93f06120a440f480eb22d1051e20584f309e2439487681e921b504de1548172803719a423a831c800b003c0028475071500160078005082a036421b867700350366069802109261bf200dc00f02ca00141878031245e0d3c1a68911082610540c08771082e034c00d94eb26420acc339843b07ca05fc1e382e70695006e0078165000a0c3c018922f069a0d3c15580a11222104c20a81810ee2105c25381950ce610ec06c801b08060c2c0bb8b01069622b41b380b301250366917834f0142244400e83e501aa04dc18540d5869a036406a8a5505dd00160078165006212bc3658005032a53e40a3843b086e19cc25786cf0da6071424a810b01a611ec39e8975069a0d3c15583f727be0b240bf9469078e58341a583d725a20a1c5a78329097602f482841d9854a026c16941a187da0782099c0d30042484c360869281bb0fc41f9808281af0a8c1e68078814302840d0892f03b23ba2060c1bf0a2e10e4269876e81630534389403181823aa4007841500ea10dc21d803080eb034c01086c92d0100c6060800f016200c420b8473061e4a3405689e71d52558452482cd082e034c03a845b264200741f880dd02fe05b40b5847f076501d675489e714920b3420b841300020da425382f9044e1b4c03a801b080603cc0a74075aac2007406b83bd00e9035e06980d701b204840bb85a281af55841f0817f13820adc19c40c1801e02c4060843b01f6423417a40c1811a008432284ae816319a423a863f0042023624981c48063143407d80310002003c06982f50112105420b8a491d520dbc42d8e11044a116c99094eb1352008421d83f70b1a023411b82a2811b034c1fb829702fe02c4533804a806303ec0184045845612ba018c50d05ea022415a400f81f600c4007808705e900c633486970c7e003c9d9910326e203ec099400fa76e08bc00782ff01a612c4a1a806b27361cdc07d808c801f08bc18780d30182000c007864b008a29240d8900f044a085407d86c5096219cc1f9803101ad069605f87f681af19c41f9817f14ce0d34025c48f091500c606b885f02fd003e9b8830f018248bc1f780fb061e4dc4b08846b08da401c1878405001e4dc4b08846d08d63f04917863108da11ac1878f87043a00c451988cb101a012c0d240c181f60c3c9b88369245e1ab405b961103c619c406041e388da0c3c2358dfd0686129c0698543123e1b6c0f143438a8a52c20f1c46d08d637f406981e3009e06fc4e78342845f0c3c9b881e126e20c3c42d8045201e377c4f380fb045e0d54a6394b103c6211217fc6430009074617f81d086ab58ec17f91b6866f0b4c539872b0f090b0e161857883f3134c20a800283df07e4b32805103de07c47ef41f9866e3ee402881f922a50cde19b8fe903da3f5a19bc1eb28bd0cb6023817d065a29444b5886924420cdc595959702150cde196817d008e29444b588691652488433e810a865b059467f432b8a7204820c3c489030d0c7e52287f681930ce406480e885ff11ac2378fdc8567034c269928d004200542498816853746c4296910e8517100c0a741b5816a375209ec60919f9042e0b2818102fa28bc6cc8d9b1a160ebc0858ab70de22f0c1a290930baa072c4358d8704fe35f2086cd0b075e1bc451780951786590c2ea886b04fe361a085c1811b320594685838302fa366c0238b33065a33740a483af1a5a319c0858d7d0516329407d80f3021a2f0c04d909309da)))) (q (q (ReplayFast.packedGroup 6 0x3fea03ec08b00f902b619793b5030d022e00780fb000a0cbc34681870c7a0362026c48f069a039a013c13b02ca009c056800f01f600140c384170116061c31e93db037601341f883f3108a16941e481f5083d01360c3863d037604841c8835901b9009e056800f01f600140c38417011618f4013813b07e20fcc9ed8a270376020c754804d25c6185409140ad85d6022e00780050269016625b8fc480af05ecb0c405380460d341a7898705460a9410283c505561f0c18f4043801a05fa018c081122a07ba011c077001e001401180310086014c44a855300ae0a8c1528059130e219202ccdf5096e380a02bc057096e1c8c7ed40579fc207a40fb81dd1f8a401c2648fd280870d14685403180460bcc00780051fca00c47f68043096e3f5c391828d1a1100c67f2803100ae407c13b405790b6528404140318546096c12a823900623e447e484b90cc6162c0e04023801e0014011805381f6289a011c48f001e001401180771fc9008e011848f001e01dc021c2a50546126c7f684b70cb600c421888871122119438f871d1fd23fac31c86db27b60692018c05900a63f241298f908047123c02d95d3001f03ec011800f284205dc0218175078e4f0c1ad8365027608840438047000a00c40858181010a123c1a6848708264caca088a4912ea426c39b84bb0d5500c60078177010e008ca10804302ea0f1c1ad84a9044204ec023800505460adc018848708264cac1a683a6806300c431d8639143a1fda018c02727b600c2021c087000a490420b84af038a166402181b30022121c3338079275d010e043800f004650849208417038a124c2cf84af270a0174846816d02760014a0d80fb090e01e406288090c720adc4c287f727761b6c3e4952f05de230c2a98170805b0d1427b400f81f600b4007808b0442047c011942102fa001402194c900ad022e3878782808700b40438005001e02144f2942f090e088408f80232842042c0b2878302fe010c754829d169e00bc30c829b03b602b2021c00f005a021c0428165000a279403f8049285e0b94110811f0046508408587192ac225dc010864f0f06121c20980710936010ca4780bf005d010e05d8525068a010a042c40d00f1003e01680870046001404280fb090e2794209800f044250bc08f8403011605fc05880f3108a0fcc1f882fb05860af4185408b81a60524464809905460adc2d2808b264a1c42045c2fb01e60ddc185404f8ab636aa007c02d0442047c011890d010a021c00280fb13ca50bca108487034e022c15183ed02be013c1ff800f060e0802045d0a720ee429419481250a5a29243248782810b02140434031854600c44224085804600b404584850e164f6c0029421108a015e26683fe805b0014016840d00ae021c03c8085011718e4abe4085a7b64f640e240798d1a1a3c0994057a6b600b601681b3010d00b601180050936021c24389e5005a104c1f88165029a02641f98713163e5084a17924100f2170402b890d0d6501e603c890d08860e9a03cc291074d00b6011800513ca00b4151829d24821b4c22d82ac805b0014243841513ca05fc9208551055a116c01686d312120342016c00513ca50bc0119421090e3aa45a784cd0651008e00280d30046021c0168085037e06cc1f9808b02fe495c01d942f00fe49045048551055a166405e848709620da439e81050f1e0a9403c964d001902f620681c4807700ec20b89e50c4a2674ab082df095d022e04383f3036606fc04588e302d636ec4f2873d0c72009a045c3cb02ea490420b80c513c902160118087000a02140bb83cb017a04ec0ba9241082e022c062c4af07160fa446a8078817b02141e581770046021c47184171b7602f41c5863907e6587c0969090817b021c4718417000a022a042d25701f6008c042840d017a0e2c25782a50d921b6c1f4866b01ae1fda05ec3f3004502160118221023e00b40438005090e2794a178085052a3aa40078844810b0014011802d0442047c043848713ca50bc062807f082601c40698783054a003c1028a491c42225c0bf956105c6268c12c8043068a0cf40428b0d197e02d466440438936015c02180cd017a40b2062c29707e63aa40078782805b008c043800501f60fb401682a50e7e1cdc24389e5069a1054754942f11c601fc92083c524c609c4024820d08d227443278783005e001438c849b017f0924046c289048500b601180fb07da021c0028297011a05dc1e580bf018a05d4920811d0059031604388e302d627940f984a4817f0f2c14b83ed0442021c05f88e327ee094c4f281f327b60d2a05fc3cb02ee0a5c1f6808702ea506c9208313005b07cc4f28417005a01e2046c02307da495c046808702fe0034ab0938503e601d403d834c811b008c110811f01f60fb4002808d04b25194969834a811b0fb43c182970426021c24d8977011a1034022834d069e00bc1e282b9019e01e443380ee811b0fb4043848713ca1054a17802101ae01e433c83c50f4502161a2833d1989008e042808d007e0014043942f00fe238c240841504d6017411d802301921e0c06280bf0b4903261358415004608ec002855111b60f1493340c584d61e0c20780bf86a21ea2042c08d007e001404283bf017e021ca17807f11c6120420a8165142209ac02e81b10046236c2a8802f03da19fc35c40bf877e) (q (ReplayFast.packedGroup 6 0x130c0328b8c800f011c0168009000e006c0439257008606cc04280350076121ca17841511b100d6043830f086e0654257401b805a002400381bf008e03b40a480350366006c28b832f05ea07e420a850100ee168c15383b28037001c0238035036606fc016800901da0524346868f0e721ccc26980770b46006c0c3841700ad01de2cc830280af001c0df8047029e153492a8053002900d607d802d106e002400380570e721ccc01a80ad0cce02c202bc09b03a1006e0df802d054e11d4135801b27c5010e0038009008e03b4016925700860c3c0308751095e0d6c1af842a8087021c0d987b5037e13940a780470a9a00ec0d495d8800f00b441b8009008e1e0c02180050c22001c399804100ae10341c540578086042c04d80770115001e0168837008e00243c18043000a18240468057000e03ec3ef832e811b579c56881b08087026c5748043172d015e3c1802d106e0024023822124ae047c02b809b02162ba4051869480af00b441b8009000a182430894ab0136011c92b8087021603ec9e2955908ee50bc024c051065212e48bc81db2361010e1d684ec805f00b4198934d091d002607980fb001100561a6848f0085002601680bb09fe03b439e8737095e00241fb834f0aa6010c187848a8013002439b873d095e1cfc03580bb005a01b42b8802f061e20dc7548014805f00b419894f7091d005605d8273008e0ac405e4009801200b441b80470e7a12bc75480ed0962124c22d87370e7e02ec0c0817d065e021c02e942f082615343c1802f016e0054120805702c1005605d802d00120cbca178571095e021c20a841300ba012400a8273106e126c0238719070a056cab38331017a092412188a9011902f608580bd172d02de02e8047005a05f4373960d01f2090407a93cd016d02f60b18ae88177011c07692570e7a03ec39f832f054e12c205bc48f01cd022e7ed84b71fc102261a683c7069500b6016813b011205f40c08be716e22e5c0458be4811302dc016817d01f606042418047017602f40448cff0986042a044c0b7005a03ec0c08047090605f405d80bd1a420e3c1fc80891a2102f62fd814521260d140f3886910d6228447e881f2b3a02fc1d58191017a042c31a8db30786375205fcc5d18fe0fe463540bd9ac635dc6ba86fb04fe17543c140bb898a042a05bc02d02fa06040238a9d150e2b5456b808b8576042a044c0e50b62055c52d881c8107060c26f851c806f021c1a6848f0da200dc2378fe6810305dc0a7833a80fb1ccc9db8042805b05940c0817d021600b403e8d23021605940be8181005a01f404085db02c6165c4e68b74810306040be81b7169100b6016888309062f945b8819b15d101f62668165030205f408584f70bb2288403e808106a6020c37c82810541020e5b98b05051a51ea040c9a707b21be443482fd160901f65108383134e0f6443482fd14a501962618ae1035e303a031c34d091e048403b86ba80bf08541a780598aa604aa02bc20704820d3c2d4405381a64c8425881a90ba21e74a98404fac9a55a41344045a95a3aa40c34043821608cc17491d480735a5c67740338a864a3a018c64302ee052c2d1830b0dc1009e999937d0869008e7a583ad20f9006e33584d3078a13ec272826d06e60d7c1b6873901fe12bc048400f83de1ccc085801b001e04ba00dc01b229e3f940f5919a8037020c01c84b722ae07ac7f6400f83d207d402c8fbc800f001400380fb065e552c007400785a6001cad6809a801f034c14793ff27c6376c36a4007800a04f4304800f0046001c00d8089082e3aa452480bf000a0abc1cc87b50c22009c13780312be2019424f4027869a377ca0b86010b3a126200dc081059e1242003c023001e001409e87b503de0d3c1a68313055e0c54013801b0386001c01987f700ae097c16d891327fe04d2019c1c309c21ed430b86110eca0f8c0cf839d09d24ffc05389eb0039006e0138005027a07bc3da86170c224f9c0e7801b00261fdc108839d12160c32013c0050f6a009c9f3801b0fee1d9492c40279ed6219435680b68047003c002813d05460a94128824d0046010c1cc8e47016e0ec4070836103860d32011c0d3008a0da41148a4909621684723400f800a04f43da86170c22003c15182a5004601141b48a4907c605fc1578ab30fed008e1028911245e05fc1cf8ada803705ec4a3400f81f6001409e885b069a182419784910826006c0318ea9001e58ec19b87950f260c4402782f711b609f200dc0050c12124420b813d10b60d341a787b50c2e1844069801b27ce017c3fb86db07c5006e1a78399065e0d341028adb078a029c2d080c10af5003e00286090922104c20b813d065e216c1a6861100c63aa4b1d8eeb066e013c007940b251a09f403588ba801f034c0df86d4800b001400780fb004e01f405d80cb030e0cbc31e84170066289c34981bb0046014c4eb808b03be0d3405e80c51d5201442e780c900360622064c34d02ee0f1c1a582e7021e046414540c5869a034caa780bf078e299c490834a817f02cc1d940bd856e553c0a14033801e03ec00280bb065e061c31e807d004e05ec51386930046183c01940bb801e03ec002832f00fa1a62045c34f1d56020a03ec00501f6003c197808b015a199c39c807d0163116c008407d81f6022c002800f02162114216807d0abe) (ReplayFast.packedGroup 6 0xd3c43280fb008a004c4718dbb0986303c00a846680271cfc39980fb0026004200ac4b7002a005c83682192081005e10d821722e1005635480508027042c04a808b02d6062a007c0fb0e721cfc0168011015600040078015081a42349ef81ad0462004c09c83df012a408200ac011005a02ac00780150e7e052c0c389b5002602540b5812e801f00b439c873f09d6000c347868d0e721ccc0168011002a0974a3b8021267a05ac0a583cb09de17dc3ca87830e964f4c39f81810002042c02283a505da2c7c0078b5b068e119c04a852d096e444200ac7330e7e004401683cb02ee000c347868d02fa0f54134804508d200540b5872d0b361e8c1e48782802b00b42a9848f189a013a009c7390e7e04ac2068028802303ec01683cb02520044206805d24824e141c5908d00161cfc0b780030d1e1a3401683cb09f604a40bb814b01fe1ccc39c874d04d609b4af493990aa600a2008c02d079604a40a580030d1e061c0088069273226d4191939d005a0f2c09480030d1e1a3427d801309c2154c03e4013805a000457e873300fa09b466d855280231ccc37f802c80070004016808701f605fc1e580030022061c31e93b50c2219ac39f81fb005a03ec001800102fe0f2c0088087030e05ac05580130f06199c33580890c1a123c1e440138c7a1ce40dc85510cce01da008d487256a019c094400381f600040bf802d0796021c197937100060bc40b586730c1a00da001c00102fe00b41e5808701f60cbc008801f00064dc417a81810252515408881170a7e02041a6932b255e403cb0682ed03fa083a008d4b10ce204a2004c17f0003042c00084c4800f1cfc1d140018002004400a834f073600b41a683c502920aac3c5800702fa004a000c0010e7e00b40008297002200541a7839b002e011c003834d01da042c103821507ee0cfc105859f0126094c0508008802f03b40ae4015805a000414b8011000e011c076810b002a006c21c873d002e1d44187839b0aa601bc1968c0f161206bc64440178002011c008801500361cdc0d9802d078a00ac00b860d269a14f41b881690ae1005e0238011002a006c00381b3005604040ad802d00020a5c39f82f51d5222c43b587770e7a06fc0a4824d118a154c3eb88b70a9e005c79583208057011c0088015003606cc000873f05ea1cdc21b8439030206fc01683c501da052429f8549287e00ac18c802f06f213bc2508647083214d42a981551e5d00be000802d029203b402380150022006c0df84390e6e14fc2a4943f0056094c1cd8553091500ae1e2832704e20dc495885a2803700b41e293ff00365a9c0cb857109b1006e9ff802d078a05f4306934d0ce60c5a00ac011000e011c085817d091e0054a1b81b31c3a0cac3c18063048a44742618872802b00449f1848f005a000414b8007008e03b40a4817d002a006c02593cb0a12093c03393f9020222dc017803b030200ac39f82e3008348bc0e9402b837e27bca27802a80771e0c06386ba805f056c080401b808e03b4016925700c21d441af837a802b000400880ed005a0d6c12b815d00950006076801b005e0004247801506b6010200ac0ed0002005400881b327c6123c017801b007601063a8812a8077011c016835f050e056c3c085f4800300b40768011005e006c003804702920f1401d81bf008614fc00083630b460a9c0b7800b00fe0eca000c04100860c640168011003600bc01d853f01da10dc0d981bf078a0604003814902fa1d4404887b506ea0004269868f05ea07bc20c960f0c8614d4131855303a5010e021802d003600bc1e280ed0bee51843a8805880870104008802d003600bc01d843701da06cc0df83c5000e0524223853d0636010c02480910066056c0b78101001650ba024c0ed06c61d441d94043836606fc02380ed029200b49e580af256205a413281d509a61d0432182c8808300b4008801b005e00ec0d983c5008e0104223853d269a0db41b8816904cd01060168011003600bc01d81bf078a001c0768149064e183426383710a7e0b4413d403ba7fe4a3c97b84c6805f006c008802d02fa01ac21d806d0872010400a83c5031e183200dc011000e0524016817d069a0d3c1e2839b05561e2c0178013802601ac21d843901ea100400d402f869a0d3c1cd802d078a03b43a883f70e06029c04d8590802b1e0c023834d091e048402d8e31221100460088783008e00b400a80fb005e061c19783c50e7e1ccc01d80432796030a021c00701f60054197873f00be1e4201dd6a7030a4d24180401581f6011c92b801101da00b401783c5002a1cfc399826d12ce0d7c3a84015808e00440178221023e495c003802d02fa2794243942f00fe004c00a87010e0a1cdc20088bb003703cc00d402f82fa013200dc0ed029223a419a4015808e088408f9257000e00b40be801524c615c41e288e9064a10a410a834e802306cc008832f0036121a008c1b3037e011c0768149005a1cfc346868f0e721ccc26980770b46153400881850646054200dc047036606040df8007021600b40be92571d46020c01f842929320984a17807f248218142a8859b0efa0f1400d87410ae213d41388273005e07fc01d816316522d144798af28077064c0518ed91a0634944798bfc803700b41e2804724ae001c085817d0e6e03dc133836d005e026c02481d28013))) (q (ReplayFast.packedGroup 6 0x2c0a007c00d02f20034029801f001e0084b0280b5002a04fc63340218042007a007c01f001e00862658d9a801f040c07d800d0292014c00c801f05260f4cb0280b518ce04fc0528109183233743c18a1702820f14434803f09be003c1a74015803e00642ee80b502ce3062006c01907a6008400f805700320f4c00a8783003e0eb402c8d99001a30643ba81ab0206041c6be804d0f3609d2006c019003e0a4c02c8d9907062abc436881b07a60054029956101be016c006804d020e18b45e1400d8032007c1498aaf10d221341e987830f661f3402982f30f3628a400686e90082133463380450166091c00280750046015413c80270cde42fa02dc34517850166265801e802b016400c83ad003e0a4cb2c801524420d1443483db07062f9202cc01f00af132c59940538582014c00c801f00ae35d45358d5a80af007c0bc8a4f1aed014e268801e800705e45a340018002000a01cc0010071014600082dc809f000416a404d8002151a025c00111f1012600085ca808b00049ee404380020622020c00127cd00fe0798e9c807b00046e9403b800233ba01bc00118f900d60008dd08067000452b4031800236aa017c0011a3900b60008cb880570004618402980022b4a012c0011ae5008600087f6803f000400c8b430012565c91088690037424c0054019800200640108b43003e2b4c00480251ba6006c0af8dd0804b0534010c17f003f000400c80991a39006600c80990996342a00cc17f003229a400f8af31eba057c5a2401f82be0534000801916662d1c37580210166133400f8b02804300645a38b4505820e4c5998a69052a363c4808c850fa22c643be88ed161637240718b3513661d648b18005017100662658018803f1c4c1418b828033007c0a68ab71b365814633815f06ae006200fc01f02be007200fc14d016a2b5c61a8f5d02be006200ecd99156e3d7460c400d8292003200dc0010cfa2fa44158c7d103e0d5c8378c30803336640da8b44802f00046d585cd15a63474ac28c7c801b21940064015ab765962009c00105c1003e1ce82ab0f6201ec432878b001e0f8a008c7b11251003e0c0819e801700045ef40098216364a003c3410595000e06d87b109be00c411a400182ca00040bf802d00060a5c00386d309d5001e0168003040a0a5c07f80fb0796001c004832f05ea15ec950849d005a081414b83cb02ee052c397823d0d8609b4a9a81a3122500260168205052e0f2c0bb814b243e005c846807f0af64a8411881cd0016549cad5823c800703ec01683cb02ee06040038003000205f40048013002a0d34247800f00e2506c28c803f0252556404f892300de00440e940158026042c00480fb005a0604000801502d6045400b844727fe4bdc13585ab04e60cc400c83dd098633fa00cc86b103e130c10f8d74802b00b41e580188027002407d802d0796004c00a8019825202ac00b93ff251e183200ac0fb000e000c016816b022a005c9ff8014802f001c0019431065d005608a83cb088e4bdc946826b004a0ccc39e8dbb2a95004e1a6848f002605aca0d848a802700b4001817d0f46123c1a687830796001c11c871902520f249f1940b0c9e18440028245223a46348f380550d1206f2004c0fb005a0f2c0bb8181000e000c00080090442020c7048013069a123c00a8687002e234c08d89e51b7610dc397873d2a6a25d466d8112802f03ec0038003005a05ac92089e5007e4f8c257872f0e7a09aa00ac0030026123c1a6800901fe03ec003802d002a05ac08b9241211a279401f93e30a7e005c39787370051005e1e58177029609c42b8835f06ea024200ac48f069a000411081770106382401683cb000e04a4469811b007e00f400b806f0052096c5db90d501d6580a009c009000208840bb80fb0106382407f814b0302001c001802d28aa046405588e3211a279401f8437002a004c396801700321b9c3b9825304ca1d0200cc007000200b4489864d05da134c16b8553074a54c4089806f06422a2c86a40178e7a02541d3401591c600fc2568dbb006a54c415f891280270cc40049455013e00040388181021605f40e984c30023303c556824b1ae9002607f80fb005a0f2c0a58181000e000c0008517065e0bd421c8009001e515408c80a900220cc41a783e70026022400a824f07be03a407e8ddd1c1e04c47154015800e0cbc01683cb029605f404780330142074a009c003000e0cbc21c82f5023200b4a2a80a9069e0f9c0008253062a217c995809b06710046a2a80a902320bd4197814b0ed61ddc48985e50ac2094c13287410412522a007c00705ea3aa4197817d069a123c9f180408013001c07d82f51d52000c19784390a2e05dc0a58181000200b420a81f9082e140403b814f0332007402980d901e20d3424793e301be48bc0958273001221ac1ee8b968013207c53d8153099d001e001802d0d1a1a3c269800f08f211d423e800700ce0ff493a81bf03021cfc399873900ee00241e5801127c654d434d836d06be03fc00c8090802300b41e2800f000e0ff4001868f0d1a1ce403b873f037e019c93a847d08ea11e4269811901fe153c2d1879500f2023c38b8101013a00a404a812e800f000c007847d08f200b400483cb025221bca2a93e3000d003e000817f00061a3c34684d3021600b40a580110e7e1ccc39c800f069a) (q (ReplayFast.packedGroup 4 0x21ac3b6881f02a6135406f8413050900160038003008e000455b838100120a4c00583db10d6207c2c38d7d001a366492c8763000a2f0a006c001001a366c0018047156e0024149838100160f6c435881f0b0e35f409d810c801b00040018047156e0024149838100160f6c435881f0b0e35f40038179001e3662005c00100120a4c0018047156e052c1d783ab0752366c6338cdd0f6605e44328d992b8a3292003c0030002011c55b80091ab6013c1fa83af02f2366a000c003008e04ec00684cb002a00f41d7800b006a1ec40008007004a01442da8273002600e4af88048800300f40058035075e000c1c080470276026c01582c7012e0564434886b0d0616c447e8849005a00c4ad992310eda1ab40008223009607fc00840078996003400a803d001600d42ec83af00060e0409d86db24b20e843ac8017009200b4a8f80e3000e010c0ce8954802f1ec400180470276052c27e8031002e072c4328038801717641d780330006011c09d814b0b6e1bec0e382bb02b200b401d803700560e641e382051c8e0254005800500a10056265801510d6006a00ac4cb001a05e401a881f2b3a3a340128031001f03ec1e1400d8006011c2658028800700641e9817f00a6007c00c800d001e2ccc0018293242e01cc3458353120a2bcc427813f11ee) (ReplayFast.packedGroup 1 0x180010276342c265802e8003000c023813b0002002455b82930702001c002801d1832025c3418ca50e2a366c1d78ce7058a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35974 : (runProg 6 (evenMask 217) (s35974,get4 s35974 0) p35974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h64 h70 h72 h76 h80 h84 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,Z6864,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4547,Z7785,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z6012,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3641,Z7066,(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1209 8),(R (R Z5099 u60 60) u124 124),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1859,(R (R Z5585 u60 60) u124 124),Z1859,Z1859⟩,⟨(R Z2649 u60 60),Z6210,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z511 u76 76),Z3882,Z7316,(R Z511 u76 76)⟩,⟨Z1380,Z5231,Z1380,Z1380⟩,⟨Z2165,Z5723,Z2165,Z2165⟩,⟨Z2817,Z6456,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z4304 u60 60) u84 84) u124 124),Z7579,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2304 45),(R Z5822 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3012,(R Z6719 u70 70),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R Z6905 u70 70),(R u65 Z31 65)⟩,⟨Z1117,Z4608,Z1117,Z1117⟩,⟨Z1759,Z5492,Z1759,Z1759⟩,⟨(R u113 Z2521 113),(R Z6062 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3733,Z7103,(R u8 Z308 8)⟩,⟨(R Z1251 u72 72),Z5148,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 Z1938 40),(R Z5626 u103 103),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2713 113),Z6266,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4154,Z7355,(R Z561 u76 76)⟩,⟨Z1404,(R (R Z5265 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2186,(R (R Z5750 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2847,Z6500,Z2847,Z2847⟩⟩,⟨⟨Z906,Z4354,Z7638,Z906⟩,⟨(R u93 Z1535 93),(R Z5375 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u124 124),Z6758,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R Z6955 u70 70),(R u65 Z69 65)⟩,⟨Z1161,Z4666,Z1161,Z1161⟩,⟨(R Z1813 u103 103),Z5527,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),Z6116,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3799,Z7152,(R u40 (R u8 Z360 8) 40)⟩,⟨Z1323,Z5176,Z1323,Z1323⟩,⟨(R u40 Z2033 40),Z5656,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2763,Z6374,Z2763,Z2763⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4211,Z7503,(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1425 12),Z5306,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2231,(R (R Z5771 u60 60) u124 124),Z2231,Z2231⟩,⟨(R Z2889 u104 104),Z6560,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z962,Z4426,Z7674,Z962⟩,⟨(R u93 Z1582 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),Z6800,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R Z7002 u70 70),(R u65 Z118 65)⟩,⟨Z1190,(R (R Z4726 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u40 Z1830 40),(R Z5560 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2590 49),Z6156,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3850,Z7231,(R u12 Z460 12)⟩,⟨Z1349,(R Z5199 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z5694,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z6416,Z2783,Z2783⟩⟩,⟨⟨Z724,Z4250,Z7534,Z724⟩,⟨(R u93 Z1487 93),(R Z5328 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2255 12),Z5798,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2970 u60 60),Z6644,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z996,Z4506,Z7718,Z996⟩,⟨(R u80 Z1638 80),(R Z5413 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2411 109),Z5960,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3292 128),Z6825,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z6872,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z4556,Z7825,(R u93 Z1077 93)⟩,⟨Z1733,Z5472,Z1733,Z1733⟩,⟨(R u113 Z2508 113),(R Z6030 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3647,Z7085,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1216,Z5116,Z1216,Z1216⟩,⟨(R Z1866 u104 104),Z5599,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2653 u60 60),Z6224,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z3886,Z7332,(R u12 Z519 12)⟩,⟨Z1384,Z5238,Z1384,Z1384⟩,⟨Z2173,(R Z5728 u103 103),Z2173,Z2173⟩,⟨Z2828,Z6468,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4318,Z7584,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),(R Z5827 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,(R Z6726 u70 70),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R Z6919 u70 70),(R u1 Z36 1)⟩,⟨Z1132,(R Z4628 u103 103),Z1132,Z1132⟩,⟨Z1763,Z5499,Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R Z6074 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3759,Z7112,Z340⟩,⟨(R u29 Z1255 29),Z5159,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,(R (R Z5635 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6278,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4162,Z7377,(R u12 Z567 12)⟩,⟨Z1409,(R (R Z5282 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2196,Z5754,Z2196,Z2196⟩,⟨(R u40 Z2856 40),Z6512,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z927,Z4366,Z7645,Z927⟩,⟨(R u29 Z1554 29),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z5846,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,Z6767,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R Z6964 u70 70),Z88⟩,⟨Z1172,(R (R Z4697 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1818,(R (R Z5539 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6124,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3813,Z7165,(R u40 (R u8 Z369 8) 40)⟩,⟨Z1331,Z5182,Z1331,Z1331⟩,⟨(R u40 (R u8 Z2039 8) 40),Z5662,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2770,Z6382,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4223 u103 103),Z7508,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5312,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2235,(R (R Z5780 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u49 Z2908 49),Z6580,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z982,Z4444,Z7690,Z982⟩,⟨(R u93 Z1592 93),(R Z5398 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z5865,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3199 128),Z6807,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z7017 u70 70),(R u65 Z128 65)⟩,⟨Z1196,(R (R Z5070 u60 60) u124 124),Z1196,Z1196⟩,⟨Z1834,(R Z5564 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6178,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z478,Z3861,Z7241,Z478⟩,⟨Z1355,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1355,Z1355⟩,⟨(R u109 Z2128 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z6428,Z2787,Z2787⟩⟩,⟨⟨(R Z748 u16 16),(R Z4275 u84 84),Z7549,(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2270,Z5806,Z2270,Z2270⟩,⟨Z2989,Z6668,Z2989,Z2989⟩⟩,⟨⟨Z1000,Z4519,Z7725,Z1000⟩,⟨(R u80 Z1646 80),(R Z5417 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2424 109),Z5980,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3299 128),Z6833,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R Z6885 u70 70),(R u65 Z23 65)⟩,⟨Z1091,(R (R Z4580 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1737,Z5479,Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R Z6046 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,Z7090,(R u65 Z239 65)⟩,⟨(R u8 Z1220 8),Z5131,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z1870 u104 104),(R (R Z5605 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2675 u124 124),Z6246,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z551,(R Z4126 u84 84),Z7339,Z551⟩,⟨Z1393,Z5249,Z1393,Z1393⟩,⟨Z2177,(R (R Z5735 u60 60) u124 124),Z2177,Z2177⟩,⟨(R Z2836 u103 103),Z6476,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4334,Z7601,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5366 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),(R Z5831 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,Z6737,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R Z6926 u70 70),(R u1 Z41 1)⟩,⟨(R Z1144 u70 70),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1788,(R (R Z5503 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2529 49),(R Z6082 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3764,Z7119,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5166 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5643,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2743,Z6352,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4179 u60 60) u124 124),Z7490,(R u12 Z574 12)⟩,⟨Z1413,(R Z5288 u103 103),Z1413,Z1413⟩,⟨Z2209,(R Z5761 u103 103),Z2209,Z2209⟩,⟨Z2870,Z6528,Z2870,Z2870⟩⟩,⟨⟨(R Z932 u84 84),Z4402,Z7654,(R Z932 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5383 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6773,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R Z6978 u70 70),(R u1 Z100 1)⟩,⟨Z1179,Z4702,Z1179,Z1179⟩,⟨Z1822,Z5544,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6132,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3821,Z7181,(R u65 Z434 65)⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5671,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2775,Z6392,Z2775,Z2775⟩⟩,⟨⟨Z671,Z4236,Z7515,Z671⟩,⟨(R u29 Z1468 29),(R Z5317 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,(R (R Z5787 u60 60) u124 124),Z2239,Z2239⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4459 u60 60) u124 124),Z7698,(R Z986 u84 84)⟩,⟨Z1604,(R Z5404 u84 84),Z1604,Z1604⟩,⟨(R u45 Z2385 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),Z6813,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z7039,Z141⟩,⟨Z1200,(R Z5079 u84 84),Z1200,Z1200⟩,⟨Z1838,(R (R Z5574 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6186,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,Z3874,Z7285,Z502⟩,⟨Z1359,Z5217,Z1359,Z1359⟩,⟨Z2150,(R (R Z5705 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2801,Z6436,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4281 u84 84) u103 103),Z7557,(R u80 Z758 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5810,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),Z6692,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z1004,Z4531,Z7748,Z1004⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5428 u60 60) u124 124),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5988,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3306 128),Z6837,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R Z6892 u70 70),(R u65 Z27 65)⟩,⟨Z1108,Z4596,Z1108,Z1108⟩,⟨Z1752,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2516 113),(R Z6054 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3719,Z7095,(R u8 Z262 8)⟩,⟨Z1236,Z5141,Z1236,Z1236⟩,⟨(R Z1920 u103 103),(R (R Z5614 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6254,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z557,Z4138,Z7346,Z557⟩,⟨Z1400,(R (R Z5255 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2182,Z5745,Z2182,Z2182⟩,⟨Z2840,Z6484,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4342,Z7633,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5371 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,Z6748,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R Z6949 u70 70),(R u1 Z45 1)⟩,⟨Z1148,(R Z4646 u103 103),Z1148,Z1148⟩,⟨Z1800,Z5516,Z1800,Z1800⟩,⟨(R u113 Z2549 113),(R Z6096 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3771,Z7132,(R u8 Z354 8)⟩,⟨Z1307,(R Z5170 u103 103),Z1307,Z1307⟩,⟨(R u40 Z1984 40),(R (R Z5647 u60 60) u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2751,Z6360,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z581 12),Z4196,Z7495,(R u12 Z581 12)⟩,⟨Z1418,(R (R Z5300 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2224,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2224,Z2224⟩,⟨(R u128 Z2877 128),Z6548,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z941,(R (R Z4411 u60 60) u124 124),Z7668,Z941⟩,⟨(R u29 Z1568 29),(R Z5389 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z6795,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z6986 u70 70),(R u1 Z104 1)⟩,⟨Z1183,(R (R Z4710 u60 60) u124 124),Z1183,Z1183⟩,⟨Z1826,Z5552,Z1826,Z1826⟩,⟨(R u49 Z2586 49),Z6148,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3843,Z7209,(R u65 Z447 65)⟩,⟨Z1345,Z5192,Z1345,Z1345⟩,⟨(R u40 Z2051 40),(R Z5682 u103 103),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2779,Z6406,Z2779,Z2779⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4242 u60 60) u124 124),Z7519,(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5323 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2243,(R Z5792 u103 103),Z2243,Z2243⟩,⟨Z2946,Z6632,Z2946,Z2946⟩⟩,⟨⟨Z992,Z4494,Z7712,Z992⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5409 u60 60) u84 84) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2396 45),Z5938,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3242 128),Z6819,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3633,Z7057,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1204 8),(R Z5084 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1852,Z5579,Z1852,Z1852⟩,⟨Z2626,Z6196,Z2626,Z2626⟩⟩,⟨⟨(R Z506 u76 76),Z3878,Z7310,(R Z506 u76 76)⟩,⟨Z1370,Z5225,Z1370,Z1370⟩,⟨Z2158,(R (R Z5714 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2807,Z6450,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z807 80),(R Z4294 u84 84),Z7569,(R u80 Z807 80)⟩,⟨(R u93 Z1499 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2298 45),(R Z5817 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2997,(R Z6714 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z1008,Z4539,Z7755,Z1008⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5461 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6004,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z6843,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,Z6867,(R u1 Z7 1)⟩,⟨(R u29 Z1057 29),Z4550,Z7789,(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5466,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6016,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3642,Z7082,(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1211 8),Z5109,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1860,Z5592,Z1860,Z1860⟩,⟨(R Z2650 u60 60),Z6212,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z512,Z3883,Z7318,Z512⟩,⟨Z1381,(R (R Z5232 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2166,Z5724,Z2166,Z2166⟩,⟨Z2818,Z6458,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4306 u84 84),Z7581,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1504 29),(R Z5353 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2305 45),(R Z5823 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3015,(R Z6720 u70 70),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R Z6906 u70 70),(R u65 Z32 65)⟩,⟨Z1119,(R (R Z4611 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1760,Z5495,Z1760,Z1760⟩,⟨Z2522,(R Z6064 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z309 8),Z3735,Z7107,(R u8 Z309 8)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5149 u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u40 Z1940 40),(R Z5627 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2714 113),Z6270,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4156,Z7360,(R Z562 u76 76)⟩,⟨Z1406,(R Z5269 u103 103),Z1406,Z1406⟩,⟨Z2187,(R (R Z5751 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u40 Z2850 40),Z6506,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z907,(R (R Z4358 u60 60) u124 124),Z7639,Z907⟩,⟨(R u93 Z1536 93),(R Z5376 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),Z5842,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3048 u124 124),Z6761,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R Z6956 u70 70),(R u65 Z70 65)⟩,⟨Z1167,Z4678,Z1167,Z1167⟩,⟨(R Z1814 u103 103),(R (R Z5529 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),Z6118,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3800,Z7154,(R u40 (R u8 Z363 8) 40)⟩,⟨Z1327,Z5177,Z1327,Z1327⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5658,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2764,Z6376,Z2764,Z2764⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4214,Z7505,(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1427 12),(R (R Z5307 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2232,Z5774,Z2232,Z2232⟩,⟨Z2893,Z6564,Z2893,Z2893⟩⟩,⟨⟨Z979,Z4434,Z7678,Z979⟩,⟨(R u93 Z1583 93),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,Z6801,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R Z7003 u70 70),(R u65 Z125 65)⟩,⟨Z1192,(R (R Z4727 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u40 Z1831 40),(R Z5561 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2591 49),Z6160,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3854,Z7234,(R u12 Z471 12)⟩,⟨Z1350,(R (R Z5200 u84 84) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2116 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,Z6422,Z2784,Z2784⟩⟩,⟨⟨(R Z745 u16 16),(R Z4254 u84 84),Z7537,(R Z745 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5329 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2260 12),(R (R Z5799 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2978,Z6656,Z2978,Z2978⟩⟩,⟨⟨Z997,Z4510,Z7719,Z997⟩,⟨(R u128 Z1639 128),(R Z5414 u84 84),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2412 109),Z5974,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 Z3293 128),Z6829,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z6874,(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z4560 u103 103),Z7833,(R u93 Z1082 93)⟩,⟨Z1734,Z5476,Z1734,Z1734⟩,⟨(R u113 Z2509 113),(R Z6032 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,Z7086,(R u1 Z195 1)⟩,⟨(R u8 Z1217 8),Z5118,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1867 u104 104),(R Z5600 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2654 u60 60),Z6228,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z3935,Z7334,(R u12 Z522 12)⟩,⟨Z1385,(R (R Z5244 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2174,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2174,Z2174⟩,⟨Z2831,Z6470,Z2831,Z2831⟩⟩,⟨⟨Z830,Z4322,Z7585,Z830⟩,⟨(R u29 Z1508 29),(R Z5363 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),(R Z5828 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3022 u60 60),Z6734,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R Z6920 u70 70),(R u1 Z38 1)⟩,⟨Z1134,(R Z4630 u103 103),Z1134,Z1134⟩,⟨Z1765,(R (R Z5500 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6076 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3760,Z7114,Z343⟩,⟨(R u93 Z1281 93),Z5160,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1971 u104 104),Z5639,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2731,Z6286,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z568 12),Z4163,Z7383,(R u12 Z568 12)⟩,⟨Z1410,Z5284,Z1410,Z1410⟩,⟨Z2197,Z5756,Z2197,Z2197⟩,⟨(R u40 Z2859 40),Z6516,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z929,Z4378,Z7646,Z929⟩,⟨(R u29 Z1555 29),(R Z5380 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,Z6768,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z6971 u70 70),(R u1 Z91 1)⟩,⟨Z1173,(R (R Z4698 u60 60) u124 124),Z1173,Z1173⟩,⟨(R u40 Z1819 40),Z5541,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2558 113),Z6126,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3817,Z7174,(R u40 (R u8 Z372 8) 40)⟩,⟨Z1333,Z5183,Z1333,Z1333⟩,⟨(R u40 (R u8 Z2040 8) 40),(R Z5664 u103 103),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2772,Z6384,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4227,Z7509,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5313 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,Z5782,Z2236,Z2236⟩,⟨(R u113 Z2921 113),Z6582,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z983 u84 84),Z4446,Z7691,(R Z983 u84 84)⟩,⟨(R u93 Z1593 93),(R Z5399 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,Z6808,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R Z7022 u70 70),(R u65 Z129 65)⟩,⟨Z1197,(R Z5075 u84 84),Z1197,Z1197⟩,⟨(R u40 Z1835 40),(R (R Z5569 u60 60) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2605 113),Z6180,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z3866,Z7242,Z491⟩,⟨Z1356,Z5208,Z1356,Z1356⟩,⟨Z2133,Z5700,Z2133,Z2133⟩,⟨Z2795,Z6430,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z755 80),(R Z4276 u84 84),Z7550,(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R Z5334 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,Z5807,Z2273,Z2273⟩,⟨Z2990,Z6674,Z2990,Z2990⟩⟩,⟨⟨Z1001,(R Z4522 u103 103),Z7734,Z1001⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5420,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2435,Z5982,Z2435,Z2435⟩,⟨(R u128 Z3300 128),Z6834,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R Z6887 u70 70),(R u65 Z24 65)⟩,⟨Z1095,(R Z4589 u103 103),Z1095,Z1095⟩,⟨Z1749,(R Z5481 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R Z6048 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3708,Z7091,(R Z244 u70 70)⟩,⟨(R u8 Z1221 8),Z5132,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z1905 109),Z5608,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6248,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z554,Z4130,Z7341,Z554⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨Z2178,Z5739,Z2178,Z2178⟩,⟨(R Z2837 u103 103),Z6478,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4336,Z7612,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5368 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,Z6741,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R Z6946 u70 70),(R u1 Z42 1)⟩,⟨(R Z1145 u70 70),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1789,(R (R Z5506 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z6084 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3765,Z7121,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R Z5167 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1975 u70 70),(R (R Z5644 u60 60) u124 124),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2748,Z6354,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z575 12),Z4183,Z7491,(R u12 Z575 12)⟩,⟨Z1414,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1414,Z1414⟩,⟨Z2211,(R Z5762 u103 103),Z2211,Z2211⟩,⟨(R u128 Z2871 128),Z6534,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4404,Z7655,(R Z933 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5385 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),(R (R Z5851 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6774,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R Z6982 u70 70),(R u1 Z101 1)⟩,⟨Z1180,Z4706,Z1180,Z1180⟩,⟨(R u40 Z1823 40),Z5545,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2577 49),Z6134,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7203,(R u65 Z440 65)⟩,⟨Z1342,(R (R Z5187 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5674,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2776,Z6396,Z2776,Z2776⟩⟩,⟨⟨(R Z692 u16 16),Z4238,Z7516,(R Z692 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,Z5788,Z2240,Z2240⟩,⟨(R u113 Z2934 113),Z6592,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z988,Z4467,Z7699,Z988⟩,⟨Z1606,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2386 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),Z6814,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3619,Z7042,(R u12 Z149 12)⟩,⟨Z1201,(R Z5081 u84 84),Z1201,Z1201⟩,⟨Z1846,Z5576,Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z6188,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z503,Z3875,Z7307,Z503⟩,⟨Z1360,(R (R Z5219 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2151,Z5707,Z2151,Z2151⟩,⟨Z2802,Z6440,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4282 u84 84) u103 103),Z7559,(R u80 Z759 80)⟩,⟨(R u93 Z1496 93),(R Z5338 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5811 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),Z6696,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z1005,Z4534,Z7749,Z1005⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5438,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5992,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3310 128),Z6839,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z6894 u70 70),(R u65 Z28 65)⟩,⟨Z1111,Z4602,Z1111,Z1111⟩,⟨Z1753,(R Z5486 u103 103),Z1753,Z1753⟩,⟨(R u113 Z2517 113),(R Z6056 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3722,Z7096,(R u8 Z263 8)⟩,⟨Z1242,Z5144,Z1242,Z1242⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨(R (R Z2680 u84 84) u124 124),Z6256,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z558,Z4146,Z7347,Z558⟩,⟨Z1401,Z5259,Z1401,Z1401⟩,⟨Z2183,Z5746,Z2183,Z2183⟩,⟨Z2841,Z6486,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4346,Z7634,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5372 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z6752,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R Z6950 u70 70),(R u65 Z63 65)⟩,⟨Z1154,(R Z4647 u103 103),Z1154,Z1154⟩,⟨Z1801,(R (R Z5518 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2550 113),Z6106,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3773,Z7138,(R u8 Z356 8)⟩,⟨Z1316,Z5173,Z1316,Z1316⟩,⟨(R u40 Z1987 40),(R (R Z5650 u60 60) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2754,Z6364,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z585 12),Z4198,Z7496,(R u12 Z585 12)⟩,⟨(R u12 Z1419 12),Z5302,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2225,(R Z5766 u103 103),Z2225,Z2225⟩,⟨Z2879,Z6550,Z2879,Z2879⟩⟩,⟨⟨Z958,Z4414,Z7670,Z958⟩,⟨(R u29 Z1569 29),(R (R Z5390 u84 84) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2357 109),Z5855,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3179 u64 64),Z6796,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z6987 u70 70),(R u65 Z115 65)⟩,⟨Z1184,(R (R Z4711 u60 60) u124 124),Z1184,Z1184⟩,⟨Z1827,Z5553,Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z6150,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3845,Z7212,(R u65 Z452 65)⟩,⟨Z1346,(R Z5194 u84 84),Z1346,Z1346⟩,⟨(R u45 Z2084 45),(R Z5683 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,Z6408,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4243 u60 60) u124 124),Z7524,(R u80 Z709 80)⟩,⟨(R u93 Z1484 93),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2246 12),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2952,Z6636,Z2952,Z2952⟩⟩,⟨⟨Z993,Z4498,Z7714,Z993⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5410 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2397 45),(R Z5954 u70 70),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3243 128),Z6820,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3635,Z7059,(R u8 Z160 8)⟩,⟨Z1205,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1205,Z1205⟩,⟨Z1853,Z5580,Z1853,Z1853⟩,⟨Z2628,Z6198,Z2628,Z2628⟩⟩,⟨⟨(R Z507 u76 76),Z3879,Z7311,(R Z507 u76 76)⟩,⟨Z1374,(R Z5227 u103 103),Z1374,Z1374⟩,⟨Z2159,(R Z5717 u103 103),Z2159,Z2159⟩,⟨Z2808,Z6451,Z2808,Z2808⟩⟩,⟨⟨(R u80 Z813 80),(R Z4296 u84 84),Z7571,(R u80 Z813 80)⟩,⟨Z1500,(R Z5345 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2300 45),(R Z5819 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2998 u124 124),(R Z6715 u70 70),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z1009,(R (R Z4542 u60 60) u124 124),Z7761,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2495 49),Z6006,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3314 128),Z6849,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z6869,(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),Z4551,Z7818,(R u93 Z1070 93)⟩,⟨Z1712,(R (R Z5470 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6020,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3644,Z7083,(R (R Z191 u76 76) u84 84)⟩,⟨(R u8 Z1213 8),Z5110,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1864,Z5593,Z1864,Z1864⟩,⟨Z2651,Z6216,Z2651,Z2651⟩⟩,⟨⟨(R u12 Z513 12),Z3884,Z7321,(R u12 Z513 12)⟩,⟨Z1382,Z5233,Z1382,Z1382⟩,⟨Z2170,(R Z5725 u103 103),Z2170,Z2170⟩,⟨Z2820,Z6460,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4314,Z7582,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5358 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),(R Z5824 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3016,(R Z6724 u70 70),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R Z6910 u70 70),(R u65 Z34 65)⟩,⟨Z1122,(R (R Z4612 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1761,(R (R Z5496 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2523 49),(R Z6066 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3756,Z7109,(R u8 Z310 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5154 u60 60) u124 124),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1943,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6272,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4158 u103 103),Z7363,(R Z563 u76 76)⟩,⟨Z1407,(R (R Z5274 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2188,Z5752,Z2188,Z2188⟩,⟨(R u40 Z2852 40),Z6508,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z908,(R (R Z4359 u60 60) u124 124),Z7640,Z908⟩,⟨Z1552,(R Z5377 u84 84),Z1552,Z1552⟩,⟨Z2329,Z5843,Z2329,Z2329⟩,⟨(R Z3049 u124 124),Z6765,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R Z6959 u70 70),(R u65 Z71 65)⟩,⟨Z1169,(R (R Z4682 u60 60) u124 124),Z1169,Z1169⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6120,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3810,Z7156,(R u8 Z365 8)⟩,⟨Z1328,Z5179,Z1328,Z1328⟩,⟨(R u40 (R u8 Z2037 8) 40),Z5659,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2768,Z6378,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4218,Z7506,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1430 12),(R (R Z5310 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2233,(R (R Z5776 u60 60) u124 124),Z2233,Z2233⟩,⟨(R u49 Z2895 49),Z6574,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z980,(R Z4440 u103 103),Z7680,Z980⟩,⟨(R u93 Z1590 93),(R (R Z5396 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3195 128),Z6802,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R Z7004 u70 70),(R u65 Z126 65)⟩,⟨Z1193,Z4730,Z1193,Z1193⟩,⟨Z1832,(R Z5562 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6164,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3855,Z7235,(R u12 Z472 12)⟩,⟨Z1353,(R Z5203 u84 84),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z5697,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6424,Z2785,Z2785⟩⟩,⟨⟨(R Z746 u16 16),(R Z4270 u84 84),Z7546,(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5330 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2263 u60 60),Z5803,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩,⟨⟨Z998,Z4511,Z7720,Z998⟩,⟨(R u80 Z1640 80),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2420 109),Z5976,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3294 128),Z6830,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z6875,(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R Z4577 u60 60) u124 124),Z7835,(R u93 Z1083 93)⟩,⟨Z1735,Z5477,Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R Z6036 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7088,(R u65 Z232 65)⟩,⟨(R u8 Z1218 8),Z5122,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1868,Z5601,Z1868,Z1868⟩,⟨Z2660,Z6238,Z2660,Z2660⟩⟩,⟨⟨Z531,Z3939,Z7336,Z531⟩,⟨Z1388,Z5247,Z1388,Z1388⟩,⟨Z2175,(R Z5730 u103 103),Z2175,Z2175⟩,⟨(R Z2834 u103 103),Z6472,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4326,Z7586,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5364 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z6735,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R Z6921 u70 70),(R u1 Z39 1)⟩,⟨(R Z1142 u70 70),(R Z4635 u103 103),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1770,Z5501,Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R Z6078 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3762,Z7115,(R Z347 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5640 u60 60) u124 124),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2734,Z6288,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z569 12),Z4175,Z7386,(R u12 Z569 12)⟩,⟨Z1411,(R Z5286 u103 103),Z1411,Z1411⟩,⟨Z2198,Z5757,Z2198,Z2198⟩,⟨Z2867,Z6520,Z2867,Z2867⟩⟩,⟨⟨(R Z930 u84 84),Z4386,Z7648,(R Z930 u84 84)⟩,⟨(R u29 Z1556 29),(R Z5381 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z5848,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6770,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R Z6973 u70 70),(R u1 Z92 1)⟩,⟨Z1175,(R (R Z4699 u60 60) u124 124),Z1175,Z1175⟩,⟨Z1820,Z5542,Z1820,Z1820⟩,⟨Z2574,Z6128,Z2574,Z2574⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3818,Z7176,(R (R u8 Z374 8) u16 16)⟩,⟨Z1335,(R (R Z5184 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u40 Z2044 40),Z5667,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2773,Z6386,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4232,Z7510,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5314 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2237,(R (R Z5783 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u113 Z2927 113),Z6584,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z984 u84 84),Z4450,Z7692,(R Z984 u84 84)⟩,⟨(R u93 Z1594 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2383 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z6811,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R Z7027 u70 70),(R u65 Z130 65)⟩,⟨Z1198,(R Z5077 u84 84),Z1198,Z1198⟩,⟨(R u40 Z1836 40),Z5572,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2612 113),Z6182,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,Z3868,Z7245,Z492⟩,⟨Z1357,Z5211,Z1357,Z1357⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨Z2796,Z6432,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z756 80),(R Z4278 u84 84),Z7552,(R u80 Z756 80)⟩,⟨(R u93 Z1493 93),(R Z5335 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,(R (R Z5808 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2991,Z6676,Z2991,Z2991⟩⟩,⟨⟨Z1002,(R Z4523 u103 103),Z7735,Z1002⟩,⟨(R u80 Z1649 80),Z5425,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5984,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3304 128),Z6835,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R Z6889 u70 70),(R u65 Z25 65)⟩,⟨Z1102,(R Z4591 u103 103),Z1102,Z1102⟩,⟨Z1750,(R Z5482 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2514 113),(R Z6050 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z255,Z3710,Z7092,Z255⟩,⟨Z1229,Z5139,Z1229,Z1229⟩,⟨(R u109 Z1906 109),Z5610,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2677 u84 84),Z6250,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z555,Z4132,Z7343,Z555⟩,⟨Z1395,Z5253,Z1395,Z1395⟩,⟨Z2179,(R (R Z5740 u60 60) u124 124),Z2179,Z2179⟩,⟨(R Z2838 u103 103),Z6480,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4338 u103 103),Z7618,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5369 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),(R Z5833 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,Z6742,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z6947 u70 70),(R u1 Z43 1)⟩,⟨(R Z1146 u70 70),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1791,(R (R Z5507 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u49 Z2531 49),(R Z6088 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3767,Z7122,(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R Z5168 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5645,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2749,Z6356,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z579 12),(R Z4190 u84 84),Z7492,(R u12 Z579 12)⟩,⟨Z1415,(R (R Z5295 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2212,(R Z5763 u103 103),Z2212,Z2212⟩,⟨Z2873,Z6536,Z2873,Z2873⟩⟩,⟨⟨Z934,Z4406,Z7658,Z934⟩,⟨(R u29 Z1566 29),(R Z5386 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2338 45),Z5852,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6793,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R Z6983 u70 70),(R u1 Z102 1)⟩,⟨Z1181,Z4708,Z1181,Z1181⟩,⟨(R u40 Z1824 40),(R (R Z5548 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,Z7204,(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5190 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u40 (R u8 Z2049 8) 40),(R Z5680 u103 103),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2777,Z6402,Z2777,Z2777⟩⟩,⟨⟨(R Z693 u16 16),Z4239,Z7517,(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5321 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,(R Z5790 u103 103),Z2241,Z2241⟩,⟨(R u113 Z2939 113),Z6596,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z990,Z4470,Z7701,Z990⟩,⟨(R Z1627 u16 16),(R Z5407 u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2394 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),Z6816,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z157,Z3620,Z7054,Z157⟩,⟨Z1202,(R Z5082 u84 84),Z1202,Z1202⟩,⟨Z1847,Z5577,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6190,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z504,Z3876,Z7308,Z504⟩,⟨Z1368,Z5220,Z1368,Z1368⟩,⟨Z2152,(R Z5709 u103 103),Z2152,Z2152⟩,⟨Z2804,Z6444,Z2804,Z2804⟩⟩,⟨⟨Z776,(R (R Z4284 u84 84) u103 103),Z7567,Z776⟩,⟨(R u93 Z1497 93),(R Z5339 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5814 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),Z6704,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z1006,Z4536,Z7752,Z1006⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z5996,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6841,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R Z6901 u70 70),(R u65 Z29 65)⟩,⟨Z1114,Z4604,Z1114,Z1114⟩,⟨Z1755,Z5490,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z6058 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z3726,Z7098,Z267⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5145 u60 60) u124 124),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u40 Z1936 40),Z5619,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2682 49),Z6258,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z559 u76 76),Z4147,Z7351,(R Z559 u76 76)⟩,⟨Z1402,(R Z5260 u103 103),Z1402,Z1402⟩,⟨Z2184,(R (R Z5747 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u40 Z2843 40),Z6488,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z883,Z4350,Z7636,Z883⟩,⟨(R u93 Z1533 93),(R Z5373 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),(R Z5837 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,Z6753,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R Z6952 u70 70),(R u65 Z64 65)⟩,⟨Z1155,(R (R Z4662 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1811,(R Z5524 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2551 113),Z6108,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3793,Z7139,(R u40 (R u8 Z357 8) 40)⟩,⟨Z1321,Z5174,Z1321,Z1321⟩,⟨Z1996,(R (R Z5651 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2755,Z6366,Z2755,Z2755⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4206,Z7501,(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1421 12),(R (R Z5304 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2229,(R Z5767 u103 103),Z2229,Z2229⟩,⟨(R u128 Z2881 128),Z6552,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z959,Z4418,Z7671,Z959⟩,⟨(R u93 Z1580 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3180 u64 64),Z6797,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R Z6988 u70 70),(R u65 Z116 65)⟩,⟨Z1186,(R (R Z4722 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1828,(R (R Z5556 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6152,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3847,Z7216,Z455⟩,⟨Z1347,(R Z5197 u84 84),Z1347,Z1347⟩,⟨(R u45 Z2095 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2781,Z6412,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z710 80),Z4246,Z7532,(R u80 Z710 80)⟩,⟨(R u93 Z1485 93),(R Z5325 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2249 12),(R Z5794 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2963,Z6638,Z2963,Z2963⟩⟩,⟨⟨Z994,(R (R Z4502 u60 60) u124 124),Z7715,Z994⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5411 u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2398 45),(R Z5956 u70 70),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3245 128),Z6822,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3637,Z7061,(R u12 Z161 12)⟩,⟨Z1206,Z5093,Z1206,Z1206⟩,⟨Z1854,(R (R Z5581 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2640,Z6200,Z2640,Z2640⟩⟩,⟨⟨(R Z508 u76 76),Z3880,Z7313,(R Z508 u76 76)⟩,⟨Z1375,Z5229,Z1375,Z1375⟩,⟨Z2161,Z5720,Z2161,Z2161⟩,⟨Z2810,Z6452,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7572,(R u80 Z819 80)⟩,⟨(R u29 Z1501 29),(R Z5346 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R Z6717 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z1014,(R (R Z4543 u60 60) u124 124),Z7776,Z1014⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5463,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6008,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z6850,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z6870,(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z4553,Z7821,(R u93 Z1076 93)⟩,⟨Z1730,Z5471,Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6024,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3645,Z7084,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1215 8),(R (R Z5112 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1865 u104 104),(R (R Z5595 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2652 u60 60),Z6220,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z3885,Z7326,(R u12 Z518 12)⟩,⟨Z1383,Z5234,Z1383,Z1383⟩,⟨Z2171,(R Z5727 u103 103),Z2171,Z2171⟩,⟨Z2822,Z6466,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4316,Z7583,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R Z5359 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3017,(R Z6725 u70 70),Z3017,Z3017⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R Z6918 u70 70),Z35⟩,⟨Z1128,(R Z4624 u103 103),Z1128,Z1128⟩,⟨Z1762,Z5498,Z1762,Z1762⟩,⟨(R u49 Z2524 49),(R Z6068 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z320,Z3758,Z7111,Z320⟩,⟨Z1254,Z5158,Z1254,Z1254⟩,⟨Z1956,Z5633,Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6276,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z564,(R Z4159 u103 103),Z7364,Z564⟩,⟨Z1408,Z5279,Z1408,Z1408⟩,⟨Z2189,(R Z5753 u103 103),Z2189,Z2189⟩,⟨Z2853,Z6510,Z2853,Z2853⟩⟩,⟨⟨Z926,Z4362,Z7641,Z926⟩,⟨Z1553,(R Z5378 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2330 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3050 u124 124),Z6766,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3527,(R Z6962 u70 70),(R Z87 u70 70)⟩,⟨Z1171,(R (R Z4683 u60 60) u124 124),Z1171,Z1171⟩,⟨(R Z1817 u103 103),Z5538,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6122,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z3811,Z7158,(R u40 (R u8 Z366 8) 40)⟩,⟨Z1330,(R (R Z5180 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u40 Z2038 40),(R (R Z5660 u60 60) u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2769,Z6380,Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4222 u103 103),Z7507,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R (R Z5311 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2234,Z5778,Z2234,Z2234⟩,⟨(R u49 Z2902 49),Z6576,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z981,Z4442,Z7688,Z981⟩,⟨(R u93 Z1591 93),(R Z5397 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),Z5864,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3198 128),Z6806,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R Z7016 u70 70),(R u65 Z127 65)⟩,⟨Z1195,Z5067,Z1195,Z1195⟩,⟨Z1833,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6170,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3857,Z7238,(R u12 Z475 12)⟩,⟨Z1354,(R Z5204 u84 84),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z5698,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z6426,Z2786,Z2786⟩⟩,⟨⟨(R Z747 u16 16),(R Z4274 u84 84),Z7547,(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5331 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,(R (R Z5804 u60 60) u124 124),Z2269,Z2269⟩,⟨Z2982,Z6664,Z2982,Z2982⟩⟩,⟨⟨Z999,Z4518,Z7721,Z999⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2421 109),Z5978,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3298 128),Z6832,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,Z6876,(R u65 Z22 65)⟩,⟨(R u93 Z1088 93),(R (R Z4579 u60 60) u124 124),Z7844,(R u93 Z1088 93)⟩,⟨Z1736,(R (R Z5478 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R Z6040 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3689,Z7089,(R u65 Z233 65)⟩,⟨Z1219,(R (R Z5124 u60 60) u124 124),Z1219,Z1219⟩,⟨(R Z1869 u104 104),Z5603,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,Z6242,Z2666,Z2666⟩⟩,⟨⟨Z550,(R (R Z3963 u60 60) u124 124),Z7337,Z550⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨Z2176,Z5734,Z2176,Z2176⟩,⟨Z2835,Z6474,Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4330,Z7599,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),(R Z5830 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3024 u60 60),Z6736,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R Z6925 u70 70),(R u1 Z40 1)⟩,⟨Z1143,(R (R (R Z4637 u60 60) u103 103) u124 124),Z1143,Z1143⟩,⟨Z1786,Z5502,Z1786,Z1786⟩,⟨(R u49 Z2528 49),(R Z6080 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3763,Z7116,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5163,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5642,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2742,Z6350,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4178 u60 60) u124 124),Z7489,(R u12 Z573 12)⟩,⟨Z1412,(R Z5287 u103 103),Z1412,Z1412⟩,⟨Z2199,(R (R Z5758 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u128 Z2868 128),Z6524,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4390 u103 103),Z7653,(R Z931 u84 84)⟩,⟨(R u29 Z1557 29),(R (R Z5382 u84 84) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),Z5849,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6772,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R Z6975 u70 70),(R u1 Z99 1)⟩,⟨Z1177,(R (R Z4700 u60 60) u124 124),Z1177,Z1177⟩,⟨Z1821,(R Z5543 u103 103),Z1821,Z1821⟩,⟨Z2575,Z6130,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3820,Z7177,(R u1 Z408 1)⟩,⟨Z1336,Z5185,Z1336,Z1336⟩,⟨(R u40 (R u8 Z2045 8) 40),(R (R Z5669 u60 60) u124 124),(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2774,Z6388,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4234,Z7513,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5316 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2238,(R (R Z5786 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6586,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4458 u60 60) u124 124),Z7694,(R Z985 u84 84)⟩,⟨(R u93 Z1595 93),(R Z5403 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2384 45),Z5868,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3229,Z6812,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z139,Z3617,(R Z7029 u70 70),Z139⟩,⟨Z1199,(R Z5078 u84 84),Z1199,Z1199⟩,⟨(R u40 Z1837 40),Z5573,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2613 113),Z6184,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3873,Z7278,Z495⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨Z2149,(R (R Z5702 u60 60) u124 124),Z2149,Z2149⟩,⟨Z2797,Z6434,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z757 80),(R Z4280 u84 84),Z7553,(R u80 Z757 80)⟩,⟨(R u93 Z1494 93),(R Z5336 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5809,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2992,Z6680,Z2992,Z2992⟩⟩,⟨⟨Z1003,Z4527,Z7739,Z1003⟩,⟨(R u128 Z1650 128),Z5426,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5986,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3305 128),Z6836,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R Z6890 u70 70),(R u65 Z26 65)⟩,⟨Z1107,(R Z4592 u103 103),Z1107,Z1107⟩,⟨Z1751,(R Z5483 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2515 113),(R Z6052 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3715,Z7093,(R u8 Z261 8)⟩,⟨Z1231,(R Z5140 u103 103),Z1231,Z1231⟩,⟨(R u109 Z1917 109),Z5612,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6252,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z556,Z4134,Z7344,Z556⟩,⟨Z1396,Z5254,Z1396,Z1396⟩,⟨Z2180,(R (R Z5744 u60 60) u124 124),Z2180,Z2180⟩,⟨(R Z2839 u103 103),Z6482,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4340 u103 103),Z7625,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),(R Z5834 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,Z6743,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R Z6948 u70 70),(R u1 Z44 1)⟩,⟨(R Z1147 u70 70),(R Z4642 u103 103),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1799,Z5508,Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R Z6092 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3769,Z7124,(R Z352 u103 103)⟩,⟨Z1304,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1304,Z1304⟩,⟨(R u40 Z1983 40),Z5646,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2750,Z6358,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z580 12),Z4194,Z7494,(R u12 Z580 12)⟩,⟨(R u12 Z1416 12),Z5299,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2223,(R Z5764 u103 103),Z2223,Z2223⟩,⟨(R u128 Z2875 128),Z6544,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z936,(R (R Z4410 u60 60) u124 124),Z7667,Z936⟩,⟨(R u29 Z1567 29),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2339 45),Z5853,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6794,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R Z6985 u70 70),(R u1 Z103 1)⟩,⟨Z1182,(R (R Z4709 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u40 Z1825 40),Z5550,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2579 49),Z6142,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,Z7205,(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5191 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u40 (R u8 Z2050 8) 40),(R Z5681 u103 103),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2778,Z6404,Z2778,Z2778⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4241 u60 60) u124 124),Z7518,(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5322 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,(R Z5791 u103 103),Z2242,Z2242⟩,⟨Z2942,Z6630,Z2942,Z2942⟩⟩,⟨⟨Z991,(R Z4482 u103 103),Z7703,Z991⟩,⟨(R Z1628 u64 64),(R Z5408 u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2395 45),Z5874,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,Z6818,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3632,Z7056,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1203,(R Z5083 u84 84),Z1203,Z1203⟩,⟨Z1848,(R (R Z5578 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6192,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,Z3877,Z7309,Z505⟩,⟨Z1369,Z5224,Z1369,Z1369⟩,⟨Z2156,Z5712,Z2156,Z2156⟩,⟨Z2805,Z6449,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z806 80),(R Z4288 u84 84),Z7568,(R u80 Z806 80)⟩,⟨(R u93 Z1498 93),(R Z5342 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2297 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2996 u124 124),(R Z6713 u70 70),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z1007,Z4538,Z7754,Z1007⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z6002,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z6842,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,(R Z6903 u70 70),(R u65 Z30 65)⟩,⟨Z1116,Z4607,Z1116,Z1116⟩,⟨Z1756,(R (R Z5491 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z6060 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3729,Z7101,Z300⟩,⟨(R (R Z1250 u72 72) u84 84),Z5146,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u40 Z1937 40),Z5620,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2708 113),Z6260,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4150,Z7353,(R Z560 u76 76)⟩,⟨Z1403,Z5263,Z1403,Z1403⟩,⟨Z2185,Z5748,Z2185,Z2185⟩,⟨(R u40 Z2846 40),Z6496,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z894,Z4352,Z7637,Z894⟩,⟨(R u93 Z1534 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z5839,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3046 u124 124),Z6757,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R Z6953 u70 70),(R u65 Z65 65)⟩,⟨Z1158,(R (R Z4663 u60 60) u124 124),Z1158,Z1158⟩,⟨(R Z1812 u103 103),Z5526,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),Z6114,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3794,Z7143,(R u8 Z359 8)⟩,⟨Z1322,(R (R Z5175 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u40 Z2032 40),(R Z5655 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2757,Z6368,Z2757,Z2757⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4210,Z7502,(R (R u12 Z588 12) u16 16)⟩,⟨Z1424,Z5305,Z1424,Z1424⟩,⟨Z2230,Z5769,Z2230,Z2230⟩,⟨(R u128 Z2884 128),Z6556,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z960,Z4422,Z7673,Z960⟩,⟨(R u93 Z1581 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z5859,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3181 u64 64),Z6799,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R Z6994 u70 70),(R u65 Z117 65)⟩,⟨Z1187,(R (R Z4723 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u40 Z1829 40),(R Z5559 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2589 49),Z6154,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3848,Z7227,Z459⟩,⟨Z1348,(R Z5198 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z5692,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,Z6414,Z2782,Z2782⟩⟩,⟨⟨(R Z722 u70 70),Z4247,Z7533,(R Z722 u70 70)⟩,⟨(R u93 Z1486 93),(R Z5327 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2251 12),(R Z5795 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2965,Z6640,Z2965,Z2965⟩⟩,⟨⟨Z995,(R (R Z4503 u60 60) u124 124),Z7716,Z995⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5412 u60 60) u84 84) u124 124),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z5958,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z6823,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3639,Z7062,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1207 8),Z5097,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1858,(R (R Z5584 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2644,Z6206,Z2644,Z2644⟩⟩,⟨⟨(R Z509 u76 76),Z3881,Z7314,(R Z509 u76 76)⟩,⟨Z1376,Z5230,Z1376,Z1376⟩,⟨Z2164,(R (R Z5722 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2815,Z6454,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4303 u60 60) u84 84) u124 124),Z7574,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5347 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),(R Z5821 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,(R Z6718 u70 70),Z3011,Z3011⟩⟩,⟨⟨Z1042,Z4546,Z7778,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2500 49),Z6010,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z6863,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35974 ok35974)
