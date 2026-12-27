import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s38879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577798361) (lf 8559964871516177481748) (lf 57349)) (node (lf 6510092305) (lf 954870333050617872) (lf 1071957874974769208) (lf 6510092305)) (node (lf 12953575599) (lf 112162400469046) (lf 12953575599) (lf 12953575599)) (node (lf 12691792317210438565960) (lf 1130533261996294212) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 4899020805) (lf 3482023) (lf 1062930884510711828) (lf 4899020805)) (node (lf 15772016811) (lf 864785697394393132) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 8265060175009817395246) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321431) (lf 666607514862911496) (lf 15101321431) (lf 15101321431))) (node (node (lf 44531361898509) (lf 3408193) (lf 7305793448880598712356) (lf 44531361898509)) (node (lf 16308936883) (lf 138548129792016) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 138002668584987) (lf 130306155323589) (lf 130306155323589)) (node (lf 1892455) (lf 8781532959386884407304) (lf 1892455) (lf 1892455))) (node (node (lf 10268893331) (lf 3228003) (lf 8707836071577133973542) (lf 10268893331)) (node (lf 35737953558553) (lf 7084360455804573614104) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 1071938082556829716) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718443) (lf 828739301008605196) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1335431) (lf 1007731) (lf 6789149498030877360148) (lf 1335431)) (node (lf 125905692565637) (lf 900827138058944536) (lf 936856483223175236) (lf 125905692565637)) (node (lf 96718788228421268288241712) (lf 123158724870216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14564368585) (lf 1130522267685158992) (lf 14564368585) (lf 14564368585))) (node (node (lf 900803497552822404) (lf 3195157) (lf 8781478923887937257494) (lf 900803497552822404)) (node (lf 130303739076749) (lf 1135014320561684532) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 8265105214304626065460) (lf 57730333745161) (lf 57730333745161)) (node (lf 1013431976714764496) (lf 8559964864919107715080) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5436219409) (lf 3457353) (lf 7969930278730879074340) (lf 5436219409)) (node (lf 99517816152213) (lf 7822230214356251344912) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 1130522262853320712) (lf 7449665551) (lf 7449665551)) (node (lf 16040911047) (lf 9002947931467330224136) (lf 16040911047) (lf 16040911047))) (node (node (lf 1677910037) (lf 3391859) (lf 1062950674377408560) (lf 1677910037)) (node (lf 12953526425) (lf 8265006119719660945432) (lf 12953526425) (lf 12953526425)) (node (lf 8117540287063797563540) (lf 82471963025430) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 9076680866765797359628) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630814725) (lf 1139548160517701820) (lf 7305739396888977145876) (lf 4630814725)) (node (lf 1035927981531652258) (lf 12080144436) (lf 936857582734803014) (lf 1035927981531652258)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037))) (node (node (lf 9887652990688889487364) (lf 3457321) (lf 8560262110191096102934) (lf 9887652990688889487364)) (node (lf 91277957880799342247591950) (lf 1144021520621748288) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119310502109321) (lf 7822320312737077985344) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990885) (lf 738665114269679624) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3424597) (lf 1044925282094219300) (lf 12013723795)) (node (lf 31339772698647) (lf 7896125277042280857616) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750363153) (lf 1130511268005314572) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906726091) (lf 1062924287440945160) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410057) (lf 3391869) (lf 972891874627551280) (lf 3825410057)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151126) (lf 101158828245019) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549875) (lf 1062926486464200716) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2617368583) (lf 70927023841345) (lf 8707754996888236507156) (lf 2617368583)) (node (lf 7046832165) (lf 14227767363) (lf 972891877311971408) (lf 7046832165)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369941) (lf 7305541231908302716936) (lf 8389369941) (lf 8389369941))) (node (node (lf 25839664226315) (lf 3506485) (lf 882795691481890852) (lf 25839664226315)) (node (lf 3288719405) (lf 1135030264486920288) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 9371864833728054919240) (lf 1679437) (lf 1679437)) (node (lf 7047258181) (lf 1062924286098276360) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136316053) (lf 3359067) (lf 8560118003799113007142) (lf 117110136316053)) (node (lf 135802102669463) (lf 139648178307096) (lf 135802102669463) (lf 135802102669463)) (node (lf 102158438002440724053245970) (lf 1130517865209397262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 130307900154029) (lf 6125057699778824273932) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972878684850667668) (lf 684626312694005776) (lf 8560172056890246201400) (lf 972878684850667668)) (node (lf 8389107757) (lf 116559910174766) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 1130511270958104632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086116386390102) (lf 747675612059320334) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 548869) (lf 16443580601) (lf 6125057704176870785044) (lf 548869)) (node (lf 319523) (lf 1134996725959720976) (lf 8560181070686570725444) (lf 319523)) (node (lf 1564855) (lf 138550679928886) (lf 1564855) (lf 1564855)) (node (lf 12691792317210304249880) (lf 138001863671876) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 4899151881) (lf 3211529) (lf 7674584207470803320854) (lf 4899151881)) (node (lf 26941055082509) (lf 1008900885470511148) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745223) (lf 9371954891426951331886) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827031) (lf 7674512142180183867400) (lf 1827031) (lf 1827031))) (node (node (lf 3288473615) (lf 3178821) (lf 8781532974780047196196) (lf 3288473615)) (node (lf 8929043885775664726162) (lf 7084324422609508073488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 1130484879457419272) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047274535) (lf 7674737322161552801800) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282175639) (lf 3211625) (lf 8707908129171172032550) (lf 12282175639)) (node (lf 3825639449) (lf 7896017195049270280216) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 1130493676490096662) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718383) (lf 972854491231944716) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1597579) (lf 2056435) (lf 8560036929110215540756) (lf 1597579)) (node (lf 1026915284114751620) (lf 963877532842246168) (lf 9076770969544670511172) (lf 1026915284114751620)) (node (lf 12953567420) (lf 117661435084876) (lf 12953567420) (lf 12953567420)) (node (lf 123709622395033) (lf 1130534362313244752) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1006739467) (lf 3277079) (lf 8560172038198548529174) (lf 1006739467)) (node (lf 1062944631225090188) (lf 878307492667850806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147973) (lf 7527136373262611120182) (lf 128106595147973) (lf 128106595147973)) (node (lf 123709958062288) (lf 675614719486377992) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 114908697059465) (lf 3490125) (lf 9002947946860493013028) (lf 114908697059465)) (node (lf 101716973625493) (lf 7084369458605781860368) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407022094) (lf 1130537656016338952) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15503777959) (lf 8707836055084459556872) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677910025) (lf 3309941) (lf 891820483057057840) (lf 1677910025)) (node (lf 499739) (lf 7896107267041817853976) (lf 499739) (lf 499739)) (node (lf 9003002018649834291348) (lf 137999716188196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662547) (lf 8707754992490189996044) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221568645) (lf 69826975227967) (lf 8707691946493453205524) (lf 13221568645)) (node (lf 3288653861) (lf 13087719478) (lf 9076770970644182138950) (lf 3288653861)) (node (lf 97926681115943860034904130) (lf 7084360466799689891884) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827027) (lf 138004279591016) (lf 1827027) (lf 1827027))) (node (node (lf 95117487743115) (lf 3457325) (lf 747687701318516772) (lf 95117487743115)) (node (lf 96218744414351) (lf 1008916278633300040) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 7896125303430559924288) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990887) (lf 7305658325498614562824) (lf 1990887) (lf 1990887))) (node (node (lf 46732801122323) (lf 3359063) (lf 1107975676877520932) (lf 46732801122323)) (node (lf 93694038668630720082395158) (lf 9372080975723843518480) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912724066449) (lf 1130531059214909452) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941613) (lf 6124958620587021942796) (lf 1941613) (lf 1941613))) (node (node (lf 84122774184073) (lf 3506557) (lf 1062968266563715120) (lf 84122774184073)) (node (lf 1564843) (lf 109962706092076) (lf 1564843) (lf 1564843)) (node (lf 119311441748119) (lf 138001863180336) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 738668407435853838) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4765048839) (lf 1729453183732547648) (lf 7969930269934786052116) (lf 4765048839)) (node (lf 3825606665) (lf 14362894422) (lf 9076861048134287851600) (lf 3825606665)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980386013) (lf 8707493781512778776584) (lf 16980386013) (lf 16980386013))) (node (node (lf 9731956875) (lf 3424567) (lf 1044925280483147812) (lf 9731956875)) (node (lf 3288719377) (lf 83572547584016) (lf 3288719377) (lf 3288719377)) (node (lf 59928820162573) (lf 9298167929425630068808) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852564517) (lf 7305739390291907379208) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230218758660702340) (lf 3490139) (lf 8560172046994641551398) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 7527046284777389129752) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 1130538755930636302) (lf 16309215443) (lf 16309215443)) (node (lf 16980484301) (lf 7674584201973245181964) (lf 16980484301) (lf 16980484301))) (node (node (lf 221203) (lf 13087408144) (lf 8560181064089500958776) (lf 221203)) (node (lf 12685058221) (lf 139649654702126) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061472918) (lf 1130522266074546232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 78073915899918) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135256306679992) (lf 7305649324896429572116) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 10939990040) (lf 9076689904751377694788) (lf 1368227)) (node (lf 2089151) (lf 116561118134336) (lf 2089151) (lf 2089151)) (node (lf 119311441764505) (lf 1130522267014070342) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 110511187370119) (lf 3457291) (lf 747680004737122326) (lf 110511187370119)) (node (lf 90671650296583557193433100) (lf 878307492130979886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874309) (lf 8265006135112823734324) (lf 57729796874309) (lf 57729796874309)) (node (lf 6510321745) (lf 9002677715489687502856) (lf 6510321745) (lf 6510321745))) (node (node (lf 26939175837705) (lf 3293509) (lf 7674737337554715590692) (lf 26939175837705)) (node (lf 64325255864341) (lf 6715398548333900709904) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 1130504670667014152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798663) (lf 8781541966586139164680) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782161559) (lf 3539307) (lf 9076861025044543668262) (lf 118209782161559)) (node (lf 101717107974297) (lf 7084369463003828371480) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510599237781) (lf 1130511268676403222) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040927441) (lf 1107962482066325516) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1089541) (lf 68727329366077) (lf 891794094777827348) (lf 1089541)) (node (lf 3691372583) (lf 1144021517937393688) (lf 1044942874280263748) (lf 3691372583)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 761931) (lf 138002668978256) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3277089) (lf 8707754997987748134934) (lf 11476770955)) (node (lf 1433647) (lf 900825489529700416) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 7896125297933001785398) (lf 114912455614601) (lf 114912455614601)) (node (lf 827427) (lf 7231862342004387381256) (lf 827427) (lf 827427))) (node (node (lf 936828446616682632) (lf 3440975) (lf 8707836070477622345764) (lf 936828446616682632)) (node (lf 134702322458773) (lf 7896071233846752313360) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 1130484879725854732) (lf 6510223437) (lf 6510223437)) (node (lf 15638257865) (lf 972852294893371400) (lf 15638257865) (lf 15638257865))) (node (node (lf 48929945346057) (lf 3252619) (lf 1062957271447273520) (lf 48929945346057)) (node (lf 516123) (lf 9298077831044803428376) (lf 516123) (lf 516123)) (node (lf 65426915254295) (lf 1130511269750145062) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 9076734909961325903884) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 115457138711704186097745982) (lf 7969876226739257507860) (lf 11074183301)) (node (lf 3825606695) (lf 13087801408) (lf 1044943973791891526) (lf 3825606695)) (node (lf 97926681115943859833552900) (lf 7084369473998944649260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2056403) (lf 138005084897396) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 3408175) (lf 7674593222366639472676) (lf 112711552868493)) (node (lf 131403384938639) (lf 1135019269370642508) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 7896161332227578953792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925315) (lf 9002758780282980319240) (lf 1925315) (lf 1925315))) (node (node (lf 10182981044251920580612) (lf 3490135) (lf 972868784883105830) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 100065759117336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206729) (lf 738668406630473742) (lf 15101206729) (lf 15101206729)) (node (lf 59930162339885) (lf 7969633027961332547596) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 119307280507017) (lf 3441023) (lf 1108013059601662000) (lf 119307280507017)) (node (lf 2056363) (lf 123156845821996) (lf 2056363) (lf 2056363)) (node (lf 119311441649815) (lf 138002668585008) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 7674584203072756809742) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 9076734914359372414996) (lf 13355786375)) (node (lf 10920724719606016802824) (lf 15033983072) (lf 1044953869396541528) (lf 10920724719606016802824)) (node (lf 963880284776317062) (lf 9371765740242601426990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1135030266232471756) (lf 639585917098639368) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 11745239183) (lf 3277113) (lf 1107975676205858852) (lf 11745239183)) (node (lf 35737416605713) (lf 98965710602256) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344237589254090412032012) (lf 9298113888429124780108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241445) (lf 8707691939896383438856) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832447000599) (lf 3408225) (lf 8560181054193896308774) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7379481339386699038744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1130511268542185492) (lf 1744981) (lf 1744981)) (node (lf 139104127590573) (lf 738667313292935180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12751913102) (lf 810737552788455440) (lf 8560226100085774745656) (lf 12751913102)) (node (lf 1564735) (lf 112162266251316) (lf 1564735) (lf 1564735)) (node (lf 48934106603545) (lf 1130537659237564472) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783927) (lf 8781623034677966864398) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1335429) (lf 134155989614776) (lf 8781388850795878055956) (lf 1335429)) (node (lf 3557138469) (lf 878300893584719896) (lf 8707800059272789360708) (lf 3557138469)) (node (lf 4362543153) (lf 139650862661696) (lf 4362543153) (lf 4362543153)) (node (lf 14564384969) (lf 1130537660177088582) (lf 14564384969) (lf 14564384969))) (node (node (lf 110511187435657) (lf 3260685) (lf 7231952421693516349462) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 819754099167117364) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259970569) (lf 8265042163909842763828) (lf 57729259970569) (lf 57729259970569)) (node (lf 8657838161) (lf 7231799291609604079624) (lf 8657838161) (lf 8657838161))) (node (node (lf 44533509398541) (lf 3227975) (lf 8781541981979301953572) (lf 44533509398541)) (node (lf 93091568025198314593337364) (lf 7822203192758487072784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449747527) (lf 1130512367248523272) (lf 7449747527) (lf 7449747527)) (node (lf 16577798375) (lf 7969930263337716285448) (lf 16577798375) (lf 16577798375))) (node (node (lf 14429642887) (lf 3309933) (lf 891813885987192880) (lf 14429642887)) (node (lf 12416639129) (lf 7379562404179991855128) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206597) (lf 1130534358420930582) (lf 134705007206597) (lf 134705007206597)) (node (lf 130857723298000) (lf 7305793435686459179020) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 1409392645) (lf 139104664527037) (lf 1071938082557001748) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 11678277678) (lf 8707800060372300988486) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 680011) (lf 1130538760896692312) (lf 680011) (lf 680011))) (node (node (lf 1155085) (lf 3227943) (lf 891795198181949462) (lf 1155085)) (node (lf 61026049810471) (lf 954870336271843392) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013061) (lf 9371909859828724056118) (lf 119311039013061) (lf 119311039013061)) (node (lf 942187) (lf 8560027915313891016712) (lf 942187) (lf 942187))) (node (node (lf 1204243) (lf 3244369) (lf 8707908128071660404772) (lf 1204243)) (node (lf 9002839869819446395028) (lf 7822320286348798918672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223377) (lf 137998104920076) (lf 6510223377) (lf 6510223377)) (node (lf 1908937) (lf 1044909888931430408) (lf 1908937) (lf 1908937))) (node (node (lf 5972893717) (lf 3449251) (lf 972886377069330480) (lf 5972893717)) (node (lf 352283) (lf 8265105198911463276568) (lf 352283) (lf 352283)) (node (lf 52232641372183) (lf 1130531060959739942) (lf 52232641372183) (lf 52232641372183)) (node (lf 64328208916533) (lf 8707908114877520871436) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1105927) (lf 1148555360443547838) (lf 9076680871163843870740) (lf 1105927)) (node (lf 7046897703) (lf 13691543628) (lf 1098987169320435782) (lf 7046897703)) (node (lf 117111747289221) (lf 7896107278036934131756) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321749) (lf 6124949611188743929864) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828891648401546) (lf 3522863) (lf 8781397866791225835556) (lf 918828891648401546)) (node (lf 1071952929991475342) (lf 1008923975214694486) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5167996939) (lf 9371909865326282195008) (lf 5167996939) (lf 5167996939)) (node (lf 8929278100447367282850) (lf 891787497708060680) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516071190675) (lf 3227993) (lf 91268055433254) (lf 99516071190675)) (node (lf 105015777091751) (lf 116558433779736) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229187940496) (lf 137998239137806) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980484331) (lf 6789068428839538032652) (lf 16980484331) (lf 16980484331))) (node (node (lf 119309428007061) (lf 3178881) (lf 130850474541104) (lf 119309428007061)) (node (lf 4362575917) (lf 100067235512366) (lf 4362575917) (lf 4362575917)) (node (lf 135804116164759) (lf 138004682096688) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298262528114529304756) (lf 9002749776382260445198) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208417415) (lf 3293443) (lf 972858891963138068) (lf 11208417415)) (node (lf 11745468587) (lf 17046986878) (lf 9076870070726705397868) (lf 11745468587)) (node (lf 1646665) (lf 7822320302841473335342) (lf 1646665) (lf 1646665)) (node (lf 8523620447) (lf 7969633025762309292040) (lf 8523620447) (lf 8523620447))) (node (node (lf 1187857) (lf 3506491) (lf 7674674287159932289060) (lf 1187857)) (node (lf 3691405331) (lf 112159850332176) (lf 3691405331) (lf 3691405331)) (node (lf 114912724082885) (lf 9371954907919625748556) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 10256777027746147745798) (lf 3514795) (lf 8560226090190170095654) (lf 10256777027746147745798)) (node (lf 35737953558581) (lf 8264925054926368129048) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 972858889278283796) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735147) (lf 7305658327697637818380) (lf 8523735147) (lf 8523735147))) (node (node (lf 122058542596238) (lf 900809545336029200) (lf 8781623057767711047736) (lf 122058542596238)) (node (lf 4228309039) (lf 138550545711156) (lf 4228309039) (lf 4228309039)) (node (lf 53332287332425) (lf 1130517868833275972) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372058511608756486326) (lf 7231799298206673846292) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 90117) (lf 16577798329) (lf 8781325800401094754324) (lf 90117)) (node (lf 158333969563664) (lf 963849490866135056) (lf 1098979472739041336) (lf 158333969563664)) (node (lf 1581247) (lf 116560447045686) (lf 1581247) (lf 1581247)) (node (lf 12691792317210438565912) (lf 1130534361507938372) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 1677860873) (lf 3514795) (lf 738672805482364950) (lf 1677860873)) (node (lf 8633859947400709554314) (lf 918841537910636588) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 8265096203806836424750) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114603743) (lf 6789068426640514777096) (lf 17114603743) (lf 17114603743))) (node (node (lf 1140973577) (lf 3506497) (lf 7674728330355460833316) (lf 1140973577)) (node (lf 12282388627) (lf 139647641436176) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 138005084799003) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944167) (lf 9002893888271801679880) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615582834835) (lf 3309923) (lf 8781623047872106397734) (lf 100615582834835)) (node (lf 3825655833) (lf 7379508360984463310872) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 1130534358286712852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 882782497342357516) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597575) (lf 1007723) (lf 7305658332095684329492) (lf 1597575)) (node (lf 125906229436549) (lf 918841536568459288) (lf 8560262135479863541828) (lf 125906229436549)) (node (lf 106115624304824) (lf 138551887888456) (lf 106115624304824) (lf 106115624304824)) (node (lf 119311307448473) (lf 1044949469739221019) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 900803498022609030) (lf 3277077) (lf 828744803398647830) (lf 900803498022609030)) (node (lf 130304812884109) (lf 1144013272338382900) (lf 130304812884109) (lf 130304812884109)) (node (lf 99135164195684672269221896) (lf 9298167918430513791028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1013431976714764496) (lf 8707538817509052563464) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 82209907429028706310520840) (lf 3375437) (lf 8560226089090658467876) (lf 82209907429028706310520840)) (node (lf 134702322573477) (lf 8264952072126085890064) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407054918) (lf 1130531058946473992) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040911015) (lf 9076734907762302648328) (lf 16040911015) (lf 16040911015))) (node (node (lf 13745439023113) (lf 3178869) (lf 1098979471933243440) (lf 13745439023113)) (node (lf 864792845495992472) (lf 9371810764144247308312) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9003002018649834406036) (lf 137999715532836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 882782501369053196) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9463472261) (lf 9335178535360133824700) (lf 7674674278363839266836) (lf 9463472261)) (node (lf 1035923583015338118) (lf 13087703092) (lf 8560262136579375169606) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 139654889193596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643))) (node (node (lf 9887797105876965343236) (lf 3375405) (lf 972859991474765846) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 918844288233209928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 7896107289032050409536) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876163) (lf 747672308155727880) (lf 1876163) (lf 1876163))) (node (node (lf 14161207443) (lf 3473749) (lf 9076861023945032040484) (lf 14161207443)) (node (lf 65424767508519) (lf 9298077826646756917264) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396644407632368042000) (lf 1130512367516958732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040943819) (lf 1071931486695702536) (lf 16040943819) (lf 16040943819))) (node (node (lf 5972893705) (lf 3416479) (lf 1044949469739221040) (lf 5972893705)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 103367511405016791359471638) (lf 138001057775664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443662549) (lf 6051198666989325418510) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764852231) (lf 70927023611969) (lf 9002902902068126203924) (lf 4764852231)) (node (lf 3825508361) (lf 14228676692) (lf 8707908152260916215888) (lf 3825508361)) (node (lf 8412670172895966150788) (lf 8265105209906579554348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369933) (lf 7674476113383164837896) (lf 8389369933) (lf 8389369933))) (node (node (lf 3154255887) (lf 3522869) (lf 891802890870849572) (lf 3154255887)) (node (lf 35737416622125) (lf 1144037463741677664) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710789) (lf 7896161336625625464904) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852630117) (lf 1098953083654111240) (lf 7852630117) (lf 7852630117))) (node (node (lf 810731505810817156) (lf 3391835) (lf 828753599491670054) (lf 810731505810817156)) (node (lf 100617327796375) (lf 6420241640352802766872) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 1130531059349127182) (lf 14430150867) (lf 14430150867)) (node (lf 16980484325) (lf 738667307924226060) (lf 16980484325) (lf 16980484325))) (node (node (lf 7969822186296669536392) (lf 878285499884830736) (lf 882806690624864312) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 117659421818926) (lf 12953559221) (lf 12953559221)) (node (lf 8191327264458147414166) (lf 891813885987192859) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390070) (lf 891790796242944014) (lf 13798732086116386390070) (lf 13798732086116386390070))))) (node (node (node (node (lf 155655) (lf 16443449529) (lf 738671705970737172) (lf 155655)) (node (lf 352291) (lf 1135014318145765392) (lf 8707755023276515573828) (lf 352291)) (node (lf 17114325175) (lf 139650191573046) (lf 17114325175) (lf 17114325175)) (node (lf 123709622509781) (lf 1130517868967493702) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 79791760533807327459983364) (lf 3260681) (lf 7969732112650693017622) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 1135014320024813612) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964745) (lf 7084369478396991160372) (lf 48933166964745) (lf 48933166964745)) (node (lf 2089183) (lf 7969660047360073564168) (lf 2089183) (lf 2089183))) (node (node (lf 5435957263) (lf 3195205) (lf 9002893903664964468772) (lf 5435957263)) (node (lf 1482805) (lf 7379472327789397770256) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 1130485978969063432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986864231) (lf 7969885227341442498568) (lf 7986864231) (lf 7986864231))) (node (node (lf 14429659287) (lf 3228009) (lf 9003056034351061729318) (lf 14429659287)) (node (lf 4362543129) (lf 8264952076524132401176) (lf 4362543129) (lf 4362543129)) (node (lf 119311307530389) (lf 1130494776001740822) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144045712696983726) (lf 1044912086343614476) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1335443) (lf 2056427) (lf 9002758786880050085908) (lf 1335443)) (node (lf 1026919682161262724) (lf 1008895936929988632) (lf 972885280242204740) (lf 1026919682161262724)) (node (lf 12953567416) (lf 123158993305676) (lf 12953567416) (lf 12953567416)) (node (lf 15101272217) (lf 1130537660848177232) (lf 15101272217) (lf 15101272217))) (node (node (lf 2885787659) (lf 3326231) (lf 882787998927192086) (lf 2885787659)) (node (lf 1062952877763674252) (lf 1008906383028650038) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 110514274869385) (lf 7822284278442500816950) (lf 110514274869385) (lf 110514274869385)) (node (lf 123709823844560) (lf 6125057697579801018376) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 114908697043081) (lf 3539277) (lf 9076734923155465437220) (lf 114908697043081)) (node (lf 134702591025317) (lf 7379562399781945344016) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879004368910) (lf 1130538755527983112) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1908841) (lf 8781623031379431981064) (lf 1908841) (lf 1908841))) (node (node (lf 3825410071) (lf 3162487) (lf 936856480001851440) (lf 3825410071)) (node (lf 1007677) (lf 9371846792941266337816) (lf 1007677) (lf 1007677)) (node (lf 1761367) (lf 91262686642203) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 9002902897670079692812) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10000375941) (lf 115457138711704186634747998) (lf 828743703887020052) (lf 10000375941)) (node (lf 3825524773) (lf 12885426211) (lf 972886379753832518) (lf 3825524773)) (node (lf 97926090784102505085681668) (lf 8264952087519248678956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827019) (lf 1130534364192292972) (lf 1827019) (lf 1827019))) (node (node (lf 112709673787531) (lf 3506477) (lf 6789149506826970382372) (lf 112709673787531)) (node (lf 131403384971431) (lf 1135017068199903304) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 8265060184905422045248) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892547) (lf 7969741112153366380552) (lf 1892547) (lf 1892547))) (node (node (lf 46732801155093) (lf 3408215) (lf 828753594659766310) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 94568200896536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206733) (lf 1130533258238197772) (lf 15101206733) (lf 15101206733)) (node (lf 68726792478797) (lf 639588116121894924) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 101715094462613) (lf 3359103) (lf 1071975465952673840) (lf 101715094462613)) (node (lf 2056383) (lf 112161729380396) (lf 2056383) (lf 2056383)) (node (lf 122610110881991) (lf 108856349163547) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549845) (lf 6789140487533087719438) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 8560226080294565445652) (lf 9597689991)) (node (lf 7046897713) (lf 15033172003) (lf 8707908156658962727000) (lf 7046897713)) (node (lf 127008023060679) (lf 7084369475098456277038) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832804045) (lf 9002641686692668473352) (lf 14832804045) (lf 14832804045))) (node (node (lf 96216999387275) (lf 3473719) (lf 1062939679261065252) (lf 96216999387275)) (node (lf 35737416622097) (lf 7822104113566684741648) (lf 35737416622097) (lf 35737416622097)) (node (lf 59929625468997) (lf 9371954905720602493000) (lf 59929625468997) (lf 59929625468997)) (node (lf 6778560549) (lf 7674674271766769500168) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087049461892) (lf 3539291) (lf 8707745999584586399782) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 7822194189957278826520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 81367081902100) (lf 14430134419) (lf 14430134419)) (node (lf 16980484269) (lf 7969732107153134878732) (lf 16980484269) (lf 16980484269))) (node (node (lf 221195) (lf 774708755769425936) (lf 9076689898154307928120) (lf 221195)) (node (lf 16980091061) (lf 100067638165556) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 1130531062167699512) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 828740405352136718) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 135256306548920) (lf 7674584206371291693076) (lf 1106053)) (node (lf 1400995) (lf 10201096216) (lf 891820486949388356) (lf 1400995)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 123709622509769) (lf 1130531063107223622) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 84122371432581) (lf 3178765) (lf 828744798566744086) (lf 84122371432581)) (node (lf 90673421238059478307651620) (lf 954870335063883822) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120437257) (lf 9298023803242437673012) (lf 44535120437257) (lf 44535120437257)) (node (lf 8657838173) (lf 9076464691784659927048) (lf 8657838173) (lf 8657838173))) (node (node (lf 44531361882121) (lf 3342661) (lf 7969885242734605287460) (lf 44531361882121)) (node (lf 64324987297813) (lf 7084333429808762830864) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 882780298318929928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798631) (lf 9002902895471056437256) (lf 7986798631) (lf 7986798631))) (node (node (lf 12282159251) (lf 3195245) (lf 1071947979370119206) (lf 12282159251)) (node (lf 12416639157) (lf 7379517368183718068248) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 1130517865746268182) (lf 134704738771141) (lf 134704738771141)) (node (lf 15906709713) (lf 76974404272140) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 872488965) (lf 114852675792889672658288700) (lf 936830091722620948) (lf 872488965)) (node (lf 3154436103) (lf 11544059948) (lf 9076861041537218084932) (lf 3154436103)) (node (lf 581699) (lf 123159530176596) (lf 581699) (lf 581699)) (node (lf 761883) (lf 1130531064315183192) (lf 761883) (lf 761883))) (node (node (lf 11476787339) (lf 3326245) (lf 8781541974282720559126) (lf 11476787339)) (node (lf 26941189316623) (lf 900827140743299136) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906183) (lf 8265060179407863906358) (lf 128107668906183) (lf 128107668906183)) (node (lf 876647) (lf 7305649318299359805448) (lf 876647) (lf 876647))) (node (node (lf 114358941237388) (lf 3457359) (lf 8781623046772594769956) (lf 114358941237388)) (node (lf 6936804533563976614036) (lf 8265006115321614434320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448785) (lf 675616911731638284) (lf 5436448785) (lf 5436448785)) (node (lf 15638257865) (lf 8707908112678497615880) (lf 15638257865) (lf 15638257865))) (node (node (lf 48932092846103) (lf 3277175) (lf 1098986069003108400) (lf 48932092846103)) (node (lf 417835) (lf 9371864807339775852568) (lf 417835) (lf 417835)) (node (lf 65426781003847) (lf 1130512369261789222) (lf 65426781003847) (lf 65426781003847)) (node (lf 64329148440629) (lf 8560262104693537964044) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 8560172037099036901396) (lf 13221666949)) (node (lf 3288653833) (lf 13423108168) (lf 9076861042636729712710) (lf 3288653833)) (node (lf 117111747322053) (lf 8264961094718503436332) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056395) (lf 5239505895649074839560) (lf 2056395) (lf 2056395))) (node (node (lf 112711552835717) (lf 3440943) (lf 7969741127546529169444) (lf 112711552835717)) (node (lf 131404458745999) (lf 963886881576763476) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262142083443769480) (lf 8265096213702441074752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925283) (lf 747672313524437000) (lf 1925283) (lf 1925283))) (node (node (lf 10182981059645284720658) (lf 3539287) (lf 1044926379994775590) (lf 10182981059645284720658)) (node (lf 93696104730988573316399126) (lf 105563317338136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085524113) (lf 738668412469018638) (lf 123709085524113) (lf 123709085524113)) (node (lf 68726792233005) (lf 8559928838321111941132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007063) (lf 3473791) (lf 127551939608624) (lf 119309428007063)) (node (lf 1126004373065187498) (lf 138550008840236) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 135804250415255) (lf 138003205521456) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443416757) (lf 7969732108252646506510) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10134610055) (lf 3227907) (lf 8560262109091584475156) (lf 10134610055)) (node (lf 1400875) (lf 16912769148) (lf 9076861052532334362712) (lf 1400875)) (node (lf 1035937878814244998) (lf 7822284274044454305838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1826911) (lf 7231763262812585050120) (lf 1826911) (lf 1826911))) (node (node (lf 11745222795) (lf 3359035) (lf 90168543805476) (lf 11745222795)) (node (lf 4362477585) (lf 100065222246416) (lf 4362477585) (lf 4362477585)) (node (lf 100344827885064449117683724) (lf 9371900864724097204300) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443613413) (lf 8781478916191355863048) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832446984211) (lf 3440993) (lf 9076689888258703278118) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 7527055291976643887128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158341) (lf 1130512368053829652) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127393965) (lf 747674507178983436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14899396750) (lf 819744752043212816) (lf 9076734934150581715000) (lf 14899396750)) (node (lf 4362592311) (lf 116560312827956) (lf 4362592311) (lf 4362592311)) (node (lf 53332287348809) (lf 138001058365496) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 9076861011850404134926) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1597573) (lf 2056315) (lf 9002749779680795328532) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 878301993096364056) (lf 8781587035567761784900) (lf 88255274414894044026257412)) (node (lf 70922862534705) (lf 112163608428616) (lf 70922862534705) (lf 70922862534705)) (node (lf 14564384921) (lf 1130538759688732742) (lf 14564384921) (lf 14564384921))) (node (node (lf 684626317392527492) (lf 3162383) (lf 7305739397988488773654) (lf 684626317392527492)) (node (lf 130303739125901) (lf 864790095440904244) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333810761) (lf 9371846808334429126708) (lf 57730333810761) (lf 57730333810761)) (node (lf 106390194929471084095537232) (lf 7305586267904576503816) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 3288473609) (lf 3260743) (lf 9002902910864219226148) (lf 3288473609)) (node (lf 93091568007182266614972436) (lf 8264925050528321617936) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5436399631) (lf 936823494652682248) (lf 5436399631) (lf 5436399631)) (node (lf 15638257863) (lf 8560226073697495678984) (lf 15638257863) (lf 15638257863))) (node (node (lf 14429905047) (lf 3342701) (lf 936849882931986480) (lf 14429905047)) (node (lf 106115288703129) (lf 7527136356769936703512) (lf 106115288703129) (lf 106115288703129)) (node (lf 121510330671253) (lf 1130537656955863062) (lf 121510330671253) (lf 121510330671253)) (node (lf 15973843152) (lf 7674728317161321299980) (lf 15973843152) (lf 15973843152)))) (node (node (node (lf 2483134469) (lf 1139548161054703836) (lf 1107966880112836628) (lf 2483134469)) (node (lf 100617059360903) (lf 11677491246) (lf 8781587036667273412678) (lf 100617059360903)) (node (lf 1630403) (lf 138552827412566) (lf 1630403) (lf 1630403)) (node (lf 679963) (lf 118755846455323) (lf 679963) (lf 679963))) (node (node (lf 42334217674763) (lf 3260711) (lf 8560226081394077073430) (lf 42334217674763)) (node (lf 61026049777679) (lf 963877535526600768) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 9298167919530025418806) (lf 128107132035269) (lf 128107132035269)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1543675923) (lf 3293523) (lf 8781695104366632828964) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7896107262643771342864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395977) (lf 828739301008433164) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976939) (lf 8781713103371979554824) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759285257) (lf 3187075) (lf 1044943972181000240) (lf 31337759285257)) (node (lf 1007659) (lf 9298122867041077215256) (lf 1007659) (lf 1007659)) (node (lf 65426780905495) (lf 1130533259983028262) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798484) (lf 9003056020057410568204) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1543577607) (lf 1148555359906676926) (lf 7674737328758622568468) (lf 1543577607)) (node (lf 7046750217) (lf 13690830915) (lf 8560262142076933308496) (lf 7046750217)) (node (lf 8412670172896167502018) (lf 8265042159511796252716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321741) (lf 630578717843881992) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828891447050372) (lf 3375413) (lf 9002758795676143108132) (lf 918828891447050372)) (node (lf 1071961176664260750) (lf 1008923977362178134) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15772262603) (lf 9371954901322555981888) (lf 15772262603) (lf 15772262603)) (node (lf 1876069) (lf 936823494652854280) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 3277145) (lf 7231952430489609371686) (lf 117108257235091)) (node (lf 105015777091735) (lf 117657945423896) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 1130504671069667342) (lf 1728595) (lf 1728595)) (node (lf 15906726093) (lf 7674512144379207122956) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007049) (lf 3211649) (lf 7305793459875714990136) (lf 119309428007049)) (node (lf 8389140541) (lf 105564793733166) (lf 8389140541) (lf 8389140541)) (node (lf 135804653068487) (lf 138005084799024) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 9076536752677232869390) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 8707908119275567382548) (lf 13355901063)) (node (lf 11611234443) (lf 17046683715) (lf 9076897092324469669996) (lf 11611234443)) (node (lf 44535120453701) (lf 8265042160611307880494) (lf 44535120453701) (lf 44535120453701)) (node (lf 778327) (lf 5534689829625983565832) (lf 778327) (lf 778327))) (node (node (lf 9346855575561) (lf 3522875) (lf 7969822192339821985828) (lf 9346855575561)) (node (lf 7717969971) (lf 116557896908816) (lf 7717969971) (lf 7717969971)) (node (lf 130305886871749) (lf 9298167937122211463254) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547813) (lf 7969876220142187741192) (lf 16443547813) (lf 16443547813))) (node (node (lf 10256777044238889312274) (lf 3539297) (lf 9076734924254977064998) (lf 10256777044238889312274)) (node (lf 3825655861) (lf 9297942723055982067736) (lf 3825655861) (lf 3825655861)) (node (lf 64327403610133) (lf 1130522263658627092) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438324271) (lf 8560036924712169029644) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 4362280977) (lf 900827137522073616) (lf 972878683172438072) (lf 4362280977)) (node (lf 8523341879) (lf 139650057355316) (lf 8523341879) (lf 8523341879)) (node (lf 53332287332377) (lf 972885277557686299) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577896681) (lf 7305586274501646270484) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 155653) (lf 16577667257) (lf 9076473705580984451092) (lf 155653)) (node (lf 158336117047312) (lf 963877532305375248) (lf 7674737355146901635140) (lf 158336117047312)) (node (lf 17114341567) (lf 117659958689846) (lf 17114341567) (lf 17114341567)) (node (lf 12691760790363645214744) (lf 1130537660042870852) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 40133852274697) (lf 3547567) (lf 7231862349700968775702) (lf 40133852274697)) (node (lf 1417261) (lf 954870334929666092) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 8265105211006091182126) (lf 57729796874311) (lf 57729796874311)) (node (lf 1843423) (lf 7231790284410349322248) (lf 1843423) (lf 1843423))) (node (node (lf 26939175854089) (lf 3522881) (lf 7969876235535350530084) (lf 26939175854089)) (node (lf 16308953267) (lf 6420241635954756255760) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301325) (lf 1130480481410842632) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986815079) (lf 9076680864566774104072) (lf 7986815079) (lf 7986815079))) (node (node (lf 118207768879251) (lf 3342691) (lf 9002983976757023670310) (lf 118207768879251)) (node (lf 4362543157) (lf 7527082313574408159256) (lf 4362543157) (lf 4362543157)) (node (lf 102762089264516544363790356) (lf 1130537656821645332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 891789696731316236) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1204363) (lf 2072827) (lf 7674593213570546450452) (lf 1204363)) (node (lf 810742502000967812) (lf 954852741401444376) (lf 8707836088069808390212) (lf 810742502000967812)) (node (lf 106115624304824) (lf 139651399532616) (lf 106115624304824) (lf 106115624304824)) (node (lf 14564368537) (lf 1130531063778312272) (lf 14564368537) (lf 14564368537))) (node (node (lf 900803498022609028) (lf 3162391) (lf 7305793441184017317910) (lf 900803498022609028)) (node (lf 846771849111306380) (lf 1144021519816441908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614661) (lf 9371954894725486215220) (lf 114912455614661) (lf 114912455614661)) (node (lf 123709958095064) (lf 8781325793804024987656) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 79724190736521) (lf 3391821) (lf 8707800041680603316260) (lf 79724190736521)) (node (lf 103916265447589) (lf 9297969740255699828752) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322848423588385046542) (lf 1130533257969762312) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577781959) (lf 936823497874341896) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 3195253) (lf 1107986671322202160) (lf 31337759301653)) (node (lf 499763) (lf 7527172385566955733016) (lf 499763) (lf 499763)) (node (lf 9002984002601856041108) (lf 891802890870751259) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111830139851395719213236274) (lf 7969885229540465754124) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10000343173) (lf 70927023792239) (lf 7969822183543728963604) (lf 10000343173)) (node (lf 1035927981061849222) (lf 12215148598) (lf 8707836089169320017990) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 7084333445201925619756) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810635) (lf 1130537662458789992) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017446539126980612) (lf 3391789) (lf 9076843001849941131286) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 954873085252239432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668971721) (lf 8265042170506912530496) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876131) (lf 6789149491433807593480) (lf 1876131) (lf 1876131))) (node (node (lf 945853788350218387) (lf 3490133) (lf 9076870031144286797860) (lf 945853788350218387)) (node (lf 65424767508503) (lf 9371864802941729341456) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 1130517865075179532) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943787) (lf 1098953084459974664) (lf 16040943787) (lf 16040943787))) (node (node (lf 5973155865) (lf 3441021) (lf 114357799878704) (lf 5973155865)) (node (lf 2056381) (lf 100067101294636) (lf 2056381) (lf 2056381)) (node (lf 103367511432038939215052822) (lf 107756703318043) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662517) (lf 6051207674188580175886) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617434119) (lf 70926889394241) (lf 9076689878363098628116) (lf 2617434119)) (node (lf 7046897701) (lf 14362632278) (lf 9076843033735778336848) (lf 7046897701)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 15101305045) (lf 7969624018563054534664) (lf 15101305045) (lf 15101305045))) (node (node (lf 3154239495) (lf 3359031) (lf 936838887815643172) (lf 3154239495)) (node (lf 26941189365777) (lf 1144052852273938467) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162629) (lf 9298113886230101524552) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693637) (lf 74775381016584) (lf 7315693637) (lf 7315693637))) (node (node (lf 954846693886673028) (lf 3440987) (lf 7305793449980110340134) (lf 954846693886673028)) (node (lf 135801968418967) (lf 6715389545532692463640) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 1130533258372415502) (lf 16309199059) (lf 16309199059)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941))) (node (node (lf 972878684850667656) (lf 10939924496) (lf 7674737348549831868472) (lf 972878684850667656)) (node (lf 12953559213) (lf 123156980039726) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061571222) (lf 1130512370469748792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 936826793187737614) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 548871) (lf 15638143161) (lf 6789140490831622602772) (lf 548871)) (node (lf 417827) (lf 1144003925214478352) (lf 8781541999571487998020) (lf 417827)) (node (lf 1564847) (lf 109964048269376) (lf 1564847) (lf 1564847)) (node (lf 119311441764553) (lf 972886377069330459) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 84122371432583) (lf 3293449) (lf 8560027923010472411158) (lf 84122371432583)) (node (lf 59926672416781) (lf 1144008874291871788) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 8264961099116549947444) (lf 57729259986953) (lf 57729259986953)) (node (lf 1843297) (lf 8559955857719852957704) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398543) (lf 3227973) (lf 9076680879959936892964) (lf 44533509398543)) (node (lf 31339638579221) (lf 8264916043329066860560) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117504253868195217548) (lf 1130494775062216712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834823) (lf 3260777) (lf 9076843010646034153510) (lf 100615582834823)) (node (lf 11511056563710617616408) (lf 9297969744653746339864) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134704470319301) (lf 137998776008726) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040960233) (lf 1062926485121531916) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1597587) (lf 2072701) (lf 828743699055116308) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1008913529116033048) (lf 8707908145663846449220) (lf 8412526040113556504708)) (node (lf 12953551032) (lf 138552156323916) (lf 12953551032) (lf 12953551032)) (node (lf 14564270233) (lf 1130538760359821392) (lf 14564270233) (lf 14564270233))) (node (node (lf 80396297311661228071944203) (lf 3211553) (lf 7674737329858134196246) (lf 80396297311661228071944203)) (node (lf 8707709974640019669132) (lf 1135014320695902262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013063) (lf 8265006136212335362102) (lf 119311039013063) (lf 119311039013063)) (node (lf 942181) (lf 738665108900970504) (lf 942181) (lf 942181))) (node (node (lf 79724123619464) (lf 3359055) (lf 936838891037130788) (lf 79724123619464)) (node (lf 134702591025301) (lf 7527136352371890192400) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 137997837139976) (lf 1712209) (lf 1712209)) (node (lf 1621353597059760200) (lf 9002983960264349253640) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5972893719) (lf 3211639) (lf 972885277557686320) (lf 5972893719)) (node (lf 516147) (lf 7822338305145354944536) (lf 516147) (lf 516147)) (node (lf 65426915254343) (lf 137999849750566) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 9076689873965052117004) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074117765) (lf 115457138711704186634747966) (lf 7305793440084505690132) (lf 11074117765)) (node (lf 2617548809) (lf 12886237248) (lf 8707908146763358076998) (lf 2617548809)) (node (lf 97926681079912863791333380) (lf 9297969755648862617644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743109) (lf 3522861) (lf 7231871364596804927524) (lf 95117487743109)) (node (lf 131403384971407) (lf 1135017070347386952) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769540) (lf 9298077853035035983936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515))) (node (node (lf 46732801122309) (lf 3424599) (lf 882796790993518630) (lf 46732801122309)) (node (lf 93696104730989123407855638) (lf 95667712540696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 1130534357749841932) (lf 123709085556881) (lf 123709085556881)) (node (lf 59930564993069) (lf 7231763265011608305676) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 119307280507029) (lf 3383707) (lf 118755846455344) (lf 119307280507029)) (node (lf 1466539) (lf 116559775957036) (lf 1466539) (lf 1466539)) (node (lf 122610110881943) (lf 108859906113584) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549813) (lf 7231862345302922264590) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 8781587009179482718228) (lf 10134560903)) (node (lf 7046832137) (lf 15033720928) (lf 9003056061838852423768) (lf 7046832137)) (node (lf 127008023044231) (lf 7896026214343152943150) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980353237) (lf 9076428662987640897544) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731956871) (lf 3506487) (lf 1071946878650023972) (lf 9731956871)) (node (lf 4362477613) (lf 94567664025616) (lf 4362477613) (lf 4362477613)) (node (lf 59928551661581) (lf 9372081006510169096264) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443580645) (lf 7969822176946659196936) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087250813060) (lf 3318163) (lf 882796795020214310) (lf 954862087250813060)) (node (lf 9076653869361651925158) (lf 9371720692151699734552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 137998641790996) (lf 16309182611) (lf 16309182611)) (node (lf 15906480301) (lf 8560027917512914272268) (lf 15906480301) (lf 15906480301))) (node (node (lf 12819030159) (lf 774698305241579536) (lf 891813889879621688) (lf 12819030159)) (node (lf 16980091053) (lf 105565196386356) (lf 16980091053) (lf 16980091053)) (node (lf 53332287348821) (lf 1130533261190987832) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 936826796409225230) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138821) (lf 1108019664322756792) (lf 7969732111551181389844) (lf 1138821)) (node (lf 1466531) (lf 13087473688) (lf 7969930296323065118788) (lf 1466531)) (node (lf 4362592313) (lf 123158187999296) (lf 4362592313) (lf 4362592313)) (node (lf 15101272279) (lf 1130533262130511942) (lf 15101272279) (lf 15101272279))) (node (node (lf 110510650499205) (lf 3195149) (lf 882787994900496406) (lf 110510650499205)) (node (lf 90673421184014633310388236) (lf 1135014320159031342) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745221) (lf 7822320306140008218676) (lf 57730333745221) (lf 57730333745221)) (node (lf 6510288977) (lf 675614714117668872) (lf 6510288977) (lf 6510288977))) (node (node (lf 3288473613) (lf 3162439) (lf 8560181053094384680996) (lf 3288473613)) (node (lf 93089501971846011145191444) (lf 7379481334988652527632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 1130511267736879112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 6912794663) (lf 9076689871766028861448) (lf 6912794663) (lf 6912794663))) (node (node (lf 14429642899) (lf 3244397) (lf 1098969577134391334) (lf 14429642899)) (node (lf 106115288719513) (lf 7527091320773662916632) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311307415701) (lf 1130522263792844822) (lf 119311307415701) (lf 119311307415701)) (node (lf 130857723298000) (lf 8560117989505461846028) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 1409359877) (lf 114852675792889672121417788) (lf 972858889278455828) (lf 1409359877)) (node (lf 30239724199943) (lf 11543273516) (lf 7969930297422576746566) (lf 30239724199943)) (node (lf 614467) (lf 138552693194836) (lf 614467) (lf 614467)) (node (lf 778323) (lf 1130533263338471512) (lf 778323) (lf 778323))) (node (node (lf 13624270987) (lf 3162407) (lf 9002902903167637831702) (lf 13624270987)) (node (lf 61026184060967) (lf 918841539252813888) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125705) (lf 7896161326730020814902) (lf 119310502125705) (lf 119310502125705)) (node (lf 942183) (lf 7674584199774221926408) (lf 942183) (lf 942183))) (node (node (lf 114358941237384) (lf 3490127) (lf 9002983975657512042532) (lf 114358941237384)) (node (lf 9002857885867424759972) (lf 9371810759746200797200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 738667307118845964) (lf 6510223433) (lf 6510223433)) (node (lf 1908965) (lf 9003056017858387312648) (lf 1908965) (lf 1908965))) (node (node (lf 1677893641) (lf 3309943) (lf 107760730013744) (lf 1677893641)) (node (lf 417819) (lf 8265096191712208519192) (lf 417819) (lf 417819)) (node (lf 47834326425623) (lf 1130517866820010022) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329300533) (lf 8707836057283482812428) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13221798021) (lf 1148555360443678942) (lf 8781532965983954173972) (lf 13221798021)) (node (lf 7046832167) (lf 13422362691) (lf 1062958372301406278) (lf 7046832167)) (node (lf 117111478853765) (lf 8265006130714777223212) (lf 117111478853765) (lf 117111478853765)) (node (lf 1126021967398977738) (lf 5460866824533992112136) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 774698310208405636) (lf 3457327) (lf 8560036937906308562980) (lf 774698310208405636)) (node (lf 855780147877691534) (lf 1008922877850550356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560262142083443753096) (lf 9371900858127027437632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990851) (lf 828737101985349640) (lf 1990851) (lf 1990851))) (node (node (lf 83418980840614172431630340) (lf 3178841) (lf 1098969576328527910) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 109961363914776) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027399313) (lf 1130493675953225742) (lf 14027399313) (lf 14027399313)) (node (lf 13429788191944845590572) (lf 6051198665889813790732) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101715094446217) (lf 3506559) (lf 1108015258624950320) (lf 101715094446217)) (node (lf 1548349) (lf 139649520484396) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 138004279394352) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 8560027918612425900046) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208351879) (lf 3260675) (lf 8781623037976501747732) (lf 11208351879)) (node (lf 3154485291) (lf 16912449603) (lf 1108004264179843160) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 8265006131814288850990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338135) (lf 7305550239107557474312) (lf 6510338135) (lf 6510338135))) (node (node (lf 11745222791) (lf 3391803) (lf 7231952429390097743908) (lf 11745222791)) (node (lf 1466419) (lf 105562780467216) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 8265105227498765598796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676933) (lf 828737106817253384) (lf 15906676933) (lf 15906676933))) (node (node (lf 47832446984199) (lf 3473761) (lf 891803994274971686) (lf 47832446984199)) (node (lf 9076653868811560468630) (lf 7822203197156533583896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 936830091722448916) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298226494919463764140) (lf 6789149493632830849036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14899724438) (lf 864780748316999696) (lf 936849886153408568) (lf 14899724438)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 53332287348761) (lf 891820483057057819) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 675621311187435540) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138823) (lf 1024123) (lf 738671711339446292) (lf 1138823)) (node (lf 99517413499013) (lf 878307490654584856) (lf 9002947964452679057476) (lf 99517413499013)) (node (lf 8657575993) (lf 116561655005256) (lf 8657575993) (lf 8657575993)) (node (lf 15101272277) (lf 108860241657883) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379382255801213173892) (lf 3244303) (lf 7674674279463350894614) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 900818892459933748) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852041) (lf 8265060178308352278580) (lf 48933703852041) (lf 48933703852041)) (node (lf 123710025179345) (lf 7674521149379438624776) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435957257) (lf 3293511) (lf 9076689887159191650340) (lf 5435957257)) (node (lf 101716973740197) (lf 9371729694952907980816) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747471) (lf 1130517864806744072) (lf 7449747471) (lf 7449747471)) (node (lf 15638257831) (lf 8707800026287440527368) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026202252887867526) (lf 3285391) (lf 972878680487821360) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 7822284261949826400280) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 1130538756467507222) (lf 134704470204565) (lf 134704470204565)) (node (lf 15973810384) (lf 7969876222341210996748) (lf 15973810384) (lf 15973810384)))) (node (node (node (lf 4630618117) (lf 1139548161054703804) (lf 81372450783252) (lf 4630618117)) (node (lf 127005875364007) (lf 13087653934) (lf 9002947965552190685254) (lf 127005875364007)) (node (lf 1663171) (lf 139652339056726) (lf 1663171) (lf 1663171)) (node (lf 614427) (lf 118755846742104) (lf 614427) (lf 614427))) (node (node (lf 42334217707533) (lf 3326247) (lf 9076734915458884042774) (lf 42334217707533)) (node (lf 91276186993368266130636814) (lf 1008911880586788928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455598217) (lf 9371954895824997842998) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892581) (lf 9002749773083725561864) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3375445) (lf 9003056033251550101540) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8265042144118633463824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535388905489) (lf 828739305504964620) (lf 44535388905489) (lf 44535388905489)) (node (lf 109412288176133265261412394) (lf 9003074032256896827400) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 48929945329673) (lf 3219847) (lf 1062958370958917680) (lf 48929945329673)) (node (lf 94905178124558540946620442) (lf 9298167903037351002136) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038939215151174) (lf 1130534359494672422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101522781798452) (lf 1044912087954685964) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 4764803079) (lf 9408965512754617893054) (lf 7969885233938512265236) (lf 4764803079)) (node (lf 3825606693) (lf 13691805772) (lf 8707836094666878156880) (lf 3825606693)) (node (lf 7822338331541218279556) (lf 9371846803936382615596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389402717) (lf 6789032397843495747592) (lf 8389402717) (lf 8389402717))) (node (node (lf 918828891648401540) (lf 3391797) (lf 747687706687225892) (lf 918828891648401540)) (node (lf 1071961176664227982) (lf 1135024766928781398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980235) (lf 9372081002112122585152) (lf 13758980235) (lf 13758980235)) (node (lf 7315726437) (lf 972852292208689160) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516071190661) (lf 3293529) (lf 7674674288259443916838) (lf 99516071190661)) (node (lf 101717107859607) (lf 123155503644696) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 1130511268139532302) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 8559955859918876213260) (lf 15906726061) (lf 15906726061))) (node (node (lf 828746454143238280) (lf 3244417) (lf 7674728341350577111096) (lf 828746454143238280)) (node (lf 4094074925) (lf 109962840309806) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068439) (lf 138005219033136) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975260759) (lf 747675606690611214) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 9076843000750429503508) (lf 13356032135)) (node (lf 15772000427) (lf 17047249022) (lf 1108015259296120940) (lf 15772000427)) (node (lf 48933166964805) (lf 7822338317239982850094) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604055) (lf 6051198663690790535176) (lf 8523604055) (lf 8523604055))) (node (node (lf 1140973581) (lf 3350935) (lf 8560118002699601379364) (lf 1140973581)) (node (lf 12282405043) (lf 117657408552976) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 9372081019704308629600) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 84023517546404981246148614) (lf 3162467) (lf 936839990548758566) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 9371729699350954491928) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327672045637) (lf 1130531059751780372) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438291503) (lf 8707610877302113878028) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6509764625) (lf 918841536031588368) (lf 9076861034940148318264) (lf 6509764625)) (node (lf 8523341871) (lf 105565330604086) (lf 8523341871) (lf 8523341871)) (node (lf 48933972287513) (lf 1130522266879852612) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577896665) (lf 7674521155976508391444) (lf 16577896665) (lf 16577896665)))))) (node (node (node (node (node (lf 286725) (lf 16443580633) (lf 675621316556144660) (lf 286725)) (node (lf 303139) (lf 1008895936393117712) (lf 7969885260326791331908) (lf 303139)) (node (lf 12819292335) (lf 123157516910646) (lf 12819292335) (lf 12819292335)) (node (lf 12691792317210438467608) (lf 1130538759554515012) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 4899086345) (lf 3178761) (lf 7305649325995941199894) (lf 4899086345)) (node (lf 26941055131661) (lf 963877534184423468) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453641) (lf 9298167915131978907694) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587351) (lf 7305577260705321746440) (lf 17114587351) (lf 17114587351))) (node (node (lf 44531361898505) (lf 3547567) (lf 8560172045895129923620) (lf 44531361898505)) (node (lf 16308920467) (lf 6641602564839673528336) (lf 16308920467) (lf 16308920467)) (node (lf 130306960629957) (lf 1130481580922486792) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047274567) (lf 882780302345797640) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268893319) (lf 3178857) (lf 972868787567788070) (lf 10268893319)) (node (lf 35737953542169) (lf 7822230218754297856024) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726248130400632852) (lf 137998642446356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 936825693676109836) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335435) (lf 2089211) (lf 7969741118750436147220) (lf 1335435)) (node (lf 1026919682631049378) (lf 954870333587488792) (lf 8781623064364780814404) (lf 1026919682631049378)) (node (lf 106115624304824) (lf 116561923440716) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101272265) (lf 1130533262801600592) (lf 15101272265) (lf 15101272265))) (node (node (lf 1138699) (lf 3211543) (lf 7674728322658879438870) (lf 1138699)) (node (lf 1062952877763674276) (lf 864791194952532022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125765) (lf 7379562420672666271798) (lf 119310502125765) (lf 119310502125765)) (node (lf 123709958095056) (lf 9076473698983914684424) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 114908697059469) (lf 3457357) (lf 8781587017975575740452) (lf 114908697059469)) (node (lf 103916265447573) (lf 9371756716550672252944) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920488879407054862) (lf 1130534357481406472) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577781927) (lf 8560262102494514708488) (lf 16577781927) (lf 16577781927))) (node (node (lf 48929945346069) (lf 3277173) (lf 101163660148784) (lf 48929945346069)) (node (lf 499755) (lf 7822320290746845429784) (lf 499755) (lf 499755)) (node (lf 9003002017000365523092) (lf 1130512369127571492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 8560181039900245147660) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 69826975227999) (lf 8560117993903508357140) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 12214362166) (lf 8781623065464292442182) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 8264925065921484406828) (lf 46734412128261) (lf 46734412128261)) (node (lf 2056413) (lf 1130538761970434152) (lf 2056413) (lf 2056413))) (node (node (lf 9887797121270329483268) (lf 3440941) (lf 9076861016248450646038) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 963880284506996808) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311039013001) (lf 7822338327135587500096) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925351) (lf 7231871349203642138632) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3539285) (lf 1098968477622763556) (lf 1220629)) (node (lf 65424633159703) (lf 8265105194513416765456) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 1130522263121756172) (lf 14027432137) (lf 14027432137)) (node (lf 9224444023324234301610) (lf 6051171644292049518604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48932092846089) (lf 3473789) (lf 1044953867785797680) (lf 48932092846089)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 119311441748167) (lf 107760394469424) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 6125057700878335901710) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764917767) (lf 1729453183866765376) (lf 891794098670321684) (lf 4764917767)) (node (lf 7046733833) (lf 14362001475) (lf 1044949471350030416) (lf 7046733833)) (node (lf 5839069255) (lf 9371954890327439704108) (lf 5839069255) (lf 5839069255)) (node (lf 15101305037) (lf 8559919828922833928200) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961448974183116652550) (lf 3408183) (lf 972867685371478052) (lf 9961448974183116652550)) (node (lf 4362477615) (lf 1144052856904466556) (lf 4362477615) (lf 4362477615)) (node (lf 44535388872717) (lf 8265105225299742343240) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549))) (node (node (lf 954862087250813074) (lf 3473755) (lf 7969876236634862157862) (lf 954862087250813074)) (node (lf 105015642742935) (lf 7084324427007554584600) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 7305649320498383061004) (lf 15906676909) (lf 15906676909))) (node (node (lf 972878684850651272) (lf 9664225296) (lf 7969885253729721565240) (lf 972878684850651272)) (node (lf 16980123837) (lf 138550143057966) (lf 16980123837) (lf 16980123837)) (node (lf 9076770979996205891734) (lf 1130517868027969592) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783987) (lf 972855590743572494) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 155659) (lf 135256306680024) (lf 7231862348601457147924) (lf 155659)) (node (lf 1351843) (lf 1144021517400522768) (lf 9002902928456405270596) (lf 1351843)) (node (lf 17114325167) (lf 112163071557696) (lf 17114325167) (lf 17114325167)) (node (lf 14564384981) (lf 972886379418288198) (lf 14564384981) (lf 14564384981))) (node (node (lf 110510650499207) (lf 3326217) (lf 8781388851895389683734) (lf 110510650499207)) (node (lf 59926403915789) (lf 1144021519279570988) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852101) (lf 7822284277342989189172) (lf 48933703852101) (lf 48933703852101)) (node (lf 8657838175) (lf 8707529810309797806088) (lf 8657838175) (lf 8657838175))) (node (node (lf 1140957193) (lf 3260741) (lf 882795695508586532) (lf 1140957193)) (node (lf 64325255864357) (lf 9297933711458680799248) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 137997836484616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927719) (lf 8707754990291166740488) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879239) (lf 3309929) (lf 1044926381605847078) (lf 118207768879239)) (node (lf 106115288719541) (lf 9371756720948718764056) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 1130504671606538262) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040960209) (lf 1098955282677366796) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 7158066364012550996100) (lf 70926889558125) (lf 882786895388868628) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1135014318682636312) (lf 9076843027138708570180) (lf 1368103)) (node (lf 1597507) (lf 139651667968076) (lf 1597507) (lf 1597507)) (node (lf 8265118743802991411352) (lf 114357799878683) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 9597722763) (lf 3244321) (lf 8560181045397803286550) (lf 9597722763)) (node (lf 1062952877763625100) (lf 1144021519950659638) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035271) (lf 7896107283534492270646) (lf 128107132035271) (lf 128107132035271)) (node (lf 827459) (lf 6789140484234552836104) (lf 827459) (lf 827459))) (node (node (lf 936828446616682632) (lf 3408207) (lf 8560262117887677497380) (lf 936828446616682632)) (node (lf 103915996881045) (lf 7822284257551779889168) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 1130481581190922252) (lf 5436448841) (lf 5436448841)) (node (lf 1908967) (lf 9076770936559321677832) (lf 1908967) (lf 1908967))) (node (node (lf 31337759301641) (lf 3228023) (lf 1044942872669356080) (lf 31337759301641)) (node (lf 516139) (lf 7896125281440327368728) (lf 516139) (lf 516139)) (node (lf 48934106488855) (lf 1130504672680280102) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 891789700623810572) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221601413) (lf 115457138711704186634616894) (lf 7674728321559367811092) (lf 13221601413)) (node (lf 7046750245) (lf 12885450816) (lf 9076843028238220197958) (lf 7046750245)) (node (lf 97926681115941660810297348) (lf 9371756731943835041836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1728715) (lf 1130538762238869612) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787525) (lf 3359023) (lf 7305658340891777351716) (lf 112709673787525)) (node (lf 131404458746023) (lf 1144024269602144328) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 9371864829330008408128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990891) (lf 8707610875103090622472) (lf 1990891) (lf 1990891))) (node (node (lf 10182836929063844724740) (lf 3473751) (lf 936839987327270950) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 98966247473176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432081) (lf 1130485979371716622) (lf 14027432081) (lf 14027432081)) (node (lf 68726792429645) (lf 7674485122781442850828) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 101715094462601) (lf 3408255) (lf 1062977062656868400) (lf 101715094462601)) (node (lf 2056371) (lf 117659287601196) (lf 2056371) (lf 2056371)) (node (lf 135804250415303) (lf 138001997414448) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 7305649321597894688782) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 9002947938064399990804) (lf 11208302727)) (node (lf 7046897673) (lf 15033172035) (lf 9076843038133824847960) (lf 7046897673)) (node (lf 1035945575462789314) (lf 8264961095818015064110) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16980353229) (lf 630578723212591112) (lf 16980353229) (lf 16980353229))) (node (node (lf 96216999387271) (lf 3522871) (lf 1098968476816900132) (lf 96216999387271)) (node (lf 3288702993) (lf 95667175669776) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947140) (lf 8265096220299510841420) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 3375457) (lf 7969885243834116915238) (lf 1237015)) (node (lf 9076653869361651925142) (lf 6715398552731947221016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 1130504671472320532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590605) (lf 8707601870102859120652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14966513807) (lf 783715955024183312) (lf 7969930289725995352120) (lf 14966513807)) (node (lf 1135012671898681516) (lf 109963242962996) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 48934106603593) (lf 1130534360702631992) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783959) (lf 8560262105793049591822) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1204357) (lf 135255501242552) (lf 8560027921910960783380) (lf 1204357)) (node (lf 1351717) (lf 878296495538143256) (lf 8560226106682844512324) (lf 1351717)) (node (lf 8657575999) (lf 138551351017536) (lf 8657575999) (lf 8657575999)) (node (lf 123709622509721) (lf 1130534361642156102) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187370117) (lf 3244301) (lf 972859988790083606) (lf 110511187370117)) (node (lf 90673421238059478307651596) (lf 1144021519413788718) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166948361) (lf 7896107282434980642868) (lf 48933166948361) (lf 48933166948361)) (node (lf 8657838169) (lf 6789077433839769534472) (lf 8657838169) (lf 8657838169))) (node (node (lf 5435957261) (lf 3211591) (lf 8707755005684329529380) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 7527055287578597376016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436432455) (lf 891787497707888648) (lf 5436432455) (lf 5436432455)) (node (lf 16040927463) (lf 891787501600555016) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159239) (lf 3260781) (lf 882806686598234160) (lf 12282159239)) (node (lf 12953526455) (lf 7896026202248525037592) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771093) (lf 1130531059885998102) (lf 134704738771093) (lf 134704738771093)) (node (lf 15973843176) (lf 828739305840508940) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 4630585349) (lf 114852565098911132447113276) (lf 1044916484390125588) (lf 4630585349)) (node (lf 56628540203047) (lf 13087637548) (lf 8560226107782356140102) (lf 56628540203047)) (node (lf 680003) (lf 139652204838996) (lf 680003) (lf 680003)) (node (lf 778267) (lf 1130537661385048152) (lf 778267) (lf 778267))) (node (node (lf 909820592747806859) (lf 3211559) (lf 9076689879462610255894) (lf 909820592747806859)) (node (lf 61026184060943) (lf 954868685058244672) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 8265105215404137693238) (lf 128106595147913) (lf 128106595147913)) (node (lf 843843) (lf 7969732104954111623176) (lf 843843) (lf 843843))) (node (node (lf 114358941221000) (lf 3539279) (lf 972867688056160292) (lf 114358941221000)) (node (lf 9002857885867424759956) (lf 7527172381168909221904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436416017) (lf 1130494775330652172) (lf 5436416017) (lf 5436416017)) (node (lf 15638241481) (lf 9076842994153359736840) (lf 15638241481) (lf 15638241481))) (node (node (lf 3825410069) (lf 3342711) (lf 936857579513495600) (lf 3825410069)) (node (lf 1007667) (lf 9371900836136794882072) (lf 1007667) (lf 1007667)) (node (lf 65427317907527) (lf 1130522264866586662) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329169461) (lf 9076770938758344933388) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7231862348606289805445) (lf 1148555360443678910) (lf 9002893894868871446548) (lf 7231862348606289805445)) (node (lf 3825524745) (lf 13423370312) (lf 1071965571556163654) (lf 3825524745)) (node (lf 125908377247941) (lf 7527172396562072010796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810525) (lf 6051162634893771505672) (lf 1810525) (lf 1810525))) (node (node (lf 918813498284261508) (lf 3506479) (lf 8707610890496253411364) (lf 918813498284261508)) (node (lf 1071961176664260774) (lf 1135023667417153620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 630859) (lf 8265105220901695832128) (lf 630859) (lf 630859)) (node (lf 1990819) (lf 882780298319101960) (lf 1990819) (lf 1990819))) (node (node (lf 10182981059645284720644) (lf 3211609) (lf 1107976775717486630) (lf 10182981059645284720644)) (node (lf 101717107957911) (lf 112160387203096) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206673) (lf 1130494775464869902) (lf 15101206673) (lf 15101206673)) (node (lf 13429720636300764741676) (lf 666609713886167052) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119307280490633) (lf 3539327) (lf 129750962896944) (lf 119307280490633)) (node (lf 4362575925) (lf 98967723868206) (lf 4362575925) (lf 4362575925)) (node (lf 118211661586583) (lf 138004547862576) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 8781388847497343172622) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 9076770943156391444500) (lf 13355835527)) (node (lf 3154468875) (lf 16913031292) (lf 9076861061328427384936) (lf 3154468875)) (node (lf 1035945575395639430) (lf 7527172397661583638574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 794719) (lf 7674485120582419595272) (lf 794719) (lf 794719))) (node (node (lf 783705509597364358) (lf 3473723) (lf 7305739405685070168100) (lf 783705509597364358)) (node (lf 3691421747) (lf 109960827043856) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 9298167931624653324364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 10256632912558071889926) (lf 3490145) (lf 7969930279830390702118) (lf 10256632912558071889926)) (node (lf 1515577) (lf 7895990173451506008088) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 1130517865612050452) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 7231871351402665394188) (lf 1957999) (lf 1957999))) (node (node (lf 14899724430) (lf 878307490117713936) (lf 8560262128882793775160) (lf 14899724430)) (node (lf 8523358271) (lf 123157382692916) (lf 8523358271) (lf 8523358271)) (node (lf 48934106505241) (lf 1130512371275055172) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577650871) (lf 6789077440436839301140) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1204359) (lf 1040507) (lf 747678905225494548) (lf 1204359)) (node (lf 125906229502117) (lf 900803493190197272) (lf 9076734940747651481668) (lf 125906229502117)) (node (lf 8657575985) (lf 117661166649416) (lf 8657575985) (lf 8657575985)) (node (lf 123709622493337) (lf 138001997889606) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 900799099506311300) (lf 3490065) (lf 8560117995003019984918) (lf 900799099506311300)) (node (lf 130304812884133) (lf 1008905283517022260) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 8265096207105371308084) (lf 57729796874249) (lf 57729796874249)) (node (lf 123709890961617) (lf 7969669054559328321544) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 44533509398537) (lf 3424585) (lf 891802894763343908) (lf 44533509398537)) (node (lf 101716973740181) (lf 7084360451406527102992) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449698375) (lf 972852292208517128) (lf 7449698375) (lf 7449698375)) (node (lf 16577847527) (lf 8781587002582412951560) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 3482023) (lf 1044936275599491120) (lf 1253401)) (node (lf 12416622745) (lf 7896071238244798824472) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 82471962238998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15839592656) (lf 8560172032700990390284) (lf 15839592656) (lf 15839592656)))) (node (node (node (lf 4630683653) (lf 1139548161054572732) (lf 7231952420594004721684) (lf 4630683653)) (node (lf 819750800901554310) (lf 12080930868) (lf 9076734941847163109446) (lf 819750800901554310)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 104576584825608356753915930) (lf 138003205849176) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217674757) (lf 3424553) (lf 936831194455736342) (lf 42334217674757)) (node (lf 91277957943850287122169894) (lf 1135014321366990912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906181) (lf 7527172407557188288576) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925349) (lf 9076536749378697986056) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3391829) (lf 9076843009546522525732) (lf 14161191059)) (node (lf 1499191) (lf 9298059812248247402512) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 882782497342185484) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040960235) (lf 9076861008551869251592) (lf 16040960235) (lf 16040960235))) (node (node (lf 48932092846101) (lf 3375485) (lf 108860241657904) (lf 48932092846101)) (node (lf 1564861) (lf 9371954879332323426328) (lf 1564861) (lf 1564861)) (node (lf 103366625961301253300994070) (lf 1130537658029604902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 9076861010750892507148) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1543626759) (lf 70927023841377) (lf 8560181044298291658772) (lf 1543626759)) (node (lf 3288637449) (lf 14228414548) (lf 9076770976141740277840) (lf 3288637449)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 7231754255613330292744) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 3424565) (lf 828752495148138532) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1144031966183538774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 8265060189303468556360) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852597349) (lf 1044909887320358920) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108257235077) (lf 3342681) (lf 7969822193439333613606) (lf 117108257235077)) (node (lf 135802102669479) (lf 138548666662936) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933395) (lf 1130512367651176462) (lf 5704933395) (lf 5704933395)) (node (lf 139104127639757) (lf 675616913140924428) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 972861642219094152) (lf 684626310546522128) (lf 7969876246530466807864) (lf 972861642219094152)) (node (lf 8389107765) (lf 112161863598126) (lf 8389107765) (lf 8389107765)) (node (lf 135804116066455) (lf 16845373488) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 7969741115451901263886) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1122313) (lf 3449251) (lf 9076861015148939018260) (lf 1122313)) (node (lf 11745452171) (lf 783720904101576748) (lf 1108019657342632052) (lf 11745452171)) (node (lf 57729259987013) (lf 7896125293534955274286) (lf 57729259987013) (lf 57729259987013)) (node (lf 1040479) (lf 6124985639985762959368) (lf 1040479) (lf 1040479))) (node (node (lf 26939175854093) (lf 3375425) (lf 828752499980042276) (lf 26939175854093)) (node (lf 12148170899) (lf 123154966773776) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 137998641618964) (lf 121510062301381) (lf 121510062301381)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10256777044238889312262) (lf 3195235) (lf 8560262118987189125158) (lf 10256777044238889312262)) (node (lf 4362543159) (lf 6715425574329711493144) (lf 4362543159) (lf 4362543159)) (node (lf 51132995510293) (lf 1062930883167870996) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735087) (lf 747674512547692556) (lf 8523735087) (lf 8523735087))) (node (node (lf 6510092313) (lf 954852740864573456) (lf 1062950675720011832) (lf 6510092313)) (node (lf 12953575607) (lf 109963377180726) (lf 12953575607) (lf 12953575607)) (node (lf 53332287234073) (lf 1130531062973005892) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577896633) (lf 7969669061156398088212) (lf 16577896633) (lf 16577896633)))))))
set_option maxRecDepth 524288 in
private def p38879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25b44da53f58422091243dc87b12214fce4dd89aaa6a300dc9a3935101154fc687c93ef84d243929f4c05d086616bc2348915123626ec4ce888711524fa29f6c9a50f794fae058802ea7d3022c002817ca7cf0d7c122530b886200dc22741cb83964c2a9eec43927b94f9688184a908e54d469a8890aa7c700dc9a353e18a423f429eec05327b94f7e38e9318a7bb12fc23053db88661c442d68468a7b3263c39653d788224f5634581f4a7a74b4448b53d1a76e4f3e48e93cba7961cb29e6c64b0a151b3e38f87f90b9b1b3c3c545c98b9a172432a53cb92da263a9e4d341130d4f1e1b0912aa68f10c43738577089d17a621d84ab268d179e2f386490bd14f1603e92eea78718449e0c5630bc94efe2bc844ea77b1be42c99348a52b10e494a53bb886611a40bc93a912354ee62d78ba8a76f1c442dd8468911b25b444653b583a24ece03680a086e71c94038847486e30dc41e38372a763017c0bc53af90b21e2a9d6c9b111394eae2e8847488df10ec23753a9933a22a29d3c4cb01490cf603b847286730cf41e08338a74b199434086a2a59f01f49674c9383161a242f24c4d8d761f844bf89bd135931266268c9307c23122626c3db07ae0f6462653a38c8e190420588588b331fc42cc53a18e0a1b7c3d1872d130e26ec4d587e2a73f083c0268224a73b0e241bd838517214e6e09e8162a73315449cbc6270d514e5640e8663017a4cbc3a982972727271c464c99f1191233648388cca72309d4161422d8dfa08b29c7c58f0ca94e3605780d4a7170efc9c4c68503ed091e204840d048d4e1e203836aa5270b0c40f9292a70b04f40b453838d7a1afc3c58798a7034ac41e987ad06114ab69568654a6ff08449bec727048d1aae07b827b015e0ab2354c6ab0c821aa29bdc9d711f70ef448388faa6f30d349bbc9d111d326e44745375854e0abc13d80d6a64f4c9c10081fd16a54dce05780d6a6e315943d7536f922e4db64de89a4a6d7084c13d802ea6d30acc58953678802108a9b2c0210db14d8e219806908d1269e4ce89a6a6c30bf41e9535f83a24c8a9aec05302c94d6e10887230db14d660a185c90add4d5e09980a4a6ab1c8c0378242a6a70284052806b02654d464de8888a69f127c2428d18a69b09e416a534b938a25064dc8940a69310e42609347809211829a2c6d910521eac32a534387ea1082226c43108994d064dd8914a67f01b404e4ff7836a06a40e08ff68f5320a43d4533d88621b84248844c8f531ea432a533b8fae20fa99cc13d02c94cde26b865b09e10376345841110b5036606c801501b94a5e2049296a66b19ac229850ca6671ce42a3879ea663101441387e710b14cbe1f08753106913de4bb8979120513ce279863109ed4cb632c85f90d354cae412866d0f96210a994c827080a216a993cb5d03f63052420c66f108105b6412883f10821e9c37986d882cf059c00b816ca64b003c00284e7018510b610780470df60cac115442b885a0efc21540a5814a004c051532380da028a990c05308b921c62b5802d003e17942f1872508e521be008887110dd4c7e3a184de88ef01ec23b531d904e1f9c42c86490f5d4bee4e5896e8003003400092fa88ef10ec2ef872508ed4c6e377845aa63308441ae82448b33102c42b458d8b1a166432a53178e3a091298ac30507a54c4e3358510a6231f4c40a530f887612bc38d8474a61b014c0b4487790ee256c302530b827a0672478c99d11e111c621d8470a61310e41078055005d4c1e2b18654a60b1bd4283845a935312a497e48e38016000447148a1937a228243dc87b13514c0e37e805508bd4c064b6891091c70554471860488e317442568470a5ff12bc97ec71b25e922ce2bc8ba690fb21f445952fb8c0a4b0422752f9933a256a97bc43b08e14bd621d8472a5e71c8439482d6a5df10ec977529187860b6a499d29112654bc649689be90bb209c12387230e4e2172977c72908e54bb63938244a5d7084412352e98a8a1a8a973c4dd016d4b960ad815f005d4b8e13c82daa5c319ac2d052df887611da96ec43b0e5211da96dc2110e52091a96cc90d112f26c444b52d787ce10a296ac8c3125b273449652bf921e228e4ce88a2932b26c44ca48e3a57e2282442c88511c527764d889dca5a7209442052d1937a242a967c729048925264e68948a5774aec4a44881910224ca462c9c311894b364e0897092a325e44a8487f90fe2532965c95112f223b2964c8e9137224c2963c66f0a254b161f292aea5871814960c90b257f26f44ab52838d764a0c4844857904e215a95ec8df1372271295dc9cd11b54ae613c82d6a56f272c4df528787ca108a1cdc39b250d4ad6079813d01ea00ba959c375079a0b7a958c213042a0f4a957c27905554a6e1f9929a913f4a8421048839106227a956c14303e923764e188dca55710f421f8654a55315742e052a785fa4a8a952c3db18454a8e13c83e907a54a864e08900a53f2d540fd8af6a53b0b0c1d9834ca5370bdc1a6529982c2079a94bc18903e94a5637c8460916b26ec45a497d93ae1084482c8851209236644288d890db21b44be86baa5274a344285291933e274a947c2c3251b274c46ac99f11a9233e4e688cea51704f401752898ac6168a4e0c9c31381272e4e689caa50f0f8c211528587d20a9a941c9bb12f94a064e589cd11fd) (ReplayFast.packedGroup 6 0x11e42458eb521f24fc4a08c25121a14fc621c86ef0092118422f821104860914050809f28324fc440987c30db21e0c3ad879aa7e30da40f049aba1f244449f88eb521ca448c12890d10e3a448c400912b100e44a43d180a308f2084412293dd067e404c18889ab27fe440c02486ef2692189405053ff8dce16043df49aba246201c89480a3100244ac3d18711134626ec4d584670fc9226e4dd889aa7fb0a3437284ed28194f760eb941e91e71bbc47949158d061a9a007c00f02ed23ce2ca93dc838f273447983bc8147448c0518059038e01f403d807121a2422475a8915101a200c4049121225644a40d883470e2616c43d187e5136e23f4455817e922b01c403e90d11d6a095c87c41c7814601648919111038e2454036806f2112434438a880d10062024890912b225216bc9ed87a3278f0d1c9fb53a7835a504a7b4c4050851330e5918b70992f04ec0d38579007e05522cbc5972692440a48ad1230146071c8888eb5101a200c890912d22564fa42d68915137625549ff4b23881a07c20e3d1110866016487c81c700da01bc84490d106821c5464b8b23224206cc6614b23a1a243e48448341099620045914c9780de434438a90f900da42241a0843300b2067c0488c972242330e2d7846912362674454817e838f43e475a8f6921f23ad48888cc300b201e403a90891fa2040c0e3535191fa22aa0e3d111224216bc75a81c7225a4d4400293b10d2e22aca108606a6a316bc0e3808b111e23f44af93fc998743e466180791ed3095c8684cc3a1f210cc02c90891002201c89591290e2216ec1a293b70f464fda64fc40303e1028e89193511d6a50cc05149a58862330a485c1d70b53011404e40a3934a03e49a88eb52246444421980a30b524e9c04d9121002e327c9ef93c721a201a438a8469122e26f4485942b101244a264fd3511d6a448c4d280a301f216a404d804520264e9c89091112112019c0d394108b5344449a88eb52246269405181cf2112019c0cf94108147444407c90f9193e3da484480a30136132c26180452242440c80981bf286a16a48684f6981f2019c051809b283a132c26180452242440c80981b30b5e508a64fd0f92222067c7b484cb0986448488194270392404c2bc943521a250b489587fb225a1aa489483390b4a1a5c1888c9ea86b10cc108871d048a0cfc1b4912b0e2216b46615427a2223da42659121033e422403385af0e66509ca1a871521a150d6890912d0d2e1aa488890890b5e43e41088245283610ac872841b19ad509e219942708d1507619f834128393da607c809f00863da408a90e4934b4d4475a9123134a50ce21d871b096e11caa18c211259d50be3fb8370a85307240504b2386e206ac5c949a5a6a23ad48919111164620344018809224244b489591290e2216b43d194292112073c9ef90d100d24f6c48b891d122a26f44b689bb121626944da89550fc250ac05084c322061b9c2bb87bb10be1802a15c03100924d1c88154298e2210cc03393b7123a25b44da87e5067e0d1ca0ed0d104224c5a591c73916452e1e022809a8b53440c89090f9202615e4a0e912b0ff644a419c8311170e16962d286430b51507638a84330b5a0d0c661c579007e18144ab895d137a25b448589b5089e1ab43f24b23a222330c59190f928524484a1590d10142011480981bf283a1feca16912aa857448488882110e3a09140508369009201148959103202616b42bc81bf174e2ea42b185a10c821782a14c4331002201c89591290f4602840188049008a440c80986e706221604227887b0f7d2c8e87c819f03a20724890901328524344a16912b0ff650ac89686a922520ce404c869706222c8aa16c0690b5a509c9ed542ba026448487c87fb225a1aa489483390d2e0c4464c542983a244840cf843304221c74122824306d2060c0c8912b0e2216b4a13846900c63f4439c8b3b158e024c075802ea84f24544dd8955284b4ff48964cc38e72330aa11c13b0af205f430288ab284323f44af4cc3a11243e4661819f034a404ca0fc0450141330e66190d121f24ee612890e49987422488882110e3a091466180a1008a5074403912128364ee2a0ed01321f244a419c83111705330e38e8211048a42248888c972836422464b91210b5e43e487284190856330aa0dc7f70bcd506621c86ef08be11840ad802f25cf09fc06580eb25cd325e87c8801100e186c0eb912b22520ce480985bb0622325aa0bc1b9224124660d69120913b227448c53c78b5616b49e3819ca82b00f409d857902a1504e03184330b5e11a49dd8919001e22764d8889d01cd501621c8460a80300fc2bc813b089e05f448488a5937622929a8d40126a14fee21c804f28094fde48e93f70fc9165e2ca859727f6440a18fc327063e0f4aa08c803225644b4406912127b616b448a89bb12aa4ff2a07c90b0af226f44ab8608a81b1cec3ab52838e764a0aa05c32d02cd502609d817ca7571c6c21d84b32755501e1ab83d2a80b142422f54038baa1952a00c11b21c94ffe0e193fd8d2e181a9fdc6e722514fbe3f386d8a7d301749ed5351a2464fec9f790f926a2434412990e4a7cb21143f05351901244a440691212256084438e824526320cfc84493e9222210ec9f281b100b64d429f4c1b10e224fa29fdc80327e14fe647e89b692ff26f44bf86baa7ef)) (q (ReplayFast.packedGroup 6 0x20ee412883a88eb10ec23a4309842a0c222b7c43f0add0896107822490872094421445f8872117a22dc43908b5434603c92eca0271c94a084fd180f24f7a06ec82701b922ae03e92da88e710e498142af8a06117a122c3cd07920db2051c0a308e60abc03688ab2222091403180691fa24344108901321ca09ac87c5013a24222ac23982af00da404c051872b2646026c0249102a24322ac888824500d243440318fd108e60abc03680a3254e448489552a791564444122806921a211cc157806d2026028c04d8017033a44861ae92a6a1f343e41ae9120a2570844890c0f1047d440e30c84cca113158c2f0501388e60abc05181cf254d26360c0802e92b703a401748aba89a4344157941d28591e9e3d387f88b2f1b84488912c855f165ca1642a985520f0c15748a9828e07822cbc8ab08e6165c890944f00de422403388a9222122ae23985972242513c037824511531ca425a92f48b2f42240d680a32112165ca27847300de019c8888729288244ac2d8870525ea11e425591030dc21cb44c6899d12b650922cbd089035a4224239944f288244ac2d88211048a4b3c19f901301464efc23c870502fe22a4455899d11fa26344db8596a027513c2398211048a4b3c19f806f0e52510489590890b62028c0ea901327c2440c25592f4a7f74d1c9608608a7db01c496f46ad8c7e0ef43568968a77f09149df847300e2028ca0c80a12026012488193e188621b8424a9400a77f10ec23985ab0b620dcc89552ef85460f4a953d42b21f144b601f93bea25301c4893c72125e9246603892ee91f312d421d85cf06e522ee37a93fa848b091487246db880e4a9a122d44b0db6067c051911108e64344037944504891f8602480a08d5b25e447c4245a1a21b6c8949013285a0914356459788e65104895859722591ab6239806f2832028c39584cd0872067c022809b12324fb4844459788e601bc10880a30fc21cb489386ad0e4622ec3f24245848a24744b6898f0146444438385970e594f1e037821126aa1c8c16582cf278d44a686886db014644443839443048a24744b6898f282e028c894872c848b11cca20912b00de084436d819f01464444383843308d24edc2d5908906ba091411f872327c2449aa21c6db036e43e2894c47301461b7c3709129277a440aa20c06f224522f647e88bc8db7513436d543b8c86178236dc47321a201bc05191110db644842448707285a448c89585ad27b624744b6898f136a1cb4239806f224644ac35687e5067e511a9f6c21106ba04f40e5823f005e1a240749125881a07da36dd441222211cc0eb86db08f2028c23f91030b2a4d2437a9451211244949de91290b2e1c1ca2190d1287643e4402912d225620bc2dd83470f464fe43f28139135a4c344de830b27d950ee05186db08f2510ca1d5451808a4ce2a21c47327a3075c0229438a78f09149dcc35507a51b6e23981d7008a1b6c86893b921f24f1c844806d027a4ed430c862103960e4c0b446db8b2e11cc0518707086601bca169123288644ac9e890888b2f11cc05186db0dc2165aa20d441289f4344a26d0e52897095405153f98f4616ec1a393f8a78f028c3838433100a202c89591290f4616ec9e393b6a797012426093b492234f2c4885449833a009407b5441a85a404c05191110e0e11cc03791232256510489084890b5a4f6c48e891b12da26744c789b51152511c19f835d08c24222a23c47300de448c8958211014609143919127225a1f86422872d0d5a1f82a20c473285a01bc88880a303b65104a22c47908fe02840249102a88350b4888847300de448c89580a30e0e10cca21908928824edaa21c47303b601bc10880a30e0e10cc1ae823f048a1c8c89393e10b5611a4a20c91d12da263c4059129287f1b7c39653e188e6067400b809b01e24f82a1ec0b501ed4fe60be87e527f222aaa1dc25921a150e603780a0a86f026ca1ac01501ed4bb6108836925d950b687c80a3285709ac87254278422091c0f8542184220d7c3938240a2470844891493f938624fa9dfc4310dc24efa75ac4331d691ea63d48655028615baa0fc07d25b94e3e09f86548b37166c9c7444f8862113a9bec07904220da49be447388e64392a0ec21128393ad62d7846888e711cc75a496584220d7c967494d8c7e25344dc8964a83b0d7496753e780ee4b7a891c72727cd22ee19f824488e709b4051c0a321c9118609d81a702f9028e45d912308c21c6c21d80a308f2094c2398eb4a8330754a0f54038bb6500aa09c8bd0d7623f44c253ab80f64eaa2c5c58b0ca9504621d807b0bbe11d245dd12308c21c6c21d80a308f222ec86853178cd6168a56cc71b135710ec239c07108e522ee03e847288c3448c88889ab00b2118475a806d00de01ac84490d11fa2082438a8ad921f220344018809224244ac89485af068e1e8c3f289b3133a22ec11c82b321c92b664d584611d6a01bc9dc90d088c326ac00980232222028c23c9123091612048909103101a200440386ef11e6118487c912b2252404c19c86250c1e06ec1888257171243442dd80792111264e4de8992935744440518479224626ac4068803224244b4895848b08fa16b475a9103009202840e783992112179c3548697196e2b641a3931721a126ae88889ab224643e487294130e3a5042a09d0e50146448423e91032246) (q (ReplayFast.packedGroup 6 0x146c808813b0186224c44b886b121a1ac422650858a364402657d321195e5004992942a995f4e5428d91011ece00f427380a901862264458853504092cee843847b210926164e69323014642344c28f471f9a3f147e98caf1f9e019c2d792bf1faa028c8468b3aa57f00f438393e927a611a259ec5a10c9e14324c2c0a32642261499289cd211a1aa40998b3c930b4e5405189cd211a4c844c280450a36440488a8f67285a4f7c01e93e9121a24e42a1498581464c8c4e69395284a261428d9112930b146c88091151ece404401e93e9257e2612a29c05f22023d9c80890cf086200f4054813b130a08244de54518b5e16c488e54258a36421a9d2c939121942364e18071136250948828491225d273684693a528a2075c0ed93bd1f863f2c7ec83391399514699193a5211a028c7e994511faa2cee7e993231f8a4c947e785af01464c840998b3aa8a33f140cf8caf289f3f3c03385af0e0e512e234891b25f21a543034caf9f8a01c41b989b91fb63f1c1a385b1195e0e641b853a5a11a028c9ca944b03ae076c9de851b274a43daa25d3952646512ca26c68503e5512e051908d0a3650b46104b3d967a146ca16c6952225505e28e851b223150462ce9294a72b01c497b53718c4a3f4a992c07113614236024908d0dde5014312932500de01c40108049211a1bbca02845f0cd610e405193710e2e1e34288864f0e861b643e185a303aa4cba9b8d31b01454c960249324a65f43ec9b89442a63f1a2c0fc50fba1ee120c87d508ba116120c843508da646028c98f807100de4234a0a53258266027a846c9bb03b6505c0eb819f264a10cc2428063211a3db486a9017068204ec0548039041205dc9d48010a567101c959531f81464c7c02480a3265e4bdc7e7532f833e4c8497b89bb1ece50440eb81db01524f7c808941700721064061932f04054c9688a941704b2433a991d323014a4e540218132a6474c949ca80432646028a992c06d264a26c49ca80450092005c05189c303a20674204942d03ed510e86790f704a2438aa16c6490c821a1431788070b4d50ae7e7847b1f994c969ca8049002e01b4051942b285a510c0ce80a508124c941ae94471faa3f2c1358fc8a88f146c9db532581f2010c024803101464c947a38fcd09ce07dc320864b0a1a306a992c51b222a3d9c88090cf015210c49f4820900c22424486886b112e4c929dbd3b721ed511688a90cf04aa438aa21c0a3272a0124021942b2647024c991542b80da50aaa16c06d25ed50ae97b93e1a7c244542489100a84b126c2479106a72b01b497b9395014602840e78fcb0a3643daa11c72108e9505e87e848521ed50567ea84851f9d5046871848521d150067ea84911f994fc67e9849b1fa94fa6273933ca7c3121423d9106a7bf138427384e92202445c9dfc6f508bd4e5603680a325ee4ed49ca86a925ee4efc28d8fc91fa61a5467382510b5a3f1c8688fdaa77f0ddc871911308321a542158cc4a7773f241358fd4a76f438c1359114a74b0ddc19c9011139a446a9cac377014626ec4e193590e3a4fc29acd35926e3120c873825121a54d668718251219d4d5620c842b16554cee09e819d266f10249c4532f91622262991d32115ed4c6e7eb931aa643042c08b8f469faf146c28c8fd6a63f121428d8fd4a6373f3c28e9118937726ec8898485225d4c1632485a2a53744b4874825121a944b612c826b219144ae3918242939b0c445f749c39386444c23d91049387123c2419100937b228c00849bb8936120c88a49b98e5211d24d9c10b02423f224d8c71b08e926860d394008f534aac3d4499f834e508a4cec0792255264603393ba930b06e4a0a498387c24e5242ec21110b926064158654855f10e4157497988664eda4bbc81d265d25b6412933a92d714c499b4837903a20da10dc207043511262188448889710c42254451886211424b4c379253508e6104823888d310cc234484d903e2132429c81f10a5213e40f884e9097207c4254833903a20ca41ac81d1069214640f8850920f125489648ef920e23ba47ac97911e925164bc8976926b25e44a2492992f224d247ec9791251223e47e888e8ac325b42b0487992da21e24aec96d12b924764b6891c815b267c0564927933e249a490c99f124123064cf88c0923f26e448f48df9372237a45fc9b9117d1e964e187a49123270c4484875938621d2492c9c3124923de4e688f691cb27344724967933a26ca458c99d116124e64d88938915f26c44574895937a2252435c9bb10d51e964d087a48e7b264439e46bb930a1aea4b1c9830d7525864c086ba8c7f25ac31f493b92ce18fa47bc9610c7d23d64b4863e9123258c31f4561927615821dec8f7077921d647a83bc815b2244056401190ea0042439c873002121ae435801090f321e400853038e4211ba976c60b27490dce21d8372a5b7122c9f4433d88760cf2123c211048d08b6107822ca59f08449aa52a790524dc2943c43f26b1448621e931e90832094420511188724c82881c401250d11c603d8470a1f310e498250e588724c6a3d7c8290f5d0a0e109828290ab209c42a4859904e216242dc82710b5090e10882428483084412044df887a137a115c20f0455089e10782268453083c114423f842208fa22ec43908b9118e21c84628e8f20ac3a3483f904a20fa41ec8251079) (ReplayFast.packedGroup 6 0x22e61ca84228d63000c0558099116e3f3c08580a303a243447e98fdb0d2a16b42cec6a9168d0a8e393824285370a0436c4003992a000a053c59d08c5000e055829b195e261435888b91b4e028c370810d021601bc23c899f28824474382872d1312261c968889b061a3d9c0218a2d0e464b3c9e393f505620d74843805f01ce029c001933d09c2139488b82a301b528b6a0b80a2933f1cac9db48b98146042c03788b901550a6e0858a2d116e44544cf829b21ed267e38e806f1fa2509a14dc10b00de28b445b91150e3a509c3588a2d014602ac34a88b70832071414d810b222a1c7403793f50486101c26191011b4e11e41b194170596267c1e99011008a4cec5d083e327350a6e0858a2d014602ac34a88b7222a1c7403793f50486101c2619101013201bc23c80a3284e067c6d381c906c640442bc803f21ea138427384e51ece445c06c829b25dd28b608580a30e5622dc03793b7282e1c8c9fa835d284d26164c291150996444a4c2c4b5096e44ba45cc4b51aa51ac6085806f0d6122de085806f25b91ac696e90e2821702ac0858fc71f9209540a7c7391fa9042e64a80a30216433c0388984821702ac0a786b1099612dc87182b32226028ca16810b210e06b43548b2316f1042e055814f0d62132c25b944321c60acc26191012226028c030810b08f201b4a0b8a2d037240440e5833f06c244743898239116e22e496893ad01ce000c9a3908e945b01b405584b7098644042659113014650b423c899f2022011499d813d0396026c5168b791456102409993eb05a9267e2bc803f21ea13943c691168d63028ca2280710a3a1ac496f82550e4243b20a7c0a30a3602ac051899f029e132c25a81db276d267e0488985219d053e05580970132067c23c80a30412018488581cf03aa053c25b84c3285a444c84390112202514c09d8579007e10c487a860909c2255c06b80a710dd053e88d9445133e053a88dd0e7221b0954897510b818612dca21510982764ec2657d109096a32ba884d1130956441287dc579034e181287ac6092582112a86cc5790895433634c9136a11f202488d508da5f2246a28bd3db0b5a145a845c6691075421636e93cea0331b743964fd992220c321abc3570339354e28e92df0e4244ca6a8c9890e59267e055807108f2028c0e781d500c2147496f87250e4240648479145068e16c44cf414f815612ac038814f0145339ea07890699871c8496f4caf898244025d4c41113771a2c0fb49858a3a4b7c39090d88d63147496f87212275053e28e92df0e424422055c14f00de02ac4c2430d807a4fa20a7c30d01564c8c0a7932513763f3c7e286b1198632bc5d44cc38b76200c7ed4caf835a20347e949bb9376325628d80a297131b9c22749bb81564c8c186814f264a433c8439443137606b44069112829f053c7e38fd504aa3f2259dc72d1fb6261c9a08978939b201487849bb998607c41188409172516d687385b121e10c362da830d0156028c4dd880d0b6a028c055830d26463f144dd9325285623cc7e193bd1fb23f3c7e58339034a0c442338b8893775054a0087e180e21f822dac0ab0b6a01bc4c2c0a100864d5a45dc3bf06e916d60a7830d101a16d2457c0490b731bbc22f45b5a72a16e2186c0ab014616d418693f11fa64c942418fce8b6b42340249438861b02ac18680a326464e544dd908b0a36028c889942d035a200c354945117710c360519395265d02ae99185b503b60c34055808d114e1ac67e58fc904a23f1a055c5b503b60c347e580ab01463f244d99354861b16d40ed93952646028c358851b061a510a358c1db0146146c35848a783e21024206823e8d63445487b8259219e01bca138723263516d69ca85b51f9e4c8c7e28fd30b5e02ac05186950d52339a2dac5b526460c3499180ab272a16d405185b90a36200c35845b98146146ca2145b5a72a02ac0cf9323014616d47e28fd5289e3f4a2dac5b5272a02ac99180a30b72510428d86b1a10e444ca169451289a339a2dcd447014516d69ca80ab033e4c8c051814f1f8a3f547e38fd31f9e1c2403485af2895145e48d92f90c0d053e9ca80a30a365112055c19f2646028c055908d03ae076c9ca93e128562cec02f8517029e01bc38e93f5100e0cfc28d91012022446c09d803f062216040bb81551142229a0a7d08d03b6075c9ca93e1033e201c9f08801167650ac02f814e8a2f43dc23d90f4829f510c23d900f221a4334885813b0e224fe2055c0ab0086028c0a78517282a3f3c377848326e2501228bc071136226e49f88fd51f8e076c12c8fca882b01bc04f414f81464e540a781d703aa43ec051932313764d64186c06f0e3a509a0a7c14f2646028c9ca81f303e21034345862526921af435f878b282d053e9ca80ab1176010c99180a303c226ec84586ef280a117c33585350a36444c88b88091006446c41d911f0d5251444178cfa81874a6c87e90cb04aa437a055c19f2646028c4e6898503ae076c9908caf272a1ac46a98d511e8e3f347e28fc31f963f3c0558fd5100e3f6419c83110b02189464a40ab80ce04ec273803d257e4fa42da85b9121a243c44b88af1146030c0638151029e145c05583dd0afe0c3431f88fb082a080a358c0a3272a1ac428d8f668d63028c99189cd130a075c0cf8caf26424e548428431284a017c054803d09ce)))) (q (q (ReplayFast.packedGroup 6 0x1bc493b870724e61bf4919847d002203e48ea806f00da01ac8c890c71fe60acc9d340c1a4a6003c8a180470022475472784790132039c4399269025204ac2648ff31f7e49dc05480c1044a148493c826b04aa47f48c88325278d03069198fbf007a003c8a18047002203e4939828502ee08ac37d927b268e243444b80c082ef48cc007914324e61bac0bb91d490e7494c0738011011e003c8a1804723aa393c29684cd1b4e1bc48c8822b10e6226e12891fc90e7039c91980110132003c8a192730dd710b4194927b20fe16942c081b916b1039e25e926901ce226c7f940e7898649dc38384bd24d2003c8a1804700221bf4114822b07d210e4047847901f249cc0928fbf05564dac43981390d2a26244c3898b11424d0449c80ab0a86431c270813d08c641fc2b881b900720542007d1d5001e039c26188a681cf0044073812924d2003c0928217055247547df8289123a1bac458491d80d612ac89392fd0f31039e8ea80e71163246486340e7801e3fcc07392691136146c92980710a3a2ee244dc4ab13491bae0b7927324a6179c2d7848318b1039e7f9801101f249cc8ea812b1f7e06b401dc0a9051200ec02f80c11126226444d88b101ce0b9c101400f840e004493991d52466247486382610492097493b919123fa01bc0078129025613247f98fbf2832202402f80a920fe49ec1898b78801f24748639273246606b48ea8249232201bc13092770e3a4fd419f8243056209748fe80410dd6085c0089269091e003c7f981251f7e0aa4287899f0512139c04c8c56801f49cc24781ad002203e40078909131e113c9a3907f0ae249ec0ea940a801f017c44d88a5001e039a351c6490d45267e2969233042e47547df82a90a1e0a242738b68923b24648ea4011923a00424c7c579089d247603691d51c9e24648a18047192e47f413582511d692466130824904ba49dc8c88fd123f9229e1309276913b09ac93b417784d647f2008c0111f7e010c453925300e205dc591927682ef229c929807102ee16ac45b899e82ef47544c288a724a601c4863889d1fe6017c93991d5123211e425584b1246649a421886e1021a50c419f89a102ee41fa48cc8a71232494a453d0c7113a3fcc0088fbf008649cc453891d082a464248ec5af00be010c8ea871504aa49dc48e891b275209448fe80a5033e0754884907e923b16bc234817908fa49a491986ef055d229e8ea891d24ee229c4c2c2552321229e03788a6923b3fcc2648b46913b00447df8043218e49cc8ea806b013e026c23c819f113a464448e92530b5e1c5412891fd03aa41fc09d8990923b475425b825524ed227603580111f7e010c04f8461113a494c25b84b10f312276035846124f200447df8043013e11e486392731c9e019c2d7870d08d2245c48e92d1131e21cc93b84c31b4e48cc8a186eb00821134270937282f316bc2418468802349cc0088ff302f22272454c0470551227603580b923aa027c02480472466450c1548289113a0454585489d891e125423e9269130a49da0bcc0111fe601ac8ea817924a612dc25892770f320954230919082f349cc863817908f2119403385af0bce227493b870710e64f24234489d8172130c264923324d2143c2738b4090e74754135826123fa450c216943f24f505e608a91d48023431c93991d5015203fc4548479002205e40bbc04502ee026a0bcc05f23aa01c40379253232216bc38a82b3113a11a20bbc0df23aa02440ea88a703e247f420c9191081a100c9b44011a3aa03fc05490c720fe04ec0d380391f86017c4ef89e1002221cc9d493ad02ee05e4073833f0b5e0ac41599253115646427e1d1d501fe037c04888a703e2464420682b315dd3ad693b91911b4f1c743788b31a7ea090c11586db045127b637e822a915302948ea80ff01be49cc454907f03aa47f420c89ec94070f2415549ed83e207cca2684030d122cac59985f3166122a60cf91d501fe02a4863805f017204ec01c88a91406450c1548207051227b4060889710e5280e863813b24e6011c216809f24f601c42bd92530bce054421985af140626f26aac6fd0451354e0d38caf815616bc43bc8771235325e03681cf0135325602382249773449c93c4b79807e10c409d89bd192d2d1e28d9268967701c4591c4b7013d28b60389432934b146c929499fa5ba46424c2d2ff24a5256e02484c3013d22de12a91d48a2b00f405484e7061a4b64062450f8a1e191428a46b1807e43622cec76d0f311646168872325d5162e09e895a88c30b44895432788120dba0a7c5910b15000e00189b30145042e3708fd88157019c75a40038006042c0558479014622dc7e7859d0d623f1403389851fa616bc0a794411fb625e448d93a91fae35540378723278e4fd419f84611f86011419381ad02fa04e40b1414f800602ac7e58fc904d6053a4c2c0ab0216000c45b8fcf0d623f140338479099613047ea8fcd0e0e1b844c28fcb28822cea4c2c0030156132c9dd46b18b3a000c45b8fcf021601bc05580a3130a3f4c2658fd50d62000c05188b71fae3f3a4c2d0d11fb61c4403784790d2a16b44c28fd50e3a130c7e893f51f9a3f2c19f81c51772269499d8fc2930b01bc7eb86b18e464fd47e4835d04d63f2a2cec0ab000616743168fd28b3b000c3588fc50156026445b8fcf014617ac34a85af0b39) (q (ReplayFast.packedGroup 6 0x4dc649685268acf159c0a25369849a454a9acc3a1084d4d5e1f291d4a6ab158c2f1535384620d2a9a3c5570d514cfe34086170d494cf626b8526a677058419b532f874210aa992c8d511d54c8e3b592d2a643272498dc9450d354c663b680d105554c3e1598348a5df1a1494b51fd903e1f7c17b91fc87ff0ffc1cb8426a5d70f9c8ea513b881a44ea96ec72508dd4b6633f84d725354b3e3a484f4a5871dfc42852bfa57a0c6294dc8511266149a945c33b079a0a9a93ec683228549ee3bf91910fbe43dc4295279873a10aa93bc949124549ce47e89d4a4d31f3441f48f591ea2752929c6810c2a1a92919c7cb107d47f69bd8852a3ab100421451918cfe119c3ef85ef0aba16f28a2c7df109d446e340911aa2871874895513b81e24e22895c6650d49446e30586a4a21703c416d510991b224da87bc95113a943d639289aaa1b323f44e450c78df6089a847c4df0ca9421e4e3892709e941fe1ae81f49fe7168c2cf8053277d3f6e02882249fb30e5c2154fd78de2089a7eac227044a1af400982429f9f01ec97b48b987fe22e27e6c5790c124be401f890f131d3f2e0df8579007e4b0c2274fc78de23f1602382289f8712dc9924fbf80e64a2a79fc55d0d59164603a859097131a240fa43bd858623541de446180ee449a165c581171100c637e84b9055d003e165803100be003c8c8405f80ea1182007c00f00be3cfa75ac04d04512d1e37e8b46859747541659191001e094c79f491980a22462727c68903ed3166026813098af004c1154bb98dfa01545984b7980f24c624efc0510df60cc411549a5929616f21aac04f08b90b3e37e805508c50b2e0078f3f1fe64754018872316f249dc3c8926924fa2ee48fe89a504861e24165825f22850b2e72780310e464fd41aa8243059e0b2c1e99269001e3cfc7f991d5020a1bc46d389df064a0134919850f044e3efc09883e507da139c5a28b4310c22cb24d2c07d13492ee600782691e7d2de6007826d1e7d0a0e3a2828296d304f41948168968f0154a0245cb8b96171c32a4b41894a0aba591c5952221278637784bb055d277e02a8da69353014ca0842af809e0aba4d0c4f5133f249c49d489d8dde227248cc6f1116f0ca411548a780fa26a2435c07b25f91ac638d88b68183136c3a3403b85fa0dba018d279001e3cfc01d886b24ee1ac40188fbf009a0302358d1d5001e3cfc134825f23fa450c02a9233101a125c939403190d649dc0188013001e3cfc8ea825304d2097c088919123fa450c38e8fd100aa01449fa90c7246641fc19f805b034604ec0458889110e4b44452817d0b561ac4934930f24a616bc45346b18a321ac492948b7895e0cf2358d2ff25fa49a425984e70d6249ca453c80d24e52276254845e90d7003c4358f3e91271ca4121486b84da475201dc00f1e7e00ec060d14304be475201dc00f1e7e00ec8c8805f84a6475201dd279001e3cfc72791d504da49dc6d3807d00ea494c2908ff2801f003c02f84b524a600ec02180c123fa076c8ea84cb24ee09548c8806f013604947f984c7168d017e01d8043001e03048fe81db23aa017c0504207a86a027201dc00f018247f48ea803b00bf01bc8c88255101a49da01dc05f24d2003c06091fd03b6131c05281291fe603e444e90c71f7e4754a0c80a120fe011c0d0803b2285017e296800f018247f40ed805f009213049a9405fa3aa3efc08c889d218e48cc218803d09ce229c45b8ff30152017c10380711349081e44e90c71f7e003c06091fd03b64754a0c80a120fe011c09d9143040e0a244358893018922de00780c123fa076c44e90c700d65064050907f008e06844cf9142914f003c8ea84b50996494c93b82552322146428d806f24f211847f9489d818247f400791d500da227425a84c70996494c934927704aa464428c851b06ba49e42c88ff2913b003c8ea93b5008e24648a1489b83a24cfa28ac4cb008e4ed2060d1d5018209448c840c1a3aa030444e429d8df608aa060d1d51c9e1bac12e914280230bf4203836e801f393c0079143008e0304038889b116e4644a1880110e52090c36d82290df620540608011116e46441c99430802322dc8c891d5113649dc06088a7096249a4255923300e2003c8a18047002203e47278225050a1e642308ff304d647f49e3829d0a2a3efa45bc89b116e49da4c2c6410bc9229e0608071001e450c02388a70456247635e92f4914f47540608071113649dc0079143008e229c05048b187d24aba453c26b04aa47f48c883912861226e51680c0830b034428740e7830a0512060c0c124a60044092812b168e3fca060c0e7001e450c0238fbf018208ac1f488a6818349cc929889b24ee122438380c1001e450c02386fd0df648cc93d8815007a4d1c4849341015621cc86348a781ce4abc155889b24ee03040079143008e47544c283c9079a01bc11f80a104860e441b786cb03064daa44dc0c124a6003c8a1801124e6226c23e8483246649a42a784729137393c00791430dd6464402380c123aa229c7f9806b0142226c060925324e6073c86385e70b5e307a453d2531c9e003c8a186eb23221c5402380c1002203e493991d505664e9c12890c723fa21ce03681cf01411bae023806f1b4d05de378822881cf0304929800f2286011c11282290de21bec07380a1073e2052073c00f2286) (ReplayFast.packedGroup 6 0x4ab40ce555b86021eba43dc87b0595556619a833700a208a2aabc62d102955563318c2aaaa70bfc017555186fe469aaa7c7d11021547e33584532a3e167a39bc7370f3d13d6172827507c2198c3a980bd2a22232c47e84f4aa5b0584a96554985ae552416d429ba5620a6c1e9554d85d60bc4623554587ea5512aa5c0752245552603a93f4aa8f1ce43ce554587e631baaa1c8270d1610440fb953b256200a405986d92a830c041e95513aa260ceaa9fc27d0db154f613d953b83ea07dc03980f6aa73013c23154498d161044a7c81f503ee1fbc0399448aa6f00940ce55358f561b629f6c4d527da1332a99c06f047d54c6229850aaa5f0874154552d88a6188c2d2431d863a0f4aa95c68b10a954a605e84f58a6613d2a88c7532a21549e13e80c0aa331884a8c55258eee0372a91c40907a5548613e8746aa3f193c285551d82c21692a8dc7eb29d5546622985a4aa2f1b643fa9515847a0db2a89c3cd05591fd63f587f50db1544605e8296aa1f23f4465432785fa0c9aa86c3e9043e53ee13c82a6a9d71e0c3c386d8a9d31284a7454e589925392459c4971165339e24a8ce6a94319d4a7d549b80fa53aaa43c70320314d2e1ef934aa6b30f9c9ac54818a62526a4c7c67f290d208e10094a0904319bca40417980ce05e201fc03f131d0d5e0a083568ac310dc2b0473d90461cf23d2c8210f4902b60f580aca25b0994896514587f64512a7bc62529ed53ce1f594f2a9cf01c4a7354a58df652929f8c66127e151761f3945ca7c7125c9f142cb807e0b2aa1fc3e1287d25e60338978aa17100c9c440a78df2029a6aac0551aa951ae1f3946a915f130c45749b980fa26e2116c055045954262019488a897512c14855078d0a187c35247d787d605843eb8336a28b19f48a255058fd61fd43ad55038d06102c42c55018cce152c35054ff88120bf40c483910fe20dba0aac78901b900e6054803902a953f634286a6a9f717b495454f98d16104442c463f89ae197c31f54f78c8219249d8c7d3276153d60c4840906d553ce3e6883ca9e30f9ca77c40326b153b61e483bf0eda0aaa3b9c77310814fbe207878910ad4c7e2d988908a0f1fb49f744fb88221a2c06e88590f0a4fba1d6c411263d0d4627d85070ca90d3e1a883ad069d53ae39492df0d1224ee12381f4876f0edc1da893a87570eac1d4893aa91b19ec2ae948d0b7d53a6370891127c5539e25894ce853f1bdc14f8228814f014c0534ad989862b62a72c54f0829538e036813d039206725dcc06f0e4e2ee27eecfc91fba093473854e180264bd2a6fc76d01ad4d960119364a96f12eca5b48b3837a22caa6ecaf102962ba2a6dc6e10899536625294b6a7ff140423942a1809a0a82097c04b025d21ee43d93fea9af06440f054d58392026a150c6f7054208a2a69c39927e953464068336a97f1be4a5f54cf8256010c04f54cd8c42134aa65c07906ba08faa64d3a50899224e03e8892937b448c2f24155937a0552a63c4730a020aaaa62c7ef0bc152ce37a8049097a52ca9a5c14b2695530e3e087aea97f12e4a5f54c1a68216aca5d54bf8b26116aa5ec053273552ee02e8468a9731cfc9ad54b78dea52caa5ac6f5097252ce280845ea963211467054af8d8e1dd2a56c0a901fe0312a51c7232946090aa55c99926021132a04c05b03465022a54c71d0485529e2e7836e92db19b41f5896c90ef16b443b93daa94b0cac11354a38f0e4bd23adc75b0eca1b62a50c1ff15d1527e0ca8199005d527621c843d0a15526e32d84f4a9331d8c3ac86d8a92f1f1c3ea86d8a90f09d40719486a92b1024344819b03e9336633a867919b1524e38d92dea92310240c481f0a91f1a240c581f2a91b1494a45c881129d5226344818b03e9521e172948587fa1dfc94954838812065c0f854818ed2144a1d3c73108d6133214cc64f0c96179214ac299074e0a52a3fd2171e36120491b547d88f6124c774534b8cc21edc41b934b227151ee3a084dea8f318549a351398aba17c42c350878cc6421ca1f50d79d7644e412d90d6a8ef103c16ec7ef0d0e216216cc2dd07920b624bbc65b264225daa3ac7690a1551ce2ae88f6a8df1e24a37547189da478aa37c40f10b551b64e8884ea8d719a4969528f8efe4a3c429546988020b5aa33c7270481260e13a82e5130551961f392d2a8c7190c2f2546180ea08faa2fd01313720db2a13d427138951762028426a2130b0c8848526a8b71eac2b75459a6ee214aa2bc1c711860a4aa2ac39d084d514e03c823ea8670f7417b837b04320c54a198298a8a31bdc113544f8fe2216295ed2bd062d24562a586671229446e332911aa8970ecc18b5447844e1bec37b8842926b1da442048e18632236c47081c7126a18ec2c3544587ce3da2a21c66d07ce48caa1fc7530cc620daa1ac66312ed50ce46f88c689eb135c27a542d8d0650ae2ab86a6a84f25042c3542584764e1aa0bc87912c550563b3875d0db150461fb884ea81f0e149a1540b8a9a423aa00c9d5128a4fe6298869aa7e30f7c3db8832a7d743dc2e053e1819a4f829d4c3ed27514fa63159346a7c3032401753df85fa0cda9e9c64b0a21251e44f8832910b0c644428946a7934b2c1a653bb869a4ddc42753b789ae13ba9d8c1610b454eb634186a4a57f0f7c95f8832a75319a499153a78df2117a9bdc7230481))) (q (ReplayFast.packedGroup 6 0xae64e5881f2b760ae2b4fc3db10695a763f485690bc15a6e76e8edf09123b62b4cc7e90fe650529a2c7252689559e3259566a273052c89c56838d7a5a0a9c9c27505ca4e4a43ac27507ba21d2b4bc4c712155a563bf967e906f0f7c41b45cd8d921732b49c14706311dce1f68772ad230fb41e9568f804a007c07b568d88b2015ab45c37d069918de161910911a218dc43a56898ed6593441e5687860a0db2a2cc2f7062d15b62b687aea6f30fec0bd87df02e24de295fc3fb28b20d4a429c8170f4f1e9c40c47cf8b42168c3e7845e82ff1edc330814b257d05ee33e8852801705fc005817aad0b052c61956838d7e1e2ab40c61b0fee205a919c66d246559fe26b85330a4d59f602180d6acf705c4b325679880659de1f28428aceb1da441d567387e60fdc65e5671887210f4b1d88208edf19bc3b756578f96595a3b7c76f2cdf1f2441d566d8e361b62b35c3c106dd59a63e5883aaccf0efc0fb560f8812583a17ac6250b3d0b3613a83f5057a21d411782f529e904061668100accb0fec3ef93792289578ea4881892bc653d2b31c30307a5598613c92af054e597e026965d8de208aa1d7c305058b1f0c95342c1858a0ebc160542f8fee0644a1788932be955b62a3956cacb74b843279334acb31f3c40c56578c4a204ab2ac7190ff127b602a89ecaca7594c64683851959594e1bd837f1921594600b801f0135593e3e786d8ac9b0aac153964b809a0a72b24c0270032035ab23c98126c95916026804b0665590e1f59454ac830f64149563f80260592aa6d3392a9958f619b8051066958ee014801b01a958e633585130c9e169ab1bc62d09a958d6aa68047066558ce694882f1a4958c628d8feaac5f2184633460d8c1a158c970c45325c156b6109821105ad5536199954d0451545e31695ac90a71f7c429538785fa1f443e2951685930b249c3562d8ac61834b15c66b08a6167ab14c197032600bab13d62500f20b52aa0c8292a81589616d82d52c471c8c9fa530787d649a27c3c66b260d39c6208957a8507004c07b410181660a0a07dc1011ce203ec0838f86ac431d2499950f7a1ee16f2ae6c4092b993ad6aa68eb50665513e205944eaa9b0ccc37d8336a7270ff4071877f0cfe14cc26b9108852f0f8414b9393106d548e17e9522a82f5534a0b8c74aab30cd437b9558a51f19fc947561f817a1d4c14a561d808a0592421c66f1085505e17582e518a9210e3b48842846b08dc11a941685730fe44e588e50572071ab0dc275052158663079288ac2f19ec49689490c73149c31c85c0ac2b18b4b09c73910315846335850aa87f0f84a1f93932a21583e344819b03f10e6e201839aac1b09948a955e3abc60dba376c6f30dda1e52b05cec51d56099476656098f0a215ab03c6510c8e1682b00c68b25554da6b0090e926d23b7ab00d60104b6099c864529b8cfe4a6aa12c18d28490c8e1e68323054d581617982e918e9580e7729159049a43cab00cead049e3b0aaffc689033207e2afec01d047d57ee134826d04a64582afcc2511d8d57de2b487e90f8a556aafac61b0bcd57ce23f8f08abe33b4c77282551e7157be17e836a9fd33b940358fe89dc70ba41188ec29dc33b8c772882f1dc1537ea6f82a4abdb07d403981f6abd726fc4e591449fcb010c04d4e719ce23d2c0898fe4abd3579c688826b1a45579e6878dc304de3752080ce711cb6040476d55e580860272ae2d5c51da5578e3938075048556bead78f96abc315bc32a432186420f4aa1bc06b286d577e8b18ed304c64372aeec06d0339576e9bd946710ad576616d82d50e46575e03793f4abab15dc8f155d39dca54cc8ac55d186520a92951c40d254554363b3950ca55317c495455cf919e239415f8845069557363fb819b06dd572e47f89cb25855726009823eab8f519c455823f00f2179aae2cec1049e3ce2ae1c1710fbe0d3aae0c2bd07660d22adfc68b0822217294ec68b01ba53e40fa81f70eee1f6c0b780df253956f61ed8832ab7718dc42755b987d61f34a7987632ab156de1f58934909b0f645e842b985722132adac7770b3956ce316919cab631f4c0b08338ab5f03ec77a55ad8e72134aad5c76b29e556a63b682a889f703743c084fa82db4aac0b655a78ede210a156c3c90559569606f82bcab471ddc3ed952aa58719fc96155a1809e1682acfc06b00e6077a279c1d303e9055e29e844309e5054e0ab800502a5567626b84672919566e0b082ff2b19554e10a9552ab3309e4207878927de552439392b8a7a719049e95597905609f41e9559587d2087c3e88334aaaf1ce4aab498d830e2632ac9c06b013d26ee20880df137556463e88338ab1f17bc954558d8302159aac5c53708ce149215cc3b305720d2aac4c2ff2545558607a9560ab0f08740ae8338ab0b50d486c9528ab0708c45f255818a8e1672ab9c21d26e5550e06e84110d1655ccaa1557f8f6220caabec7a310f555ee0fb80af2a75550e3c2878107d2104434581f72a76550c057957987d21d9c10f82acaaef01e412155758d164a5aab9c1f72ae302cca9d556f8fe253e2ab6c4530a1d54a633187532a5118fe2ae863eaad7527c0fa55698e7e0a9aab3c4dd2a75217642e807513755596118837f22955126a7c87f128910a6e1e683c30535558e1e683c306695586079802eaabf0564017555d83ea) (q (ReplayFast.packedGroup 6 0x52ac8fa975d0ff6480c8f186e7100247ecaea84e5089224344878995134e5dbc3ab86b90f7e0c2c359965d21fd1ace3fd8803100247ecaea920323c61b9cbae94ab23ea1394224890d132a5dbc3ab86b312124d0438c824922c64344aeb90a30fee05e4bb0576f850a0a2c7e390fea9575d7440187fb2406478c37384c90f261e448ff920129563e5c095976ea95713b401e94ab27f95dbe02194e72b2647b4bb6c5211fd55d7640191e3100247ec38c84792eb95dae8f6847d23c55da68f2847d23b95d9e910847d24815d962338f0a8437010410d5763882207d264dcced29e6326abb0cfc323d95d7e33393acabab5754901575d88fa125c77a89ab23d95d6e332859eaeb345d423e916caeaf3b9c23e8ee89d8f3b2423e8ec69d633ac423e8eb2aeab120488250cda19a028a980c64f0c8a167a228d30108a15d4e335859eaea326e43fb9430a7f715dc9fd563f803e58faba7cf291e6220bc796574d8cca167c32486a4ae97447c23e910eae930f9c41e556b880655aa944c6650c164a22ba3c3a12c2959ee00a8013012e5b2aaf4c2f72cf54cee17e839126753b3632c8afb2bd23b34ba2c7692cd15d0e1f38934ae835b34b9fc21901455cf638d846eae770fb43b494fa8ebf1d7c0605427a7e21edca13573980ea52a2b96d72d093212348d44c57848208fc35e8c56ab1b089411380130d7a4fd23b8c3ed0ee155560ad958caa0f1974aaa52c387fa4b0a2b6c6652a0d0c1e183856ca8970f74a2551fd87f647f22c5c0730b15517e03d945eae6f0fec635517984c209248bc55fbadee57eab6fc7f70bc13fc61fb83f507e631c215bc2b71fbe3fc415a8fe6856f0adcb6f9150a8370f8441941918322506a563d435178d2b165698ac70bda2b12b9ac62d0c3611d2ad8c39f2b61584600e801301b52b4e2f985f915a5039e0ac80e6abf357e48ad82531dcd57e613495f89cc71654b08410d8b260cda07fc0fb020a03fc0868e62ae67047c08c8e52ae6301ec23a571d803a004c06a55398e521b627a8d71d1cf204447a845098a1254e2b97cee708fe3ba2b96d1af090246eab95d1e1090247a2b7fd6ff238e3b74137919c8dff1f4437f5729a2a6117237fc21f0dfd5c9e41a89c107ee24042105725ae1a5c3e77d970f1e4d5c8e03d81f2ae433b7c76b847f1db15c7e35e8474ae3b03fc0828e64ae37193c32285a2ae330f1c0fb5717878e0efc19a413f827e0592b88c20f2e215b4e10096d2aae70fa4153957305555c5631184d2ae2718b4269431da6d20c746ea8d0f2bcf096c6d64ec39d86579aaf4c65d16013b3632d8af89d8757a4134826d1bd515067668ec28a77150429d8af8ae1b5c34911848124855c4610982a6ae1f11fc785570d891a1264903570b8dee1dd2b84cb470a1d039e2b580e6ae0f5c1c5e382eb17815c1e17882e517b55c16a1a8be6ae075184151803aae0311cc22d91110df20ce2b7fd6ff04d209ac79356ff9dda09b48fb56fd8dde5012b7dd6fb173a17d466856fb8bf617b45cf52cda59a20cab7cc65b0cb2309a8a9c05522a50c8e1f48322abf7439c8a8824d1db93b36afd8ecd04aa09ac7624ecdabf63b341288eeeadef5bdc76582491d6d5bde12f825321a55bd6393937d12755bce22f80190db15916b2280da819f033c0174fc58d8a1b4c3ba42ff8dee3f12073c2ff01cd52be35e94aeade3197432d8c2c866335542d083310b3d5bbe606820115ed5bb632e86591869557e025955eadd748d492d848d1e314a2e1f4928aadd31bd422d55398dea54e2b73c0452abe0282b72c3d907b62f4ab05c07121fb011c04f4325808e564a18ec3250639098e13196e521fa093c133960aadcb098c13782592c1543f6757825b2195098e87e96e50496098cb0556e5a2c2093477750fda1fa435412b8eb8adc75b8cb72824f04ce3b2ab72ceb704b6434ab71d12f1e4e09348bf55138d1a208c9938af4a2a70fa402780532a253b0eb71914b22a609bc76156e3adc63b7c12c8ed4adc7096c12b919eadc31b242b756d585fe05640a24c4580e601d4af74b05960a3112666c65d0cb63332622d6d5188a0bbc58942b7856e0acc8c14b0585e62c12b6fc2bb23955b764e09434adb747247c4828f21cd0d2e1f9834aa3f346748af82b523f1425e1fc9352a06b425c76e81a320692c1617382ed16095b661ec83db161d5b5e33a85bcaa6f0074a9b50878ea60f8484356d585d20b8458456d383fa2872b68c01f002605aab27c7c32c9d59a63369668ad9f0b8413a82bead9b3554a28939f0a1d5b2e31292e503cd5b261a382bead271ec4b4956c785ee21d2b62c30907a54e06080938086cb1044ab782dd03390c261b28308ab5f56bc7f5429d853a08ac37b883c8507005414156c3880a59dab60d6512bb95afe023809aaa6b4aaca9a86548ee31dc4b5ec7c910795a567b98e5b04b63e2a184c1410f5a0c229bbc67f01c65a520bdc3fb0fbe05ec9bb9352ad7708fca99807903b95ae6336859ead6f037ca4855cbab961082379c6f30fb125f64be9144a5434a849a142c1a64a0b02b5ad28d05815ace3e9933aad63063c03581e4aad71a24ab556af8efe4de293fc7b724fd5ab63d8883aad57096c8ac56a987f605eab53c689278158e68639451273e08b47ed9638ad4b431ca28883cad47007c0b456a187ce0ffaaddc0510549) (ReplayFast.packedGroup 6 0x17c6f98fbd1f723d4c7c58fa7020a097c1348f6d1f2a11cca528f9f1f761204417908b167d37ce133826d04de3e047b18f85294a2de423987071f1e3e0ca748f8917731a740f94b8381f2152c06c8e5b0212394c3c88e6700be2d0612a8e589677218ca084999873a4d9a4cbc5ad0e221f924adc31110f504be022812e912b10340fa92b503ed221e2a7876d0f351e861f5866924d11d5e20288588d671a1420181f48c0b0cacb2545db995e16bc35a86050f7e4db44ab45d58b4a158c2c7859f0c824d522c7c06d008a50a2062c0c50f423c5a151c5db25b902a623c87350ff61c6440080a90036004c00c82a300a601242c7975104864fd42ea87f50f261e4414080c10e8e5c6c872458f808202a41518049100601542c745d58baa1acc925848724c11ace245849d248117567988f2509063c5a2c7d5df04ae092c76044518d664904909848f24950a8e0548479008220042c7804705465d44228825d0d710a8e054858f08f2011c40080130082175415184508d7347348df847d2369175638c92f48b1f1c6423c80a900262004062875725ea1e82054c7350e3211e440080a90baa1fec020858f10061d5c3d097510d7257e48da46b9892e1ae48c347a1a426125c925475780823c5c77293c504a23b4a2eac8010e321fec39a80410152163c2ea8f312496229c12b91868d73094c8e645d588f21cd440087190ff60104054858f0d72127439a940508be19ac020875709f2175413491be8bab1cd438c92dd25fa1fa42ea85db2c8d1d5e13491c48d733c5c4538ed300820944772458f88f2031421c940508be15c4270858f0906122c7a28f2513c252dc3c88e6f1e823b947a1828d0dc61cec3ab8997134e0974760820f2cba08a418583e90f7e0aac3d0953e8b1f3cc413491cc818b031479884812455031623e848b1e0d02a60208801015203142c7847d1c1246d412e8251221e1bac8b646b38d6648ac23d92608d671194241976688a35d2c89b42a384960974bac9150818b02a438c84790082200406289ab08f2484c925848f2ece533c8df806f04a245d2062c0a90ff620040629213249649647d786e7091e15dc01e97670f261e448df925524ae4ff427684511331031638c8479135502a639a8479008210e4a02845f01520a8c35980c51f8e221c12e86b8818b153c33587350e321db4288879b0552136c10780c48d672cec20a91750d660102445c13b00710a8e054847905451ae656c91be8547278439a845f08721c6402086b901a20a8c7e3888704ba22261259158910f2b6488f46b9967610548ba86b384a246fa054c801008202a42c7c58f23990a8e108806f2bae0a8c3f5950529d61e6a2c7ce3f04a209748c386eb226d0316283965d11621e2a054c479090602a471880410b1e028c5dc80c522f9163e12e91c4818b09448e240a98e6a117c03f804129ca1e442a7895b2b2602a48c985211fc102a61288fe90a424762020c735100620048fd8041015211e4062845f0b1e3bd456c91ed090647d43c8854f2402564cbb6458f891647b445391a704a6458a062d1fb0026012477a849d091647d497f91ec8153010440187fb240620048fd873501523bd426193fb018a163c851806d115e1384261804912b602842a7819f23ea1a543048543127225622c7c803008202a477a8ad923da1cd440091fb0ff6480c26193fb115e012421c87190b1e01ac0378feb22c61c54657819f014a153c28d91f48b1f02840cf8caf0e2a1c348b192010422575ca8d82a289fb01ac04e40c5900601040548ef515b247b439a880123f61fec90184c327f6012407c841522c61c5406290a3195e0d460cf80a4818b03e4020880301523bd4036895a8153200440191fb0d72428c0d8805b018a3e5c01980a9011604448d340a99002200c8fd86b9214602a48f685af036201043fd92030e6a221c445934125f21acc055860522c61c349fd9201097647d402f9630818b200c05491ed008227848fa9631100601044f091f5100247ec35c90a3015247b42d787fb24061cd439c93fb26c625549a086b302f2458c386805f240102a640180410e3212a405480c513c247d4083833d1fd5031603f8f972b5e044c35891f48153200c02088010ff601fc35c91fb214606c42548b83113a138402d873506a247d45a094d90d623e5c8ff8feb006602a40458889112a031414691a686a3200438c87fb10061cd402086b9095201fc8fd90a303622e0c44e852d295650146f9835109fa58642cd435180821cd425488010ff6200c03f86b923f6428c0d88b83280a1c6444e94ab0b1e19ac6f995d506a258662ed846eabab1cd438c851125ba4bf426d87e926c952ae03f91fb214606c45c194050cd658642374b83a406014c02a833903c6412c87f831317054fee2b8857b280a014c82546b9900643448b1880304a6469a020c80300823bd48d3811b0d714d8e0d885af0c091ae640191a723c620048fd87fb2406010477a93e31226223c01b975d04a6458c9b1805b0d714d8e04581b10d73434485140419006469c401880123f652ac8fa869500811ace38a936280831fec401880123f6575490191e30dce5d74a5591f500823e5c2738449121a24e408c85428083200ca5591f52eba1fec8f1880123f6010c35991ff24060a8487f80410492458c86890a30d2a06b49fd46b39006))))) (q (q (q (ReplayFast.packedGroup 6 0xf4432988290c9a0f2c3238827079e083c21884710dc212641b58f4b268a1b6438087210d76016403d807700e211b4685837505be341c6868d2b1a4e0d1c15d820918da31c411c87790fba504a35dc4710932083c1b58f4b08f2125424886bb1ee334347b7c2551a1d1aee107843b1e960f4432983cf0ca2011cb0582290d764ed49ee8145005e4f8405b81291e87374412a8db48d77374c12a8db68b9f4f740ed833686d711c424a849908f21bec37b86bd0dc210c41e583cf067a247402c807b00fa01c46858d0d1a4234946948d070e123d0c693873b05761aec695880506d6173a35dc2090f460d1c35d88bd04712cdeb198d2c88e33d9423c84711a4601c448e8f6508e2348c23c8071008e0284b05843b1056194c414864d0796191c1e7820f1e964d1436c822b1b72391c3908f671c4a123c71993b503b6365c1b78deb068a2cda7b3c209061602840cf843107a2194c1e78651025204ac6b18d49016e018401796e7027205146be8039276a15e47194f65841e1bc46984471892e124c23c8e251c663d942388f6728623db66dc82531ba93d9e40283cb079e4f141ba4f6588f211c46f583cb079e3d8412b8db88b9f20a441387250b9d3d86a1894a713713d4e559855513ed256e7228dff1c8e35f43d1895a9e9720ac414843b2a713d263a5800712fd04365a3859502192da60288b689e8f11fc1654f458dc212649854ec180aa0f441e28ec0961720ac4138b0a9e8720ac1e883cb104e1c8423082d50f153b0601894b5055534c64158829087659b201ac13d039a0672019c033006a34c2737c10d168d39ae276844c8b9f173c3fc4e69891a12646fb4e599c6612346904e579c1212046964e539a56386c2408e069c7f34346d984811b6137ce6f98d211c2212046fe4df39be634542458df69be711f424b8d189a8335046fe84911c41350624a849b1bf131ae2e88fce97731fcc2f04b83970612142488df69707382c23f8df8968319341e58b3e855f0abc1554b379baa36e41e883cb05ae390c15a8b36967f04a40fb4b379baa37ac1e283cb084610646354b2b8c9a0f2c0fa4b159b6a01a47054b0f8c9a0f2c0fb4b0b8e421e2a4c8c1c9270924ee38f878a8f4f20ac414820f08721bf436c46cf8e0e1c246d944159c2637fc2408d2285a71b8436f8e0485a3139437294c90a85091e1f3883e840f15442a585570f1e1e4406c8b3f048e3ee47c58e6722523e9c1038f5305a23db414582d302122c2a169c0d91f163db4169825d1f290b4e16980491f3e11f47d981db01490b4e16984151ef50b4e1248f8a85a33e2c2ab85510d9e3dec02382511f2a325ca2642078f22091c2ab854b01b2154459f8e67040e03641928f7b1f1609247b64247967e155c2a580d90f1e154412382d305a21e9c72984611cc211fc72f847304c2395a3d3ce691cde1e9c730847f0912397c73284730d3e52fc72b8e6b10760a2c0848b0e8f4f4f145a042d185a20b4c59f85570a96036412385512a162e0c59582ed16150b4659f85570a96036416982470aa21e9c12a8e5905a22e0c58a47a7967e155c2a580d90f1e0b4c73482470aa22e0c5858b3705c63b02169c5570a96036459f82470aa20b4c3d380d904aa09841928f609217242c23f84891f39242e7cc84951f491e9e16985510aae152c06c8b3f048e1e3c3d39129121611cc13082551ec1242e485847f04aa3dda3d3c5570a9603643d38f7c921709547bc47a78f4e09547a447a78aae152c2a882550f4e3dfa169c5512252155c2a580d9167e091c3c782070d9e0b4c1308f471ede3dc43d3c41f02123d0a169c7a708fe0b4a3d3c6cf04c23d9a367c06f21f90b4e20a8047009209847b242478f1e155c2a585511cb63e3436e91291f0a0b4c7b9806f048e11fc2448f831f12012404e861f08b9091e2a891291f0a155c2a587910f1e3e3436e82d31ee6081c7a580630e4601bc36787a71f121a7412381f68f4f1c8c38385eb0e5a261c9a0846927b616ac7c8937d28820da43c487a6840f01bc2c882d125de081a367c7071ebe37cc391869d12750b4e8948f850e12350471f8f451f121a744858f571f523d7c5dc81f5034204ec1698409082226442d585bb0d9e3e427d4d35f1f113d168948f850e1238fc34685eb0e5a261c9a080ab1ebe1a1435286651e8a027422e819f03923e0c7e68f569e8b011c1278f629c7f01b40358f5f177237ce7c48d47a79e02aa6a0d1291f0a34e423f84891f063e24024869d0d3e027c22e801d0b12448432a4b3f8aae152c06c87911be62cfc7c5825b1ee52cfe13685510a96155c3c7879101b22cfc6a08fb91f7a046c20f8f429a83123471f4b3f8aae152c06c87910f1e154459f8f450e42449c237801d00261a048908d411a92351c7d984971f523e7a6a3c69f0b95350624c84a11a8e1a7c305845d1a82172a6a3c6811f3a351c7d4c45d08be166c7c7c6f925113d167d38f4509423e9259fcdf30aae152c06c87910f1e154408d8b0b166e3e3c3a98b3f28d60bb45954f8f9f723df612a8f7c9be7155c2a580d90f221e3c2a893c51be53d167d48faf0aae152c2a8869f0236107c7a184991f3211cca5f8f671f5620ec1458b0f905e2c3a7a1cb0b166e3b06595875328d62cfa71fcfb91f7a12042458f9f1f6652fc239869f1f763db441d882f0516046c5874df38e46) (ReplayFast.packedGroup 6 0x15f42b985810e5a26244c3898b25a24d044ee8d0919fe00dca5d94db0b5616dc26b862f11221a342ab892f0b9e07dc94f80df10ce361e422852696732e9c3708b2b03a61aec4058711086600943238651089213cc2d38b3919db34a46848ce192220b2a59cd30b167253044844449804a1af437b8b79089234a412d8dbe88931b843d1872d13124b449b68f45089e11243dd8f491a492e9e0188b2b03a61aec4058711004a191c3288e451a461b9c3d18ce11212243c9a089a7297616ac6768b390b4e13cc37b8e411c9220bc3dd4b39974e18bc0418557167133b62b8858116d235f2670c6e7004a0b2c9858d7d0ae22da264dd3cf12f131760188e33166e22dc5a0cd2104da374a59bc031166e38cc6f4826b1ba5147e28f88f6966f00c47618b0f8c9a0f2c35d81f4932337841358dc8916f011c6fe86e10e2200943238651085a167c71b872d1312261c96893411e8e25e46bd8d9506522642451cdd5004a24249a0897904a6365c35d8d22913304a419246bb808e131c9da45cf9ca238247a38d8689e7014445b40318e7200c4279872f0de200944158829078a0f2c4128827041e1b642e78acd13f62b3cb2f808314420e7c2128ab305e621846ef44f38f2200c458781270b9e1c742798dd904a636f2279c793161e009409386530c8e144c09383d1078a0aac412882709e61dfc6768ce118ba0b843a98dd68b9f1bc441583d110520f1410786d90f26006c155822889e703c45ee40318f260dac0188d2486d71bc44158829008e13247e38153013e1cbc9b2415387a20f142e740319a2a1b940188d291a2a1bc441588290c8e2094328820f02a634ac38c88010db234b42cf8d212c6615dc56b41539a52345401287a302a6342402889192cba0c2c1b544158e661b621b5c7db104e34b44099633098a326c3c888451a4d054e69482cb0b02243c4d38b370f7500c668a802513be201c6848d2110121fec6888d2b0b5a3f2a012c02508f2105423984f300620dac397815286d70dac24384811bf10dae68e847b1a29054e0128479082a11cc279836b1be600c43788e57101a201c107882910561b641e283cb104a1e4c21281531a1e3444b19841b157d13ce0128479082a11cc1b580310de237cc4008e53105620a44128827041e34646fb84931c161e4470b8e1f108a13cc38e86d9100e1e4c5738e19105e3852279c02508f21054239836b1a3238fc1298dce882b00c420a87a70e321c744f68479168e00941b5864d07960f3c328803312320584479836d0bc213cc35d8d2b091638e235dc6bb1a42344468685ad038a0d0c5cb46bb891637a412b8db689e734646d982571bc91056018802506d60f141e58df3018e20047298791082a346470b8dcf023610a44138e1f108a107c2a78b34882b031c2a580c70a9e0094018836b1be6031c72b83cb078a10a43c888011ca62e0c32683cb104e13cc0a98d271a1e3444422841b1831054e2408dc904d23782063c6530c8e1434150850a80670f1432383cf0ca21f4ca6885a280631aec012836b08f210546918e131aaa27b42398b470916121c142830b09c215c472c8e25006216546a48d7d0066043c0da80c702a6228c44c46bb804a0dac23c8e69168e1aec5a0848d094218947084b419a3212243128d208d770dac0128e6908f22d1c5a093ff0d763de468c84890c3a34827bcc825091a128470a8e110b26165470c8d731c3e06d44178b5e9cd339a468c847f1a291aee35d8b831edf0f141e5842897074c9ca898afe8d770dac0128b4108f20f441e286bb1be6355423980d1298d2d069a78d1d091a382a35dc36b004a4d3c35d848d08fe345401c8d1c8d770dac012934f1a32382c24c80391bed173e09582aa88e314646b3406180da07e201ccec11aa90096012806d00d60f2c32681f8804b011c1b580250d8608ac23c80a1013e10e45a08479078a0f3c2388b830b9e201c7098dff08f63892012c479008e027c05083d10ca60f141e7803900c2009435d8f7913d9009632983d108f2011c04f803900c20094050836b078a0f3c107847127ba076c7b793e11d6a08927b7c04708f202841b5865307a2027c01c806108e2076c9da83cb016e03ac7b097032bde3dbc7bd847b1b6637941288dce9ef70f141e584231b6237246f08d9108320d045fe4f6f9ba2379c6a0c2511b690186a678129016d00e602384790142067c04f836b07a20f141e583cf0ca2083c01781391a821aeca6781291ec20c2cb738145039e060cb1a962505565aeca5980391ba637a41288db680733dbc6d98d431abe37dc6b9820900c210c42bc80389edf11f46d88dc904a2378235dc479008e02841b586470ca211c44f693b1168d11c623886bb1c2211ec71046bb891e11f470544719bee37e42418dfc86d711e435d8471008e01c4050960b08760f44329820f06d6539c09480b7005e3d8407393949ec30f441e2822504561bdc1554d41a76a4f740a2436b88f20dac35d84711eee011c03880a107960f3c7b78d41276a076c7b08de104b236c27b7c4790d7611c4b0583d1078a3dba7bcd3bd0b9d3ddeb058f6507a20f146ff8f6f9aaa4c6423946bb86d63d9435d8dff0ef33d9410786fd1e963db235dc36b08f209b412d86bb278a36c235dc20f0dfa3d2c6d64471841e0dac68a86fd08db3d2c6868f651ede348a1b5c43b1056)) (q (ReplayFast.packedGroup 6 0x176e20a811f000211944788dd51a92146c6b1805f1b72094c1288d231bd601ac09296bf0bb60c92478c11f082a238e35d851b0e0e00946b288a31ab21c8c136826b1a0e356ca208b791ad2353c84289788d770004232805f116601344718dad04da09ac68686bb1b5d238e026800108ca096c12a82591a1e370c35dc06b024a1aecb5f48b39a72095469b4415882a00043cf44158846146c01e811f004a1bdc0858dd51c92046420a8d6300be36e220ac4230002031c0128647104a209c328825304a2348c6f5842d09e6105472285a71afa11342c0890d19e633c449c885f0a85228e6b18d5904aa355a08fc4230002031c012882b104a083c28c811f1c960a8437b87751a9a139c4518e4302171c1c08548a3905221dc397941490ef1ce4561411f8a32108c01286e509ca21dc693805d006e113448992d1111e26244518dd9023e09a4129808b1bde36f448c8fd11b06068c6cc48a39c861c1c80c48778e92146400080c70f320f441e28fc70a36359c1558815808e15fe09293728aeb0c2cabe4423800237e42bf8dff0aea38043c684228aeb00046fc84230aea1d242bf8dff0de220ac1e88829078a083c38b86d9003608a4155857f1bfe1bc4107882910561c5c36c801b045608a402f8db10002031c1e88dc904a6345409295728aeb00042ba8df88dcf0d744ce46bb813e176e0ed84cc8aff00046fc85190a36380c6ae805f0b6d15d628d8d5c8847146470140ab905220943ec88070ff620241858e211c5a379c2bc80aa806320ac414820f0061105637086e71c890e3639c84cc83c700f473541d98a3635920a9c51b1a5d00c63788414800307642f5803108ca00944148825000213440a98dff1a4601741c686fb13be581c6be87d9116606f42bc832b03c621dc6f58e4704ae43446dc438d8062054c6ff80011a4607640128e450aee4f8c484890f26824be496d93631c8e365c8688f6c82a700042bf803103b217ac0008829104a3b0c0a986fb13be0b4e19596070fb1054e01881d900021c1c76186e1004a054c37b84f319da09b4a748dda82a707642f586510c8e167c018800108ca1344383802502a634a41368dda82a700fc412857719ca20bca748d2c807f34941368dd680030764018800113be10b401f82d302a635bc1358d6c85a700c40ec800113be10b44c8803e82a7009401881d90002277c216803f0e0e165a01fc5eb2c0e37fc6be8579007d02ae0df85ad11c621da01fcdeb0bd60f1432683cb0c8e392421386a50d2e10746694001808e07642f58031004a20a41e28647104e0f3c328859f000237fc72286e70aee02ac6f582d31b2e108c19b8d7d12b608ac112803f037e3f2c18886bd0dee243c7e685ab0ff2054c478833f164208041c64423808e072499c42d39bd615dc37385eb08ca0f1432683cb0ca205bc2d781b30bc6176c1c2842319a102ae3738025089235f401f890f25f220546cb85af21f500060ec85eb0ca2191c2cf8047004a0f441e5870705a6000470288a30156366c2ba86bb1b7e09546ed4575800215d2451c025122e4b4401f8d850aea1126279832908921bdc0a98fda80030b4c38381d9004a351c00088a3116f22dc6d7826b1b5922de12c82551b85228e40a8d8b04aa363240ac04700da073c64b85cf8aaa02822dbcdb104aa3722000c1d905a61c1c2f586510c8e167c012806f0b6e0004055891b12ce173c2bb857b1c0e35c43d18997067e0d14aeb8de10d7a13ca2e7c5af0c9a11942f586510bc2011c0128caf102a338a000c64d08ca07642f586510c8e167c16985b70bc201bc023802507a20f2c2e786bb1b3a36442d6857719c6000440ac19f0aaa026a000c5ad000221da35dc06f192e0d7409496252a65173e0ec85eb05a616dc01888148b6f1c1c0ec8025288243442db80ab1b1e09ac6c645b78e0e00949e741d983b22cda2bacdf104d6376a0ecc57503b216dc0188e47161e34ac1368ddc8b6f20142ba457d898e054c05245758062119471987071c6615d45a08dfd004a191c3288047085a167c71b857d1af6506419481d52d4515f63708ce08aeb37f471986e1004a191c328855509a210b42cf8e37089233846bd4449808e0ca40ea965102d107660188465166e15d40ec8e33116e13420ecc575166e1c440188433004a202c26385b70afa348c69486e10e5a26244c392d126823d1c4bc8d091a1613cc0ec8b690ae211222becb370aea173c32683cb0afa07d22e7cb370aea16dc4058711006200942e78e451afa1b9c3d182cb0b0224244879341134e25e4a5d8d970b56074c43d87bb1c920c2c4178e410dee228c1158db9002e004c1ae819c8b9f202c38886e10b9e2624968802504da1aec1658dda8d7709b46b645b7806237fc263857f9a2a09b46e4457d83a618845b44575966e1c4401880250c8e194462e880b0aea37fc70282d30e5a1e8c4c4898726da4d044bc8d910d763454a5d857d0ae2169c3dd84f30dee38044178e088afb16ac35d8d1503a600944138b690c5e35c42ab81b5253e2eac5cc87df072e2e4a2bac80b0e22009459586bb03a62e9c3708b390ae22da42be8d291b0a00dc2bf85750b9e26244c392d1268216dca6d45cf804a1cb22dbcd030e2214b440d864d0796209ca5d85b709ae22444978e5103ee06d406f8d87175515f62b886e10e2214b440d864d0796) (q (ReplayFast.packedGroup 6 0xc601f80011eca08347b64001800200c401f80011bee00dc003852d018e009410786f10232385437284e5089a24344ca8153050a50340f18e1682a700046fb800702323854272803f006e0094372844d12121bc4218882b1052083c7eb817700361b6438e82d31b66386412b832b1bc900fe003852d018e000401283d1078a083c01f86f11eca37dc68c8fc70232385415584e503c6385c40a815283c720ac414871710ee1b6208cc0011eca37dc37880070a5a031c012882b1052209c10782a10f1a350c70b84e71c3e21dc36c87190e6252c470d403f807e04620a9c51d1abd04660008031800e384c01880011bee1b84003852d018e009415081531a86373c142803d09ce0c3448692d1112e2624a568d5f00ea017c70b87030e5901d612a8db2807f083c01f811900ea349437b8f4b1ee1076612a8d0c80eb001c296807103c607641058e4b0e42375c12a8dbb04d637b403a93ed2845082e21d882b1052083c37b8f4b0db21c846ec82551b79078e10781e31c021bdc7a585b683c7009438180070dc21cb44c492d1061a011c29680c7041e078c15086f71e9622ca0f1cd4b0afe14746b241d9808e19341e584b5276a07d208cc03f0876001c29680c7004a20ac1e888290796191c328820f1c8237fc69182a10dee35247a586d91baa139c6dc87210232390c16b82b518ee2c5c25a846b013209447198c7f16e637ac2f881e30b3e31f203ac64d0ca250744de403f800e1d24018c52d0f3d001e000800700621d2401f81d90416384c03a8d2284173d941b58d1883b300fc00380310002009441588290c8e2094328820f03b237dc70984310dca1bc4105891903c635cc2d38e190596160448482d30db22b5c4178e1e85a71c0438b87190e3a385c70d8db30e761e8c104886c841700046f2800104d2373a0ecc007007e3d946ea807f1d86094c1058db8807f001c0ec803e815701b4a6a403f8e56000401f80ab1bca09ac6e740ab80ea3b0a01fc03f00ea343c10580aa807f00c436e8001004a346401f92d113121cb438286cf2882386a0ecc001023e001c0ec820b041b09b4af341d980fe07620f1c829104a1bec4ef81e280c3011c32683cb2b26018404f40758c9a0f2c03a420b8c9a1944394943100fa50741af92f525be12b42f241d98e563b0a01fc0011bee00c43a480250c8e19442168e19059635cc22481d50652167c2be8fda80630004012803f1bee385437b8dcf0f26384c0ec8d19008e08ac185826b1bca10b41948e19006235ca0ecc7931c26047e1368dce807f083c21d8f65007e37fc72086f71e9637546dc82531a46011c03884b12c163d9c115403f841e047c7a586f7278a12c401f411f8c9a0f2c0558dad04b601d468740ab8c9a0f2c12a826d1a1a01d62588b3f2c15001e000820f1c163d9471280071c4e1bdc7a58f42800f00047058f651c4a07640008e0b1eca38940558e2b00ea0a146fc86e11a02009440d811f1b6a50c403e941d067e0d7c6c98e2d0f461c140038e291ba21cb44c393f30fca16ac2d894231c4212d41368d1c800f1c143d186e108621ceca4393a11312261c424884713264b444bf93f3281a1d541058007041a1f9427184eb10623cfc227411f8002382c7b28e25015638ac03a82851bf21b8401282d3044210542118e290e76521c4c48993023e1d52211c43b0c9a083c44a8b0a882b3d9471287090dc200946708d7685a73d94712870904121b84218843b004a20ac32988290c9a191c107934509e61b647168d770e421e8c16592831c5102ae0008e0b1eca38944148825041e1bec4ef8f4b0156078e40582d2815736d412c8de680eb00047058f651c4a031c01283c5079e083c03a8d4502a6389c0558e2b0df6277ca5290c71e9658d46da825b1a3902ae05581d882a720ac412970a815737e437084ed03c64b444c4811f02a6201405541538f6237e432388250ca238842cf857719e1047e4178e30815738b4382872c80eb00047058f651c4a37e4012804d273e08a418586fb1c5601d419480311aed01d60008e0b1eca076471240318dc20b2c43d92d10d6a3542000c0010846047c0188e2500ea38ac0a980aa83b3379c1358dd082a7009415086f71ba209b413582551a3a379c6da8047288213cc7b08e2d0aea35da055c00100621e6408f8001084600c471286e10e0e00946e8826d04d6095468e8de71b6a51043918e2d16f2326c6c940759ba209b41358d1d085a379a018c11f0846000401286f10062277c6bb80ab100e581a018c001023e009437881530f1a38a42908d61105620a410780310e3a01d49fa86d9003608ac1c98e311ba20f141e581d88063047c0008e2b02a61e347148dd1084600941e883cb0c8e19446da82d7056a09446f389191aee169c2c08c79152600c20a9c0010f36047c0008e270de2009441583d110520f141e5820f0e2e1b6400d81771ba20aac718815303b3379c212841b0e722aca0a9c11f0846000432388250ca224643028d770b4e38ac2c0882f15ad047e2118001018e00944158829041e047c0a986f10e2e1b6400d81770f1a0f441e282ab03b2139443b41d98036375c0ec805f1b76094c2bf8d2482a7108c20a84e509ce054c72082a11a91054e08f8423082a139c35d85db0542054a2edc11f0846105427388e2882b047c20a85db0542352428d86bb1a5d) (ReplayFast.packedGroup 6 0xa424084490cce155c06b8f9d021e27a2224c43d087e1a1432a442588763c2c21c8efb1be610542248425003600a42a58edd022a035c73244498aae1052212c42308ce2812211d11b0d02280495584430cce27f220ac43b0872105477d8f0b08f63c6220ac43b087210542438493240d105621d8439242a120491a436b94921b2c361843b0046006c0ff8201142a27a4a448a6906fe0dac1cf93f504560e3452b8467249645d488f880d049e49421c6c43b08721ce4316809909a10dae21d91fb23da18b42338a5686bf186c6494359887610fcb6f42d38cce52720ecc1d9087610e4169431d893257ca169c2d31dee120c77c42d3891e11f478441d9892e0762165c3e313310ad620681f4855f10ec21c85550719091e21d843f2989090e208820d87c610a2105c439087e5d6a0f1c8270d064aaa0ecc43b087212742459204818f006c9b2876d1a423b740ec8eb7018e597476595ab03c6094477641e388723bec19589191e5a1694745974f0b022b5a0ecc43b1e161db410b825d2dee3bb412193f506be2de4404973b1e5e3a7c2f3974f0b762b720bbc4812371054e18684911221047e37587930551046638284950b2d04361ac93b8818f084436c936500362cc203ac1cf2bb9018634286a4807f00fc08d81091cf100fe7f381031db900e6b9697208063098401840338c4a1692018c02504ca466a012d1f104ba470a003c669048d00060038033004a379c6e8800104d63892000c033000e00046e880251bce1e9c38e8d40804b00c400380331c4200044f6830b0f4e1bf46aa80250c8e194419584f31c56168c6bb82cf0af600e471286df0b3a1c84391871f1c162c540308e2c807300c400089ed06561bf427986470ca2168c5a387330f4d00ce019800113da00e43e9803e80ab27b43e98b468073000401880390dfa13cc32386510b462d1c01fc547059d00e60008033097612f4761403380020f1437e8d5507a24ffc1574031800227b41e283cf006200cc25c810c806700e400380331c4900e6018800113da0f141e784bf11e639ba019c007007200cc71540398062001c6f38001277a09bc68e40338062001c6f380010f4e27b46aa83c5079e1ec419b8595168e0b3c0198e290e4609646da40338e561ddcac04031800e00043d3870113da00941958033007238ac36f872d0072001c00089ed065638ac01987a700621c9c71686df0f461bf4185898926da1efc2b893491a3a09b46e8403980720002019c0010f4e00c438e80071aaa3b047124031800e00046aa8ec1006220347124031800e00046aa8ec11e85001e00089ed1aaa01541e283cf0a5a00c4003803309824ef42ca8473066e076c05080a500d603440994033806600043d38075007e1c9c45b403f80ea001c019872b007e000203ac0070062000437e86470ca210b40f1400780661cac0008d550dfa10e44158829168e0b3c003935b2b01001e00082cf168e00cc3958d552b02000416786fd00624d240038d5500ea1db471a407580021bf401885e90f4e1c7c1678033000e1c046aa802500ea10b445b407580ea1db472640758dbe1cb43b689871c2a36ec007934100d24f6a030c7a327b64dbc3df40338062001c00086fd1aaa191c3288061098613047208033085a13cc2d1876d059d00ce018800100c2130c6ea80331c261bf421c882b105237ac1288db926b6031a030c031000227b46aa8473168e01d41e883c5023205840304119878a0f3c3e9833680eb00045a3847300621bf46aa83d1078a194421684f3262e076c030d319014900ce000844109563dda018c00100620184019877900021e9c709871d1b9e094c6d9403380c200c408f820f00021bf47a5872b0066018600080310dfa083c2368d18806314b44158001087220a437e803126b61e9c38e879c806300043d3803108ca001c2968d5500c21c5c720876d023211ca030c0070002355428c8e4b1c861ce43b68472806705dc4f640318e5600044f681771ee1001e29680010f4e1d24003803300c200c468c8007006601846918d0f03b2001c03080010dfa10e4415882926b6054a030c033000235543a483d1078a0aac3d382b500c21c8c1058e1300ea373a105c061000235543a483d1078a0aac10587a70e4600cc28d88a280c300046aa874907a20f141558061041a082e00089ed00aa10e41e78651041e082a030c0011aaa1d241e883c505560ad40308e16856b00046aa84ab2c16034423940618e9200046aa83d1078a0aac0008061095627b402a8439079e1944107851d1abe082e0358125015e026c984898d2abe0512030c0011aaa11cc0688060806700046aa874907a20f1415580070f4e27b47b287170416130c4578b4701a202940b08032841b146c238420b9a32054e28c8d26807f4c444f640078e92001c29680010f4e00fc00087a70e5e00046aa83d1078a0aac03f852d0f4e19341e584d30f3211cc3c3815283c713cc2d1417780fe0f441e58ec304da0c720a9c0d12af5001e00080070e92188499982ce8233533416740c78a32390a01fcf6500631c843cc40078c9a0f2c0fa83c500022d1c2c989ed079e194c3a4852d08e6398c19b81d30c3a00041e28b470b2627b41e786530e9214b42398e63066e3554323851101a20e745c14001800e14b401f807f00023d94018872900fa4f1496f861909a9)))) (q (q (ReplayFast.packedGroup 6 0x106435c445188a211f4244923088a310ec21c9213092a4942227c43b08725daa217c11f08761074217841f233110be21c847d072b107c8cb421ba37612548d44191823e064424a843b08fa123c91b843908a20e5420e91e4832310ec21c8451023e086c0c883958036008c0638479023e10ec21c88732832202440185e70b4a1aa421141918322106c8d484832355086e21d84390436482424d9204843712242419216832310ec21c97690906476a0bbc40d2911047e06384790d961b0c21d8023003602840c880010456086c1cf811f23ce2cc4128916e823f1b0c00d81910456008c0638479014205dc1cf821b04520fa4000809f072a533c09487910f2610ac08f92af085e09448fd91f9083e2a42217d1830a423f7a1cac4790036008c06380a10322086c361822b0d960e7c1ca847b000247bc598825122ed0e56361801b0d960004011843923be2cc4128916682ef086c0c880010036008c36586c308722cc40bb922304aa459a0bbc0c70036008c23c809f08720e540bb8129299e064400086c30d962cc410d80a104560c2c0cf842f08fe45fc7d98fef041201a412891f7039e10b419490c124da41cc2c0888a872b006c0c8800100461b0c365843b1662086c921825522dd086e21d843904360a261ca91b88437006c01180c708f2027c21d84392372086c09487911fce14848e54191887606448dc847908760644889801b0046031c05086cb0876008c124825d22de534c8f34191887206441448395a38e11fc8d64289832210e4144821b08f2006c01180c7013e10e4a6787930a9e0aa47c491ad089e4722144c4790322008c0638289299e1e4cb6d42898872086e8e0847b235906460c8821b0f260a2210dc01b0046031c23c80a1013e10e40bb812904361b2c011912f049245fca4893f48323006c01180c708f20284365843d087206442358177299e0aa4236821b1c66488c897926b1f66092412e84ed22fe47dc54193f5278e0e44963839507dd11b621d843908da11fc485828d244911b6897828b24d511ae0c887910513006c01180c708f20284365843b087211ac23d89c3051209241cc93f522cd11ae36580230146092412e917729a647ba0c8c0c708f2008c3cd94cf05520642144d10504ba477a0c8c4790d9610e410d846b0036008c06380a1013e04a42a78289049209740c8916729a6477a144d1330a423f4a0c8c24904ba064414582891f69064623c86cb0036008c06380a1087610e4541846708862a1c54281910baa4fd4404915e88d7006c0118479018e027c21c8799244644bc93594cf0a9e0a2c1548fb3089f13b4541421b88fe0984882417782ee485423f925a82ef121423d9222818f031c0bb821b04be113a10dc4390876031c36186cb02ee086c6f9802300362cc4235848104a645ba235c43904a6459a227c21b018e10ec21c9755222505de10d80c7087610e40bb91ac889300b400d81628437031c24b848b087210ec1058df30046006c8d4825304be45946d3910084175c3424584a1092e48220ecc6870ca9031e063882d03b21b0c016801b087210541058efb08e21e4c3c894f31e523b74795822b02d61b9439d8eb71d160a2c3aa899b10fa086c12e83131dda2024796420b818e10ec21c81d90d86006c2248793041653cc11588091d625d5c227847d04ba3b5a227c25d1db1112621d843908920d6623e84891df9082e10580c7082a108c0ec86cb0d8610ec011801b087210fc3c994f3107608ac3208eb10bc20d6440193f52eae092c76344158f9611aa063c1d9041610ec063841515c6091c56d976515b610ec21c80dd0f22119c22444158416031c570843b087203140ec844f082a11f42448efd0f261e4477f8f01105e211478187fb1e09113e10580c715c210ec21c80c503b211c43c987912e9e3cac3fd88451e5d105621d84391dee125478687930f223c3c788882f108a3c4c3fd8f14818f10ec21c80c5018e217c236844f082a2b7a227c46d089e10ec21c80c510be076427184710f265d3c404842a89c71b2c21d8023087217fc51883a103225d5c9fa8aaf1d8e0dec1188aa505962a5a236c44f080a091c23685f30bfe4cbc514446d83b211c43c987912e9e1fec42b444f887610e4062885f10ca2b041238abb082b17ccbb240c7887610e406280c7157e218c57384150be611b220ac43b0872031420f8edc818f076436886cb0d861b5420a84711dba113c2a780c714160bbc545444f88e210e477d802d0036113c997842b10120e740b185a4882b1b2c21d8023087217cc2ff8add145e06441d093f5155a5d5c763837b04622a841658a9483b3076420a4471887610e4b87446d848e2b72235c439087e5ae2227cad708862b42211cad315b617bc56a42478d0e091a105c4390416108c245847d0876076406284891dfa10fc2ab8ed7083e113c4fb842b08ce281434088030bc1113e2ab854b0872006c08481151ce64dcc72f44499dee109624a8f0c8847082c0ec843b087203142118557087610e424b81c32352046c20f89f7265e278a211c43b0872031410581d90aae37cc77b8ed9083e109421189f7140a4cbc2fb89e2884b10ec2ab854b0036042408a8e7526e63982105c439087637cc20a80c5084a155c21d84390892481cb86854b2372046c20f89fd13ee110c2158a011012082a224c4390036) (q (ReplayFast.packedGroup 6 0x113c21796d31ea607fc510855513c520c61fb83fb155115fe33c82f504521e9c27587910a5a20c434d844f14a208042bf4831903e1ddc4b78971139624b4428884b07620fdc55a8abb09ae4c7c29142f585ea0f8c01886d10d9647543c54705a1e611268a0825521b90bd617a8449116515f633c884a88931124114857d106213ac3c8852d0eee19e41fb8851040227544a2869b089e15fe38289e88afb13ac3c7852d0eee59a4224867907ee214410089d513d2298c4a28555265a295a224c03114f90bd615784eb0a5a08a4018877705ea20c42be8a2f143a28c433c844910a20fec7ec8a1a889328641ef8439139e27544e0894527e220cc34d8a270f6217ac22485a48afb08a417a84eb0d1a00b400d857d0372058c2bf457d84520bd4275868d0af90bd6275878f2cd20bd450a8a63148629442fd814b2d425d2483c8a4910160df482544eb8062091c528886314f9091e01886d10d961e2c975824688d70bbc10c8f62848f00c444f8a76845300c436886cb0d8610ec011801b0872225c114854f0f22151c3c7878b09d611ac45188f11416027c01c82ef048e2a2a275c031105a217c45188f1141e1b0c21d8023003610e404f803905de2a3c123c3e504f2266411582a68453225c436803109d6228c12387390f3e1db4114889f90be29f2114c01b0d8608a40518a8b043200941ce8aa0848f13ac53b8031112e13ac451932f0062225c27588f1018e21b4011801b113e028404482470f1a201c78e882f1e4123c6566885f159d227e517885f1461225e2358a770cba00c453e867910da10ec21c88f1113e1d243b6878d146e225c1f08a57106a13344e485eb263523c62a7887d13d2285410088b3a65e294244fc43d0872142c287889f01a221f44f48a15040222cc528489f8c8200c436886cb11e258ea436c0310da21b2c21e84390a5a227c285864110da23c63c588e381e2449245bc0f103ed22ce1f294ee913f1e343b687490a5a13ac01887770da21b2c21d802d087221b453e8a77146e1e2c33c885f0cba0f84078840d0a6a20d452b89bf099e272c42883f714a207c4228889e9147228c57388651581228e431885f157d227e21591d500ea0f0c1ae82d4912f10ec21c9221248211fc933489583224f1c881488b80020f441e282a690fb07f44f4487b81e22ea2372c9e3145e288cac28a168bb719645314247887610e4123947f08fe10562468ef886d72004a7c40318062176a123c43b0872481418e9236806300c4157811f823e091c3128414848f047c3728247071a2b143458411175207d452b8a6914c6297406f816f0a6a567208fc247071a047c562836a823f189408f436b94ee00c443284112ade0daa43bc4670886484a123c61b048d21261b29762908f119c291457590ca56f2235c6e50ee659c221fc555013204d2157c1ff142900c652885db055e15542358575108e031c215802d003610e421f839d101620140b18030908f176c15787058aaa295a2bac625018e4cbc559446b88d64cbc424446b8bb60abc2aa868d08d615d406386dd0c5d15d62aa842b156511ae2ed82af0aaa1b2c361802d0046006c40a80c7048e2acc5108ac508d60e5c1ce819d02d608ac9fa96f720690abe528840505ba176c99787050aea211c1cb839d102a006c361822b0d96008c9fa82af01422b14b7b91c0908f10ac52847058e0a2942018c5a70c821d5a012c03100491c1620286d10d861c14a7c967908564b5c3358775108d2126208868b157207d4a7c87db01ba1ddc20882dd1576176c33b8575005a008c0b7836529420e344a78ab31752220423380df0a51176e01485da9063197432d8ad09037038cb3f4815900a53e22bac43b087214b440a8575109220c4ba1840510ee0b7429c8a050a6a27ec39c84cd0c5a188440d8a012c424d2a43bc539141521b629c89e88817102c34581f529f20d842154849902a15d452886e50a5a10ec21c840514ee14d452b838d142a0b7439c933314d213343a486212696298a423c8030f3d15d65288a43080a15d4a2a48318a7227da40dc53913c520562988a5c8f4f196c52e47798fb61d56204818900751cce3e986252a391c8e2aa879e8e2f110c8da4705904e58022edc68b0bb510be21d843f0c361a24217470187da1dac41e46f187da4c8a375c21905da437a372c54f09d719bc27546dd88220b7236ac6052e563bba17ac02d003610e421f816b02c61f2c33682f48d9f39fc74082491cf91aee3b594fa8d73201c4058eee8d6b1044a4446538f9a19461f583368c0b5cbc246849923b5176e0aa84112a7517561ed89468b6f0f7c44f93f08b2f190494b457d94ba29c453b857d146e164e33b853112ed15fe52e86d10d8629dc2be8775146e1d4c840457dacf2285453881ff14a115d61f18a428a4319e459d4511a5f61a6a275c43d087251d2272c6a90aa2047a271c3a1013511c6130824922fd11b634085e2823f295c063c11f018e11e4997846b8046006c05044518806393a08fc11f14a110be0c585e288470f24152419188024d3208fc11f087610e40c88451084610ba1cac41d07291146227846b08a1108e23c80c70046506400d8873013e047c21d84391012200c2ab85a50bce108a235c49508fa10ec227841f2375114621d843908a2122420f91a888a3107c8d7444f88721142217c42f089e) (ReplayFast.packedGroup 6 0x316342862b0d8a006401093990d52450c4fc809f280a2a440624a958cca4eb2549c5512a8d2a4636680210aa24bd2547c7df10b52a16010802702aa03da53ec6650c3a1a824ffca7d0c3a18544ff86d7005615bc334882515092a2e0a58a3e950b1b4c01394fd0d3a502a4ffca7d0c4e27fc529430f9d0e3a1473e847f1d1a20344038e83061e3a424ffca7d0c5600ac30e86270032008404e89ff0d9a185423a86c5280a05a45428a3f0112052c1c48e871d0a3a0c23f8a87901a3a32542ca7d0c562842512ca25150a416c249904c950b1204243904e944b3a1c742847b1d1127fe53e861d0dae00ac30a856f0c5619a44128a250d0a13ac32a8ab7150a07ec4ff4a858da6009c4f484de95070dec1c28aa694fb19a40304a778bc2178c3ed816f277529c6108820f04c529a62a286a894c71a0ca374a5d8f120b5a42dc2f72d1506ee3f687e7122259a207fc75901fe216c320864b25a60f0c3a340ff877e0f2496986450e8d03ee07d80ff2e6639dc0888f4e835f02f45ea41a383463a7484e81bb1ff9068e0d18e89035e410a0d1c1a503463baa52bc2db12ce0b52528c3591ded292616d95ad1315290e00e801301ad28f639984732b6127a634289e8946f10349c4475f8cf614dc233852885030a043af4a31881a03c40f84a2f85c64d0a514c0b9259d289e4369434944721b49f84a218ad606542f24a1dabba005c44d438d84f20e3250dc27925c60e3616a92af071a0a9250cc4670b7d285e34187568b3f168ca5e859e942b15fc47f46878d0e21523d6c7190f5a1b62507c097012200ba42cc83f0c8221649588506803702bc025801a85ff355417f850e94171fc4a814a0580ee4bda42bd2332cd20f041df931d10ae1e144884a01904e104495649fda3f649d41a1918693f7157433a85be93ef1a0484449e98cce153435349e3a2861874982418d83060634065497992f216ec9fb401b80363efa4e1c01b2ad526f600d967a934f006cb79499d8036554a4cdc01b2d95266600d964e932f006cb14498d803626324c9c01b2d31264600d93869317006cab0429b80360a6a27dc01b09f5141e00d850692cf006ca5c495b803650524a3c01b29d51fd600d87f49233006ca4f491380364b92488c01b29311d6e00d875a921f006ca4b490d80364f822c5c01b0b15242e00d936a9213006c9ad46d980361b62017c01b005d23c697a86c709bd227697f801311391fbe34387ef10a922e603886252e6a1af42f448b7a53e3032459c661284d228e024845c90db15fc4df484b80a65bf228bc05d0916145a3bac0011b45176e022806d0392027214ac5630c16167a067c2190529032e00d80cb019d10be7fb8e8303423a5a097c12f02c5031eb7d80c6871b006c37b94b8823f1e4c41e40c799a6335c2f88ba0806310240c483910075006e3ba801b006229c410089e880370e343ba801b006229c4217811f0cee295c5348a7d018e17cc29a88630c4a176c531869b045225bc3ef89cb149221b428fc0f129210e361c6801a845319f440f855d0cb21a6c4b789cb1292213c42585bd0762147a018c229003700c400d8a5103f6285200dc01b13d121f61f6876b265515fe4e592c289cb03c420692e28877103488542af8d12238a00dc2af0afe1394063801b01ba1a1489d861508764aac53484671c2e29f43bf8a3c8eeb00c452841538dc2054a272c4e5055f0abc53844e589ca189c52b46e58c8e193435342af80620abc52846d18d164ca2018d67900610b4e2aa9546806300c499782d314e221f450a46c390be50d2018c2d314e21b9433b85550a9e14b436886c314ba100c96b877514ee00c452b80c70bd625dc51b403185a629c4018801b11e210ac3cb880d018d0d5eae2824d04ce463a17ac35707a5030e06182f504ba0984124916085eb0bd4125960c913f1ce440b48978992027a436ca7d258628f2418d66b11711b96436883114ae1b94063489584ba028a436c7391063006c3ce443987fa1dfc071929a85a70b4c272869f087115fe272869f0cce20c452e443d890a127c77b42d389ca21b400d82d309c910e600d82d38dca1e720f1d2b7286900a6330855d0296509a011c40903e9006e011801b14e2152c169876d087210f4333850d2c76078c2bf4023804600a400d8a7109ca1a7c436c69d1ede4aaa365c3c5085100a601186d10d9600a49ab96c30f1500a601480230da21b0c3ba801b14e21394372879e9063139421d84390c4e185430e8a5714d2298c22187a788ce14bc90246e5901a10aa014c0230da21b2c1f391d51ed21e2a011ca510052008c2bfc01b14e21b44365913b0f1500b600082a48047006c53884e50c56006c5388683005a008c424444fa196437c1298eae85eb452c127919e821711ec0854247848e107420c91c4848f47d420f919a845318ac2724029803629c427289e903f618ac50a401b85ea27a41008a51265e00c436886cb0f16100c12382f504521b4436192eb003659dc3ba401b8052006c06b92c510fa1b9217ac229089e0bd401886d10d96006c01482af14a2100c3c588b701e21934099813501b60f9444a44eb88064b5a227c0310da21b2c3c580f10d961b44018878b05ea08a40998023003600a420694912c4a09e406d42f5806229f433c82f504521e9c27587910a5a1ddc2bf9495106221444ea89450d36))) (q (ReplayFast.packedGroup 6 0x456412791d295330924130918e889f0844107844f0492097c762416982d605a2541c76b2e2127e64fc8a5914db29b41008a4c881f0844109840e8d770fb435d49f981f227e41874a79956e17e45584a7395062a6c1bf8a9894e30bcc1778a8094cb15bc8474a5d8b124a1a52cc7a10189294e764824f1e1929161cc942e881f103c52e4a1190be45124fec3e9066521de19d880b0665141640287fd067103f634281f48083010453984130a0a27fc4f48a590da61b3436280210dae1a1407e9399268e450c53c8a53134e185452f886114ca11d443b45d588ce484a282c041142207ec4f2404194e6104c36280191566291428285d5008221944308a6d14f218ac0f693e90d06298c1cf89e52a0228e452c84632c920bac4fe8a7104220064010837f0462027c7ba915b0aa2139c8ae49fd93ca29cc00c8021042a083c3fd8739066a294c04f83e9010e3f1477040418a0a2acc5228a7313fa2914108820f06fe010406149fd8baa297c1cf87ff157628fa2eac7db07e60f6c209820f2b6207b451f8a6d06f20bdc43285d5084223fc4e588e50a420d3453c816f27ad14165598a4507e629cc1ed8413041e1414ad881ed147e29b41bc88650baa108447f88e5041e56c451f82f706f2104c0f68a6d0c4a0fcc108820113ca2aac51c935304620d248a8816f0b625a9c53245d585e6279455582e71471141653994f914f221845598a4507b6297c3308ab50f6220cc4df89cb228a299430d86c50dae1f641cf8213041e205c2ea8ab907d24a1415285090a0a1ce45294505842227f44df89cb228a29942fc8a6d08321aa492991e30a0a110c52c45d594e621845598a4514be19843d883f306fe175255aca7329f229e44308a5f156629141078abb147e0e7cb8b88130c5a18ac5298ab514d92aee1f98211041e0de43db85b7232a09248a34ab985da28ca55ac5f9291229943ef853504512ace1088215073253d2557c6130d5127fe4ff8a1082ff0bdc0bf45758cba15d2556c66f2ce92aae1088213081a2a2a554c67910a12226108820f21e622248d34aa58422083c170823104324322543c21905c243ca187c403061d1b2e2a39530861f1b2c1098215061e0f9c1e94553803200ac0ea8162861f4ac4187932f07c603141f18a330aa629b4108820f147e4da410c82e1150e1c12545c0f105a92a1e108821314e628e442f82d70f1229e22a9c42b07c628cc406873914da083c51f821914a6284404485ff1d6d0c3e18780190042154a187d2b107c60c3c5438a8b14652a7688690d29517006401080c5265e0284536820f04321c1434c855501451c16108820f0e092a1e1f18a3e9457095c86446cf889e3b54126914a8aa71ce499780a089c7153c09b44bba29e093c8e1430f80320084271842a82d30c3c0b484bb03ce201c53844bb942229c44038a9682d30314187880b101212ec5088a6d151617ec0b444bb8422083cb718aa514d90c3e0628553097628fc1878a1114da2a940b4c211041e05a473e8e7f1d16093c54341698422083c3679009202a096c0b446cf849a099c367430f8d9a1b1400c8021041e2a7451581e703ba5cd4316940515920c3c9978abd03122aac1bc903f0902410254eca1114e2079c0ee8a9d0c3605bc5268aa914c912ee2a980c5142212ec0f381dd0c3605bc51f8a6d14e2299454e8a4d155306241b58a4514f20de417b88632cc92a76400861b14ca06241b594f1148a29e453987df10be49fa25dc5531422031451f86c5042200641078a6d154a2a745548581155a5b8c882940509764332556c6cd0d8a0064010820f2e6a186c3168a65280a294c23391009553084410791351d7a436c406825b22792a761898a9c954b17ac2f681df0316299254eca9d04ce09348c5880d23092a767968ed1101a093c79a49ff94da07fc5264553951608441078a3f0712154c81090091cfe099c0e186cfa052203481345538d8a006410785531cfa3a0c1278e8d0e722034a028e8b1d0a15dc74845538386093412d900d202a05a64069016818b1b14108801900561b5c10789ff018a28243ec81690aa64e64a028a1115522a945458a9d01121b3a554ca0914bd2a960a58aa50bfa02243668021041e3a2c30a8475061d2a96108820f15961edc748901b049a40aa2a9c019004202842a9809a954306dc73d4a97952e06e40e181c51d052a5e54b8eed036e3a2a54bc1c1036a4112548ca91152e06a40da8ffe952f2a4474581a11d3d2a460dc81c3035a39ea504c6852285154e2a9939693f30f9400c8213041e009ca6f9710912f4a049a141ed912e07b406289ff0d9a1b1400c802100561b5c0b18a3f13ca29cc9cc93470aae187430a87d908ea1b1400c940514a6297c0a587b720c6415c23d906e912f031450841ed818a07b2424c1f5081a03da0f6ca1103f6293207ec02100561a1442440c5912e0e841cc862b0d52031407c89ff0d8a084400c821300421b5c10a820f004e4e642a5809f01ae2a14323866514121f640ef89f90f260aa41f783d3081a07b45828fdd020603f472d49f981f21b3436b880f031627e43fc4a858c56018244bc62b00c218ac35480c501f227fc362801900421b5c3328a090fb2079c44b8818818b03149f4932f13e9282600c802b150903164ff80c527d22822542c66502d503169f480c510c228344fcca851751) (q (ReplayFast.packedGroup 6 0x24724c6ca61131a17bc2fe86850afe4e6435286431426299ca47818b149b324c51ac5e30fe60cf24c6d39914a915fe4c6857f14f526363418a350c56263457189e6946b18ac30a8a75103a198c5338683289e18542f5939929f2201496e8a35142526964da89a4946b53e43ed8437086610d4523838102e219ec6f1894d0b8515fe30a857e931b07ec509457f8c3a29842f5862b0c3a284c9cc81fb13ce2b9c89d8a75147621842bf8a670052290432f84e1086210dc49e89bf0b061614a1a87b1034206dc0da8a35134e478c78390ab0726263251fc04900e2027247ac81f086e10d433e88f5228928ce478801508bd283e564845c941b0bf4ae64a07a58619fc47a49ff936a252c2df49fd8f6220d43a4951e93f3252c49f858493eb5424509473f8cce1cfa4f9c99f09e127c633392e893df02640ef49eb94b658ac53049e589ba0952238c4711539270e41a866315f1194617e8650937b09e4b2649b5886a10dc448499b8e72151c26a49998efe4a6a4cbc0771361264e28096e893231dac3cd498d958621ca4c5d187068e430a4aec0f105b1256e4ae89b4928f2fbc5aa814b183924660928fe48033006456641bb803206ea11dc0190475215e00c885681af006406b401b8032006a489c019141d063600c818c8197006406549118032270a487c0191379243600c8d3091130064a9a47f58032266a3adc01913311b6600c89968da700644c646cd8032264a362c0191321162e00c898a89f7006427d416d803205b2283c0190a0d113e00c895a881f00644a3430f80321fd2134c0191231095600c891284a30064488421580321d6a108c019121d083e00c890c82d300642c5404180321b62017c019005d00ae26b8704804f1b2c32792e0804319040fa4019808227f41878a4d003201044fe82152b7229640158889004e00841c28a9f10c62a8a013c019008227f410a95b914b200ac187956f14e600861078a3f21bd006602089fd14b200ac013821502d207540e781db15ba279404c802127ae0062010c66f0ed2153c52f879e80331b4c36686c50032008422f8aab0f164bd451f8211041e432487390ed2016420c87090e30e1e15e423e8d5282d305a4020402b85da00aa0b4ca5913fa05a2013c04113fa009c52c8169861e27fa013c04113fa29645198211041e0944b01804113fa0c3c4fc8215004e27d45038863141a103cab78add13de27cc55289f0804f083c108825126d201044fe821515ba009c3c9966902d1009e09b8019041e084412893690e721b140208b2b280a27f441286d30d9a009c06d866f0ed224d42a7850b10761e6c1df864b0ff62aac9d74251808227f452c802b05da27ac02089fd061e084410a820f157a2b7454d821904d209441298255089e29e475c42698422083c755826904da113c86a8a79901a1ce453c96f693d701044fc89fd13d62cc459b802b861e2a040158a8905ce218c53f840f15192cde18782ed14992cc630f934693d70c3c4fa82ed13d52cae4fe8019004e5d1406d4041808259e41874b218aa21aa2020c04114992c5640490ee834f069c0de8e94961f0ff49494b0b8a9204da4f2c9e513f20102573c68515c719a4a154ae1a1ae2b848c4824d1e652b86133824f1d9d297e404883a82d305a452f4adf8d2a028a51fca3f043228ca56ec39f2b710d5e1ab95c521ba096c8a04adb8d021854a804ad78cba4c849f8499d8d0a298ca9d473f8d0a152c35345a5881a2ac2028cd5500a216921e9c79d0e7e1e7a1b3c21d13390d8e1b3836307a52b5625489a8943b074450e4ad388f21c1c3964ad1809213040ed9438959f1af422f47eb8fd60c141b74acd8cda1f2cb3487630eb220fc40783c10e5e4a9c36c4acb8e6a5962564c01325ed02a640980a910312b162a586a89587005c009819c958304ec1a281a502f92afe023943894370aa4287c9ed0a1d009601280a28477101c13c82d5047620941f68a1b2cc6243250dc3ed104a101c13c93151435215e312859907321fc43c087851332204a0ddc1bb0f96215a55dc407079a0c1452b499187262642365c66b0d9527ee2f689fa94031a2c500435989160d6218ec49106392ae61be95e8956f00046d347ad842a1eb2055c045015527de30589f694431a2451042958cca0a5255ac4cb27a1084e1e482128ec31d84a934ab3896244a2553c0011b112a0e0008da8859b0b8c166423587f24a72104c209046929c61fd95ce94db57b4aae416d904a05b215cc3f9057126462038990947319f48fe49a7add25ca2382c67b2b151b5e1f095108aa70ff494743d1873e5aca14dc3992d01084e1e8829a82cb101416e40d7a7aa162c5d440c5ab623554399402b805629c406b83e507d228e455589e5018a29b206bd7110eda084c10782a50032009c06b8aab147100ae1738a71041e2ad40f69679005627fc36986cd0d8a084436b816515661894ad88aa714e61c1411891630e72202486e825f1da6269c2a985a482cb29c4015967902c927f61f68a8283db0344ad44165957a27fc108820f15662a9c38282310e72437453c825d230e20348b1402b94e22ad42ab86a9041e59e400c802b042a1a1435386650e0a4fa40f6880d02ca27f255ad679156a0bac4f24ab585d227d2558c8252d2129c61878a8114e20b9c4f58aab14fd05a600c802b02d11c1610887051532) (ReplayFast.packedGroup 6 0x1d6c4088735075e0102182c7f1289e192418293a30b321e143c082512cde0102182c305298515fe30d95f729e61f341cf82510fe6204a295c825260e53cc1f587cd0c8619043b1875910b2141c1e387af10aa1e1412844ef8c4a0e7c39995b10fa61bf440996150a0e28f43c087611aa9115600c87630eb210de3f987e9008110ce13f86d8875326ec0fb42c78e824b4a07fc78101fd00262bf800914dd07e6344826903f1002655282c70d2e002218cc7d32a590036229899a80130c640cf82c70d2a10dc53d83a9149e08044f389ff14ce17cc52a80990e7215540048a0711ea28ec28f8a468013003400486b70d5e346c711888d01150ea621b8a7b103e0b1c34a8677063210cc4e089b5075254242018a670be629549ac97472afe29d2219c9cf125e4b0c4d284331476037c3bb8ac8886f10dc527932f063110de18c82c70bd608044f386b50d162ea49eb841114ce57b407481810bda17cc0178a6114aa025422a87390aaa1352218c58b03ed0c661638a130bea299c18c8a7b02ca27e218cca13124e0b1c2fa8a670bf629842ff8a550cf213bc4e389e7063214c42188a75288627e2218c4ef0cf2249c16385ff14aa10c43a484358e721c8a18cc81f14c2158c16385eb086e10d452d89eb25c21ec43e587d3028e29d452083df106626fc4e288f711be0ed418c83870a55249e16385fb14c217d453385630bfe29542f5865b0cba249a4e3c1fd1425249e53a87cb13d513be16385fb14c2218c42f8a8881af104406b4431886210dc21a84ef124e271c1d58834911b22349ec49f5815e077cacf8043005d04c62a78130886710cc21a86770a451fbea1a82e325410ffe3c287ee858f0b1c2bf8a6f14ce0ffc4fa8a4f10c61b7453d49f5858e299c546857f14de0ffc42f84eb14e90ffe1ff82c714ce2a7c4fa852b93ce293c2bf8a6f0cf210cc21a8689080607dc15780df0a5628ea4faca9f149e0b1c533857f14de07f44fa4a9f8afe29bc59583ff058e299c4ffc57f14de19e4219843503fe0abc5098a3b291e037c295c77f258624cc29543ff87fe29ea4d2c433086a20c633b852487ff0b1c533843327ae53e42e985df24950b1e21982c7149e2a8c1ff8a7b27ae05bc4ff868b0eae11dc70e43ff95460b1c527840307fe2af42bf8a6f103e2a7c4d28a470fb60e840c4883095470b1c527857f14de0ffc5518a7b10be53c453a4aa38afe29bc34c8aa329f127fe1638a4f157a15fc537867507fe27fc40e8a7528ba38f40e98da0858f2cdc16383ff166e29ec2bf8a6f10c62a7c52388d513a60804a4889e7258603c451d4b378afe29bc33a83ff086e10cc21a84110d162cdc4f393d7175257b40b7818101be16fc4dd894f01262204292852d0a62296c0658136966f15fc1008a6e96631f6ca7c42c7957a15fc53783ff14f6207c43183f7134a2a7c3ed8a4703120e641b8822f058e2cae10089e6858f291c0c494911462037c51d877f140e0ee41634abd8afe29bc552c65914c2196c52d865d2e8a29d2551c7db01ba1ddc5514a9f8cfa10dc21987df21ee451244fc62d113d26ee07689ba953b52442f489bb81d200ba42dc40d0b1607c21ffc3ff142517a6076948287ff17a44dd885b02e229845238a9d149e510c53a881d0cba55bc53d885f134a1f6c1ff49a58cea10dc21996d7134a21fc1d8946c87ff293c1cb840902de0dbc1e083fe953b07fc4dd485b937617a4530885b13f307fc527485b93f22a7453d868b086610dc33a85bf12a623bca21956f0eae29d452387db103a26941d8885b24f2290254ec433086e19d42df887f12e6274454e83b1288629d442f869b10a207f43bb89e70a6a0b4c52a49f98cba27e2544ca4f13f3510c53a49bb8afe29ba2f4c57f14de26ec2b885ab0afe10c42198a890bd237ec6fa862f096a27e468945e993762a242b885ab0afe10cc54f862f1c1a17a44fc8d1e953f26ec5448433153e27e632c8431086e10cc0d481b513f227ea54fca9f1c1a130468b4a9f894e12ac68f4a898cb219f440f8431086e2a222f4c0712e3e17a2544caa513fe24f45444651872619424ddc9bb14f52a260d08584807710241c9803a937703743bb94f90fb610dc21984350cf616f44a78881137614aa50fc231069d15fe5448a670afe2a7c9cc8b2b157a17c49978a1e96572a7c2f78abd957a15fc54f8433086a542c55586b2959b09d48844ac988024a448ea4abda732295429694fd0cce14bc52d4aab82de037ca46457f8afe293a552c437086a207c33e88f6954710dc21984350cf6148ca4585bc934b10dc21989a4953f1a148a18a60953b207c33e89fe951318545444a9b932652fc41d4a898afe293c544911b085629849cc8a5501f24cbc1ce8a1314822a560b380a5010a17f40a58e8a951b059453d4a89a68e279a4ffc437086627fa540c255005e11642d0457f8e7e15fa53fc79b14f31f04207457f8afe296a48ec46f25ee1af4009845e8aff15fc36e891c94e7117c14a4a5f80f64bd22bfca5f123a1a0ca37857f273253e496e934714ce29544f3843314c228ec2f782eb2371297e2bf8a95123928d6a47818b2786158c51a4a598e4a0cf248ec685123a19942bf86a4940f207c21b8435140d2476342857f123a263633486a4923b26342bf84e12732247453a886114f5247621884332456492c22e845b0026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x275406f89c111d222044a281f30a461a6c0b784650bd607142fd8c110ac6178453b87db074a0ed417d82f9069e20d44488561046e1d2c3a7896281771d2410782aa80131b74a898b53181e02ec60885fb001102ee3448d1a8013196c5ed8c190efe52545b4881f0cee135c5fe86891822347c5f6816706fa0bdc0a58009178e1dac1f687010f6202ec06680c904d207cc0938d0281770aa4155821707920c6c0fb8d1711b5002617b865b0cee135c344827507ba23843d887b90f660a2c3a4876301761e3c0048d75017223ec4959480817741d46c0906d0c321ab44c9857320a900263a482750b9a1e3c4b38d751eb6409447d86ad017e02ec39e855f00110a2e145883d01be599a145c3dd04ea149c884892f11ba21d418a828b1afd347ea7995ab2bee1f343a487630eb209445e384370e5e09d44078619181a0b8411884431a3b0afc9db88fd11ad346e91985630cda25b43e5860f077e167c0fa4d1781be4dc2689c5112585343e2888850965b14c45964c49adca325c6244d038f3e1e6c397965d1a061e2a0fcd46103f13436449942106ba179a25dc4bb014507e6b0795fd03f109b61368253231d0906120937b0e3a1e5a685c28326e5341e33b933c897745e425d4d0384fa55a2125d17d049647d20ecc82703b1340632093cc99ff0f340a2890a92770aac3cc827d127507e6b0795c903f1168602480450b4133ce61285f9186d11c623890e722a2093c8e34cf199c61792676d15923a6093c8794bb98c8619045dc40a783ce029c2684ce581c6154a671c86b0bc1338614184030d1207d448880b50b913346455937f0bcd32e652195e4995f1e741e9878a9937142426a46f785561bdc1524c9787be305a41bd2bd106d31fe1ff80ff008131f61e4953c98f332ac6548443194d194e3e68c790ca52a2613c83e911620a9cab98797148608745444c79ac7a4ce2122c909048931de3e8873510312c461f983f5162131b613e8040934f4b0c57746f988b61be44d3407b8ac6178403d93c092f319dc26b85310a490b1e388897882db0b1c0b64c5d8cb230420c7c5e50bc2063c893475b8c1e5a9c30787f30eb5313639787912a9129365a382a89437062c3448a4c8b4b09e42d245d38ba64f5a069c0d31435168e12a85a2974f537457d4b438a622d0a5d0c743016a137a506c3931419261632189849733087cab1957886670cec3ff83329727029402b432d901e0cb440b432180020c8220ad47f063a10549024b7987ee2da61fe9736816f242c05b422184420aa25a0c5690bc91d6e2b1875b086e115cba94b3fa78a118495c4b3d8ed64aba59dc09d113601ac0f94b398d1210340fb81f5032a162a59bc0f703e50d261188348963b19dc2988ad693bf0ff442c417f86fa05fa4cac2e716391b3603b802e8d571a34355840d29124d5c5c146aba92a1a24b3c95130d6a52240c5948f077e037c30d8995040230645fe8bdb04620ba435586cd182e217c16b4995acf2544ca4a948f01be1ad45778af515e62c0c173823110c60b5a366c7010de21ffca3146ab8c360784b5889950e72585440b89df0d9a1aaa4cac1e503c20114ac942d78efe5ad4961410d821a265420782d695472a8c37d8afd138e304c0fd8b5a9657103c3cd414182820b524dec3ed0ed626f43804a9f84a259ba544cab705b129ee3b8850693cb55b436580272e3a27923d5c7ab028615ba008c393002129be39387f88df72a2499786fb15fa0bcc609499d840230e237dcc3b15124cbc5448a9f0df6298c609899d14de218461e4a6f95fa1a1420692ef03ee29ec06f8c3d18522a149cc84d70a66450c60f929b1862110c3bb91b521f243943cb499d8c562b1237dcc13153e2a2457e86fb17c630f443086850c5654045098c288df72a7c5448afd17c618acbaf8c2914de1a0c2088ba9133a15b406e84fb27321aa4abd8015016630c43c79579183e11741548bf508861bec3db91b29593110c2784a9f953e2a8a55ec15f03c12a961c285b6954730e45518c1294830fd45204aa384022bf24b0c961281921e643c8962953f4cbc54443bd8c7a0ef2546cbe304623012544ca891875098e052826295132d6c50381fb15f929ee1fb83f319712656414931492c326544b04209a58630f2004c00904112586004896092c700244b1497f801225fa43cc00910f121be004886e94eb00246264a6f89ea2f3a533c27b0db1281e5038c1294c310041f28279280e440a52dc6272c25281e503873f15fa30a426b85330d0a100cb3b8bcf09ea02f45f1908723aa0f8c5fa87b7228630c2445c40d0eda0fa413c950d1162550444580d3081e56245244a55899a293e39293ec9337114c310899a948f0c0c2c54a4187e631b251dc2f7212d281e5038c3894274ddc49992c2940f2d6c4ffc1fd15f927f64fe883293f30bf4af149eba8c208fc03c8c9e93cf18ac9d649c78cd22a124dac40d146e07d40c0858a934b110c17391b4924f02bc36948f585da16da446c0df290921663bf853125b11fc61f487350fa2087c3b382a925161bfc3cf804b0a064dd23c0c2150f3d05060a080790339014611290c700a11d8647288cf07e60b9c11895c08e8319ac065845916791abe39286ae8e67037ca47422384465642391c3ed0ee6116cb7486f910791bf637c845a8d6f1cbc12846afa5be11dc03b83ac875f) (ReplayFast.packedGroup 6 0x10a41bb83c3145e258c4ff8c3d17aa2fec6058be9184a0bdc0b8823105c20864044834904e2230447549ff90be30ec5fc8c0917ce0bdcb5747f187d61f34a79839305fa55623abd6690c42348237fc2b300121a340fe86972cf21bfc3b5887d2b562bd45f68167182210d40a58c0d0e4618bc22190508dff0accb3c8d02866b1edc89c432187d210241c982fd27be58f419a95972b2a0c8418789fe8da30f24b4445998efe5aa22bed7051781111e07f86f10e0219043b88a7b0f8221543c28040856707fc159421f89f61f443b387350dfe454c10f87f101ae4a2a1d6c7890b32566217ac68b082255c45d442d382aa5122159c1fd05a6196c004868d189e0bd42238b83182619d42fa82b30d350bd617a82d30bea19d49eb816f1752037c345865b0a621a6c4b7875701ba1f6c3bb9616869f21ec34584112bda4f5ca7c840b08565bd456188051006089423842f580120b4c17a8afd075a071443d93d702de1a2c61d8bcf286a55bc3ab89bf180a2a343ed834e875b0b4c00482f50afa30ea159c96f125a19d40aa8bdb29f203743bb84d70a620cbc29180df08ce0eb4606937d0aaa0aca17ac68b082257b49eb8ba9104e0f9c368945d02020bd2563cac7182d35065fa814b1861313e62782d30012196c6098ba90cea17d406f85310d3625bc4969525065d0d261fc8348989f5b0c169c1ff05a51cc613f873094cf0f641eb8c4e805b0fa413c802d254510ce219952293ff299c19346518f9a1942169c2d313fe544a1a4c383069134e60fe8b029a6f1f7c9f549ff89d60b4cb3c89ff0bea07f45768593160127fe00489fe92d750048a242d3801225ac66c865b1832304c2fa85311a6e1a6c1698bda9a6f196c698c5311a2534be29887df045125ae004842b072e25ac2008d2da3aa0f0c517c0f12c4e28c24b5c65b12d619d42fa84eb2cf228bca008d29a28a4b0c5ec496b97c613acb3c82091876078c5e7457d8b262f3a169c96f12e224944e08d29178e50d460b8d29178e24b44e5881f0cb6135c29882d30eee15f2169c53108760b4c1e18c0d246625ac2218c109a5324b44e580f1081a207c32d92e30eee135c298857d90a215f429183b10b6623da530d541081d064651888e30c9a03c4206819125c6298403c878727e9349eb348d218032346e3b18759061d345e40b836f06da1cbcabb4c97886a03bc1e9876304a210dc3e0880e8013002468b82af192d177e2ef85d1101d345e68d8d172a25346e6908d1b00124baca3b8a3e9a43345ca898d171a360024a3b81fd25d629da68dc0091a2e1aac68d8b4b0d1a2e0c9758b5f2b0a2ba268dc6dd1a350d3e472834e9a3f0f641eb8b069a3714c400494951a2e1aac0fe868d17062bb45798b0325d619e493c8b0115e20f84a1a897706fa0bdc4e281b911be086418a4d178d12238c004496b8cb64edc4b58749051a1e5c41e8807239915a62b494c29a1b340c4328c42964f218c57a4b25964e217c5924731880e4d82077c7870e6103ae07580ef005d341e22193b69a07305c42f8c18999b2f14a1a8c0896d3052c10c901c842f04cc09a804301b500260048165042d2cf61fc8b3c842f085c6668b6917bd333610b8c2e992f2d5c0fe8af896d3085c0048b69176f217c2758c2c96d30024a4a821718024b0c4e988d50efe0ff4b3c8bcb167b08c4b674a49a4e652024c1c0df13bd085e00484eb1306085c5a681fd15dd085e4c18009169a2fa45f3867910be52542288bd901be0fec26b853125361ddc169967917ba085c5e04983801213ac5248983147f2d7c42f8b609307292451f86ab13052cb62fc8ad693072d7c5a5898315d1292651f81fd149229de581885f160129260fe800908a2037c51f89df160528fe004842b24f20e5c201967908a207e4214896301be0f545248531147e2d8433b8a769493292434c868f14ee2f546218c0b17f62a3e13a82e1103a1d4c1fc823105ee08646d5945694ef0ff442f8bd304ea0b8426b877f221129264ef8a2f0bfe309251fc9df16c128be621859317a9246648c879e92c715544b14a1f8706287a4f1c3fd103e5b1a4dec2192015258e39c8435123352bc65748fb878e5562470cbab08862eda398c7310f3906be0d78b02913314e4596476186fe1d8242ccd0d2b8d0cbe2988d0686430cbc19040298be200a22b9c3fb0ae51fbe1eb8c968e9f0fb459e474bab5626f239ec4ab147d194e26488988bf701ac48c42cd87b20b322f0c3fb14ed08d62088234845317b4114457382e22a3a2b0c40d1491157e33289e288ab037c5874009801211540ff8b568a3b0afc28e82bc88ab303c004c5310011111e2988c0e888b196c5ef43a5888e111443c42b39fda45f415991c48637196c32c8bac85f3183c22a9668817709a40fa4009801207fca898b57169a1a2432d83f505f22d7c43286dd16c2216496180df139e07dc0f989c1077e0f240ca8199286a5a7c05d8b4a85f307fca4a8b5107ea1a245ab86dd16c2218c42c92c301be27444eb81f703e623a448283c7077e48cc0b783f505f20c6c5a783d705ee4c3c9a1431b85f20becad58b4a85f70f6451742f986ee0de43298b4e85170f6c3f74237841e04ca10bc5ff12ed049e022812c80131b74a4a8689001233342d58b531832303c5ed8a4b17fa305c26b8677103e0ff43bf885f10a24a6c4e789d113a6)) (q (ReplayFast.packedGroup 6 0x230c46d8205115a22841a588750c7a07a410c945905220c5414987b1017e1d243a684e9107a1d440a8883b077e1ecc320897f03ee1df406f8636869709d417183f511a2239c15f884506952dc613a82e307ae0fd4603837904620bec4be88ff1872233cad2948e96d70bf41c884092bc5029e0158bd107ea2bac1718275188217a494b8189292219cc06f855309ae1dfc3ed910907320dc4297949b184252a404c95570c5a029a59fc3992cd2346cb2b4aeb97ca2f44182954505c609d4575852b0d161ad45d493d7082253e406e95ed09f6135c65080df01d2060423b8777005e1cd433d8093221214b4297971319312bae1718c0717524f5ca7c80dd01be05bc3ed877712d24c949c8423585ce08d2555c3790469115694b94910ce611524cfc279133d25f61fb897c93f310244fc4a9ba52e5244339888c940f4b241a647618ec20dfc17388ff2685267e28f840d145d24ae20f892a9247248c8eb492b883a4682491c41923fd2466046802e915328f4312839f01324a620acc15902ba00ba015cb5d00761b5c5ab9679005652542018d451152185435482071aca47541e18d689153542c340882525d619a4670402b94122d5c20988a9140e542cb3c80df12322bac5b59529124624b49cc802b16a92466359816f2a16037c574939916aa14f42f7959c915313ac5af46d780762d7421593470aae59e489d8ae7101a201448c45bf87be2d3a01dcb5316ba00ec5ab9399116e1a14169914316c22d641fb84430b7e2d7c43086d711522a8ca4a861524a61aa429684d715d210e45a6840d146e09e46ba8b3f0eee2ee4aa448a98d0a450c5ac82d316c221842f784d708ce14bc5748439169a103451b8aab03e91b5e06c8d4516963e8c3a996e91f8116fe9cc88b70d0a450c5ac84430cbe0b4c5b0881f0cd24ea44c692530d4e03646a28aa3153634fc26b867b133e2b221b5c4d70cc620743a982f1017a54a44d0892b0772233436b403b96ba155c454913b15ce2dcc5d89399268e18545d28baf08ce00ec20f841d10c22ecca7c86af100a466201dc615175e19ec9cc8ba508ce1a1453e8bad0aba17ac1b58bb32586273c4e889c110fe4fc48c885bf0b7a2e145ca816f0fb600ea1b5c68514fa18549cc94f927ae282c1b586af15864944920845d0922484a470c27505c65212454cb5d0aae2dec9d49399268e18746af8d5b09f62d7c454841f10c223846ae8baa9153155c9cc93470c3a44ec4548b7516e2110c6bd48a98aae4e649a3861d1abe13ec30a86850d4e341c9d4865716be0f6c961877f139e274c4e08881106a1d24454879f1a962e5c40682e72aa1352e6b38b549a0f35fc5d548a98d0a10242f4938903ea03a40c986d9041e22a409b45d3a9f2174c9a34b7b96ba2b9c5bd841f083a341c5af886116c1341e9a386150d0a155c53e939929f22ea49eb8a0b100a03a456180db08ba35225bdc5570d0a1a9c32b8a7d27322b9c89d8d4b1b022d8c5bd8b710ea650d486c8d069b032d7c6c08b4a9a97155c9a386150d0a29f49cc94f917524f5c505880501d22b0c06d845d1a8e10646a54d81a86a26fc4e592c316c135fe4708d7b8a5e4882683cb750a5e341a6bbd5eb286908d611a93429aeb4e2406f92d89adf19eca39499f8aba267a6b6c385171d2b2632f84d70a5e2b226b4d549295e1cbc3cb47898f124fbc3f695489acf19ec26b852f108d21b6436883481771a2405d423591fe233c472823496ef1dfc17b817a96df2dbc3ef8b76942f2d443ef8b5a9233285c48c4ce199c226326b2cb4b169a2ba427a8b5e9ac70e145a74b7f86fe0e145bf4d6186fe2d426afc7350ece1e7a6aec52f235535366a6846e9ab75ba4872879e9ab3135c07185330cf644226abc95111ad354e0a08ab09aa30de45a84d4d940a35326a7c4df0f512946b92820b14a1353639093c505b1352e8da8f9309ce47126a4d1972336139c7c04d47a3c63e5c27391f49a8b2ba405e8b4a943f287c6a1d32516790d3e1a782251a850d3e1a782430b210d3e1a782d30b21350e0ff8c0e869f1644112800903fe30a460785f52cf20d3a69bc65d2d3d34865f8814b184d2ede8a281711a6d23ee29a8c1a8b2307fc1128591181e2edc61745918b2208946078c2f1fb249e46008ab917e1166613f802e8b2300241128c28881753cc3e683eb2b560e7447d96428567037c884422583fe166411294f90fb603743bb815517524f5c06f816f2ade2f6c5fe832f126223a450f422580120acca7c80dd2cf2090c5d493d7081610ac2c88ac3100a200c1128cd98d2e11c21a4c2f70691313e2338ca691830b84b0d46ff82de27ea31dc1710fbe4aa22e0d2cb2551166637f82b300121a344608cd91a06313c2e0930712da1fc45c1864111c630646088bfd17b61f7c0b892a910fe27442cc45c18dfe23043468b83189e17d400482b30dfe23046818cd918322f1c5f68d2117fa1f7c0b8857306fa0bdc47388ed26f225443bb92a90b82304431d923313c60f0c21d8bda9a4317a45f68bc718321a642fa82191a42059c608814b1a86155439c80a328a21e7a6a1c68d181a4bdc317846720b9348634c96690eae1d8c3ac9451181a4bdc18780a308ce44743c78845223116162768584989f002437f8c13118313ac4604a7b843227fe1c4900c9183100c159800903fa49e453b8fd90856) (q (ReplayFast.packedGroup 6 0x6645ad8b990d3614d428d8b5517562d642ae89fb0b7a05bc3ed8327142d2eae31089fc973319742f585ed0be62d644fe8b548333153c34481f3032a06640658132911b186c073815d111911de39c97132aae11dc0f2488d81ce062c04981de8faf010c9c642c384022bbc161820110462bc4ad5820115da1f5c2958b028faf09d4171839f07ea0804209867910c62234551877f25862c3c4e889d313ae037c43f88d5120a524415f82fb15e60d041a194a115f61f5ca7b971885870804577820110460b0c578820117562e645814bab84022c041ed886507a22bcc35586fb174b0b9c277c37f12f90b0e1008af110462e9410083f515da2c0c17182750d6a4f5c5d486fb02de037c1cf84fb01ba13bc39a954f0eee2bec3ed82c31aae52825d2c82310c619e410083f515da0b8c13a877f25862c3c4e980df11aa524415f823115e52236446948e8eab2f548a28bc487a30fa41cf840905fa1d54aca9597061d0c061cf86250fa60f4499d881310320c04b2a4b998d160e7c27d87d11ce22e625cbca1505f5143e2a780d10eda143c0f64127a736012c0934101904e104406e94f9175204049eb40db826a04b42a780da972b1554b1b4b858aaa5c4a540c66b15012dee2018fd91a5906360c684e901952dd630894d696e7153cb664b71844e5a0ca288fd70f2d2bae8798abb9fae32547ea91d32d5657c253fd39f0a2529c67758eef09223b9a45dc3c11175295eb178c6494733bc40da904882030404b6248d19e365bac2448f088daf014c22f46d19e5249ac12d9180814f318c2f78c60811f0254047802e807700ec3b980a68c7704f49ae41a7a06a069c7fa81b11d011706066952e814f00ecad5803b2cf2029c0cf803b0ed621f421a870102ce1c8c2e08c911996334c66296850bfa110c828880b071240fa2e0cbf7007621f43b584350e46029c0cf81670e020e1cb428c2b186630842fe844320a2202c81f40a780761dcc01d83ed0dae029c1cd86d1085109064928ac8817f0aa4155821d079209ec36981f503e21924076815919fd029e01d86d70ed6029c3a584350de2190c2e080bf18ea32b46658cc50efe1d441208cd6817f00ec3a580bf1855170601d86f10c824a5c36b40a78076111c0538bbf29e2336a053c03b0ee6029a073d48f01ce26ea053c03b0e96111c05f8cf8807700ecadb8bd10076102c0538c2a869719f431d40a78696029c2e083fb00764c1c32b864129e61d8c3ac874907d648cc3e68c151866238c5f2827505c6234461c95f7086e0944397880f0c32560c6108443109a1dfc68e48d1870219f43ef81712552254c47795832b85170601d87f1180d029e1a5803b260e19041f592330fe21f3436b857f073e0e6cb0a85c107f6238c33f80a719de33d466f927b1901029e0538cd7198a31d43bf87508b8332b40538cb2869700ec2958c4080772f4401d85c111a2161449a80ff18d20f041df8ca50efe52243758ca1069632324ded28d1679234601d932f1922067c0538c9c82a30f7413a81508b8300ec99785c10b0a24d407f83c1077e5224375965318822f946038b7718711bae1cc95e28b8300ec9978c150076067c0538c2a8a0f0e1437540ff8cde1da441d87c1126a0efc3b780ff0a0e58240204567ac22036c12a95a089d30c0c0ad8566807713ac5e88bf7182a00ec60382f706f22d7427482f9037648cc61c8c4107864de43bb877f11a113a65ae8c330b822f9427482af0ae630e22e0cb5d2d0a059c1bc82e3074640b22b9c67d0ae61f7c0b885c091a310ec5f248c98eb21d8c12884370ad100eeb50803a909b30ac2978c208077305401d8bd08b0b19bc3b4854f0ede29fc41d403b8b0a03c4162897f02ce1d5c01d82ed17ee5a144de47578a9e2342162c4072cd248cc3ac876315760f0c18782c514ad161660a8bd1292a0c141768b5d14722f945fb8c41187219fc10c8585185619bc3b787692e8a089c41d816718665a142f8900d101640522c2c30518821dfc5fb8219103e09d41fe884d0b0a59a43ab87491842590496a8d668b0b135c5fb821904ea059c61996850cbe15742f885851ad61ab22c2c55d0cbe135c1da83b71ade232449e82910b0a0a4a51cc38717ed234620485e903e22344099497fa73e3254096494d929a07040d58ea4929b3bcc0d490a0926732241188cbc8b3f183c2b1859e91a3064c06548c38a92188ca8f4513845a5144289408b88f2022a05fc0a7017e00aa3a8d6a91266359a120c61b040b286ca4740bf8ed61bc4320887d086a1c8c5f28c331842110c94b8c0704620904173914c814f00ac0538205017e1d42450d3070c82238a3a8c155180e31045fb881f073e1f34a7993070afe25b4b0a865721f230e46198c210cfa15742218d4d09ae119c8c88df5129902fe185802b014e05541028bd11882301c10c8177146210345178c39030e0bb41e187df24665a9405f875121e2200c89193688ea330cc0498099192a1174610844321c113a60aa8c40840b029c28f802a817f2f446198bf704320bb41c290df1fb63554863902d232e16048d140a797ca00ac05380bf04090d2e59e928d2d5108165e88c0705c62fdc1f5839f0f9a48ccb0a8c3318425c04221837f232d02fe5e880a700562bac05f41518efe28e205fc27505c60f5c1fa80f91882207c5b88c0714d60bdc1bc823114e2) (ReplayFast.packedGroup 6 0x1d605f80d70286087c1cb89eb00ea0664592824583fa2e3c42f8b8c833306641228abb06ad01d6a1b9651193e114403a42458e723f5c0529602843f035c05f842b028506765fd885f17f1066617082e9160d050e58f81fd1701035e0cc80d7073e53fc27d95bf0e6a31dc9eb81d10a81035e0cc80bf048a087c12193d702de2ea406f84110d1657b42d98b670dba13ecab780dd173e1f445c88ac3033a1ddca7c80d702861f6c59e88d311ae21fc49494a1065e2e745cd866b08ae169a2d9c0c9069d15d611891588633151c39b424585a6066605f824506320e6c0cc43018a6a30320cccb6b17fa22346098c19073e1dfcb5489d110fe0c0468181990f9a3044b0a919118190c064468c1318321dfcb5489d311aa1f7c18085c1181e22a4298822918210c6612280bf0631147629a85f30d350c6693c8319073e2bd468187cd2b6e25b4b0a8c0f182256ac6069701178e0364b838443017a3e0a18ccc1915ea147435583d118262ff48a289d311020c649bb8c0e86330f445fe914513a622043ef877f0a72038c114875f18220c64606451d931e2f1a161c5ed0be63302122c0bf048a0b0a193ca8d2d9d091693c8b530b220914adb8d02848b1644adb8c170cba164460c86790a9e0c9c60985f5048a30443e9866b2586273c4ea89c1128a1a6c29a8c0d08a62eac31093010a1a0f840688bc6848b304c2fa854f183219e42ae8bb717fa102417e8393258627544a2869b0a6a303439c851d178e0fa498c80d10eda0c84acb9595127616743e282448a3b09d496189d311aa274443f877f07fa19e417096cf161e08bc28d86ff2bdd0c9e2c88c19141a2ff43bf92c313a6235428e8301967a2f1a161c0bf24f22d4c93c81fd15e9088e4e08baa817f02fc5eb80bf0586088c18093d702de2ea406f86b5082614ac2ba886501ba53e43bb87db064e2fc2139c4d704e50c9e5fa8bf9065e06ec498832717e515d62ba85310cee196c9eb8ba901d21b4c04980df08221a2caf686b509f6037439a877719862e14197888112ea1a6c5fa85f317dd15d62098bf10a57143c07f844587de0402211d3d7175203a436980930302104434595ed0196138a180c0bf04960c0411180bf0586108c5fd867725861dfc4e9888117e22fd429884d71ace148c5f78465043b155410e4423a91e2fec4c18bf0860302fc12582c3044602fc2878bc317f60b8c13a92c30efe274c22a88d5167a2faa149c0ed01d2555412a8741137509ce1718acc8497218c5fd4223817e07fc5a740e781a21db4b8481ec817f02fc16180e70446092c2228b6b1152047c5f18bdf17b22f845f486750bda218c4b5424b869e2d32111c88d0011039e05f82c301ce223408f839f17c62fa4431877913a221fc5b58bd90fbe19dc2e0854f018a2f842f6855d232216f45ee8465043b0264a8b411f88221a2c08f4199818a0fa418040e7817e07fc5a640bf858602fc295868b0822047c073886501920d3c5af40e7843e1a2c20880e7023f2ea49eb95ed01d2056436984fb073e088a073c0c9069e55bc5ab8b5f1696358414540c98a9e13ec39a87650f3d02fe05f95ab01920fac073886312da24d46178c370f9a0e7cb0a9701184a110c1ca40e78192039cadb8bd5185e0b8c3e6839f018a585461b97010e2e3092073d5b707d615fc3e6930729e60e7c06286410cae1d24b0a80e7179a2f3c2f6827281cf19e41ec82e304ea4b0c3bf8273139e2c3c2f58695118a037c4098819052607cc9be811f04950326064886301cd032606480e7ab6e0d3c5b040c98fe256dc1a7800916962d445ad83d9174902fe20982bf03320b0c10e80bf1886207432e83db111a30f433a839f07a2302c4468c3d0b8230bc26b82e704620dfc9a1914b1b822404a0f9467112246642d991a4817f1704b7880e70b820fa41cf92c3139e270469b8749017e03242f5862d04e719e496189d5128a1a6c29888fa81cf039c2e08679185a30ec961877f0a62135c1e889d3181222043ef87510a4608a46118465186a155404c87392e2908760ff8b6103fe06641618b5f07b619e410e800916b64b0c4e789c10aea1ec41908ba516a108761f480d10a9e4c64099827301be221c1738777161d039e1f480e72912033410e8422841334a410440c98192033436981e103ca02340ac45c181a20fa43b680be8a3b0fa43b693190b820f2413d80ba83330b0c2098199057f218c686419983320afc6218bd5018a30dc4468c3d0bda19d41cf865d08ee27e4605447784ea0b8c1fa837f04620bec47f8903119e251428e869a857f066451382bf111a2f3c0628bcd0bda0e7c32e86790ef2273c4ea89c1128a15d434d87b10a5a14d45e480990c5a11da0f1c20903c630a215fc199144e5b94446827505c6197433c83f5073e0314961877f139e27444e989d513ae115458789c110fe23544a289050aea0afc9a187b1151a2e642f6855d0d3614d428d89fb0b7a0d043ed955717fd2e665d28c028ef314843bc8d28944f2f4c13a82e307b219e41fa888d018a30ec61a96ed0bda4b0c3bf89d113a627544eb8455161e21fc46a8945120a302415f869b26860d0428d89fa833307fc5b081ff16be06645a5432790fe52820ccc19903fe289c5ab419984ea0b8c1ec865d0cf207fc961877f139e27444ea89d7161e270443f8945120a037c9a1854f06ee)))) (q (q (ReplayFast.packedGroup 6 0x53c437d40d5826200944de80d515465254a47817703160c5c2f586950bf25bbc2a3873905065a3c9c6816b03be54cc17f84ba862f52241f883bf0316523c01287d10cf224d439993f10f6e2b5c4df89c50a5a272c4a0861b109e1f6c1af8a21130a0a642ad85830b0e11040a389f50a19035601281310fa226f433c85ed0aba14ec94b94910312190432583170e662b5c9f887b7116614b44e281471282160c220850d015e0354021839903b90c5e098853b252e192c3208409031252443b4831711520a0c2a3938d10424a5441d47d195e21f1e1008bec8e67305c1008b00862f14ec94b864108120624a488769115214b411487db062d14ee2f680bf13f214b48a287df139e27444e0887f294205bc3e3807527e214ec5f38733182d14ee3b4853b11511f1e2968025081a22a43a48769189220d42d9c53916010c5e1cc87eb06e20dbc02f823d07820a0402087c92b4d0c0e0c481e52bc6024c1818a9c82634cbc18b813100ea16cc6088c1717b64fc44df842313964b0c60c45b3862e04c403a85b3252e5254aba81890ce61f1c3e88bcd0fe230da3e8d5750fa21fc45118bd28fe309d41718a9a8fa30fd46218bd505c62a923e3cbe717c22f8c2f6855d15ae22cc1cc8535028e077404c8bdc8b670c5c098807508460cc42d992c313ae1ccc4828bcd0b9e300a399c9cf13ae270448293f117a630242e7c37905f516ce2118ff100ea2f9c5e08be117b20de447a45758bda2b5a29dc3bf12690c5e07f831689ef13dc34d431782620c5c94b85e90a9e1da49e980cb060616ca285c2e10432439a18bc131062e2f1c5fe8c190aea2f6a18bc1311fe20cc418b82e705da2f0218bc07507ae0c5c5ec83852b950c5e03a83d70ed219bc17b8379084223fc48089cb11ba2aa428596ad062d142e3bf847784322f02198c0750cee302c5f48bd50a9e00945b9847704322b7a18cc7331825084634d932d0bda307a012c0250cb60c64108834f16ad0846185807505960c64012865d042222340ff8c1684230c2c18c80752a2603c41084319861601d4062840d004a0c6476682012dda4d6462e4319804a0c6406296f886330c2c03a8131927628c40788187030204c2012c39d0a76544c29d8319061601d4004850b0fe20e4c47186410c920d3c33b8b4b16ae2d6c5af853112ee17ac2f985ed16aa2d6439c855506620092285c0f114620cee561953701b6085c03685ce86330c2c29d8075055e28c407887570a9e04d4a71806d0266010c18c87d32a32028218cc30b0a7601d415788e30c9628c42a780f10eae04d4a718133081a05043208a2f06320f0c3e8833b0542142a098c0cb026114ee29d830b00ea103451880f10302061c28f896b081a28c449d80f1073e147c3e3421384261d1a29dc30b00ea03140aa839d061601d42069489154614ec2f68afb0ecb0804608453b873a0c2c03a840d291224a429d89bd15460e7c05f89f90a5a45143ef89cf13a2270443f88c5138652840b781f103ea22a407986490c82192c3b296d501ea056442d81e103ba4d24021850c938714e457d48c58a7222645a196d913862be43a98aec8a770e744de830b00ea1034a448aa3073e1f3432895b72c2a5bbc29d85f3017f19d405f89f8915307d445488c493f32ff41008af2937b2c0c1008c188e6334e45b043e3a28a300a120c24112e10e761f1830b073a4d9c03a46b787d61f3441f8643107a2044aad86b68ca30e7c1f588250e6219424bac7b125991126a18844927e91cc617e94250e6205624b5c15d0b311f1eb1383c30f8d24ee51881870302147c078840d012616623e3d6270f8e04b2494c2fd031200c41c89425252e524432480f302b207840ee814510b6011c2824431ab3653dc2184919999a3002393cbbb10ca2e7a224c7270bcd10966768425089123ee68688631a05109654c8cec86b3196c5ab420bae4a294410583590849142e6aa850a91af4bcc9f348d3890e490a3e8c7d10f8a2024207879c89ab134c26a94311aaa57ea462c1f103ea4e349e948a9a7a6013c6804843900e0ce238ec40d2c4e07c218cd62707861c72136d5f104da5aac8e94215881a09e4a8683e914c21392077c54701de085418c8b2a8fab011c62c45998b3258923e3c3cd1d691e66037809a8e3b2b0caa68141879a0502108c54f07d61da442187d50f8e103c14082d90f321c74108438d81e2103413c83e909ca0344aa0838c8ff31b0435e87f8911b19745af48879876217c61e481387fa26f455447f58bf2344a060c0c100811e1604989188f0319e429a8d128ce302bc01740e78a9e034433880e68ef30b9c2104751869e2e7a338c099161515065f3944317c10e961d285828a231ce45c244fd8cb22f820ced5ab0fe102fe288914480eb01d405f927917ad02fe03a80bf17b5035e9eb81810d161044af68ba9104e4cc41d094f126521fd45d086712bc101d627e819d00ea150406b8741069e2d3a3a0c68b29f210ac2a78737a6521e1499888030f011c5e00e8013011a03b406d46ff9306523a2d9c4090dd515d61fe86790efe26f4428419d81ae1504275819d0a8259e42a080d71fb227ac5e18beb05c215d22a0c0d7017e2fb203ac07509fb035c05f932f17d901d61698074843f0a0c27e4143818632542a04075817e035c0a19679017e035c0a184eb00e906665a781fd15e1) (q (ReplayFast.packedGroup 6 0x1d2181c0d50c4a0c0c18b8c7102a30e640a8431781aa00bc0c3c40d11c628c4078851f030d0c0e5f48293867e00bc06a818d881a238c51880f1030f24ec3248641030e0604312812d0ace00542cc402f804a03540178625031a0a4c6028317004a035402b8075005e06343128293187a4cbc5e7820918260c0c4eb431781aa1894149818d004a015c5f142938a1a1524149418d804a0354017853f0cba015c03a818d062e0cc423b800d8c4a0264006447788ee2ffa198c54f265e0f7c32e9145139e27045d5833108ee2f22198d14513a622044e7867513c618f41938301181a1dfc4234317831a0354012805700ea00bc29f83df0cea16ac32e8209139e27544e08945106a20cc3a487b1118614745ee418d804a035402b802f0a7e19749978331183100be3359297292217a40c4864b01d206342748a7f005e0954049968c82db1c940b640578cd6238c518893b25ce0c5c325818703021b4c0e680cb08b2144c02b453f81aa0094312831700ea14ec29f932f0a9e31241498c170b6630ea149d489291e0f1c14945b398862f4c1938c088b0f305ca848c3a8a7f189418b8be68a775d1406a450d8ac6081223bc5f30f01115634d853518490d7e1eb8240862f238c51892e70c92061c0c08a80860724142e742c785da090215ec2ff15450ae615c8c18841308246948be2843b0fd41fb8be8838f30648a28bfc82a310241814131812626ea06ac13102a22f3406a8c2715f61d94ac2858682a3071c03a815127ae05bc5d480df08221ad409880d52df20c5c10e94f10df619d423b8af906be30b210ed3d702de1ad4aba8aa313f22cc433a94a112a621fc477897312d2226434d41c782aa05460988151179a03546138c3715f61d940e3898f17c1071e97595851869054609880d5038e0af403a821d058e100ca84831715fa30a461e853f0cf20542163c9bd15ea0ae65e3898f17b5087615e8075038e04c406a96f9004a19d42f682b9043a53c428685b3163a2c044c78be6843b17b433a821c857317b433a82b8857b04c40bb82bd0df64bac55142bd81aa5be409881c702ee103418b8677265e0ae6012821d0aba03644de8af5178e226440f80bd09ae08a434d80bf0fbe1f744b79491031224b447b80df0e0a25e41638d32843b2fc46078af90a722b5ca788c2c838f04c406a8025082608044de87d115f22bb468f881f07ee0874577827505c6115457982f706f2090417d8afd11fe523c0c588cf0572071c6cf80df068e0af222ac9832921087633c881f0262080406a8af908265be42068177062e2bf429884d704521a6c05f896f292206244968d6f01be25e42dd8d9e8263115409893d7175203a4369809310f601d435a957501aa1a345e68be11806087406b8c1088ab04c49eb8ba901d21b4c049887b00ea1ad4aba80d52df21a3422a8be3180a2f3c10e80d7182508761ee821c88ab19dc9eb816f1752037caba845508ee1a3406b8c0e88ab4f5c0b78ba901be115423bc5ed0a62135c34d896f125a252429395a32941115603a83d717be2f2c600821d85c62aaa098c13101aa309c61b83e3043a30c21f1d48f02ee037c1abc9df17c1087606a8c272df20872193c2e304830de44be421d979a00945f98531043a17cc60e8739013215545ca822d2e7d087633c8d130d362f844b7851f13960f8a098d32f02610546a848ad729e230ea098c0d52df205440989491292a037c10e8c3d1852277c5f1421da922037c94b8673031217b410e85b304820c9c13a877f13be11541718c0e864f14c45ef4241903e17b419f869b12de08a43ee8d13125a2f7c4bc84d71ade119c1638d9e843b30bc29884d70d3625bc496883108ca119c10e8c2482630354b7c81510a760094098824106ae17ac34a85f908ee0c9c27ecbcb0dfe2f3a193ca1516f213dc3bf92c313be274c06f88d5291e0c9a23bcbe317ba062c04c855508ee077c7ed80a286af19dc1ab8c011a622f621abc6770b662de41ab84fc8b672f2c6988bc089fb13f42d943578cee23fc4e5884f15521dfc1ab45b396f21a6c4b789cb109e344c1abc7db17c6062cafa861b1156262a120c6770a7600940988c2f17aa30f46058c1917d20904a47948903160de42f585f901da0efc1458cd1184a310c04c87392d4a0d5a29dc025026217b433a82411a5227544eb8945120a1a6c27e8531179513f629884f787ba2f7c6078c0105c60de49a14241985e2f546058c1917d20de429884f705f5054606a96f902ee24ec078851f0cee05446148531026a04b42aa80b90422090460f41518cee5be42f68135025a14b42aa80b90d3625bc4b889cb124a05448a28c0115922ffa0a8cc2f15923092098cbf100ea2fec0bb851f17ea34bc5f540d5804a035432c86912dda2f340988ecd29e21d92098c65917e65bb409880ff186d04c6b76813129e23172098c6590c620fdc27e8c03026230c4a47817702a113f631894910a3e054606f899909f904c631982f706f20544b3284fd02de28c206ac1310b6603549eb816f08221ad43458131062e1fc437d946f0cea01d4a7c87db2942252c43f89c112e614ea3f8c41127ae1a2c413866f02aa2ab4ab387a8862f17b418b8aa281ab04c406a85b395f64cbc3b24587a9e230d206ad32f01a914ee9f885b30d3514365818bfb18860d7e29c8ad6862f17b49ac86fa85ff) (ReplayFast.packedGroup 6 0x61c0c286430c9e15ac1df83c901da00cc10795ba830b062c0ef416187ae0b9ca07415b83da170427e4055805e0154066c4fb17524f5c07680e90ece0604369820f04410156017851300aa0264163843f0c5a155439c8511026e01dc06880cd041e06040ef815b08c614249c140e78daa106401c4055842200bc02a96f10a2619dc99783310fde05840738c1917b630341808d1313be17cc18c40e784224cbc01783310fde0154b788513030a08240738bdc84130844289802f06624cbc3f780552de2061422a81610a620ae4104949102a2037c3128356841300bc1988385043a19dc1f18459041227544eb8945120a1a6c21085f305ce2f8a1f1cbe118060f8c5d28c3088ab039c5f34185805e0cc433b8c4317d2309415c82e7070a30dc9a18459120630f44a285f308a905865ef8c2f181e039e96182e7070a225a02ac76d03da13f407380d10a9e0614989805502c21894b8d4513933e00ba1f8c76d03da13f406888b084234cbc017876b086a19dc017876b07da20f43e092d30c82190c99587230ee21dccb7c95ab0e9611dc13e80410e5e1e7c3cb852d0eee1c7c28983f10a3a0ff442889d313aa22044a2869b0bd6063c1088c1d1ace30c228ecc19186e269461243f197b62fa41f8821d1a1d144e33b96f917be30bc61387f518350ae633b82b88a1b19f45db44598d1211620afc65b02bd13f62878b72866b198419a431b863600aa1acc34f06b113de3f4856889d301d463444db850a00ba26ac30b00e9101e0cf8590844b1384112434f833e0d3a086c407021911de1f6968888b3184451a43f197c217e45ee4331933e01d2181cbe704320c0a18bc1292bb10c0e1708aea85ff326c09b42c78e722e5212ac0990aaa0952149c3dd04320a4a15ed43126d10ae629a8b2c85270deca2c42558e7218b4b7f839909a909062f9859283c708645fd416b978e5d045f6415f8cee4fe206acbc70a9e2dccb9f4033a71e05aa017c03301aa00bc31283a103c500be0178033052600941f7815f01aa0954b47824129f10a4e01981bb01a909565d48032848310444138857270203720f1cacb09f5057e0aa8033805e00cc0af950905fd057e0f18033005e2a8c100817702bd078e0f1802f048214c457c424183c60354019802f15461a240c593c30fb618442b185e308ca090433c948f01be52240bb83f1109e274c44085290efe25e458b424180660904a848c3c8483078c12a8241005e00cc55182f901a9078e06a8033005e078c15e4255806600bc57e95091379078e0c5866b0ac61a243ad84db130102fe17b83792cc900ce019802f15da4cbc1008bc680674cbc017803301aa02fc0f187330402561460741e3acd21d2459f8201181e071c05e8a48817f009401780330fa2035457c8b03017e2c0436189bf1396451412a859715e502fe0178af507ba035459f82c715e500ce05f80330a7200945e185ab01aa08045e3974317a60f7c31283a10526078c5e440bfa65e02fa149c3a10c4a114c2a3873914aa227a0f1c65d0cea17cc05489750d3502fe0198539005e00cc01287c7137a0f7414980d50c4a00cc335802f040202fc0c48399252e19240f1815e817f197405f81c70be6273cb7789c10a8e27f2149c0d52e8a00bc3994033805e2bb4997853b005e26f42d5803301aa1894012802f0d2a14b429a96ef08a6266c39c8c95099a507c23842558c4a45145798189252e0e6432481e3134d00ce0178af5005e3b3433a80d50e660a4cb4f941b0e921ec412a80332dde17cc05f818909d2216c6898aee852700bc766867501aa26fc4e489cb128a451434d8af30be64a5ca4883992dde192c4878547271a4cd212ac62313c906be0d78b4484832f5461795851885078e0f285a101ad06362f98d1282db1dfc589415f85722bd206bc85b02b60782019c15f08b200ca017c02f27ae2ea407486d3012603540c380250d1a05b406b81bb088905b6211802f805e063406a81870c4a0544602402f82da0c5c0c6802f01aa20b43128151181624644df89cb1a51063606a8187005e05b40c68293179e078c5f1418d848245144e7818d02da00bc4e0882d04aa4cbc5634255a65e303a120c18d265e30620c6c33f02da20b4017841307b60a4c03a818d228a09044e789d71382241412a82e70af9095627b8bca831b0de45ea8c2f05162fa20c3d48f01da03a412a818b0c2227bc286416d830e03540b6862502a2301417c8c08830f05b4017818d01aa18940a88bc5030e0c0a0a8c51f02a10c0e604944317f9061e06a862507b2061c0a88bd91812300417187cb0cb600643ed852113ae241423b934306ee58520c6c16d01aa189418182b102a2302a0b6c02f0662144c0b680d5179e0abc27e853e82db0cc406a8625031a161ca21816d1825063601783310a26147419f80d506f206345cb853f8c4a2f8c0b68be68a3b009403a82af17e9144e06a83310c4a30f4621816d8d1252240c585630bc6324c412866d077e05b432a433181aa0cc415880750a2614745e99443178e0f5c17382408a3b144c8a289cf103e035419882b100ea0bdc1fc862507ba21d4193932f1c7617cc34a8c0d0aaa38ba289cbd501aa0cc4158807505ee1894621944318320de417d88ff11ca00643ed909686630a4c5e0830305260cc406a83dd0ae215041638bda86630cfc01780d5031a))) (q (ReplayFast.packedGroup 6 0x2d8410880212cd21d8c3e5887d2e8a19b404080e50c4a2cfc00c86250e92218c53386750b562fec6178bd51816196c1f982f7018e14b42aa8c251fe64b7426b85f308ce156c70691b91c1e0a1c4d040c790c61a6411d82270145008604088630422039433a85ab0d2e1a4c34c81ff083e107461b8b610aba031c2aa854f184a30bc26b846708860b1c0108723063646a2010cbd50a9e30bc61b8555184a110c0f180212dd25144870402197aa078c6178c37184a110c07682cf2d4a431c16283bf004220ea076cc2f186e309422180ed0c8220ec96987c9077e116c06a910081db238c94b8be9181608c407681f328c24322076cfcf28a6433a063c0ed17aa078c06384fd0145031e0768255184a2f540f180a3059e5a9464a8fd7077e035420a40818102084406397450405031e0728211018e155407680810d3205ac101c34f16a5031e2d5868d010218bc063816718ba039434c8c0d03d635e4834854f069e2e6c5d18241173907ae5a981e983762fb206ad2f71f9e01dc0f840818422020433686f10c4a2cfc06a85550e720264b89805128621a5cb7140d581021894108866d0de216ac0728b3f00325d14b3487cb1fe6159453780510eb219243b188250c9e22243978cd881030844040877317da0354180833b18210206040855501ca084407681ea81031a641618c5d033e084407280f9181e304460c8c0d103e090410188ad03d215742218a4b0e961c045ed87b10102160a0f4c3b10772303423385ab178e0c9c0f48bdb01e235344bf8da483d3135c33a82e10efe07a488496b717f903b63a580ec8423039447d41bb82963042072c0e5071a0f5c0aa844701fe06ec182834f00ea19d45a68b5904222d2c1fa85ed05c60aca1ebc38d01ca21940aa84d516be08741a7438d81ca2d4c1a7815501fe135410e43638786552218cc55d08ce2b2493b96d681cb039418c80ff060a111c0aa86970d32107c20b83598cea01d4159d3d702de2ea406f80dd0eee53e43ed835712d22f146008bd904ea135c159435791d623b444089510c710cee2f6825486631abca7c40e586320c140dd80ff02aa1a5c34c80e50aaa1ce404c862d0a2258dc45582cf2dc50396a7c80dd17524f5c3ed877701be05bc072432f97a608645fc4327978e08645f6431982aa0c6218dd39525ee01dc09642ff8aaa1ce404c862d05fe10d218cc075019a0c0e1858444856703745d4877705650b1e05c83551b8a371c4f942c59f9e481c0e991da83d71a5c12a41e98aba119c33a8d67126224dc43f88d913f65b242de40e58cea03944a78881065e14a42338cbe81cb0b0c33a85c52942119c66040818886157423384d70cea24f44a1892d11ee24844bc81e903d6128c072808110dd0a1e14386ac8483157426b8675103e2244497894b0aba17b46b38467108a5b5a11dc1e317a90096093838d004908864ea85f326350646093822100ea0fc4012819103fe2dec5f64221844208ec0938741105a0c2c10e422183220c2c09382210a1e3f645bd84fd04462ae45f48a8717a9088e5ec8a87178908860c881ff04760f7c014865d0bea049c2a78221183230445ed878104464b0a11dc19103fe0c2c0938055046e5d0c2878bd316f60c0a11bc30b182e1dccba28bc702ce304427e8b68844306440ff8127183203c455c875717f908263b4933283230644093854f00aa01d40788133169e03440124191824e153c104842b03221a2c39b94f883230824185812709fa143c02a842b072e0ddc2d58b7b13d606441108a8716ee2d92110cb6316de086421288032291082618581270a56082210ec50f088908260938055041203c4518875702de2d4c5b080bf16a1082602a82090fde0c2c33a8b4d043a2d2c11082368447273c1118c0c846f2d4c5b0832716a1088602a81270eae037c5a988e116c10876287812684130c2c09380550ee616145a58b4d09fa2a1a0c8cb7d150e2db20c2cd5f09f5049e0938191043a0612093c1270412238c339887b00aa0d3c18d80090442084434d897b120a08dc0128b4f16a600941eb8d6316962d841fb82ed084108865ad85ed16b1049e1108127032301540c88009146203c47ec833a824f088443d822111c6193451880f1081a01540048127046e00941f7823b0aaa04cc10b80b12a6e0d8c16a423b80120d3c5ab8b5b16962d7c1208b54846f28c40b788e30ce603c4206834f00aa09e410a84e505aa1ddc1178079046e064c5a78009069e2d845a88a1705ee4afa11bc20f046e04b42aa878f157e0aa2093ca3101e2103402a8009069e08ec0938025169d049e02a8009081a03c4518823b11c61904324830b024e0b145619537042e036c3e596692966169a162c0f1058908ee13c823b1aa508860c28209043b5b0ca228055069e2ea406e80df0eee2d7c5ab8b4b065e4bc4a1a4209830a01d402a834f17524f5c06f816f169a0d3c5ab834f0d162d4c1fa80dd289e1ddc5a894f9065e0de417b87db140d07b626f8a6c830b08740f6820909d6258c0c241ed83da01d210ec055069e08462988b56841301d4b3c81ed80aa0d3c5b08b4d16a6063696189d7120a05820c2c05506b200241a78b6116b62d345aa8679031904c63a5802e81db0fb4ad5876b13221c043b8879f0b9a59343978c6c8067186c102948f006615ac09840338c360814a44948f0d12) (q (ReplayFast.packedGroup 6 0xbc1088173015a19e429c84390c62344a108c17301f21aac55185ed10fa1d920b9c0ad001205cc5808127032230ec0129495055e143c6048be70efe204c5e94173801205ccba1834f024e53c4574417380122bd402a812716a6009411b8bec815b00cc0b980f903fa26f40568b6082e700cc6218203006630640b980258012009426a41738066002402a8b6107ce049c3378bfb0ee6510c0b38173288e08ec80e420380662c0a0fcc033292a30f2016c27907d200b41b382a483c7114c4cd87390a8e02442ce8cc30999035e1cc8189157a035a0ddc3871aa1066e20686d9047a4acc523837482f71834b49962c82cb2f8c0b28be082eb0f7c1fe896f12e2272c4e08851109e20cc41a877d0ef61f743da896082e7052c61b41658012049c2a7860f006605945ee85ff0a6a49820b5c0090321059630784530e720e9c657403382aa01d4019830b02ca067c1a780ff043a544a0b2c03300120594a8981910dba2d6a0b2c033001200bc02a957502aa111c3f7816504020e14579823515dd0596004803300aa55d45d480dd29f21f6c3bb815501be2ff457a8bdb05d2008411882c081db19d4004857481c30e5cb1c90fe806700240198741024d00ce01982d2815b0024b3c802e80670024b61802e80130594100816b01da00cc0b980e1178e05ac07687cd015a56dc203896d02ca03840048c0f18222d4c05e839f0afe1adcb0a8aa30fb60b0c18c8c0c82e71c043b583230b4900ce019807481db02b40764165815a03840b2416b81c202b447d40ed81c200cc1258bec81c3038420580ad01c25d0c2038033169e53c4070c39d015a0384019932f048903860198009164902b6019815500e900ce3498697006600240dd816b0336544c4de886303f2078c5e38c0f14961aac3a587010de221f45518bdb0f6219043b2929717fa05cc3ef802101da23ac26c827701c202b20b9c19b006600244de8863037607e45e386f10c821d2c3b583ed017231f415540ed8fbe0bdc2ae83fd06f600840bd80ed11ce1dec3be817502e624fc3d283a483f300cc004819b137a218c40f951302d606ec34b830b050a03640f18c0f017a07e40bb8203137a2a8c5fe87df2a260c9c108876506325bbc3168fb71ed61fe411342118c4a01447b542038012135ca898177154602f414286990d1e1a4c59f8765064e157417782030e92514469a89a084074a5c320883b218e3d8a0fcc1e302d600cc004819b137a218c607939317b5078e0198165033700cc0b584070336078cb3c8b4a833706ec975803302d6101c004819b03c61cc45ab93931699078ea7881ba833700cc0b5840700124cbc574416b837600cc00497430ee626f44318bc703762ab401997430f821dbcba280090ed221041df951329122a8c4de88630ee61ec41e086990616078c3b281f9081e0a04020816b0336151c5fe96ef05264aec8c841f98ee62f6cb83827501c6154c3ef86eb17f9078e0dd80332e8605920ddc03311f600cc9978a3f001207f453b419b87320c3ca8a418f81de1f0cb16418787320c3c40b416580122c9c58140338066002499782d2818f350c010403386160024019816502aa53e406e84110fb61ddc34b86992a264f5c5d482f52aea52240b7830901be2a8c5588187018e2ca20c3d70717fa2f1c5ed80ff07f209d46ac8c0e82cb00cc07f800902aa08041828b1104062a8c22381650d2e1a641ac416582aa2c12072c3bd0c6d00ce36e80090df655bc34b869927ae2ea40aa94f901ba05bc06f87db0eee00cc5fe80c78cea031c5ed403380122194399402186f628ea00cc403171100260198019265e0024ba192790041006601984eb01ca006444340e580661d04072803302ca00641a78b5a81cb4cbc019c1e30066063c43182410b0a039411280090afe2fea072c03304821d2c2c2818f10c6078c11282f90012186c0c3830b186e30bc5ea823b184a33cc176844301c9063e01982af0421061e2aa8739192d0396873822d235900ce0f184d5030e218c5fd818710c6135411280330012143c0f188fb05f224d455690c7031e0e8c072418f87821fdc0cd95cd1176202c42c4187844a52545ed81e309aa089401980090a1e01d447d82f9126a2ab40b383bf218e07e41d18187172231440dd8a7a830f059c2a7869903d608c48124033844a1354019818703c60894522861b2b8e218c26a807529120efc5f4886317aa0afcb52821910c61a5c86982311815061e112861b09aa09040c387010ed61bc43b884350f82190c320847704fa010421b872f031e1e5a0c3c2250482186c26a807529120efcb528bdb178e1a5c2854033a912061c1e582ff006509060f188fa844b00640f1821110c630f2108c0191825078e0aa801903c6084407f82030ea207fc5ad42118dba078c00c872703fe089426a821d1991080e1ff82dd078e0efc27b88c92d7a31fa0f1c0190dba0334211956f01ba2ea43bb80df0d1e1a646098be3179e30a4520827281db4f24a5040e582ce2d8461b823b029627fa063c2f706f60d5c84b401980320e7400c84eb00420062040c2e104624322010c699265e008451f834f0a9e13f4051850f0476217c197402188560e5c99784051ed25b0c1ea83c30f12576c3a0834f16ae2d7c5a78b5116962a3c5a640198422006418588a100e900660408863042203940109745069e) (ReplayFast.packedGroup 6 0x245da42738012334a134c009190509560048c628497002461c42458012332a120c009198908f60048c4a8477002464e423780122e2a11ac009194108b60048ca284530024652422780122efa112c00916b9088e0048bbc8443002462f421d80123152108c00917a1080e0048c208403002453541ff801230aa0fec009186507e60048afe83e3002464041e3801231d20e4c00919d5071e0048c7a8377002462d419981e61b620cac19515ee14bc57c41958a6614dc60d41919486533a0c7c6130d0227c20bfc6690d4105ee414882b008105d61c58383165105ce1df8a0282d700245f241658012301a0afc67b0aba17bc50c415b801230fa0a8c009188104c6006812780123052006c009001a4fa401d80cd0889003600493e9007630fc098800d00124fa40a88c4100124fa46198661024d054600483db27d232946508c9d10c219fc2878c4b05da0544646965312f90546a48851f01be2384274413180124fa401d8c3f00124fa40068c410cc603d4093c00910c20f6c61c8c33031a1edc5f2802d0a3e301a07ac00917ed015e004850717a1003600480f50c4a4fa401d8057194633ec67e8cf70a1e00342a78c6519d213f428382ed04320e6487380a31976126c3ef90e9100643c202bc00901ea18949f481512ca600240938ca519f232f40ad84fd00ae319c38b8c89043208fc040412780120f6c4308131024e33d40c6815b00ae3212093c009031a049c0ad8057188e31bc176897c824f00240938c80826300246508c9d191a056c02b8ba509d1049e20680f111c624ec4cf8a2f025a1924320827f0acd03d600493e9188200ec61f886118722fdc3128151180e35dc8a28bd113ae267c482816117c903b603b8cc281d3002452b40e18a060d52069ced52336044c7c040d18012315410c8c90817702ec00494168197002462a82ef166502ee0048b33161a0b8c58d40adaa420102048cc791956313c65385ef240d01d634289b480ab18a45904033843254a4a87961e805f0f7c3318753287e0ecc41b402dabd620ca013c27519c900660048018804b0bbca1940198432314a004c009003207fc016802f00aa00cc5ad82af169a285400c81ff005a00bc02a8b5b055e2d340128b4f292a06ec004812705f6009c5a54033805a00640ff803316c101560048191005f00b44118018805b00641008033001200bc02a86ab15fa00b47668b03081a01d4580809115e20f445798a11139e2704ade87b1073e561c05685ed08622bea056c0190402002402a8075160200cc581802f0d562bf4016809115e20f445798a1113aa25140af888b15f1024600c82010012015403a8b0100662c0c766802d005e1aac57e809115f6035c3128af314220bdc1bc89cf2cca27040b795bd0f6205ca048c00900aa006410080751602104c0198b0307ee00bc3558afd0bda0ae458e93f101da5bbc57c89bf0a5a272c55487392b6901d60048131005b0064100800900aa01d4016818d15dd00b600c82010012015410140278a9e03443b694ed0266034c07480ba803302b4013802d01222dec00c40918032024416581988123006401987310cf2100441680090616024420381fd23aa4d5c21583c301c20ddc1cb86fb15e61c7434482f702fe2bec2b1860f031e1784979833c81230c2c00c800915d24d5c2158b4b072e086417790f3192a3f5cac6826c803301d407a80330122101c26a8009019605ac2a7850f1fb25b34111817f02ca00240b583df0cba00643a4886c80330fec01984070a9e00243cd8777155227444e988e911aa05d400c816f069105d659e8bce819703d420180330122101c004816b187a07e434484510032302caf680e9032a09a40bf80cb186e19ac2b1860f0b42138a07ac09103fa00cc20384d5105a002439881990806559cb3c8aed04322a0c07086fb292a1a247c38af302fe2bea070c38915da08640148ab915f60384579409189aa19740198009169a16fc5b080750122049c0c88b5b258600644e789c127e220cc5ac87b10cd6167a048cb4d15d200cc5b080092cf2263c5a5402d804e0024a89802d17b60abc0c88c12805b02b441680272a2600945f687ef0012049c0198c1916a619740c88c13292a2ff41be82f702fe304496189cf11ba05ec60685ff0f01009e997800900aa02b4416802f0d561bec33a865d00662bd40138539005a222c5f680ed0eca189406b81e3038e0884b77402d801201540568af5004e14e40178279081a20b435586fb0cba00cc60784d701222fb41f4950d2a820f4420781c705b6273c07980f52ae62494514802c812302b4004805515ea02443b28027005e09e42068033183220b435586fb0cba1fbc31280d717fa071c1fd82f70fbe273c4e889d5138223a44a2883302be1ec42f996ef02e605bc0c0966506a60ddc117890f0b160b520b9c40d03e207d407980f50c9219042d140d78c4a035a048c00900aa02b457a853900663064416802f0d561bec076822917da1f7c1e88bfc804f002402a8af50a72002401780ad02e6303c3b68bdb0066306402a882d0d561bec33a8a4b0cba136c57a807502ea03b434d87650bd617ccb77899b0d96009c0e480910c96137459b41738012015457a8bdb0066284c60c40ad82e607f40568b5f265e305a056c1730d1a02b42759326815b53c4004802f015a1d2c5ed40ad8012))))) (q (q (q (ReplayFast.packedGroup 6 0x8840ad80ff04820c9c07c82910ed60134154874f023227b462b80fb2342465c27681f081f71dac1f682ab04fa0aa44f6874f01f21dc4380829d050610b440487c1101603ec3cb80410ab21c84268404d864e1dac1f68a43009a1aec153823f04f659f49b4870110121b3a026c3ed009a0a7208cc76b05523e044f68f830ee21c0427988090ffe202c7ab8f8b1f2204647c44291848203e427580cb047603640ab80a908d632547eb958d2d2908ee11d802f0479006600c82b8848349e4ad580f9019603640ab839f29e63e4c7c0841d048103fe0ad822101f25d0cadb876902ca03d4b348773126a03fc55681fd077e05443d894891546049c3ef80f901520a4c46d88e5129225a48c8816f0406151c454415781f2055a138c39f025b267c49d80f10e3a04d409683cd078609fc2a796448443056c01d81f8829b067c0a6815b040300ec5c140cb85e6032a0abc2f9087a08820a7c2b105ce08fcab2414d89d6056a0a4c3cd0591048e4038794819f4a5c993406380c600aa062c3fd080a0ffc2038f0a817b4bcc97a408782ce053c895406382ce2a5a028ca3121a22a2a017c0f500c600bc32f805103f9018e3d8812704320bc405e8063019e587c3a4815b0522195c41d406381f20314093821905e20f74270828501b202f446388cb119a014445f88df123e23f444181fd00c60c5417b83bb02c9018e3d987b90cbe086410084e1050a03e406c80bd029a05242c0857b0766080c043853d02ae128c13884f102461d3438a806309b221e21ddc399292a4a5c69e8d3b154619cc31f402f81f20314093821905e2138414280d9017a00bc0ad83bb052308641ee80bd11820a440b543bb85e2231c46f829302ca0e647c0405181f2049c10c82f109c20a1406c80bd0c4a01447b14291818a049c10c82f1017a033c3a48290876716042bd862d1ed635547ce429185e202f41ee829107760ee41d980f902ee2a8c26b85330cf659a40fe855d1ade27cc46d83150b02512a062c127018a0dae1c280f4818b0a14062812706fe05940fe9297292a2dac339899d0ca215740ad853306d5090606293070f9a1adc3ac876315ba1904b0a87ad078e07d422d8241103207448098038887b07e405e81fe8873105460d430d89ce0c349d282da852b0a54539443185f2303a211d19b036e40ca14ac29500a64a2220bcfa5248a13b4903441585f22bda205d43b0d490c6e8ee91e509023baa0bdc72f0e6a05ea180d45117250be605e80a885670c6c17c82e7060107c612281f12aca0aca1acc35902b505fe340861502fd09362059171049a4452205c26704b6433a203c405090a3c9a202c3fd07fe126c2418f0c87ff127c24e88d287fb2344b7584a1091648da1f8c4b527290f8e32186a287630ec4b7143d78b2a18ea18ecb7f273a2e02156c3bf055904ae0958415063a10f21eace851d12124474643bd87160e0c65443b18372070c73f8e8d049e39f2095c4150256124c23d8f0c82573bf42439208816f0234049812b025202dc3c243a79256248a1cec12917510e36b4d838d237212848dd438d891612348e3437b87022ffa1a5d6e914990cc634286690d4d08462ae850c82bf155c58440a984221a14016830b0152057c5a586a90d4a4d1c2a8866515da2f2454a8bcc82bf02a4108815f291e4e6454286431435057e054833117aa0844342834b0d4a15b43348bd310c2057c5e3434b979e0844977802d06621d544e789c1138e2f4c9f8856d179902a610880a90c562d2a054c2110d0a02a4576855715c61a9c3328615179a00b41858bcf02be0dea054c1fb178e0844054861502bd02a65048210805b0e745e3833117aa08445e187a117a62184b72868522862f341c6802d179e185435480a904221aa41988bd50aae2bb49618bc102ee07ec5a540a98cc20cc45ea88610422273c4e095bd0152155c5a581fb15d900b65e2866106622f544308755005a274443f834b01522d2a1c6c2110d0a450c5e187a125de28341c6439da4f22f0a198c39d04221b74342914306610e96a7c87e701ba1c7c54f84fa873b53e43ed80dd0eee08442b68bcd08221a140fa816f03ee037ca448bcf0c56279c35486670a5a2f2c26b867b0a4e01544988bc910fe563a054c2110c561ec43db8bc3073e02a452d8bc8871b2f4c1088685179e2f345a585f102be2f1c2ae93990e7e2f245e5844306f60cc45ea88610a1a2f141c9840905fa5c040fa945f0ba90cc65e682110e7e2f2c9cc8bc908862f3cab7833105a64f5c561855708ba1e9a1bdcbd3178e2f0c1f78029020221845ea415f979a2f3c2ae82110d661cfc275927902de2f2c9cc8bd31786197c5e487b70bde110c2c1893d1292057a1bcc42f1fee2a821baca39038206dc74743678c4a09ca1acc12710c205421abc4c30092501218cc1bf06310b4624982d086a71a1c237434f8cfe2382004c0092d09029e00480a686930024426433b801224ca01dc009007500ae004802a865f002428b42d180120b42193c0092ca50c8e004967286370024b0243198012339a184c009196d0c060048b1a85ff002462342fb8012321a17cc00916650bd6004860285bb002430342db8012150a167c00910d10b1e0048866858b002430042c38012182215fc00918dd0ae60048c8c8567002465942a5801232b2143c00919750a060048cbc84ef) (ReplayFast.packedGroup 6 0x38c0694123905a018402680270246422a060c0270ed203043ca40e7905a0184026861d0c4e009c22d96e90dda422a072c82d00c21aa402640bb905a0184573804c814f0e0c64540618176018433480a70ec61d64187876b0ed206740138685138e2b9c204816701b2039439c87930e5e439435082510602201c40683072d0e1fac41f957707861582072c0a70ed202ec4e3819d00c2059c57384eb0ed6009ca2880e5160a1e745498993014a039c4a3803911264da2073c0d9206e3d5c81780e71d0104360b38ba702bd039607280bb15ce029c3b4876b01b2067403089c702ce102434286690ec61d6418780270f3a2a4c4c98301021a20fc83f817e821b029c3b18759061e009c41287c110720944086827f033505fe1e184091176066416f415f81b22c1481e903920763d5c42281ae81cb02ec57380a70ed21dac4e3819d00c213ac3b18759061e205c31386152dd2204440b802b02ce514405280e5174e050c0e08e7d04ca3a320a1c0d91eb23a0c823903f01cf126421c40e5814a00ac07180d90056020c13186b91cba26e4302843881c70e2c1c48bec81775a840ce80a70ed600ec3b494510175029e0ce80272d421e6c3cb8739014e3f5c07180c1007602ea060c72f0e6a009c55689350f820f0c06040e3804e1e5c39787350cd2422c96987c1100e0f0c02087470197192c35240bb81b207e406580ba814f4ea43b980e4804f20b4053803b009a0c140ce80270e5e5a8407380e30e9611dc3a2878a81cf009c41680a7009a2ab449a88090302201c3fd83c1077e345a071c1f901963f5c06c80bb82ae2e0c11d8f63073203441c28f80804f02ec013879e8177038c41680a7009a5a843b18759061e1dac3b4803b073220443e0818103f203640ab896701763e2c7b982591f01038e41680a7009a5a841004009844a002407a40a7804e1aa4053878d100e422a053c61d0c56189c013817f27521e840718aad2116059ca289303014e251c573843901b2029472a8f5d04ce3d52053c61d0c4e038c556908b2dd218ac01380a681c7009c3e087c910164ea43d083d31212050a053c12b15ce0292013c82d0f1e1e44a79966904221f24013804d0a96155c9d4855128d6081c22d8439014e1854315880b260600ac0b380a50072039c1ba8115051a057a053c78f105a009c026854b0aae4ea42a88207087219a4b3482110f92116ca3581810f22061c071402784221f043e481810f1e59a43c888252d42009c334854b0aae4ea42a892d3040e116c1e083bf0872061c05380e3960a038a053c615014d061e929930281c709ec10d828880c7029403140a78d3a1ff4405836d06de24243a187a8804f0c14b5082110f821f240c0878f2cd21e443bb88250076061c3b98209126a19bc1e083bf0522009c3fe836d06de24243a185c9031218ba013c0bb03f2205c3ed87f725ba2a8c013838d014e038c23382690bde46e2053c1f9154602ec233875f1b9a372c8dc8fe3125e24dc05385ef043e236413482cd04e5009e0e381bb004e0722148c3991705061e01d96a1170600ec10887c90ab21e3cb50818129e61e441cc829b0c5a061c3a2847703122a8c0fc80bb02ae03647c58f811ebe3e2412c85af1ee6507c7c242118f1e080e4169749211620ec01d81f9009a190406741818f9229e2072c03b0ab1018630e8d26804b080c0128c230cd201842758a85116d01860128c2315ce080a012c20301ca30340128c1f04222fbc1488b550526309403093471fb218745ff857318390186108829101ca303410180a5053a1aa42a5818117fe0e5c031866500c106061018293184a08445f7829116aa009460f857303010a761488b5515ee020c052821117de0e24101861d183a251c0b387b71d06202c748429384061a0c1488b5504222fbc1ef8025183e282c8a18bff183a251c17b837d066a1edc442429181ca4cbc606421181ca49e4606402581ca3034101949517fe100ca8486810522084457b911b0d4a199cb3b9279183602a45f78947082a1d4c01242918c2a080a108d347040506065048c1c81cb104c0c08af701ca22dca4a86b5291e05dc5ff8c2501be2f7443082eb04620b5a072cc1f0302104c10188b7042221840728c248423104c0c088b70422309407282028423104c0c088b704061a1494b8bff105a4a941bf8413116e080c342929717fe2bdc179897c830320b49528203030230941fb886105222d5489d8bdd2586275c482838b0ef10606101818114162ffa0c0c81d04060cfc1f9818101ca2454a1693d70ba653e45aa8c1b0cae19940b78c1f0fb60dec60e867b09ae1574954894b12a6224447783b5069906061018c250302218410186850aae29f4a3c9347183a307c2f5821085234fa41014181a7d22d52072c683104e298c5ee92ef0d6a2ea49eb94f901ba15b45ff8915183e037c5d081810eee30741fc8c1b0cf6516c2ae865f09ae19543348c23103a18ac9a3829115ee0654497888109ea22441db83ab17920ee4072967905d63032148ca6317ba4d1cbaf8af71036306a13ec45f1f1e117203ccfd106ba01e4b11879c84f71194144847d091246ba120c3e7084d088630b81de83e311e416d414da1d620bc877411982ca08c40b540ff87b60f8410e40fba7ae01cc5d4404d829a08940ad94f1044203e40ad80ff052201343a582b2809b)) (q (ReplayFast.packedGroup 6 0x32a09dd1af237609fc8e340e9a35a0a6c8d440b798e60ba4597409383aa076c0e7808d01261a140fa840d016e5132049c68503ea0f1ca268093025226ec1f18144816f4e64072408d873200361d0800c803346ec8b882492229003616b81f90132076c093839f001a00642b5820480330b5c0fc808d039e0064093839f001a1b74049890b041e02dcafa88030fe61fa407486bf0dee0efc09d829f0f2e357c18b878a8277113c15440e9845610dc3ae82a8816f006416b81f9011a083c0ed81cf024e0e7c00684490126026451690f513560a6435e80b7045611c425d82a904d20824068850f277d03468b491af0492441a00cc2d703f200a400c4081817e438a00cc2d703f2023404c81cf03b607540cf839f2a6600ec1bb807f192a034417581ed01020a1c00c82bf0572439c8059083219204ec11980e90b561b740be8281114a21844aa85b705e903a687383090b5e16d41b990e2810307b4040823d05fe08c48489151203e432418991550ffe45648ab80e90b621b7412a40818102086411684e904624f5c11488612ba5020604090e72106432417d834721e2200c87990e910c20a6c19d90e30dba1fb423a40d1854a08740f180d101010b5e1d080f9024e0b5c0b242eba7ae0c8a16bc2eb03f20bcc20981cf27ae0544176835f1546523c0bb80df02d6046416b42ed873e03d2175c04d10c205440e793d685cf11e439642dd88f20b72172c47908950b7e23c844c858b11e416242c388f20b0a16dc47908d1009624b802485ab126401242d1892a0092166c53d00490b2624980248567124401242af893a0092155c5f700490a9e2f7802485431234012429d8916009214dc48900490a5e243802485271214012429189060092146c48100490a2623f802484ff11f4012427b88f6009213ac4a1004909c624f802484d3126c01240c5a5e603120cec4bf0339098e248830c84a30d541a54241806e0b4211dc1250fad07360e683d6843717643d542178dde0d5a10ac7a101e1084637786d684172a8ca2186fa8413123c01242018cc207f20f6c2ed05ce0bfa0e4d3c10ac6338a0e3c5fd004906ee55194650df506be3f48b40833b00ac30f90e482af1a042054085810a0092059c0a901f202cc1cd815b03fe055c0b5958501f202cc0aa835882af03e4059815b03fe1d4ca83819d02ae0b9413a82970f620e7cb0a419d947a0e7c07c802502ae0364b8081ff03fa14f422185591f35066e0b582e7024d066609a81f8832f06dc0d59000830f4cdcaee414183ce2a5c015406383be018a096c017003e028202bc0570049038e01280e313622892078c03b016503be0008473168e13e47c340398072009206dc6f526910316a0f93e705a902fe2338024817b0bbc0544089881a4bcc05e8d4d067a57fa02bc31b28fa3b9c24391da80a30224012402d89a60314012402996f603c40778029005a5244096402d8052085415780f1146200b4a9b8ac301b6538c0a0402da27603c43ab802b005208541858ba900760144b72815b06b20e2c0164051a276049a014d13b024e44ec0788ba900760544014886102b500a689d80f5227600ec0ad8187227603c405f8757005603bc157840d049600a40fe805725c609e43c1878700a20eba02bc97f00ad061e157913b026102fe89d80f1175200ec1ac913b01e228c40b782af175203d4093815102ca02fc12540ef881a03c45d48a31227600ec07783930eae0d744ae8a8b04f209fc4bf82170f220d6421240efa276061c1578a3101de0e8a0a0ca3100da24ec157913b0142155420680f1030e05040cc83c30876589c16a87830726065c362836906721f5455b8810805b541c01681ff02a20bb43a9972682830bf40a04199842a03c420681f7026a04cc32680432c6a10cc077c0f1081a589c1e1818715860504a9b821503ee036c32494e310e615540998217086a03bc15087c506661eba0c3c0f1081a5244a448271026104ae267812b004906061058024816720b402680b303f206041c79326830310240598241170502ce1f5882503020e442049523292206240598c45029203da0c0c82d009905fe221802482bf171431a85c2828702d43664123882605ac0a880a906b20d3a086ccf1102d039e30a8aa281cb0a0cac940bb8e7e00aa006c4130019018623786c90d8e02ea013c82d00c201344e384eb105a018402687a10746009a071c3d501c6413c24f905281c71264249906a81830be461340bba5ee007400f8a6480c72a4401540278182039c4168061009a152c015855101761e84334882502ce038c03186150d3a009c3ac810d014a0392086d537081a07b2013c0c101ce038c08680270f2d04364168061009a19a401387930e5e4b4c1df836280c70304073882d00c201343d080bb0a96154403140e7905a018402687cb0c3a59a43c9881881c720b4030804d0f42059c4168061009a1a14060854b0056154405d8669104a494c35280e301ca54dca9d83bf25a620fc3ac8d4e81cb10bc0d5837881c7287410f81f281a720b4030833100990306060802b017620b4030804d27521e8407286270c3a029427580e701a6038c0b3802b02862e9c4a3808514e1034e05d882d00c201349d480c101b2039407386270f4218740b38123060219a41d284eb014a00ac013872f100e2004128883f060e0f0c2b08b05021a) (q (ReplayFast.packedGroup 6 0x1c1c12c90c90632402c02287990156067c84182dd00ce017a04fc1b920150166040855500b102360d6908280b3020404984b121c6004402c84c921d212f487086e115a5016604084c921d212c48718707097a438400590e71312261c9689341120e0b6c8058059170d0046049800b21ce16ac2d7808d0016439c2d685af002243c2046d6c12105020600590e7013e438c14d829104fe43a405190e1115e152c2a78081011a0292040c00b21ce027c871829b21d20a44051879121da43cc13f90e1115e153c2a5804929ca432410b866b09f252cc3ba90df029643c404081bb029a3e1c1a085dd2105020604f8080829b002c873809f21c60a6c8748291014609fc87080492966085c457866b29ca43242a587910a9e43cc87690df029643c438a80690ae213e43ba81bb0ac63e1c0ec85dd210606cc17a823712aa22d411c82b10efe291419d414b8fb616b442283430376179c343806d0bb60a045ba809c825b1a047c3409f935604b405180710016439c35e871b21d20b448708049013e117a096c00b21ce082413490e115b243a2061c72b001608bc061809314d200aa094c96526d1042e00581c321cd040e40190e881cf423416e40658ffe43ba02fd08d05b501762bb93e325820b0a008c3612105002e005805d21e1002e032800b00be131c756801121d209bc86f93692a96040c7e4405d8016017c2638ead00ca020c00890e904de437c25c90e1006e1b8425690e300ba1c1c1738989130e4b449a082df05b613842dd802b03a6420a032c00b00be155402f800b0aa207e202fc00b0c4e002c03290e3096a3ab4051801126d2017c7e481070331017e02f879c80cb019487080a300160044232812b01ce000c0858f630c5a17ea085c011021643a2073c61900150196005801121d21304756806504de437a032c00b09823ab425390e300ba0044874870701462014310880b21e2019487786df05ce1e7c4c3850926823d8c16d81130b7607e484186e726d10196051851b1f91002e00890e90016039c870806501460a4c13890e311723ab2032c00b0c56039c870800b002243a403290e305423ab40ed81d7277a437c80590ef06720c4407a406581ce438403284f909fe1dd42e589b900224da407390e100ca0124038809f8a9e027a073c00b0c36004487482d51d5a0a241f890e280cb004487480651d5a039c870828921c6002c30d83f081cf002c0328ead0c4a228a032c00b002243a415082d521c64384032806f8c36283a032c6250017002c0089369002243a40058ead0542061a005c01121d201bc86f800b21922b440ce90e08017002c2d5801121d21c24073806f21be2014405860f21e243bc3d1812d210601941a387e5136e22f411c80a50252153c7e488a30576438487682891566438a096c60f01ce004487485d121c60a2487082351145002e00890e907e2438c14490e1277a43bc36f80e729661c2403790df025a4f2c8418223100a43c487987a30b7605343f289ad136e4db49a887bb0f7a002c2b8830b02964c34805422380de437c1a389cc81cf004407390e880df0044874806f01cf039c051406f86ee0044874806f21c20a2487193c5018501be111837700220124061806f0a9e027211ac0490a9e226a111c01121d200ac11a90e3051243845918222846b06ac6359082833b0a240c3d3c521c5039e159829321c21f8487140118022438c0ce8ead099608d407380a304f6438410b80490c3e182c001806b0141039e11a819d1d5a132c00890e3048a203421581870056153405f80e6830f0674756880d21be091411a84cb035606dc841900b027a01142ed8129030e182c99c42458c5608d60ce8ead046a22bc87082a5101a437c26590f308561074122817f06cd08d60ce8ead054a08d4265801121c6153c30d8027017e1bea152c19d1d5a0a9411a84cb046f00ac2a780a4846b20340ce8ead0996004487180a304f643849de90ef11e6402c10b82a521be0ce418882370c2202fc11a42a5833a3ab4265801121c6203440390df004e0a94051827b21c223cc9e5900b034a420a152d0df21e61e4c215814d0483107460b4223836e402a0cec01121c6090405184c5051a4384479900b036a201c152819d0482028c00890e3098a0a34870802b0a020ae411b80f10446053487942b9a1de0904051801121c6131414690e111e6402c188880d21bd0a960ce82410146004487184c5051a43844f08f63021e07e42a790e50c2202fc125419d8482028c00890e3098a0a3487089e11ec623cc80581b5021e06742a6862b15d1090600890e3052e12fc870811d04810a7e3868715050f43b402f90c884830904875878d0a3243b2008c4b3002228b4756828701460b2487086ef0c2a1874a49829980265012143c01127561ac4a264011a756420c38d84b3101a200440390f321be43c487783450f460044876878d029a01341b8807d294500463bb870b108a0d4c3f18281135e0dc44ee807d11260b1cb9a8011071635b212ac275004a43a410890e0847b0d6c18f4233838606b47534231a73207e2116c98f02a108ae05f90ac84531c84b98421d939608a207fc0ff139e275c4e08905286a108410e4229a5860542107c545266907b634281f883c7261499f41d5a67e190c4c290f508d9073e34085e30c861a920a2c04908ba19943e740cb8c8a) (ReplayFast.packedGroup 6 0x18aca809399150a15b4321800b040a2a8c153805f1a1600fa01bc0f900b610ac01e8b050ada046c08a82f3006e02da02fc11b022a399202ec6650ac64d540a18654801b05640f081df0722003202dd32f00970bcc093403d85e64cbc093817702420454084811b081a03e434292ef00ea02f453181f504f24ea4b3c816f018a1bec315950127321aa42b682f304a2024402d87df007a012c86892b90f0e1e44429405b999e335405f84d7054e5232025c04b0086013c7978f151e463c142a8827e80b33c54797827f1e09012e7d88e6d0aa201249ca81d11f423eb413f8fb6807b18ac08a811b00160e8407c8093004e4e64562803701b22c1473282a702ee1bea01bc62b158a4e6407c8a850c8600dc1028aa3054e00fc6858e64806f09e4044817715460a9c008c0bf1e15002e1d0839f01f20e641bb800b00220bdc17980b704e6298c3158cd507f604240909399158a05dc342840d198e2a8c0fa867f09ae1f7c05f816f140e1492008c2f3191d002e1798caa8007000c756800521be002c13790e88017001486f80031d5a0044841805b0016439c0d8803d21e216d4197834521c6016416e84a9095e25544af90e101462294447803704ae2b040be808b2192402c09c8113020e01f47b18fc9009619c202cc00b21ce000c7568011210606c401e90f1065e438c00290df278a28aa01ec00521be000c756800b21ce095c8648739053a5d44871400580063ab400590e7000a09d487488030016004484185b521e2000c75690e7000a09d4874803d21c61c6c15780a30f221e4c40490ed21d643bc8798353004e1c2c39d86e3105e1e8c4228ae514e90016008908300063ab401e90e30016439c0d88059000600f487180112106002c00281290b6900160018ead000a402c01e90e30022420c00590e703620b744aa88a500ce5022002c03d21c6000c75680112106002c87381b100be43a413a8005094a438401b86e104b6432403e872900ba16d416e895725a20b7c27094d30055017602f90e90016439c0018ead0022420c0d8803d21c609d400284a521c2017403240058006017c01e90e3014604a40018ead0016439c02f90e904ea00f48718011210606c42da82dd12aa257c452888f0009019e19f82bc800b000c756800b21ce43a413a805b036204740459369000a01f4a189123067e16d40be405f807a438c00590e700063ab4008908303621dd402f82af004a095405190e10dde2b5402984f921de229ca0290c90ae2166c15190f10b6a1e8c389834705ea256c3f2405f807a438c0018ead0022420c00590e70362016625490e100ba2c5201ec0031d5a0044841805b0016439c0d8829d0b5e0cbc16e90f112aa4d0416d87070205004600890e900063ab400590e7007a004439c90e8807b0a7443590e28023000c756800b21ce1cac9b4826f21a2004486f90f1283a0cbc87140118006042c7564003807a002c873809f007a002c873808d00be00f40cf8081000612ac87184c321d21c1c00880590016439c03c813d219201a416d891b25f20b142b8935c80bf00f400590e7038a437a01ec081000612ac87184c321d21c1c00880590146002c87382dd12aa4d0428d82db1f92146403482868007004402c80a30102002c8738775007a3d8c02f8099024a000c03381c5035a06e486f9083201601e409e90c9011e04bc058961d047a4bb438e811880cf03e401582dd09c2256449c81f080bf00f47b1804300220164051808100be26cc0358067012602542158aa2812b02bc59c80f680cf02bc021967d0476019c3b986fa80cf063c4888b8280bf08c4040403d802201640518081022e00f40fc8aaf15f900f600590e70102438401e80590146139c033900b01720044099805f21c6133414f8095210605e40d680e6812b020414f8099008a016405184e7007a004409e80eb2e72432403482db122e4b4417285712c39017e02c808121c2028c08b84b704c643a2008c0590146020400590e70b56000c0088095024a3d8c02f90e1007a139c033900b02d2420c2d790e3096e507c87490c90e12054a033c57903720b0c96082e480bf01642d580030022020404c80950016439c26184ab21d2438c2d685af21e2420c0b490d1201643240dc80c30449004602c85ab000601ac02f90df01260044024809a8023016402f90df00ce420c03c90c90b56000c008809721c61c3c07690ec812f0164051808121c2025c7b1801121c612dc0a990e88023017c00890de812f017c86f809300b216ac001806b1fc9019e040800b21ce16bc87184b7095616d402c85ab149d017e02c85ab0006028c040800b21ce017c87184b7095603b487490e121da0c64381815320163d8c00d908314aa16d202fc00b21ce16bc84180590b56017cb6086a90016439c2d790830102025c02c85ab0006028c0fc8117124e3d8a02fc00b21ce16bc84180ab201606fc02c85ab000601ac040805f21d2130c870857900ce3f9401581ef2cb627c413b40678016439c2bc80590b56000c05180810306244c05780b51ec6045c27381f915f6083c57c405f8016439c2d790830b5a43c4868912c80b3020400590e7099212c425e90e921c6438402c90df0632402c033805f0b5e02ac841406780b2437c040800b21ce02642a481c50055017e00590e701021324874805921be12f487084b121c6)))) (q (q (ReplayFast.packedGroup 6 0x476c15091e081e33b5c76c82891dbd03b68cc8ed50542467a075c995166903a60fd8c0e817b02f478f40cf819e46aa057c0af2441039e8da91bf04fe4732072c0e5053a009490940e59e2e09fc78340df851a492a06bd197233209fc8ce40cd819a486205ec0bd2435027e04f91b881a3500c96e40cf9db60a348db40cda4720a3478e40c9819209ec14b8efe8193482c1648f0e8033034413d801880631b5c2cd801d8d7a00c400e92f4818f3a341498e86818b031c06282c905663bba063d1dd1dd60b548f840c59dce09c48f040c3a1760b2485440bd851a0b2491d40b981723ca205dc80d108502e614b9244816f42a4857828d1d4102d605a827b052e3c1a05acf170592484a01dc03b247a3c84146921c8167498c1648f3281570acc16a8f1c8133489c906829d1e010236046809905360a8479440999e1e09d49224095a4fa203c2af87f90dad023e78a82d524210236799926b053a4932041c04d1e523bfc1688f32809b013491282752459013616a802524d500f601e8f0f1e5209fc77f403d807a489414e920a807b00941469244807700ec90782971e0500ee164803c80631afc22b84de805f129c591827d08e900266ad819f0012155c0cf8ba700123484b7490e504a20232010c355114604da006c6410c860432002c28d1de9000e006803b000602a4002802106b20374a7c86dd019255bc0c280cd0eee1f6c1258165011e089433d8171017e0aac055803080430034014816b0076056c00180a9000a049c01081512586273c4e0802f009a03d419087b10fa6020a026c00d005205ac01081512586275c482800502c2049a018c1ff09ae02fc1a48522805f00840a8800d005205ac0b292c313ae24140b58005024e003401d815b07b60dfc0cd9342804300340148003015255bc0c284fb2b7e0e7439a826c801b07e40028b83005e03d40188ba901be55d40b2800d02d600dc06e94f90eee1f6c0108119058100c6006816b000a049c0a8802706b20632017c005024e07e45c1800d02d60fd401b80f102b62dac1ed816506fe00bc0a883592b9500be0fc8005170600340019543015100360068177049600dc018802f02a100c60028099024d00be00183ad0151003600180a9006e55d41e880d703fa0014093815107ee03d41b5802702b60d642db4003800a049c142800302ca00bc07a80f1009a02540fc8b83019e0e440c48409292200c432480df188a5b54091858b01e6057400681dd0c5a0c942824095800a00bc07a80f1009a0d640a8815b0006059414281270052048c0b580df25861d5c4e796dd03fd0136001956f02c900be00181652ade0014017803b06b2056c093815107ee0c2c0018165050a00a4a4a816b0262048c171822501be4b0c1c3875701fe07fa017c005004e0d640ad812703f20bc40a883f70616000c0b282851706524406f812301ae0dac2db81fc80070cfc0268005024e0dfc0028127000607e4014816b05c60fcc1ec802f051610840ff88ff01920872017c005000607e4014816b105a0a141ac80dd29f21b743bb87db049600bc07a811f044a05c450f402f800a0c0a001c005024e0bc407c83d917060dfc001802f012a05444be824b02ee02d204ac005024e4f5c5d4816f01be1d840aa816a805f20b419f8005024e0d6407d8155073e053c0b54003800a20b414283ef000604041ac4003800a049c178837f01ea03e45c1802f03fe08641f982850b6e07f4b1c800281070804ade400581060014b6180b30151020e20180052cf2025405440058596020c014800503f1020e20092d702b5001699782252cf20014215404ba3e2477414491e4800b02a407a80bd010608640258004816b08b40b5409582d60a1410680f516e20252059c16b04860374a7c956f01ea1ddc3ed80c702c902c68da91bf051a3b92057cf25051a4902056c0bb044902aea45815e814f029c01580c905a5029e05d8226812b0b8404a409f9dba0a348d6409b853a09fc76b4097827603a414482d12371025610c8002809751448638c951dc100ce047804b0aaa15442a3927903f203d42158397009a07fcb3c80330151023e2a881270a8e15442aa81f903fe2e0c0478095005e02a2047c5510aaa07e40258b830a8e07fc04b808f02ee2a8c0aa815101320624a488149019e193420686db11ae0dac8cc90930b5e56ca04cc04d02ca0f6c43084ee811f05ac047957501f6053c0b2409783f207fc5c18093012e0264047c08f004e0d6204cc1f902d62e0c208868b2aea55ec42e816502323dcc0878ee2812f07e40ff8b8302ee2a8c1cf80f5005e02a41d68151004e0e641ac835f02c902560fc80b31705024622780ac811f05ac50981508097012c20184290aaa15440fc804b07ca02f2025c5510aaa012c0fc408d8f2e0be4103408b863a4e74053407d81f200dc05240798222041403c802500fa1ac47a6407982223d447ce86b100f1020679b82d11e0901f60888025053a3e6203cc28d1f4901d672f8e6104fe3992034cf311e720a6c78b406780ce3ecc7d3827f1f3d019e0338f9d05123e92033c29b05a23e62032ce610512397a02dcf0504f63c5202ad21f247e0a34791403d9e2609ec79040378016016c01e80f9006e542c02a80e4807f00fc14d827f245d00fe9378289245100de179803d05d22f6a005c03700b61a1401e80f9265e) (q (ReplayFast.packedGroup 6 0x28b40cb402f80e201240174085852609ec0cb88af1ff102060d58ff880b7016c14982b32099016e82f827b20a500fe817827b206100b60638e88803b00fc02d801d03ba0acc1499210803b00b400e405b803a067c02d81130149016e00e803f01022d1c02d911d010a09948f54085968e2b4488e824f22e5016e00e8081168e016c01f82930146023c04291f2811f06dc0d59071039a42f2042cad1049e45ea040c03f00b61654040801d034206dc0428293279642da042c04923e621cc85e4081a0ca0a4c838405b803a046409d88a2803b00fc00e81b10102016c047828905423c12040c0f91e2a09c491f405b8232016a03dc1e92969016e02d8f15036a4194036c13b1645016e4c9800f168e03841508e6d1d7e0a3c02d80531d2602a409d86f90011016e09d845c807f0074937924f007e3cdc146922f035206d486281cd20f900fe927802d24ca09ec9178049003a49bc0cf91d1007e41f42ca8b47227e50e4124918c807f00fc0d090c4807f0074937802d24ca09ec9e5922e805b067c012c105014900760cf85eb0556044c012801d005a01b49278291007e016c932406d8bd6044c14d82d104d2484491f805b809252cc04e806d0bce016637d8129037500b60168f1505363cda016c29d04ea493a00ec1c3004a016c0a9807b005a34ac040801d024e016203dc0250bd6044c0cf80710e7a16a40dc907d05a2416202dc2ab0bd6044c37d84eb154500760a980250bd634ac040805b0286158c03d8655003a28ca02dc025010244440dc8e9280b313e432a85d7046500b6016926504ea3c8a016c269055e3cda012c02500b2016a012c5eb00b200b40128f15052204ec79140258bd6044c1558085053a06f40128afd20ca48440bd884a80b317ac0898350805b016451681fd00b2070c0e4925f059200b491441c98226021457c80590d625cf40a98791113a4f140e49229056e0b640bf8b1883fb0164797805b90d608ca02cc11300b60aac1a881fd053a0164872817b041507f678a81bd004a4194108921080b7067c089805b014a3cba02dd249051a48a410881b520ed015602a805b05920a5c90841df820a077c8e141f985420a4c74441db8286049c1aa410f821e076a0e9c14302a2162407241cfa49a0a3479941a7813621ac0d340df81be107c04d410f839e0a7408741cf9db20a6c76f4099839e026413f81d281cb19540988001878a000206fc0e52456037c79841f198621f7c60141efa15609ec85f402f959e00ba0f4c01528f5064ea7180450812064c1d441e7a35646bc14991a883af075c83541e3852642a20f0ce9d1d320acc75041dfa36e0a248d541dda47e4994144921e80ef056c0fa8077140a1034a1e85ca81d303a457c41dba38e3b7415091b883633cbc93782a1249106760ce81b083b32bbc0fd8bda83af416c144904e805b00b4090891c805b439422d88a308ba1af4a70802c83ab3f0c4cb813483a70a3479541cfa48e02640128f10837f26a40f341b3824e116a0cec19d23ee09fc8f0419d88ca0a240ce41b1836247a2020c041081e084a0d8d1db05a2479a0d6c2d124a106768ef829b23b5066e144827f24e1066614d92308213107c20c94711f2d000e0848002820f041c001402f805e000a04ac0950005063e1108002831b073c001418983c6000a0a2c145000504b6096800280bb0174001418795b6000a065c0cb0005055e0ab8002830b09f40014183852a000a043c087000503f607e800283032634001417d8e7e000a0bdc9f7000505e64f4800282ef28dc00141718d66000a003c007000505aea85800282d315b40014165a712000a0b0d2530005057e8a1800282bb4bbc001415ba89a000a0acd38b000505569cc800282a71a0400141518d3a000a0a7c60b0005053630f80028297185c00141498c2a000a0a1c665000504f634280028277152c00141398d52000a099c6a7000504c63528002825f1a7c00141298cd2000a093c6670005048e315800281e31cac07882a105aa46a2090d2ed0005047638d93c5067a0b6208cc61d0005044e9a3800281f30a4c1508f2281ab000c32686470d4a000600080d501f2000c315861d02ce185401a854b02f6155c45183f1174e35f46b882891ae503e600180d50c5600d407c80a481ab000c06a80010c5618740b380350796152c214802b010a34240fd81e881ab000c000862b0c3a059c30a8035079605ec2ab8ba71a1235f415080d51ae500d631380028003000c00083cf10ee155c001862b0c3a58fc00196970c4e1854315854b02f62c8c01592f70232070408e8113072600d208fc0030a9600aa08ec11903522a9c13380b68233346469182891a29045e372800282273794688828d1bc1044685390ad051242ea045c08b0639027e26881808137027c088809b2351044604f809b004a3b62087c27523750436798880d1d5206ac77a40b5ada24bd2057c0b5015d042e8f6802b038206dc0d58f1720ce176c85c41098c2e0752083c2ab038e2bf488d8afa812b0254ba641058aae000a034c0691e62439407240f39dd23bbc14480f2820709e43c98103189900168f6800523c5040e1df9660820302fc8dc40ff81ae107407340b18832107405840cda3da107c8cc841d237d008ea658023047d022e1c5808a8193032406640f7817e3ba207ac2891d66093c76440f39dce) (ReplayFast.packedGroup 6 0x3c52007c00f008e20bc0288f12808f33740fd8b48803710ac00d8105024600ac01f81491546005401a804700a202fc7748f0d04d603c2023c047003600fc2158149020a2a8c091802b006a014407b40479002201c00d803f025e0414091802b002a00d40e08793001e02c41c4808302163c5478987a3011900fe082803b806a048c052401b824600d400d80a50036052401d813d032500ee00d8123005600542158035023200fc0178515007602ec02181eb1a42351c20f8d488087410c81f827b208100fe00d81230056005401a803f084606dc02d8515112900fe00d81230056005401a81b700b600fc28a804304ba403a021c27b04ba404201dc03500864ed200dc1230056005401a814900ae00ec09b8135003601cc0db80e2807700ec02340538246046410a8166807700d400a812b10020154403803b0f46015c091878d016206540514047806a005409580af100e00ec007882f0406015c2158240805b0ef41668174804300b474d401f80de42bc13890ac802b007c000812f02a200d40a48119002a10240fa802100ee13e404e4021806a014a00ac01f02a2041401a81490246046400a80ab2df900560918035003e04140a88021023203844c98071168e10ac0a48047011600540098ac31091022e00f812f006a05240918119280a4a5422e881109f21fe450093d701f60d92023c1f702b605640bb83c7055a2b0caa68b05011603b2010c0491675007e0918149003e04f4010804701572b0c0f981f5081a0a0a023c119006a011a00fc13d003e00d4055401f806a046400f90e4815704f4204800903e9008601a811902fa0082038c149023200d403840a983de42e2053c2b304f642ba051c055015e02f43858845014e0b1c4ec93f307061f8a046c82f0dc60b3c3de936d13b501360f18110805b3a841498e9c801305240044019805a023482f829720d5002609180ad0232006402681cd01520e4c051822927960144016817d001102a608c8123014608a400c81cd279605f40159701001200b404681c1208d028e08c80190f2a43e4025409d8caa1ea410d8810811b00b40fc827120b5013e0f88c36809b052400c811902462b0c023c17d08b90066046809d03a24ecc2c7804702fa00ac0148c6b009e016c0db802f299612ec026801905660a4c880405b80b6075a04ed35f011b31ac095408583c2030c16a8271214d01be14b82a12175012e09e8132805f00bc0254017820a005c067404f820a077c0f3827b056646ea026c261003100be017827b056647a201ec33706720fa47e3402fa3c20a4c8ed401f824e04ca00bc01704f60b2476c40179dae0a5c8d4400f802e007c00780c9005e439409396fd009e00f2017c00f005e013414b829d02324972026c02f003e003c91c82af023202e2017c01f1e1e003c78e82910172005c064802f009e0464b7e402f805e049c007803da7a604ca017c01f001e032400b8f0f1e3a0a4405c811921c9005e007801f002e3c3c78e82931e65005e00b8271052e493200bd263054248e2007c01f001e00f4046802f009a04ec00b802a809b04bc0a8819f036a01bc591859509f201340724017827604bc0a8814b029a116c22e86c10d7e005400b84df0ade0392037d07b0542418201ec01f00de00f4091800f02760144015406f80de014e377811900a501be042806f0dde057c0d9813080df007c92281050c82054c0374085810a04ec2394085801e0a7400f911704be46f2029c13b08b5003e082801f1e1e021401e808d1e52027440488031e823cf400780a30f461c442d68b472dfa3aec02986e91d1e15ec18987bf13461e449f993e51e75028e0a1800f02f616b40dd409d810a007c01e808d027608440a0408f825e054432a81d314ba1b0422d4085825e041400f8f0f010705240374077825e054422e845b002a1b0435f8a5d09be0392037c0bf03750136029813e803f007c220804d010601bc0a8812f00ee349409d80818292057c030407798d60b54720812f02a2041403b406f809a007c05580b2809b1c6c19e886b02b5007e00f806f278a01348c48253239d01360478085003e0204b9e92fd00260134b7e408f810a007c91681872e79021600f808100de4f14018916b04a646c2018c91d02a600c40c2801500264bd447886bd08b616340c140819c823804377890c80df007c77f8f330dde1c6c03794e108bd01be3778d252e7a4bf40099405009b04b427c8120803f007c77f804d1e5209a478e8d2500de003c15180810e4a4b7401892f500260612040c12709f20342037c04d1e5209a478e81130e5601bc09393c50102054c0778ae0810306ec7e785b11d4501be3958473278a2b82026c1490101007e0268051003d00c60189110803f09d4395801f00de26e4368406f84ea09c400f925d02a603bc1339130803f09c4037801f0102053c5a382670145020608c8071a5ee11bc35e829880df00ac0a6806e803f04bc0a884f903a603942e392f708de007cb70404d8e560134635872b009a09c490c812f02a204147008076805f00bc9168eff0542482a017c1cf05aa0a247874025805606ac0e28fff006a00ac0d581c11cf600bc7fd8085004a3ff2017c02b038206ac73d81c51ffe0ddc47c9005005e3ff455981512006401c42a8845083a10ac60c402f805607140d58fff038239ec01780810566))) (q (ReplayFast.packedGroup 6 0x56019813b0002004c001802b020a2a8cb9e82ab014a0042009c13b006604140098001080610a41e2820d027a000c01581310196050c0438ba7014a041c7454013880610a41e1820d02760414b3c80d902d605c42158003005600cc009879110d63f44a34821f2d1e0a0c0b185b90002069c08a80748027100c21483c50786083409d81052cf203640b581710066000c0098c6b002e029400a80651ccd005e2018429078a05ac0b8813b0066023c03d8ba10f2d005608a80388027036409e802b0262032c3218143010e004c00780c1038e017c76e4013843e05140448097022a019a007ce671cca341414d82d11cc200c472f400b82a600040198791023a1cd4397969d0081001e3648a5f035d000e0aa8001000a041400180070f26016400280070276002c0b490e480174cbc007800b000a001c082813b0026036413c815d081a3132007c00f00060014003973d0f26041409d8191012600dc57c801502120e9a007c003000e5cf404d800f01260062005c00b0026024c007801700fa006600180072e7a039c06b841d00320a9c080401982d2304200bc00b0026003c0018093000a001cb9e87930276041457c801501fe003c00280070f26041458282a902e6194c0b240138026000c00280072e7a1e4c082813b013601d406f8115002e2be2005c003000a001cb9e8791020a04ec0c880990136037c9978791020a0374005816d01d5004e002813b020a000c00c80d9000e1e4cb9e807f01361e4404c80df0236004c9978b350efe2c4c544815d02050066002800700065cf403f809b0f26041409d807915f2037c00bd32f002b07b405f815f082e0a9c59740138f220372007c0930855001e0018007001e205c40c92dd037e027a007c0070006009c1cf800f013e4b74237880f0d921af40b487d8801f0e640038003000a041401386fb027624740078013012a1172009c80f08e6004c89180bf049a005a007c1690df9001e0498005027620640038049274d001e0019395033a003c20e8007249606b490940078336001a007c005000610ac08280270df605a405f8003000a041437d8c11054e4e5409d920702fe2be401b8096801304142188af4800f0664915400383160554001814b03ca05541cf81530296057c0c68189031e1fcc05a4005827200060008123003e00240008005101a00d40a48119002a00645079111001e001a00cc0010039001e00c81a1000d00560048001000a203408c80148013006c004803a803f00ac00ec12700950026091800902f200aa004c005006a006c000880d0292048c08c88150052034c0bc83f1195e1e7ca578009027a03f40f9801d077e0f2409295d102cd007601281a100b5006e0008005101a04ac01a814926061e7200bca531d65005606d879e801f0004002880d006a0022003c01f0041000601a8149023205440978001000e04ec0304007820a00ec0038119006a0544007813b00ed003e08282b502b604ec141845c800f048c08f800f02a204140028805101a00d40a48123023200740038815002e0e4c20481f506ba006c00a902320be096c743401b83d607ec5d340179546005c0fd8c190fbe2ff200bcb030fbe2bca00ac017051a0a848294007800a20144068035003a003c405814902320e5ca7c8105000e1bec05f8014802f3a341448e84802b01447898e871dee1604027400f800a2014406803502460524029806d023e007408286fb0036003c00b8014803700140a481230232059c1c9963f0395005e0918005101a00d4036811f023206a47868ef7002e0e4c0b3401782de001401a812302a2046400b83292c7e03d415a8022802f00140b7812302e20e8a00ad0af1d360b54852400f8b7602dc15082891d3100160be8015006a0524091802b000a006c007802d025e005c1f881ab018900b60258151005a001401a8080805b000408b401b806a31ac0024017806a052400289b910020dc44d88fc3024600ac2158119025e58fc0ea842f005a068a007c149001e00d4b9e8004801f001400a803502920464007808502a204bc0008060801f00140a483f0800b00d400b8015003600bc00280bf2149001601a800f000a006c00a802f015200f420e80171002201c2158119007e09ec85a90b7004e305c41790b10f1a54ac859884519aa05fc667403f806a08aa00bc035002a006c002802f007a003c0548801024600ac21581490232304c00b838108360dc465a8cb102fe425201ed09d213609ec84c4017806a005421581491546005c0918119157e2ad405d8d410716010a00bc057015e106c00b402f807a00bc091802b002a0e541c591e2807b00bc0028123005600d41c580cd04f6091a017c00f000a006c091802b002a00d40178807002a10ac01a81230232051c0d281eb00ae00f41e380fc805f04f40d581f300ae010c03593dc804b0444053804d2149003e01a8015000a00bc00d81230256003c02281192c7e0282007c02b036e0092002c0050036005401a800f008e00fc84c8289213d00fe0078005006a048c0158015035200fc0794047801e00140828035024600548f491db05aa0294774400f824600d400d810508560524551802b038206ac05f80a51d3500160828035004e10ac0a48aa30036048c01580150bd6201c40087910f2654ac052894d001e00140e0810c801f02fc007884500a2) (q (ReplayFast.packedGroup 3 0x2fc903400780160004009813d000604ec0158033020a057c00380091972228c033809701d2045457d81c702fe48ac20f8af48013004c000800b000e04f40af8161027600cc04f810f00d2076c128800f083e0022003c13d02be05840018105030204ec0158033278a001c00b80150bbe1e5c80986f3001a0cac19680a50761005600a813d027600cc001810502b60ad44388a59043e0a0c02e85e5027e018a00bc13d00661184b919126802b0f1406a400b800204f4009813b006604c4065814321ca005400c81570e321e4c01981050f2204f439a800b002d0066019886b0d62056a00bc003014a5a7404d80911609) (ReplayFast.packedGroup 2 0x28033000604ec01580510002004c001813b005600cc082800715460aac00493c51a9a281400b82b703b1002601980030276041400980071546002c000813d0012050c098400980560aac008802b055632e44518067012e03a408a8afb02fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38879 : (runProg 6 (evenMask 217) (s38879,get4 s38879 0) p38879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [12] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h78 h79 h80 h88 h103 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3086 124),Z7182,(R u1 Z3 1)⟩,⟨(R u16 Z797 16),Z4024,(R Z7729 u128 128),(R u16 Z797 16)⟩,⟨(R u93 Z1581 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2263 u60 60),Z6552,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R u20 Z157 20),Z3335,(R Z7286 u128 128),(R u20 Z157 20)⟩,⟨(R u93 Z1083 93),Z4326,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5554,Z1822,Z1822⟩,⟨(R u109 Z2409 109),(R Z6752 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z357,Z3615,Z7522,Z357⟩,⟨(R u93 Z1287 93),(R (R Z4766 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z5922,Z1962,Z1962⟩,⟨Z2575,Z6844,Z2575,Z2575⟩⟩,⟨⟨(R u79 Z539 79),Z3769,Z7613,(R u79 Z539 79)⟩,⟨Z1419,Z4980,Z1419,Z1419⟩,⟨Z2156,Z6217,Z2156,Z2156⟩,⟨(R u120 Z2815 120),(R Z6971 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3124 29) 45),Z7216,(R u65 Z26 65)⟩,⟨Z928,Z4084,(R Z7747 u128 128),Z928⟩,⟨Z1628,(R (R Z5152 u14 14) u78 78),Z1628,Z1628⟩,⟨(R u124 Z2282 124),Z6604,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3413,Z7349,(R Z191 u84 84)⟩,⟨Z1140,Z4464,Z1140,Z1140⟩,⟨Z1838,Z5638,Z1838,Z1838⟩,⟨(R Z2482 u128 128),Z6773,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u16 Z373 16),Z3656,Z7539,(R u16 Z373 16)⟩,⟨Z1341,Z4831,Z1341,Z1341⟩,⟨(R u39 Z1996 39),Z6004,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2613 113),Z6860,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3835,(R Z7638 u88 88),(R u16 Z566 16)⟩,⟨(R u124 Z1458 124),Z5007,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2184,(R Z6291 u128 128),Z2184,Z2184⟩,⟨Z2893,Z6999,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3208 u128 128),Z7239,(R u1 Z45 1)⟩,⟨(R Z984 u84 84),(R (R Z4139 u14 14) u78 78),(R Z7775 u128 128),(R Z984 u84 84)⟩,⟨Z1712,(R (R Z5186 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3512,Z7377,(R Z268 u14 14)⟩,⟨Z1171,Z4552,Z1171,Z1171⟩,⟨Z1859,Z5710,Z1859,Z1859⟩,⟨(R u113 Z2508 113),(R Z6805 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3710,(R Z7556 u128 128),(R u65 Z446 65)⟩,⟨Z1368,Z4870,Z1368,Z1368⟩,⟨Z2048,Z6064,Z2048,Z2048⟩,⟨(R u113 Z2713 113),(R Z6877 u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3874,(R Z7660 u88 88),(R u16 Z582 16)⟩,⟨(R u93 Z1485 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2212,(R Z6449 u88 88),Z2212,Z2212⟩,⟨(R u124 Z2973 124),(R Z7030 u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3268,Z7260,(R u1 Z100 1)⟩,⟨(R u20 Z1002 20),(R (R Z4163 u14 14) u78 78),(R Z7802 u128 128),(R u20 Z1002 20)⟩,⟨Z1762,Z5489,Z1762,Z1762⟩,⟨(R u45 Z2335 45),Z6722,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z303,Z3569,(R Z7502 u88 88),Z303⟩,⟨(R u20 Z1202 20),Z4704,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1924,Z5760,Z1924,Z1924⟩,⟨(R u49 Z2525 49),(R Z6824 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z501,Z3733,Z7582,Z501⟩,⟨Z1396,(R (R Z4920 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2107,Z6140,Z2107,Z2107⟩,⟨Z2770,Z6946,Z2770,Z2770⟩⟩,⟨⟨(R Z614 u80 80),Z3975,Z7691,(R Z614 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5108 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2236,Z6496,Z2236,Z2236⟩,⟨(R Z3020 u60 60),(R Z7106 u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3093 124),Z7202,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4042,Z7735,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5136 u14 14) u78 78),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R Z2268 u60 60),(R Z6568 u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u20 Z161 20),Z3352,Z7312,(R u20 Z161 20)⟩,⟨Z1107,Z4350,Z1107,Z1107⟩,⟨Z1826,Z5580,Z1826,Z1826⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6756,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3632,Z7527,(R u16 Z361 16)⟩,⟨Z1304,Z4802,Z1304,Z1304⟩,⟨Z1969,Z5964,Z1969,Z1969⟩,⟨(R u49 Z2579 49),Z6848,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3794,Z7618,(R u79 Z544 79)⟩,⟨(R u20 Z1427 20),Z4985,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2164,Z6240,Z2164,Z2164⟩,⟨(R u120 Z2822 120),(R Z6975 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3150 93) 109),Z7221,(R u65 Z30 65)⟩,⟨(R Z932 u84 84),Z4100,Z7752,(R Z932 u84 84)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5159 u14 14) u78 78),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2286,Z6616,Z2286,Z2286⟩⟩,⟨⟨(R u1 Z195 1),Z3427,Z7356,(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z4472,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1847,Z5654,Z1847,Z1847⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6778 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z386,Z3677,Z7543,Z386⟩,⟨Z1347,Z4838,Z1347,Z1347⟩,⟨(R u39 Z2002 39),Z6020,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2617 113),Z6864,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3848,(R Z7643 u88 88),(R u16 Z570 16)⟩,⟨(R u29 Z1471 29),Z5015,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2188,(R Z6400 u128 128),Z2188,Z2188⟩,⟨(R u113 Z2927 113),Z7004,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3229,Z7243,(R u65 Z65 65)⟩,⟨(R u20 Z990 20),(R (R Z4144 u14 14) u78 78),Z7780,(R u20 Z990 20)⟩,⟨Z1733,Z5432,Z1733,Z1733⟩,⟨(R u109 Z2318 109),(R Z6672 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z276,Z3531,(R Z7489 u88 88),Z276⟩,⟨Z1186,Z4570,Z1186,Z1186⟩,⟨Z1863,Z5719,Z1863,Z1863⟩,⟨(R u113 Z2512 113),Z6809,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z469,Z3716,(R Z7566 u128 128),Z469⟩,⟨Z1381,Z4903,Z1381,Z1381⟩,⟨Z2069,Z6080,Z2069,Z2069⟩,⟨Z2734,Z6888,Z2734,Z2734⟩⟩,⟨⟨Z593,Z3878,(R Z7668 u88 88),Z593⟩,⟨(R u93 Z1490 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2219,(R Z6456 u88 88),Z2219,Z2219⟩,⟨(R u124 Z2983 124),(R Z7083 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3290 u56 56) u60 60),Z7265,(R u1 Z104 1)⟩,⟨(R u20 Z1006 20),(R (R Z4168 u14 14) u78 78),Z7810,(R u20 Z1006 20)⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨(R u109 Z2358 109),Z6726,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u79 Z328 79),Z3575,(R Z7506 u88 88),(R u79 Z328 79)⟩,⟨(R u20 Z1207 20),(R (R Z4733 u14 14) u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1940,Z5781,Z1940,Z1940⟩,⟨(R u49 Z2531 49),Z6830,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z509,Z3739,Z7591,Z509⟩,⟨Z1406,Z4957,Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z6164,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2774 120),Z6951,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z3980 u14 14) u78 78),Z7699,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2240,Z6508,Z2240,Z2240⟩,⟨(R u124 Z3028 124),(R (R Z7117 u88 88) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 Z3100 124) u128 128),Z7206,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4050 u14 14) u78 78),Z7739,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5141 u14 14) u78 78),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2272,Z6576,Z2272,Z2272⟩⟩,⟨⟨Z176,Z3366,(R Z7320 u88 88),Z176⟩,⟨Z1116,Z4380,Z1116,Z1116⟩,⟨Z1830,Z5603,Z1830,Z1830⟩,⟨(R u16 Z2450 16),Z6761,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z365,Z3639,Z7531,Z365⟩,⟨Z1323,Z4814,Z1323,Z1323⟩,⟨Z1974,Z5988,Z1974,Z1974⟩,⟨(R u49 Z2589 49),Z6852,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z548,Z3809,Z7625,Z548⟩,⟨Z1442,Z4991,Z1442,Z1442⟩,⟨Z2175,Z6256,Z2175,Z2175⟩,⟨(R u120 Z2872 120),(R Z6980 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z35,Z3176,(R Z7229 u88 88),Z35⟩,⟨(R u20 Z941 20),Z4120,(R Z7758 u128 128),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5172 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2299 45),(R Z6628 u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3472,Z7365,(R u65 Z226 65)⟩,⟨Z1148,Z4514,Z1148,Z1148⟩,⟨Z1851,Z5674,Z1851,Z1851⟩,⟨(R u49 Z2494 49),Z6796,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3683,Z7547,(R Z402 u88 88)⟩,⟨Z1353,Z4853,Z1353,Z1353⟩,⟨(R u39 Z2032 39),Z6036,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2660 120),(R Z6868 u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z574,Z3854,(R Z7647 u88 88),Z574⟩,⟨(R u29 Z1475 29),Z5027,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2199,Z6412,Z2199,Z2199⟩,⟨Z2946,Z7014,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3235,Z7250,(R u65 Z69 65)⟩,⟨(R u20 Z994 20),(R (R Z4148 u14 14) u78 78),(R Z7786 u128 128),(R u20 Z994 20)⟩,⟨Z1737,Z5443,Z1737,Z1737⟩,⟨(R u109 Z2323 109),(R Z6708 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z289,Z3538,Z7493,Z289⟩,⟨Z1193,Z4616,Z1193,Z1193⟩,⟨Z1868,Z5732,Z1868,Z1868⟩,⟨(R u113 Z2516 113),Z6815,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3722,(R Z7571 u88 88),(R Z481 u14 14)⟩,⟨Z1385,(R (R Z4909 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u120 Z2073 120),Z6113,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2753,Z6894,Z2753,Z2753⟩⟩,⟨⟨Z600,Z3883,(R Z7676 u88 88),Z600⟩,⟨(R u93 Z1497 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2224,(R Z6464 u88 88),Z2224,Z2224⟩,⟨(R u124 Z2987 124),Z7087,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,Z7270,(R u65 Z118 65)⟩,⟨(R u20 Z1010 20),(R (R Z4172 u14 14) u78 78),(R Z7822 u128 128),(R u20 Z1010 20)⟩,⟨(R Z1813 u103 103),Z5531,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2381 u78 78),(R Z6736 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u79 Z334 79),Z3585,(R Z7510 u88 88),(R u79 Z334 79)⟩,⟨Z1215,(R (R Z4755 u14 14) u78 78),Z1215,Z1215⟩,⟨Z1946,Z5800,Z1946,Z1946⟩,⟨(R u113 Z2552 113),Z6834,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z522,Z3759,Z7599,Z522⟩,⟨Z1410,Z4969,Z1410,Z1410⟩,⟨Z2136,Z6196,Z2136,Z2136⟩,⟨Z2778,(R Z6958 u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z3998,Z7706,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1553,(R (R Z5118 u14 14) u78 78),Z1553,Z1553⟩,⟨Z2246,Z6524,Z2246,Z2246⟩,⟨(R u124 Z3032 124),Z7154,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u124 Z3104 124) u128 128),Z7211,(R u65 Z22 65)⟩,⟨(R u20 Z894 20),Z4072,Z7743,(R u20 Z894 20)⟩,⟨(R u16 Z1623 16),(R (R Z5147 u14 14) u78 78),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u124 Z2276 124),Z6592,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z185,Z3376,Z7343,Z185⟩,⟨Z1121,Z4422,Z1121,Z1121⟩,⟨Z1834,Z5612,Z1834,Z1834⟩,⟨(R u16 Z2455 16),Z6769,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z369,Z3645,Z7535,Z369⟩,⟨Z1330,Z4819,Z1330,Z1330⟩,⟨(R u39 Z1983 39),Z5996,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2603 113),Z6856,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3816,(R Z7634 u88 88),(R u79 Z556 79)⟩,⟨(R u124 Z1449 124),Z5002,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2179,Z6280,Z2179,Z2179⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6992,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3202,(R Z7234 u88 88),(R u1 Z40 1)⟩,⟨Z962,(R (R Z4134 u14 14) u78 78),Z7771,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5178 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2306 45),Z6648,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z247,Z3501,(R Z7369 u128 128),Z247⟩,⟨Z1161,Z4528,Z1161,Z1161⟩,⟨Z1855,Z5697,Z1855,Z1855⟩,⟨(R u49 Z2499 49),Z6800,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z406,Z3691,Z7552,Z406⟩,⟨Z1357,Z4861,Z1357,Z1357⟩,⟨(R u39 Z2039 39),(R Z6056 u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6873 u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u16 Z578 16),Z3861,(R Z7653 u88 88),(R u16 Z578 16)⟩,⟨(R u29 Z1480 29),Z5042,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2207,Z6428,Z2207,Z2207⟩,⟨Z2966,Z7022,Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z88,(R Z3260 u128 128),Z7255,Z88⟩,⟨(R u20 Z998 20),(R (R Z4154 u14 14) u78 78),(R Z7795 u128 128),(R u20 Z998 20)⟩,⟨Z1756,Z5467,Z1756,Z1756⟩,⟨(R u45 Z2330 45),Z6718,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3543,Z7497,(R Z297 u78 78)⟩,⟨(R Z1197 u88 88),Z4674,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1880 45),Z5742,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2521 113),(R Z6820 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z488,Z3727,(R (R Z7577 u88 88) u128 128),Z488⟩,⟨Z1391,(R (R Z4914 u14 14) u78 78),Z1391,Z1391⟩,⟨(R Z2078 u103 103),(R Z6124 u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2762 120),Z6906,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z607,Z3887,(R (R Z7684 u88 88) u128 128),Z607⟩,⟨(R u29 Z1502 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2231,(R Z6480 u88 88),Z2231,Z2231⟩,⟨Z2997,Z7092,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3325,(R Z7277 u128 128),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R (R Z4186 u14 14) u78 78),Z7844,(R u93 Z1070 93)⟩,⟨Z1818,Z5544,Z1818,Z1818⟩,⟨(R u45 Z2385 45),Z6741,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z353,Z3595,Z7514,Z353⟩,⟨(R u29 Z1266 29),(R (R Z4759 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1951,Z5810,Z1951,Z1951⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z534 u15 15),Z3763,Z7606,(R Z534 u15 15)⟩,⟨Z1414,Z4974,Z1414,Z1414⟩,⟨Z2151,Z6205,Z2151,Z2151⟩,⟨(R u39 Z2801 39),Z6962,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4010,Z7714,(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1564 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2253,Z6540,Z2253,Z2253⟩,⟨Z3051,Z7178,Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3087 124),Z7184,(R u1 Z4 1)⟩,⟨(R u16 (R (R Z798 u14 14) u15 15) 16),Z4025,(R Z7731 u128 128),(R u16 (R (R Z798 u14 14) u15 15) 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5131 u14 14) u78 78),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2265 u60 60),Z6556,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R u20 Z158 20),Z3337,(R Z7308 u88 88),(R u20 Z158 20)⟩,⟨Z1091,Z4336,Z1091,Z1091⟩,⟨Z1823,Z5567,Z1823,Z1823⟩,⟨(R u109 Z2411 109),Z6753,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3618,Z7523,(R u16 Z358 16)⟩,⟨(R u93 Z1292 93),(R (R Z4767 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z5942,Z1963,Z1963⟩,⟨(R u49 Z2576 49),Z6845,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z541,Z3773,Z7614,Z541⟩,⟨(R u20 Z1421 20),Z4981,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2157,Z6220,Z2157,Z2157⟩,⟨(R u120 Z2817 120),(R Z6972 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3125 29) 45),Z7218,(R u65 Z27 65)⟩,⟨Z929,Z4088,Z7748,Z929⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5155 u14 14) u78 78),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2283,Z6605,Z2283,Z2283⟩⟩,⟨⟨(R Z192 u84 84),Z3417,(R Z7352 u128 128),(R Z192 u84 84)⟩,⟨Z1141,Z4466,Z1141,Z1141⟩,⟨Z1840,Z5645,Z1840,Z1840⟩,⟨(R Z2483 u80 80),Z6774,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z376,Z3671,Z7540,Z376⟩,⟨Z1342,Z4833,Z1342,Z1342⟩,⟨(R u39 Z1998 39),Z6008,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2614 113),Z6861,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z567,Z3842,(R Z7640 u88 88),Z567⟩,⟨(R Z1460 u84 84),Z5011,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2185,(R Z6356 u88 88),Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R Z7000 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3209,Z7240,(R u65 Z62 65)⟩,⟨(R Z985 u84 84),(R (R Z4140 u14 14) u78 78),Z7776,(R Z985 u84 84)⟩,⟨Z1723,(R (R Z5192 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3527,(R Z7382 u128 128),(R Z269 u14 14)⟩,⟨Z1172,Z4556,Z1172,Z1172⟩,⟨Z1860,Z5711,Z1860,Z1860⟩,⟨(R u113 Z2509 113),(R Z6806 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3712,Z7559,(R u65 Z447 65)⟩,⟨Z1369,Z4874,Z1369,Z1369⟩,⟨(R Z2056 u56 56),Z6068,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2719 113),(R Z6880 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z583 16),Z3875,(R Z7661 u88 88),(R u16 Z583 16)⟩,⟨(R u93 Z1486 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2213,(R Z6452 u88 88),Z2213,Z2213⟩,⟨(R u124 Z2975 124),Z7039,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3274,Z7262,(R u1 Z101 1)⟩,⟨(R u20 Z1003 20),(R (R Z4164 u14 14) u78 78),Z7803,(R u20 Z1003 20)⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨(R u45 Z2337 45),Z6723,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3570,(R Z7503 u88 88),(R u39 Z310 39)⟩,⟨Z1203,Z4708,Z1203,Z1203⟩,⟨Z1930,Z5768,Z1930,Z1930⟩,⟨(R u49 Z2527 49),(R Z6826 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3735,(R Z7587 u128 128),(R Z506 u78 78)⟩,⟨Z1400,Z4952,Z1400,Z1400⟩,⟨(R u109 Z2110 109),Z6148,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2771 120),(R Z6947 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z615,Z3976,(R Z7696 u128 128),Z615⟩,⟨(R u93 Z1527 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2237,Z6497,Z2237,Z2237⟩,⟨(R Z3021 u60 60),(R Z7109 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3094 124),(R Z7203 u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4044,Z7736,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2269,Z6572,Z2269,Z2269⟩⟩,⟨⟨Z163,Z3355,Z7313,Z163⟩,⟨Z1108,Z4364,Z1108,Z1108⟩,⟨Z1827,Z5587,Z1827,Z1827⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6757,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3633,Z7528,(R u16 Z362 16)⟩,⟨Z1307,Z4803,Z1307,Z1307⟩,⟨Z1971,Z5968,Z1971,Z1971⟩,⟨(R u49 Z2586 49),Z6849,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3795,Z7620,(R u79 Z545 79)⟩,⟨(R u20 Z1430 20),Z4986,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2166,Z6244,Z2166,Z2166⟩,⟨(R Z2839 u103 103),(R Z6976 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 (R u93 Z3151 93) 109),Z7224,(R u65 Z31 65)⟩,⟨(R Z933 u84 84),Z4102,(R Z7753 u128 128),(R Z933 u84 84)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5160 u14 14) u78 78),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2287 124),Z6620,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3430,(R Z7361 u128 128),(R u1 Z200 1)⟩,⟨(R Z1145 u88 88),Z4494,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1848,Z5656,Z1848,Z1848⟩,⟨(R (R Z2487 u80 80) u128 128),Z6793,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z392,Z3679,Z7544,Z392⟩,⟨Z1348,Z4849,Z1348,Z1348⟩,⟨(R u39 Z2003 39),Z6024,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2628,Z6865,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z571 16),Z3850,(R Z7644 u88 88),(R u16 Z571 16)⟩,⟨(R u29 Z1472 29),Z5020,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2189,(R Z6401 u88 88),Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z7006,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3232,(R Z7247 u128 128),(R u65 Z66 65)⟩,⟨(R u20 Z991 20),(R (R Z4145 u14 14) u78 78),(R Z7781 u128 128),(R u20 Z991 20)⟩,⟨Z1734,Z5438,Z1734,Z1734⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z277,Z3533,Z7490,Z277⟩,⟨Z1187,Z4582,Z1187,Z1187⟩,⟨Z1864,Z5720,Z1864,Z1864⟩,⟨(R u113 Z2513 113),Z6811,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z475,Z3718,(R Z7567 u88 88),Z475⟩,⟨Z1382,(R (R Z4906 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u120 Z2070 120),Z6084,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2742,(R Z6889 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z594,Z3880,(R Z7669 u88 88),Z594⟩,⟨(R u93 Z1492 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2220,(R Z6457 u88 88),Z2220,Z2220⟩,⟨(R u124 Z2984 124),Z7084,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7266,(R u65 Z115 65)⟩,⟨(R u20 Z1007 20),(R (R Z4169 u14 14) u78 78),Z7818,(R u20 Z1007 20)⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u109 Z2360 109),Z6728,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z329,Z3577,(R Z7507 u88 88),Z329⟩,⟨Z1209,Z4744,Z1209,Z1209⟩,⟨Z1941,Z5782,Z1941,Z1941⟩,⟨(R u49 Z2532 49),Z6831,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3741,Z7592,(R Z510 u78 78)⟩,⟨Z1407,Z4959,Z1407,Z1407⟩,⟨(R u109 Z2122 109),(R Z6185 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2775 120),Z6952,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3990,Z7703,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2242,Z6512,Z2242,Z2242⟩,⟨(R u124 Z3029 124),(R Z7127 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u124 Z3101 124) u128 128),Z7207,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4051 u14 14) u78 78),(R Z7740 u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R (R Z5142 u14 14) u78 78),Z1606,Z1606⟩,⟨Z2273,Z6580,Z2273,Z2273⟩⟩,⟨⟨Z178,Z3372,(R Z7332 u88 88),Z178⟩,⟨Z1117,Z4396,Z1117,Z1117⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨(R u16 Z2451 16),Z6762,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z366,Z3641,Z7532,Z366⟩,⟨Z1327,Z4815,Z1327,Z1327⟩,⟨Z1975,Z5989,Z1975,Z1975⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3811,(R Z7629 u128 128),(R u79 Z550 79)⟩,⟨(R u124 Z1443 124),Z4992,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2176,Z6264,Z2176,Z2176⟩,⟨(R u120 Z2878 120),(R (R Z6981 u88 88) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3181,(R Z7230 u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z942 20),(R (R Z4130 u14 14) u78 78),Z7761,(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5173 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2301 45),Z6632,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,Z7366,(R u65 Z232 65)⟩,⟨Z1154,Z4516,Z1154,Z1154⟩,⟨Z1852,Z5675,Z1852,Z1852⟩,⟨(R u49 Z2495 49),Z6797,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3684,Z7548,(R (R Z403 u80 80) u88 88)⟩,⟨Z1354,Z4854,Z1354,Z1354⟩,⟨(R u39 Z2034 39),Z6037,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2662 124),Z6869,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z575,Z3855,(R Z7649 u88 88),Z575⟩,⟨(R u29 Z1477 29),Z5028,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2203,Z6416,Z2203,Z2203⟩,⟨Z2956,Z7016,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,Z7251,(R u65 Z70 65)⟩,⟨(R u20 Z995 20),(R (R Z4150 u14 14) u78 78),Z7789,(R u20 Z995 20)⟩,⟨Z1749,Z5449,Z1749,Z1749⟩,⟨(R u109 Z2325 109),Z6713,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z292,Z3539,Z7494,Z292⟩,⟨Z1194,Z4652,Z1194,Z1194⟩,⟨Z1869,Z5733,Z1869,Z1869⟩,⟨(R u113 Z2517 113),(R Z6817 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z482 u14 14),Z3724,(R Z7572 u88 88),(R Z482 u14 14)⟩,⟨Z1386,(R (R Z4910 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2074,Z6115,Z2074,Z2074⟩,⟨Z2754,Z6895,Z2754,Z2754⟩⟩,⟨⟨Z601,Z3884,(R (R Z7677 u88 88) u128 128),Z601⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5100 u14 14) u78 78),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2225,(R Z6468 u88 88),Z2225,Z2225⟩,⟨(R u124 Z2988 124),Z7088,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3321,Z7272,(R u65 Z125 65)⟩,⟨Z1042,(R (R Z4182 u14 14) u78 78),Z7825,Z1042⟩,⟨(R Z1814 u103 103),Z5535,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2382,Z6738,Z2382,Z2382⟩⟩,⟨⟨(R u79 Z340 79),Z3589,(R (R Z7511 u88 88) u128 128),(R u79 Z340 79)⟩,⟨(R u20 Z1218 20),(R (R Z4756 u14 14) u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1947,Z5801,Z1947,Z1947⟩,⟨(R u113 Z2553 113),Z6835,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z528,Z3760,Z7603,Z528⟩,⟨Z1411,Z4970,Z1411,Z1411⟩,⟨Z2144,Z6200,Z2144,Z2144⟩,⟨Z2780,(R Z6959 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4002,Z7710,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2247,(R Z6532 u128 128),Z2247,Z2247⟩,⟨(R u124 Z3033 124),Z7165,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3105,Z7212,(R u65 Z23 65)⟩,⟨Z908,Z4076,Z7744,Z908⟩,⟨Z1624,(R (R Z5148 u14 14) u78 78),Z1624,Z1624⟩,⟨(R u124 Z2278 124),Z6596,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R Z188 u84 84),Z3382,Z7344,(R Z188 u84 84)⟩,⟨Z1131,Z4426,Z1131,Z1131⟩,⟨Z1835,Z5616,Z1835,Z1835⟩,⟨Z2456,Z6770,Z2456,Z2456⟩⟩,⟨⟨(R u16 Z370 16),Z3647,Z7536,(R u16 Z370 16)⟩,⟨Z1331,Z4821,Z1331,Z1331⟩,⟨(R u39 Z1984 39),Z5997,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2604 113),Z6857,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3817,(R Z7635 u88 88),(R u79 Z557 79)⟩,⟨Z1451,Z5003,Z1451,Z1451⟩,⟨Z2180,Z6284,Z2180,Z2180⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6993,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3205 u128 128),(R Z7236 u88 88),(R u1 Z41 1)⟩,⟨Z979,(R (R Z4135 u14 14) u78 78),Z7772,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5181 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2308 45),(R Z6649 u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z257,Z3503,Z7371,Z257⟩,⟨Z1167,Z4532,Z1167,Z1167⟩,⟨Z1856,Z5700,Z1856,Z1856⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3704,Z7553,(R u1 Z408 1)⟩,⟨Z1358,Z4862,Z1358,Z1358⟩,⟨Z2041,Z6057,Z2041,Z2041⟩,⟨(R u49 Z2682 49),Z6874,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z579,Z3866,(R Z7654 u88 88),Z579⟩,⟨(R u29 Z1481 29),Z5045,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,⟨(R Z2967 u60 60),Z7024,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3261 u128 128),Z7257,(R u1 Z90 1)⟩,⟨(R u20 Z999 20),(R (R Z4155 u14 14) u78 78),Z7797,(R u20 Z999 20)⟩,⟨Z1759,Z5468,Z1759,Z1759⟩,⟨(R u45 Z2331 45),(R Z6719 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3563,Z7498,(R Z298 u78 78)⟩,⟨(R Z1198 u88 88),Z4676,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1905 109),Z5746,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2522,(R Z6821 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z489,Z3729,Z7578,Z489⟩,⟨Z1392,(R (R Z4915 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨(R u120 Z2763 120),Z6909,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z611,Z3888,Z7688,Z611⟩,⟨(R u29 Z1504 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2232,(R Z6484 u88 88),Z2232,Z2232⟩,⟨Z2999,Z7093,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3326,Z7278,(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z4187 u14 14) u78 78),Z7846,(R u93 Z1076 93)⟩,⟨Z1819,Z5546,Z1819,Z1819⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6748,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z354,Z3596,Z7515,Z354⟩,⟨(R u29 Z1267 29),(R (R Z4761 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1956,Z5855,Z1956,Z1956⟩,⟨(R u113 Z2557 113),Z6841,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z535 u15 15),Z3764,Z7610,(R Z535 u15 15)⟩,⟨(R u20 Z1415 20),Z4977,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2152,Z6208,Z2152,Z2152⟩,⟨Z2802,Z6965,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z794 16),Z4012,(R Z7717 u128 128),(R u16 Z794 16)⟩,⟨(R u29 Z1566 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2255,Z6541,Z2255,Z2255⟩,⟨(R u124 Z3080 124),Z7179,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3088 124),Z7186,(R u1 Z5 1)⟩,⟨(R u16 (R (R Z799 u14 14) u15 15) 16),Z4028,Z7733,(R u16 (R (R Z799 u14 14) u15 15) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2266 u60 60),Z6560,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z159,Z3339,Z7310,Z159⟩,⟨Z1095,Z4344,Z1095,Z1095⟩,⟨Z1824,Z5572,Z1824,Z1824⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6754,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z359,Z3619,Z7524,Z359⟩,⟨(R u93 Z1293 93),Z4799,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1965,Z5956,Z1965,Z1965⟩,⟨(R u49 Z2577 49),Z6846,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z542,Z3774,Z7615,Z542⟩,⟨(R u20 Z1424 20),Z4982,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2158,Z6224,Z2158,Z2158⟩,⟨(R u120 Z2818 120),(R Z6973 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3141 93) 109),Z7219,(R u65 Z28 65)⟩,⟨(R Z930 u84 84),Z4094,Z7749,(R Z930 u84 84)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5156 u14 14) u78 78),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u124 Z2284 124),Z6608,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R Z193 u84 84),Z3422,Z7353,(R Z193 u84 84)⟩,⟨(R Z1142 u88 88),Z4468,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1845,Z5646,Z1845,Z1845⟩,⟨(R (R Z2484 u80 80) u128 128),Z6775,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z380,Z3672,Z7541,Z380⟩,⟨Z1344,Z4836,Z1344,Z1344⟩,⟨(R u39 Z1999 39),Z6012,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2615 113),(R Z6862 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z568,Z3843,(R Z7641 u88 88),Z568⟩,⟨(R u29 Z1469 29),Z5012,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2186,Z6365,Z2186,Z2186⟩,⟨Z2916,Z7002,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3216,Z7241,(R u65 Z63 65)⟩,⟨(R Z986 u84 84),(R (R Z4142 u14 14) u78 78),Z7777,(R Z986 u84 84)⟩,⟨Z1729,Z5420,Z1729,Z1729⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z270,Z3528,Z7386,Z270⟩,⟨Z1173,Z4564,Z1173,Z1173⟩,⟨Z1861,Z5712,Z1861,Z1861⟩,⟨(R u113 Z2510 113),Z6807,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3713,Z7562,(R Z455 u77 77)⟩,⟨Z1370,Z4875,Z1370,Z1370⟩,⟨Z2067,Z6072,Z2067,Z2067⟩,⟨(R u113 Z2720 113),(R Z6882 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z584 16),Z3876,(R (R Z7666 u88 88) u128 128),(R u16 Z584 16)⟩,⟨(R u93 Z1488 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2214,(R Z6453 u88 88),Z2214,Z2214⟩,⟨(R u124 Z2976 124),Z7054,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3280,Z7263,(R u1 Z102 1)⟩,⟨(R u20 Z1004 20),(R (R Z4166 u14 14) u78 78),Z7806,(R u20 Z1004 20)⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u109 Z2356 109),Z6724,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u39 Z319 39),Z3572,(R Z7504 u88 88),(R u39 Z319 39)⟩,⟨Z1204,Z4729,Z1204,Z1204⟩,⟨Z1936,Z5772,Z1936,Z1936⟩,⟨(R u49 Z2528 49),(R (R Z6828 u88 88) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3737,Z7588,(R Z507 u78 78)⟩,⟨Z1402,Z4954,Z1402,Z1402⟩,⟨(R u109 Z2115 109),Z6152,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2772 120),Z6949,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z3978 u14 14) u78 78),Z7697,(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,⟨(R Z3023 u60 60),(R Z7110 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3098 124),Z7204,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4046,Z7737,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5138 u14 14) u78 78),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2270,Z6573,Z2270,Z2270⟩⟩,⟨⟨Z172,Z3357,Z7314,Z172⟩,⟨Z1111,Z4366,Z1111,Z1111⟩,⟨Z1828,Z5593,Z1828,Z1828⟩,⟨Z2435,Z6758,Z2435,Z2435⟩⟩,⟨⟨Z363,Z3635,Z7529,Z363⟩,⟨Z1310,Z4808,Z1310,Z1310⟩,⟨Z1972,Z5980,Z1972,Z1972⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z546,Z3797,Z7621,Z546⟩,⟨(R Z1436 u60 60),Z4989,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2170,(R Z6248 u88 88),Z2170,Z2170⟩,⟨(R u120 Z2867 120),(R Z6977 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3158,(R Z7227 u88 88),(R u65 Z32 65)⟩,⟨Z934,Z4104,Z7754,Z934⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5163 u14 14) u78 78),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2288 124),Z6624,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z218,Z3470,Z7362,Z218⟩,⟨Z1146,Z4508,Z1146,Z1146⟩,⟨Z1849,Z5658,Z1849,Z1849⟩,⟨(R u49 Z2492 49),(R Z6794 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3680,(R Z7545 u128 128),(R (R Z400 u80 80) u88 88)⟩,⟨Z1349,Z4850,Z1349,Z1349⟩,⟨Z2030,(R Z6028 u128 128),Z2030,Z2030⟩,⟨(R (R Z2649 u56 56) u60 60),Z6866,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z572 16),Z3852,(R Z7645 u88 88),(R u16 Z572 16)⟩,⟨(R u29 Z1473 29),Z5022,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2197,(R Z6404 u88 88),Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z7007,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3233,Z7248,(R u65 Z67 65)⟩,⟨(R u20 Z992 20),(R (R Z4146 u14 14) u78 78),Z7782,(R u20 Z992 20)⟩,⟨Z1735,Z5441,Z1735,Z1735⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z285,Z3534,Z7491,Z285⟩,⟨Z1190,Z4584,Z1190,Z1190⟩,⟨Z1865,Z5723,Z1865,Z1865⟩,⟨(R u113 Z2514 113),Z6812,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z479,Z3719,(R Z7568 u88 88),Z479⟩,⟨Z1383,(R (R Z4907 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2071,Z6088,Z2071,Z2071⟩,⟨Z2744,Z6891,Z2744,Z2744⟩⟩,⟨⟨Z595,Z3881,(R (R Z7672 u88 88) u128 128),Z595⟩,⟨(R u93 Z1493 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2222,(R Z6459 u88 88),Z2222,Z2222⟩,⟨(R u124 Z2985 124),Z7085,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,Z7268,(R u65 Z116 65)⟩,⟨(R u20 Z1008 20),(R (R Z4170 u14 14) u78 78),Z7820,(R u20 Z1008 20)⟩,⟨Z1811,Z5526,Z1811,Z1811⟩,⟨(R u109 Z2361 109),Z6729,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u79 Z331 79),Z3578,(R Z7508 u88 88),(R u79 Z331 79)⟩,⟨(R u20 Z1212 20),(R (R Z4753 u14 14) u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨(R u113 Z2550 113),Z6832,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3756,(R Z7596 u128 128),(R Z511 u78 78)⟩,⟨Z1408,Z4965,Z1408,Z1408⟩,⟨(R u109 Z2128 109),(R Z6188 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2776 120),Z6953,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u79 Z767 79),Z3991,(R Z7704 u128 128),(R u79 Z767 79)⟩,⟨(R u93 Z1535 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2243,Z6516,Z2243,Z2243⟩,⟨(R u124 Z3030 124),(R Z7151 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3102 124),Z7208,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4052 u14 14) u78 78),Z7741,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1612 16),(R (R Z5143 u14 14) u78 78),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u124 Z2274 124),Z6584,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z180,Z3373,(R Z7333 u88 88),Z180⟩,⟨Z1118,Z4416,Z1118,Z1118⟩,⟨Z1832,Z5610,Z1832,Z1832⟩,⟨(R u16 Z2453 16),(R Z6767 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u16 Z367 16),Z3642,Z7533,(R u16 Z367 16)⟩,⟨Z1328,Z4816,Z1328,Z1328⟩,⟨Z1976,Z5992,Z1976,Z1976⟩,⟨(R u49 Z2591 49),Z6854,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3813,(R Z7631 u128 128),(R u79 Z551 79)⟩,⟨Z1445,Z4993,Z1445,Z1445⟩,⟨Z2177,Z6268,Z2177,Z2177⟩,⟨(R (R u120 Z2887 120) u128 128),Z6986,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3182,(R Z7231 u88 88),(R u1 Z37 1)⟩,⟨Z953,(R (R Z4131 u14 14) u78 78),Z7769,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5176 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2302 45),Z6636,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,Z7367,(R u65 Z233 65)⟩,⟨Z1155,Z4520,Z1155,Z1155⟩,⟨Z1853,Z5687,Z1853,Z1853⟩,⟨(R u49 Z2496 49),Z6798,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3686,Z7549,(R (R Z404 u80 80) u88 88)⟩,⟨Z1355,Z4858,Z1355,Z1355⟩,⟨(R u39 Z2035 39),Z6045,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6871,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3856,(R (R Z7651 u88 88) u128 128),(R u16 Z576 16)⟩,⟨(R u29 Z1478 29),Z5037,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨Z2964,Z7017,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3258 u128 128),Z7253,(R u65 Z71 65)⟩,⟨(R u20 Z996 20),(R (R Z4151 u14 14) u78 78),(R Z7790 u128 128),(R u20 Z996 20)⟩,⟨Z1753,Z5459,Z1753,Z1753⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6714,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3540,Z7495,(R Z294 u78 78)⟩,⟨(R Z1195 u88 88),Z4656,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1870,Z5737,Z1870,Z1870⟩,⟨(R u113 Z2518 113),(R Z6818 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z483,Z3725,(R Z7575 u88 88),Z483⟩,⟨Z1388,(R (R Z4911 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u120 Z2075 120),Z6116,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z2756 u56 56),Z6903,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z605,Z3885,(R Z7680 u88 88),Z605⟩,⟨Z1500,(R (R Z5101 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2229,(R Z6472 u88 88),Z2229,Z2229⟩,⟨Z2990,Z7089,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3323,Z7274,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z4183 u14 14) u78 78),(R Z7832 u128 128),(R u29 Z1044 29)⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R u45 Z2383 45),Z6739,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u79 Z343 79),Z3591,Z7512,(R u79 Z343 79)⟩,⟨Z1254,(R (R Z4757 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1948,Z5802,Z1948,Z1948⟩,⟨(R u113 Z2554 113),(R Z6838 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z532,Z3761,(R Z7604 u128 128),Z532⟩,⟨Z1412,Z4972,Z1412,Z1412⟩,⟨Z2145,Z6201,Z2145,Z2145⟩,⟨Z2785,Z6960,Z2785,Z2785⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4006,(R Z7711 u128 128),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2249,Z6533,Z2249,Z2249⟩,⟨(R u124 Z3034 124),(R Z7176 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3115 29) 45),(R Z7214 u128 128),(R u65 Z24 65)⟩,⟨Z926,Z4080,Z7745,Z926⟩,⟨(R u16 Z1625 16),(R (R Z5150 u14 14) u78 78),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u124 Z2280 124),(R Z6597 u128 128),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z189,Z3385,Z7345,Z189⟩,⟨Z1138,Z4430,Z1138,Z1138⟩,⟨Z1836,Z5620,Z1836,Z1836⟩,⟨Z2466,Z6771,Z2466,Z2466⟩⟩,⟨⟨(R u16 Z371 16),Z3649,Z7537,(R u16 Z371 16)⟩,⟨Z1335,Z4825,Z1335,Z1335⟩,⟨(R u39 Z1987 39),Z6000,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2605 113),Z6858,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z562,Z3823,(R Z7636 u88 88),Z562⟩,⟨(R u124 Z1452 124),Z5005,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2182,Z6288,Z2182,Z2182⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6994,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3206 u128 128),(R (R Z7237 u88 88) u128 128),(R u1 Z42 1)⟩,⟨Z980,(R (R Z4136 u14 14) u78 78),Z7773,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5182 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2310 45),(R Z6651 u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z263,Z3506,Z7375,Z263⟩,⟨Z1169,Z4534,Z1169,Z1169⟩,⟨Z1857,Z5701,Z1857,Z1857⟩,⟨(R u113 Z2506 113),Z6803,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3707,Z7554,(R u65 Z434 65)⟩,⟨Z1359,Z4863,Z1359,Z1359⟩,⟨Z2043,Z6059,Z2043,Z2043⟩,⟨Z2705,Z6875,Z2705,Z2705⟩⟩,⟨⟨Z580,Z3868,(R Z7655 u88 88),Z580⟩,⟨(R u29 Z1483 29),Z5049,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2210,Z6436,Z2210,Z2210⟩,⟨(R Z2968 u60 60),(R Z7026 u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3263,Z7258,(R u1 Z92 1)⟩,⟨(R u20 Z1000 20),(R (R Z4156 u14 14) u78 78),Z7798,(R u20 Z1000 20)⟩,⟨Z1760,Z5472,Z1760,Z1760⟩,⟨(R u45 Z2332 45),Z6720,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3564,(R Z7500 u128 128),(R Z299 u78 78)⟩,⟨(R Z1199 u88 88),Z4688,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1906 109),Z5752,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2523 49),(R Z6822 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z499,Z3730,Z7580,Z499⟩,⟨Z1394,(R (R Z4916 u14 14) u78 78),Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z6132,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2764 120),Z6911,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3889,Z7689,(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5105 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2234,(R Z6488 u88 88),Z2234,Z2234⟩,⟨Z3011,(R Z7095 u88 88),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,Z7281,(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R Z4188 u14 14) u78 78),(R Z7848 u128 128),(R u93 Z1077 93)⟩,⟨Z1820,Z5552,Z1820,Z1820⟩,⟨(R u45 Z2394 45),Z6750,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3613,Z7516,(R u16 Z355 16)⟩,⟨(R u93 Z1281 93),(R (R Z4762 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z536,Z3765,(R Z7611 u128 128),Z536⟩,⟨Z1416,Z4978,Z1416,Z1416⟩,⟨Z2153,Z6212,Z2153,Z2153⟩,⟨Z2805,Z6966,Z2805,Z2805⟩⟩,⟨⟨(R u16 Z795 16),Z4016,Z7725,(R u16 Z795 16)⟩,⟨(R u29 Z1568 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2257,Z6544,Z2257,Z2257⟩,⟨(R u124 Z3081 124),Z7180,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3092 124),(R Z7187 u128 128),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4030,Z7734,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2267 u60 60),Z6564,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u20 Z160 20),Z3351,Z7311,(R u20 Z160 20)⟩,⟨Z1098,Z4348,Z1098,Z1098⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨(R u109 Z2420 109),Z6755,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z360,Z3620,Z7525,Z360⟩,⟨(R u93 Z1299 93),Z4800,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1967,Z5960,Z1967,Z1967⟩,⟨(R u49 Z2578 49),(R Z6847 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3793,(R Z7617 u128 128),(R u79 Z543 79)⟩,⟨Z1425,Z4984,Z1425,Z1425⟩,⟨Z2159,(R Z6232 u128 128),Z2159,Z2159⟩,⟨(R u120 Z2820 120),(R Z6974 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3147 93) 109),Z7220,(R u65 Z29 65)⟩,⟨(R Z931 u84 84),Z4096,Z7750,(R Z931 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5158 u14 14) u78 78),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u124 Z2285 124),Z6612,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z194,Z3424,Z7354,Z194⟩,⟨(R Z1143 u88 88),Z4470,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1846,Z5653,Z1846,Z1846⟩,⟨(R (R Z2485 u80 80) u128 128),Z6777,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z383,Z3675,Z7542,Z383⟩,⟨Z1345,Z4837,Z1345,Z1345⟩,⟨(R u39 Z2001 39),Z6016,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z569,Z3847,(R (R Z7642 u88 88) u128 128),Z569⟩,⟨(R u29 Z1470 29),Z5014,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2187,Z6368,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z7003,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3228,Z7242,(R u65 Z64 65)⟩,⟨Z988,(R (R Z4143 u14 14) u78 78),Z7778,Z988⟩,⟨Z1730,Z5426,Z1730,Z1730⟩,⟨(R u109 Z2316 109),Z6668,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3530,Z7390,(R Z273 u14 14)⟩,⟨Z1174,Z4568,Z1174,Z1174⟩,⟨Z1862,Z5718,Z1862,Z1862⟩,⟨(R u113 Z2511 113),Z6808,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3715,(R Z7565 u128 128),Z459⟩,⟨Z1380,Z4889,Z1380,Z1380⟩,⟨(R u120 Z2068 120),Z6076,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2731,Z6887,Z2731,Z2731⟩⟩,⟨⟨Z585,Z3877,(R Z7667 u88 88),Z585⟩,⟨(R u93 Z1489 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2217,(R Z6455 u88 88),Z2217,Z2217⟩,⟨Z2979,Z7082,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3289 u56 56) u60 60),(R Z7264 u128 128),(R u1 Z103 1)⟩,⟨(R u20 Z1005 20),(R (R Z4167 u14 14) u78 78),(R Z7807 u128 128),(R u20 Z1005 20)⟩,⟨(R u39 Z1770 39),Z5502,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2357 109),Z6725,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z321 u15 15),Z3574,(R Z7505 u88 88),(R Z321 u15 15)⟩,⟨(R u20 Z1206 20),Z4732,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1937,Z5774,Z1937,Z1937⟩,⟨(R u49 Z2530 49),Z6829,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3738,Z7590,(R Z508 u78 78)⟩,⟨Z1403,Z4955,Z1403,Z1403⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2773 120),Z6950,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z3979 u14 14) u78 78),Z7698,(R Z617 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2239,Z6504,Z2239,Z2239⟩,⟨(R u124 Z3026 124),(R Z7111 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u124 Z3099 124) u128 128),Z7205,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4048,Z7738,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2271 124),Z6575,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z174,Z3359,Z7316,Z174⟩,⟨Z1114,Z4368,Z1114,Z1114⟩,⟨Z1829,Z5601,Z1829,Z1829⟩,⟨(R u16 Z2445 16),Z6759,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u16 Z364 16),Z3637,(R Z7530 u128 128),(R u16 Z364 16)⟩,⟨Z1322,Z4811,Z1322,Z1322⟩,⟨Z1973,(R Z5984 u88 88),Z1973,Z1973⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z547,Z3799,(R Z7622 u128 128),Z547⟩,⟨Z1440,Z4990,Z1440,Z1440⟩,⟨Z2171,Z6252,Z2171,Z2171⟩,⟨(R u120 Z2869 120),(R Z6979 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3169,(R Z7228 u88 88),(R u65 Z34 65)⟩,⟨Z936,Z4116,Z7757,Z936⟩,⟨Z1659,(R (R Z5164 u14 14) u78 78),Z1659,Z1659⟩,⟨Z2290,(R Z6625 u128 128),Z2290,Z2290⟩⟩,⟨⟨(R u65 Z221 65),Z3471,Z7364,(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z4512,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨(R u49 Z2493 49),Z6795,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3682,Z7546,(R Z401 u80 80)⟩,⟨Z1350,Z4852,Z1350,Z1350⟩,⟨(R u39 Z2031 39),Z6032,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6867,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z573,Z3853,(R Z7646 u88 88),Z573⟩,⟨(R u29 Z1474 29),Z5023,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2198,Z6408,Z2198,Z2198⟩,⟨Z2942,(R Z7008 u128 128),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3234,Z7249,(R u65 Z68 65)⟩,⟨(R u20 Z993 20),(R (R Z4147 u14 14) u78 78),Z7785,(R u20 Z993 20)⟩,⟨Z1736,Z5442,Z1736,Z1736⟩,⟨(R u109 Z2322 109),Z6684,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z286,Z3536,Z7492,Z286⟩,⟨Z1192,Z4588,Z1192,Z1192⟩,⟨Z1867,Z5724,Z1867,Z1867⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3721,(R Z7570 u88 88),(R Z480 u14 14)⟩,⟨Z1384,(R (R Z4908 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u120 Z2072 120),Z6108,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2751,Z6893,Z2751,Z2751⟩⟩,⟨⟨Z599,Z3882,(R Z7673 u88 88),Z599⟩,⟨(R u93 Z1495 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2223,(R Z6460 u88 88),Z2223,Z2223⟩,⟨(R u124 Z2986 124),Z7086,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,Z7269,(R u65 Z117 65)⟩,⟨(R u20 Z1009 20),(R (R Z4171 u14 14) u78 78),Z7821,(R u20 Z1009 20)⟩,⟨(R Z1812 u103 103),Z5527,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2363 109),(R Z6730 u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z332,Z3579,(R Z7509 u88 88),Z332⟩,⟨(R u20 Z1213 20),(R (R Z4754 u14 14) u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1945,Z5797,Z1945,Z1945⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,Z3758,Z7598,Z512⟩,⟨Z1409,Z4967,Z1409,Z1409⟩,⟨Z2133,Z6192,Z2133,Z2133⟩,⟨Z2777,Z6954,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z768 79),Z3994,Z7705,(R u79 Z768 79)⟩,⟨(R Z1552 u78 78),(R (R Z5117 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2244,Z6520,Z2244,Z2244⟩,⟨(R u124 Z3031 124),Z7152,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 Z3103 124) u128 128),Z7209,(R u65 Z21 65)⟩,⟨Z883,Z4064,Z7742,Z883⟩,⟨(R u16 Z1616 16),(R (R Z5146 u14 14) u78 78),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2275,Z6588,Z2275,Z2275⟩⟩,⟨⟨Z182,Z3375,(R Z7336 u88 88),Z182⟩,⟨Z1119,Z4420,Z1119,Z1119⟩,⟨Z1833,Z5611,Z1833,Z1833⟩,⟨(R u16 Z2454 16),Z6768,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u16 Z368 16),Z3644,Z7534,(R u16 Z368 16)⟩,⟨Z1329,Z4817,Z1329,Z1329⟩,⟨(R u39 Z1978 39),Z5993,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2602 113),(R Z6855 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3814,(R Z7633 u88 88),(R u79 Z555 79)⟩,⟨(R u124 Z1446 124),Z4996,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2178,Z6272,Z2178,Z2178⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6991 u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3183,(R Z7232 u88 88),(R u1 Z39 1)⟩,⟨Z954,(R (R Z4132 u14 14) u78 78),Z7770,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5177 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2305 45),Z6644,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3500,Z7368,(R Z244 u77 77)⟩,⟨Z1158,Z4526,Z1158,Z1158⟩,⟨Z1854,Z5693,Z1854,Z1854⟩,⟨(R u49 Z2497 49),Z6799,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3688,(R Z7551 u128 128),(R (R Z405 u80 80) u88 88)⟩,⟨Z1356,Z4859,Z1356,Z1356⟩,⟨(R u39 Z2037 39),Z6052,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2666 120),Z6872,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 Z577 16),Z3857,(R Z7652 u88 88),(R u16 Z577 16)⟩,⟨(R u29 Z1479 29),Z5041,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2206,Z6424,Z2206,Z2206⟩,⟨Z2965,Z7020,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z87,(R Z3259 u128 128),Z7254,Z87⟩,⟨(R u20 Z997 20),(R (R Z4152 u14 14) u78 78),(R Z7793 u128 128),(R u20 Z997 20)⟩,⟨Z1755,Z5464,Z1755,Z1755⟩,⟨Z2329,Z6717,Z2329,Z2329⟩⟩,⟨⟨(R Z295 u78 78),Z3542,Z7496,(R Z295 u78 78)⟩,⟨(R Z1196 u88 88),Z4668,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5738,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2519 113),(R Z6819 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3726,(R Z7576 u88 88),(R Z485 u14 14)⟩,⟨Z1389,(R (R Z4912 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u120 Z2076 120),Z6120,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2757 u56 56),(R Z6905 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z606,Z3886,(R (R Z7681 u88 88) u128 128),Z606⟩,⟨(R u29 Z1501 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2230,(R Z6476 u88 88),Z2230,Z2230⟩,⟨Z2991,Z7091,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3324,Z7276,(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),(R (R Z4184 u14 14) u78 78),Z7835,(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),Z5542,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6740,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3594,Z7513,(R Z349 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z4758 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,Z5809,Z1950,Z1950⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z533 u15 15),Z3762,Z7605,(R Z533 u15 15)⟩,⟨Z1413,Z4973,Z1413,Z1413⟩,⟨Z2150,Z6204,Z2150,Z2150⟩,⟨Z2787,Z6961,Z2787,Z2787⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4008,Z7712,(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2251,Z6536,Z2251,Z2251⟩,⟨(R u124 Z3035 124),Z7177,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3121 29) 45),(R Z7215 u88 88),(R u65 Z25 65)⟩,⟨Z927,Z4083,Z7746,Z927⟩,⟨(R u16 Z1626 16),(R (R Z5151 u14 14) u78 78),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2281,(R Z6600 u128 128),Z2281,Z2281⟩⟩,⟨⟨(R Z190 u84 84),Z3397,Z7347,(R Z190 u84 84)⟩,⟨Z1139,Z4450,Z1139,Z1139⟩,⟨Z1837,Z5633,Z1837,Z1837⟩,⟨Z2472,Z6772,Z2472,Z2472⟩⟩,⟨⟨Z372,Z3654,(R Z7538 u128 128),Z372⟩,⟨Z1336,Z4827,Z1336,Z1336⟩,⟨(R u39 Z1989 39),Z6001,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2612 113),Z6859,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z3830,(R Z7637 u88 88),Z565⟩,⟨(R u124 Z1455 124),Z5006,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2183,(R Z6289 u128 128),Z2183,Z2183⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6995,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3207 u128 128),Z7238,(R u1 Z44 1)⟩,⟨(R Z983 u84 84),(R (R Z4138 u14 14) u78 78),Z7774,(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5185 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2312 45),(R Z6652 u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z266,Z3510,(R Z7376 u128 128),Z266⟩,⟨Z1170,Z4548,Z1170,Z1170⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨(R u113 Z2507 113),Z6804,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3708,Z7555,(R u65 Z441 65)⟩,⟨Z1360,Z4866,Z1360,Z1360⟩,⟨Z2045,Z6061,Z2045,Z2045⟩,⟨(R u113 Z2708 113),Z6876,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z581,Z3873,(R (R Z7659 u88 88) u128 128),Z581⟩,⟨(R u93 Z1484 93),Z5050,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2211,Z6440,Z2211,Z2211⟩,⟨(R Z2970 u60 60),Z7029,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3267,Z7259,(R u1 Z99 1)⟩,⟨(R u20 Z1001 20),(R (R Z4162 u14 14) u78 78),Z7801,(R u20 Z1001 20)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨(R u45 Z2334 45),Z6721,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,Z3566,(R Z7501 u88 88),Z300⟩,⟨Z1200,Z4692,Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z5756,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2524 49),(R Z6823 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z500,Z3732,Z7581,Z500⟩,⟨Z1395,(R (R Z4919 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u45 Z2090 45),Z6136,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2768,(R Z6920 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z613 u80 80),Z3973,Z7690,(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5106 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2235,(R (R Z6492 u88 88) u128 128),Z2235,Z2235⟩,⟨Z3018,Z7100,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z141,Z3333,Z7285,Z141⟩,⟨(R u93 Z1082 93),Z4314,(R Z7852 u128 128),(R u93 Z1082 93)⟩,⟨Z1821,Z5553,Z1821,Z1821⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6751,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z356,Z3614,(R Z7521 u128 128),Z356⟩,⟨(R u93 Z1286 93),(R (R Z4763 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z5886,Z1961,Z1961⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨(R Z537 u15 15),Z3767,Z7612,(R Z537 u15 15)⟩,⟨(R u20 Z1418 20),Z4979,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2154,Z6213,Z2154,Z2154⟩,⟨(R u39 Z2807 39),(R Z6970 u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z796 16),Z4022,(R Z7726 u128 128),(R u16 Z796 16)⟩,⟨(R u93 Z1580 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2260,Z6548,Z2260,Z2260⟩,⟨(R u124 Z3082 124),Z7181,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38879 ok38879)
