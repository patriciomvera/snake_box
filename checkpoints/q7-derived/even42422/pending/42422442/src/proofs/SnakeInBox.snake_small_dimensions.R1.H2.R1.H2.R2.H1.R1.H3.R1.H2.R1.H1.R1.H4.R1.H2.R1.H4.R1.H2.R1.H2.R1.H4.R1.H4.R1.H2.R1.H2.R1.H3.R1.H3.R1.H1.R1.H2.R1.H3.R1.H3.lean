import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s23640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871887822876) (lf 57349) (lf 57349)) (node (lf 11142328850567594852390) (lf 972867685371379739) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965261) (lf 7674674287159932289060) (lf 7583965261) (lf 7583965261)) (lf 1974385)) (node (node (lf 1155085) (lf 131954281152576) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1130512371275055172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101272279) (lf 16577880247)) (node (node (lf 954862087049461892) (lf 139654083887216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 7674593206973476683784) (lf 2056371) (lf 2056371)) (lf 12986944728738600517712) (lf 3285391)) (node (node (lf 98967590576260) (lf 698140415144149006) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 7305658328797149446158) (lf 1630279) (lf 1630279)) (lf 16175145189) (lf 3260741))) (node (node (node (lf 1409392645) (lf 100066161770526) (lf 1409392645) (lf 1409392645)) (node (lf 131404458745999) (lf 1130517866820010022) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 8560226089090658467876) (lf 46734814781461) (lf 46734814781461)) (lf 132507191877809)) (node (node (lf 7527046286980775231620) (lf 123159530176596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 1130534361642156102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056413) (lf 16443580633)) (node (node (lf 963870386419851398) (lf 1130494775062216712) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559213) (lf 8781316788803793485836) (lf 12953559213) (lf 12953559213)) (lf 133056612319460) (lf 3277079)) (node (node (lf 126456052375686) (lf 1130533258372415502) (lf 126456052375686) (lf 126456052375686)) (node (lf 15638143175) (lf 9076861011850404134926) (lf 15638143175) (lf 15638143175)) (lf 68727060930605) (lf 3424599))) (node (node (node (lf 2617319431) (lf 117659287601196) (lf 2617319431) (lf 2617319431)) (node (lf 3557187603) (lf 138001998282822) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 8781541983078813581350) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16309182643)) (node (node (lf 1006739465) (lf 7527082324569524437036) (lf 1006739465) (lf 1006739465)) (node (lf 135801968320663) (lf 1130538760896692312) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 2056435)) (node (node (lf 14832345237) (lf 1130533257969762312) (lf 14832345237) (lf 14832345237)) (node (lf 8523341879) (lf 7969741114352389636108) (lf 8523341879) (lf 8523341879)) (lf 15906676901) (lf 3309863)) (node (node (lf 11611234443) (lf 1044920335634071572) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874094915720) (lf 7305649325995941199894) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 132507057823949) (lf 3309923))) (node (node (node (lf 13355901063) (lf 1474612) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 1130511270958104632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 9076861042636729712710) (lf 122609976533143) (lf 122609976533143)) (lf 16980549813)) (node (node (lf 7748434236364146507923) (lf 9371909859828724056118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897460) (lf 6051162634893771505672) (lf 105565532897460) (lf 105565532897460)) (lf 1826911) (lf 1148555359906676926)) (node (node (lf 15101075615) (lf 828747552983023628) (lf 15101075615) (lf 15101075615)) (node (lf 106115691389105) (lf 792716007318929422) (lf 106115691389105) (lf 106115691389105)) (lf 16040927463) (lf 3473719)) (node (node (lf 130304007577765) (lf 972862741730230294) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 7674593222366639472676) (lf 112713566560397) (lf 112713566560397)) (lf 110621361578709332567834670) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 1062939682415673380) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948557) (lf 7674728330355460833316) (lf 16174948557) (lf 16174948557)) (lf 7584211049)) (node (node (lf 5167620109) (lf 116561923440716) (lf 5167620109) (lf 5167620109)) (node (lf 9002857885867424645268) (lf 1062957274601717828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101272277) (lf 16577781975)) (node (node (lf 47832447049751) (lf 9298240000213807661152) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 1044931879700856840) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 843877) (lf 3449251)) (node (node (lf 1026919682631049348) (lf 96767426281486) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229559387742214) (lf 891809492772634638) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1925227) (lf 3227975))) (node (node (node (lf 9463472261) (lf 116558836432926) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 1130531060959739942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 9076734923155465437220) (lf 51132995510293) (lf 51132995510293)) (lf 132506789224625)) (node (node (lf 3154239499) (lf 123159664394326) (lf 3154239499) (lf 3154239499)) (node (lf 135802102669491) (lf 1130522267685158992) (lf 135802102669491) (lf 135802102669491)) (lf 2056415) (lf 135256306680024)) (node (node (lf 221203) (lf 1130504670667014152) (lf 221203) (lf 221203)) (node (lf 12685058205) (lf 8559964867118130970636) (lf 12685058205) (lf 12685058205)) (lf 7047258181) (lf 3391773)) (node (node (lf 7046750245) (lf 1107970730014720014) (lf 7046750245) (lf 7046750245)) (node (lf 15638077637) (lf 6789140490831622602772) (lf 15638077637) (lf 15638077637)) (lf 110016824881924623630630988) (lf 3293529))) (node (node (node (lf 4764852231) (lf 98967723868206) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 138003206242392) (lf 16308936883) (lf 16308936883)) (node (lf 52232775720983) (lf 1044936280431722552) (lf 52232775720983) (lf 52232775720983)) (lf 68727329169461)) (node (node (lf 149534520999944) (lf 112161863598126) (lf 149534520999944) (lf 149534520999944)) (node (lf 9076626847213796245654) (lf 1130537662458789992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369885) (lf 114852565098911132447113276)) (node (node (lf 1302559) (lf 1130537656016338952) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 972874285931233292) (lf 12953575607) (lf 12953575607)) (lf 9003074085041038983332) (lf 3391789)) (node (node (lf 1417261) (lf 1071941933398343700) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8707601875600417259542) (lf 13758980235) (lf 13758980235)) (lf 132507057627309) (lf 3260777))) (node (node (node (lf 73735) (lf 139650057355316) (lf 73735) (lf 73735)) (node (lf 101716973740197) (lf 1130517868027969592) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 9076861061328427384936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664330421)) (node (node (lf 10182981046450943836164) (lf 9298239982621621616704) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558540946620442) (lf 5534662808028219293704) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8523604055) (lf 8523849793)) (node (node (lf 123158188507292) (lf 936833944040112140) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559217) (lf 6125057700878335901710) (lf 12953559217) (lf 12953559217)) (lf 16577847527) (lf 3473723)) (node (node (lf 103915460010125) (lf 1130533258909286422) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 828759099465728036) (lf 130306155323533) (lf 130306155323533)) (lf 132507192090799) (lf 3277175)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 96768164323366) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 8781532974780047196196) (lf 5839167571) (lf 5839167571)) (lf 62129722695761)) (node (node (lf 112710479093899) (lf 139651667968076) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772698647) (lf 1130537660042870852) (lf 31339772698647) (lf 31339772698647)) (lf 761931) (lf 140204310192311)) (node (node (lf 10256777044239291965446) (lf 698136016694919176) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389140541) (lf 9076861008551869251592) (lf 8389140541) (lf 8389140541)) (lf 942187) (lf 3375377)) (node (node (lf 6912598055) (lf 1130504671069667342) (lf 6912598055) (lf 6912598055)) (node (lf 126458200121478) (lf 1071953477867782158) (lf 126458200121478) (lf 126458200121478)) (lf 15906726059) (lf 3391821))) (node (node (node (lf 10000375941) (lf 139648580960286) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 1130534359494672422) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704738771141) (lf 9003056033251550101540) (lf 134704738771141) (lf 134704738771141)) (lf 1085498367919390896)) (node (node (lf 96217938911371) (lf 138554572243056) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 1130534362313244752) (lf 101717107859607) (lf 101717107859607)) (lf 1728667) (lf 135255501242552)) (node (node (lf 1269899) (lf 1130512367248523272) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 7305649320498383061004) (lf 16980091037) (lf 16980091037)) (lf 7852564549) (lf 3522845)) (node (node (lf 3825508361) (lf 1130494775867523092) (lf 3825508361) (lf 3825508361)) (node (lf 15637979273) (lf 8560027921910960783380) (lf 15637979273) (lf 15637979273)) (lf 110016824881924623227781164) (lf 3539291))) (node (node (node (lf 9597689991) (lf 1425454) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 138004548419692) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 972891880533196880) (lf 52232641372183) (lf 52232641372183)) (lf 13724936101522781667380)) (node (node (lf 1543675923) (lf 138550143057966) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 1130537662727225452) (lf 35737953558581) (lf 35737953558581)) (lf 15101304989) (lf 1139548161054572732)) (node (node (lf 10671546511) (lf 1130481581190922252) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 9002947933666353479692) (lf 12819292335) (lf 12819292335)) (lf 7047274567) (lf 3408175)) (node (node (lf 11068532865973856059404) (lf 738675561106538518) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710733) (lf 1107982275423682582) (lf 59928551710733) (lf 59928551710733)) (lf 9298240007368016167116) (lf 3162479))) (node (node (node (lf 1006739467) (lf 117659958689846) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 1130531062167699512) (lf 103916265447589) (lf 103916265447589)) (lf 1777753) (lf 13798732086116386390102)) (node (node (lf 99516339626131) (lf 9298113888429124780108) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 8559928836122088685576) (lf 1548443) (lf 1548443)) (lf 17114603743) (lf 8389533793)) (node (node (lf 1351717) (lf 1044920335097200652) (lf 1351717) (lf 1351717)) (node (lf 1459221260487196741) (lf 7305649321597894688782) (lf 1459221260487196741) (lf 1459221260487196741)) (lf 16577781927) (lf 3375425)) (node (node (lf 8707655931444491223180) (lf 96768030367780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 972874287541846052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203773485231) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 882796796832153638) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 8707755005684329529380) (lf 16309215443) (lf 16309215443)) (lf 132507192107241)) (node (node (lf 774704907278172292) (lf 1966192) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307581975) (lf 1130522267014070342) (lf 34638307581975) (lf 34638307581975)) (lf 104576584825608356753915930) (lf 16577896633)) (node (node (lf 819742003734659206) (lf 698140414741495816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 6051198665889813790732) (lf 4094009373) (lf 4094009373)) (lf 1990885) (lf 3358995)) (node (node (lf 127005875364007) (lf 1130522263255973902) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277897) (lf 7674737325460087685134) (lf 13356277897) (lf 13356277897)) (lf 1941613) (lf 3391829))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685166) (lf 138001058758712) (lf 131954281685166) (lf 131954281685166)) (node (lf 9003002018649834406084) (lf 1044931881714122790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577896691)) (node (node (lf 95667109314694) (lf 9298077833243826683932) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 1062968269717995608) (lf 135801968418983) (lf 135801968418983)) (lf 6510321749) (lf 1007731)) (node (node (lf 10478164998020038606860) (lf 1130522262853320712) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 8781388846397831544844) (lf 4362592287) (lf 4362592287)) (lf 16443580645) (lf 3473695)) (node (node (lf 1333122668064702472) (lf 1130504671472320532) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 15638143113) (lf 6125057705276382412822) (lf 15638143113) (lf 15638143113)) (lf 139104127639757) (lf 3490145))) (node (node (node (lf 10134610055) (lf 138550143057966) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 138005085290612) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 8781695115361749106744) (lf 122610110881943) (lf 122610110881943)) (lf 16443662549)) (node (node (lf 14161191059) (lf 9298113875234985246772) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 1130537662861443182) (lf 106115288719541) (lf 106115288719541)) (lf 16980353229) (lf 115457101795695841518534718)) (node (node (lf 14966579343) (lf 738675560435449868) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 792714907807285262) (lf 17114325167) (lf 17114325167)) (lf 7449927719) (lf 3424565)) (node (node (lf 97318390292621) (lf 828747553654112278) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 792724804888477732) (lf 59928551661581) (lf 59928551661581)) (lf 9298226494919463764140) (lf 3457393))) (node (node (node (lf 13624254603) (lf 112163071557696) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 1130534360702631992) (lf 134702591025317) (lf 134702591025317)) (lf 189122443157590) (lf 13798732086115580952630)) (node (node (lf 117110136348821) (lf 131955623329876) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 7674584199774221926408) (lf 1564827) (lf 1564827)) (lf 17114587295) (lf 3162371)) (node (node (lf 55528894341157) (lf 1071941932861472780) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295867589) (lf 8781388847497343172622) (lf 14295867589) (lf 14295867589)) (lf 1621357445551800420) (lf 3547567)) (node (node (lf 1433647) (lf 936838887815544859) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1098975077108449316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1080995317913796782) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (node (lf 11142328842320922066958) (lf 972867689868099620) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7584096337) (lf 7969822192339821985828) (lf 7584096337) (lf 7584096337)) (lf 62129856946281)) (node (node (lf 3020005387) (lf 138551351017536) (lf 3020005387) (lf 3020005387)) (node (lf 9002857885867424759956) (lf 1130517868833275972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101272279) (lf 17114783975)) (node (node (lf 7822230220957683957892) (lf 9298122900026426048596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 8560036922513145774088) (lf 1400987) (lf 1400987)) (lf 15101305049) (lf 3293443)) (node (node (lf 125356406571173) (lf 738675560569667598) (lf 125356406571173) (lf 125356406571173)) (node (lf 179227241136199) (lf 8560036925811680657422) (lf 179227241136199) (lf 179227241136199)) (lf 16175145189) (lf 3293509))) (node (node (node (lf 4630618117) (lf 105563719991326) (lf 4630618117) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 972868789379727398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327403610181) (lf 8707800041680603316260) (lf 64327403610181) (lf 64327403610181)) (lf 132507057856721)) (node (node (lf 918828892453707908) (lf 131955623329876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730988573316399126) (lf 1130537660177088582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1810587) (lf 16443580601)) (node (node (lf 7896026205551422750854) (lf 96767426232328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559197) (lf 6051207673089068548108) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 3293463)) (node (node (lf 1035927981531652230) (lf 1071941932995690510) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564253833) (lf 6051207677487115059220) (lf 14564253833) (lf 14564253833)) (lf 62129722466349) (lf 3178841))) (node (node (node (lf 4764803079) (lf 131952938975276) (lf 4764803079) (lf 4764803079)) (node (lf 7717953587) (lf 114361021718608) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834291348) (lf 8560226090190170095654) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9224480056519836713138)) (node (node (lf 5435940877) (lf 7822338316140471222316) (lf 5435940877) (lf 5435940877)) (node (lf 7010591510958326464662) (lf 1062977065811017832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820701) (lf 2056427)) (node (node (lf 12684861581) (lf 1071941932593037320) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 8707610877302113878028) (lf 4228243487) (lf 4228243487)) (lf 16443547845) (lf 3326247)) (node (node (lf 15772000427) (lf 1130531059751780372) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874766020744) (lf 7674584207470803320854) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 132507057823917) (lf 3178857))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 891813891691561016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 8560262142076933308496) (lf 135804116066455) (lf 135804116066455)) (lf 16443547861)) (node (node (lf 1220629) (lf 9298239977124063477814) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 6124949611188743929864) (lf 499755) (lf 499755)) (lf 6510338135) (lf 9408965512754617893054)) (node (node (lf 15101075613) (lf 1130504670935449612) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 6789077437138304417806) (lf 12953575601) (lf 12953575601)) (lf 16577798375) (lf 3359035)) (node (node (lf 103915728511117) (lf 1130522263792844822) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 7969741127546529169444) (lf 130305886871693) (lf 130305886871693)) (lf 13503521126143666995246) (lf 3162487)))) (node (node (node (node (lf 1138821) (lf 105563585773596) (lf 1138821) (lf 1138821)) (node (lf 97318524510351) (lf 1071946881670430756) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353741) (lf 7969876235535350530084) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913489)) (node (node (lf 5167751181) (lf 117661435084876) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 1130533261996294212) (lf 1499191) (lf 1499191)) (lf 1777877) (lf 16577781943)) (node (node (lf 10256632915856606773254) (lf 9372081028500401651824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575925) (lf 7674674271766769500168) (lf 4362575925) (lf 4362575925)) (lf 876645) (lf 3482023)) (node (node (lf 1368103) (lf 96766553710606) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 936845489046421518) (lf 15503909063) (lf 15503909063)) (lf 7449976939) (lf 3260743))) (node (node (node (lf 10000343173) (lf 117658348077086) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783085) (lf 1062940781927301158) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 8560262117887677497380) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919587536)) (node (node (lf 3154239495) (lf 131955757547606) (lf 3154239495) (lf 3154239495)) (node (lf 105015777091751) (lf 1130531063778312272) (lf 105015777091751) (lf 105015777091751)) (lf 1826971) (lf 135256306679992)) (node (node (lf 1286299) (lf 882790748243132424) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 6125057699778824273932) (lf 16980091061) (lf 16980091061)) (lf 7047258149) (lf 3440925)) (node (node (lf 3825524745) (lf 1130485979774369812) (lf 3825524745) (lf 3825524745)) (node (lf 14027366537) (lf 7305649324896429572116) (lf 14027366537) (lf 14027366537)) (lf 110016824881924623630630956) (lf 3342681))) (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 127555161251944) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 936857585956028486) (lf 65426915254343) (lf 65426915254343)) (lf 64328208916533)) (node (node (lf 149538950201356) (lf 7822338317239982850094) (lf 149538950201356) (lf 149538950201356)) (node (lf 9076653869361651826838) (lf 1130538761970434152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 139104664527037)) (node (node (lf 10551816850382935736334) (lf 1107970729612066824) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 1062946278478807052) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 3457325)) (node (node (lf 11068316684945203691532) (lf 1130534358286712852) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128656552321162) (lf 891809493309505558) (lf 128656552321162) (lf 128656552321162)) (lf 139104127590605) (lf 3309929))) (node (node (node (lf 73733) (lf 112162400469046) (lf 73733) (lf 73733)) (node (lf 101716973740181) (lf 972878684984377400) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 9076870070726705397868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9298262528114529304756)) (node (node (lf 10182981059645553156114) (lf 131955086458956) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1564861) (lf 6051171642093026263048) (lf 1564861) (lf 1564861)) (lf 6376054815) (lf 8523751521)) (node (node (lf 123158188507292) (lf 1130517865075179532) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953526449) (lf 792723703900438542) (lf 12953526449) (lf 12953526449)) (lf 16040911047) (lf 3506491)) (node (node (lf 130303739076749) (lf 1130534358420930582) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 882802294994272292) (lf 121509793800333) (lf 121509793800333)) (lf 140203907735783) (lf 3309943)))) (node (node (node (node (lf 1204363) (lf 117658213859356) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 138000521805862) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 7674737337554715590692) (lf 14430150867) (lf 14430150867)) (lf 7584194641)) (node (node (lf 95118293049477) (lf 1736788) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 1130538759554515012) (lf 65424767508519) (lf 65424767508519)) (lf 778315) (lf 9372058511608756486326)) (node (node (lf 118208171532435) (lf 1130481580922486792) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 5534662810227242549260) (lf 4094074925) (lf 4094074925)) (lf 1594336947366314084) (lf 3408145)) (node (node (lf 30239724199943) (lf 1130511268139532302) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027382981) (lf 1107982274886811662) (lf 14027382981) (lf 14027382981)) (lf 16040943819) (lf 3457357))) (node (node (node (lf 11074117765) (lf 95669054717996) (lf 11074117765) (lf 11074117765)) (node (lf 105564995961004) (lf 1130537658029604902) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307415701) (lf 9076861023945032040484) (lf 119311307415701) (lf 119311307415701)) (lf 1085498367650955440)) (node (node (lf 96217938911367) (lf 139654083887216) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 1130537660848177232) (lf 135802102669479) (lf 135802102669479)) (lf 2056395) (lf 134155989614776)) (node (node (lf 1286173) (lf 936833943771676680) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7674584201973245181964) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3359007)) (node (node (lf 7046897701) (lf 96767426330644) (lf 7046897701) (lf 7046897701)) (node (lf 15638143185) (lf 828759098391986196) (lf 15638143185) (lf 15638143185)) (lf 139104396091627) (lf 3318163))) (node (node (node (lf 10134560903) (lf 116559910174766) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 130853696135278) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 1108004267401068632) (lf 65426780905495) (lf 65426780905495)) (lf 13724904574675183108148)) (node (node (lf 82814444134824463330082835) (lf 117659824472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825655861) (lf 1108015261108060268) (lf 3825655861) (lf 3825655861)) (lf 14832804045) (lf 1139548160517701820)) (node (node (lf 12819095703) (lf 1130484879725854732) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 8560262104693537964044) (lf 12819292319) (lf 12819292319)) (lf 7047274535) (lf 3457327)) (node (node (lf 90673421238057828838834188) (lf 1130494776001740822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 8560226081394077073430) (lf 59928820162629) (lf 59928820162629)) (lf 9298240007368016167084) (lf 3244399))) (node (node (node (lf 2885804043) (lf 131953610063926) (lf 2885804043) (lf 2885804043)) (node (lf 103916265447573) (lf 1062950677531951160) (lf 103916265447573) (lf 103916265447573)) (lf 53332287348821) (lf 13798732086116386390070)) (node (node (lf 117108525670547) (lf 9371900864724097204300) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 6125057697579801018376) (lf 2056381) (lf 2056381)) (lf 15101321375) (lf 8389533761)) (node (node (lf 3557138469) (lf 1130531059214909452) (lf 3557138469) (lf 3557138469)) (node (lf 1459212463857246212) (lf 7674584203072756809742) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 15503777959) (lf 3408193)) (node (node (lf 8707709976289488486540) (lf 828752501791981604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1044931881579905060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773452463) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 94568603549726) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 1130511269750145062) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 9002902910864219226148) (lf 14430134419) (lf 14430134419)) (lf 132507192107217)) (node (node (lf 918820095354028164) (lf 2064508) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 1130531063107223622) (lf 65424633159703) (lf 65424633159703)) (lf 1827037) (lf 16577798361)) (node (node (lf 963857191810515078) (lf 1130485978969063432) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107757) (lf 792714907673067532) (lf 8389107757) (lf 8389107757)) (lf 1925351) (lf 3195157)) (node (node (lf 100067236438150) (lf 1044920335231418382) (lf 100067236438150) (lf 100067236438150)) (node (lf 14564335815) (lf 8560181040999756775438) (lf 14564335815) (lf 14564335815)) (lf 68726792478797) (lf 3424597))) (node (node (node (lf 13221798021) (lf 112161729380396) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 107763951951940) (lf 131954281685164) (lf 131954281685164)) (node (lf 8117540287063797563540) (lf 7674674288259443916838) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662515)) (node (node (lf 95668115988618) (lf 9298113862040845713436) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418967) (lf 1130533263338471512) (lf 135801968418967) (lf 135801968418967)) (lf 6510321741) (lf 1007723)) (node (node (lf 85837127663780156267462668) (lf 1044920334828765192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 792724803277864972) (lf 8523358271) (lf 8523358271)) (lf 15638241445) (lf 3490079)) (node (node (lf 1400875) (lf 1130512368053829652) (lf 1400875) (lf 1400875)) (node (lf 1044953874766020804) (lf 792723704437309462) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 139104127639725) (lf 3514795))) (node (node (node (lf 11208351879) (lf 139649654702126) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 135251742646390) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 9076861034940148318264) (lf 135804250415303) (lf 135804250415303)) (lf 16443662517)) (node (node (lf 12013723795) (lf 9371900851529957670964) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 1108016360619688046) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 1148555360443678942)) (node (node (lf 8191210140077751713934) (lf 1130494775330652172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 8781316789903305113614) (lf 17114325151) (lf 17114325151)) (lf 7986798663) (lf 3359031)) (node (node (lf 130304007577771) (lf 1130504671606538262) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827885064449117683724) (lf 6789149506826970382372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9298240007367613317292) (lf 3482023))) (node (node (node (lf 11476787339) (lf 1572928) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 1130537659237564472) (lf 134702591025301) (lf 134702591025301)) (lf 189122443157588) (lf 113039213249465437307715638)) (node (node (lf 810733704834072708) (lf 138552693194836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 8560027915313891016712) (lf 2056383) (lf 2056383)) (lf 1144037465621446814) (lf 3187075)) (node (node (lf 99517413499013) (lf 1130534357749841932) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609413) (lf 9076536752677232869390) (lf 15369609413) (lf 15369609413)) (lf 16175145191) (lf 3178821)) (node (node (lf 25841409253391) (lf 936838892849070116) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 1107982276363206692) (lf 1712209) (lf 1712209)) (lf 1144046262788374702) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 95667980976156) (lf 155655) (lf 155655)) (node (lf 11142328850567594852366) (lf 972867687720615972) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271053890756684) (lf 8560118002699601379364) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 7584211053)) (node (node (lf 3020005381) (lf 139650862661696) (lf 3020005381) (lf 3020005381)) (node (lf 9002839869819446395028) (lf 1130522266879852612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1777879) (lf 17114783959)) (node (node (lf 954862087519248516) (lf 9371909876321398472788) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056363) (lf 828759097586679816) (lf 2056363) (lf 2056363)) (lf 15101272273) (lf 3318163)) (node (node (lf 125355869642884) (lf 747675606019432462) (lf 125355869642884) (lf 125355869642884)) (node (lf 179226167271430) (lf 828759097989333006) (lf 179226167271430) (lf 179226167271430)) (lf 1908965) (lf 3162439))) (node (node (node (lf 4630683653) (lf 112160789856286) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 1130522264866586662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 8781587017975575740452) (lf 48933972254741) (lf 48933972254741)) (lf 132507057856689)) (node (node (lf 1171471) (lf 138552693194836) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1107994370387132486) (lf 101717107957927) (lf 101717107957927)) (lf 1827027) (lf 16443449529)) (node (node (lf 237595) (lf 138000521560072) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 6124994649384040972300) (lf 16980123837) (lf 16980123837)) (lf 7315726437) (lf 3326231)) (node (node (lf 3825524773) (lf 1130534357884059662) (lf 3825524773) (lf 3825524773)) (node (lf 15637995657) (lf 6125057704176870785044) (lf 15637995657) (lf 15637995657)) (lf 68726792429613) (lf 3211609))) (node (node (node (lf 1543626759) (lf 138550008840236) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 138002669371472) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 8781695105466144456742) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 5435940873) (lf 138550008840236) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925158) (lf 1130533264412213352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369933) (lf 2072701)) (node (node (lf 14832607389) (lf 1130534357481406472) (lf 14832607389) (lf 14832607389)) (node (lf 8523341871) (lf 891809492638416908) (lf 8523341871) (lf 8523341871)) (lf 16443547813) (lf 3424553)) (node (node (lf 15772016811) (lf 1062934734143586324) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874766004360) (lf 7969732112650693017622) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 139104396091597) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337364) (lf 1130512370469748792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 9076861048134287851600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443547829)) (node (node (lf 29139004465171) (lf 7822338327135587500096) (lf 29139004465171) (lf 29139004465171)) (node (lf 516139) (lf 792710509358055432) (lf 516139) (lf 516139)) (lf 8523620447) (lf 8523849841)) (node (node (lf 12886196380) (lf 1130511268005314572) (lf 12886196380) (lf 12886196380)) (node (lf 106115557171377) (lf 7674521152677973508110) (lf 106115557171377) (lf 106115557171377)) (lf 15638257863) (lf 3391803)) (node (node (lf 130304812916909) (lf 1130531059885998102) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 8560036937906308562980) (lf 130306155323589) (lf 130306155323589)) (lf 13503584176538450182190) (lf 3211639)))) (node (node (node (node (lf 1204357) (lf 112160655638556) (lf 1204357) (lf 1204357)) (node (lf 131403519221931) (lf 1107975678689460260) (lf 131403519221931) (lf 131403519221931)) (node (lf 16175079633) (lf 8560172045895129923620) (lf 16175079633) (lf 16175079633)) (lf 7584211025)) (node (node (lf 42334217805837) (lf 131955086458956) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 1071964473856475204) (lf 31339772796967) (lf 31339772796967)) (lf 1843417) (lf 16577650871)) (node (node (lf 10256777031044682629126) (lf 698134917183275016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575917) (lf 8560117987306438590472) (lf 4362575917) (lf 4362575917)) (lf 942181) (lf 3514795)) (node (node (lf 3691372583) (lf 138000521609230) (lf 3691372583) (lf 3691372583)) (node (lf 14430036103) (lf 972874286065451022) (lf 14430036103) (lf 14430036103)) (lf 16040960235) (lf 3293511))) (node (node (node (lf 11074084997) (lf 131951999451166) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 1130533259983028262) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762089264516544363790356) (lf 8707836070477622345764) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085498367919587504)) (node (node (lf 3154370575) (lf 138552827412566) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091735) (lf 1062963871671484496) (lf 105015777091735) (lf 105015777091735)) (lf 1728715) (lf 135256306548920)) (node (node (lf 1302683) (lf 1130511267736879112) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 792723703766220812) (lf 12684992669) (lf 12684992669)) (lf 7852630117) (lf 3473693)) (node (node (lf 7046897703) (lf 738675560972320788) (lf 7046897703) (lf 7046897703)) (node (lf 15638143173) (lf 7674584206371291693076) (lf 15638143173) (lf 15638143173)) (lf 110016382146554406048989228) (lf 3359067))) (node (node (node (lf 4764917767) (lf 105564793733166) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 138004279984232) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 972886382975057990) (lf 48934106488855) (lf 48934106488855)) (lf 13724936101522781798484)) (node (node (lf 149538950184968) (lf 117659421818926) (lf 149538950184968) (lf 149538950184968)) (node (lf 9076653868811560468630) (lf 1130534364192292972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 1139548161054703836)) (node (node (lf 10551960982613777399830) (lf 1130538755527983112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 8707691942095406694412) (lf 12953575583) (lf 12953575583)) (lf 7449944167) (lf 3506477)) (node (node (lf 11068532865973856059428) (lf 1130537656821645332) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 936845489583292438) (lf 1679437) (lf 1679437)) (lf 139104127590573) (lf 3195245))) (node (node (node (lf 9195012228) (lf 1490998) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025331) (lf 1130522266074546232) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061472918) (lf 9076897092324469669996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023543)) (node (node (lf 10182981059645083369476) (lf 138552156323916) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 6124958618387998687240) (lf 1548467) (lf 1548467)) (lf 8523603999) (lf 8523751489)) (node (node (lf 15033958558) (lf 972862741059141644) (lf 15033958558) (lf 15033958558)) (node (lf 869299194305118384) (lf 6789140487533087719438) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040911015) (lf 3522875)) (node (node (lf 6936768500368374268044) (lf 1130537656955863062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 891809494249029668) (lf 130305886822541) (lf 130305886822541)) (lf 132507192058031) (lf 3342711)))) (node (node (node (node (lf 80273610948740) (lf 131951865233436) (lf 80273610948740) (lf 80273610948740)) (node (lf 105015240155279) (lf 828753601303609382) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309199059) (lf 7969885242734605287460) (lf 16309199059) (lf 16309199059)) (lf 7584161873)) (node (node (lf 112710479093893) (lf 1753174) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 1130517868967493702) (lf 65424767508503) (lf 65424767508503)) (lf 680011) (lf 16577896681)) (node (node (lf 118208171532423) (lf 698139315229851656) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 6051171644292049518604) (lf 4094074909) (lf 4094074909)) (lf 1892581) (lf 3457297)) (node (node (lf 56628540203047) (lf 936833944174329870) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564253893) (lf 7969822180245194080270) (lf 14564253893) (lf 14564253893)) (lf 16040943787) (lf 3178833))) (node (node (node (lf 13221601413) (lf 98967589650476) (lf 13221601413) (lf 13221601413)) (node (lf 131953275027628) (lf 1130538757541249062) (lf 131953275027628) (lf 131953275027628)) (node (lf 134704738771093) (lf 828759099599945766) (lf 134704738771093) (lf 134704738771093)) (lf 1085497268139327664)) (node (node (lf 783713206178758790) (lf 139654889193596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 1130538760359821392) (lf 135802102669463) (lf 135802102669463)) (lf 1663131) (lf 1024123)) (node (node (lf 10478164980977407000588) (lf 1130517864806744072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 7969732107153134878732) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3408159)) (node (node (lf 7046733833) (lf 138000521658388) (lf 7046733833) (lf 7046733833)) (node (lf 14564335753) (lf 1071953478270435348) (lf 14564335753) (lf 14564335753)) (lf 132507057873101) (lf 3375457))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 138004682637422) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 1108015262517346412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13724936101521842143284)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 1130538762238869612) (lf 4362543159) (lf 4362543159)) (lf 16980353237) (lf 9335178535360133824700)) (node (node (lf 14966579351) (lf 1130485979237498892) (lf 14966579351) (lf 14966579351)) (node (lf 17114325175) (lf 9076861010750892507148) (lf 17114325175) (lf 17114325175)) (lf 7986864231) (lf 3506479)) (node (node (lf 11068532865973856010252) (lf 96767426347030) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 8707800033984021921814) (lf 44535388872717) (lf 44535388872717)) (lf 8855504637150434525356) (lf 3260783))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (node (lf 134702859493557) (lf 1130533261190987832) (lf 134702859493557) (lf 134702859493557)) (lf 1549291054346977364) (lf 13798732086116386258998)) (node (node (lf 99516339626117) (lf 9298239989218691383372) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 792723703497785352) (lf 1564851) (lf 1564851)) (lf 17114587351) (lf 8389402689)) (node (node (lf 6778363941) (lf 1062934733606715404) (lf 6778363941) (lf 6778363941)) (node (lf 1459221259950268420) (lf 7969732108252646506510) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 9076870068535266164902) (lf 3440961)) (node (node (lf 8707709974640019669132) (lf 882795697320525860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1062946280089419812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144046262788374758) (lf 3391869)))) (node (node (node (node (lf 2483101701) (lf 95668115193886) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 891803996086911014) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771796639890) (lf 9076689887159191650340) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507192107185)) (node (node (lf 918828891447050372) (lf 2080894) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 1062958374113345606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810643) (lf 16577798329)) (node (node (lf 963870386419851410) (lf 738675560167014408) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107741) (lf 6789068428839538032652) (lf 8389107741) (lf 8389107741)) (lf 1990887) (lf 3277077)) (node (node (lf 126456052433063) (lf 1130531059349127182) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638077639) (lf 9076734911060837531662) (lf 15638077639) (lf 15638077639)) (lf 68726792478765) (lf 3539285))) (node (node (node (lf 1105927) (lf 1409068) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 138001864065092) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 8560118003799113007142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880275)) (node (node (lf 95668115988614) (lf 117658348077086) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015642742935) (lf 1130534362850115672) (lf 105015642742935) (lf 105015642742935)) (lf 8389402717) (lf 2072827)) (node (node (lf 10537312397) (lf 1130531058946473992) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 7305658327697637818380) (lf 4228309039) (lf 4228309039)) (lf 16443613413) (lf 3162407)) (node (node (lf 3154485291) (lf 1130517865612050452) (lf 3154485291) (lf 3154485291)) (node (lf 972891882010476680) (lf 6789140491931134230550) (lf 972891882010476680) (lf 972891882010476680)) (lf 130307900154029) (lf 3162467))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 138005219508342) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 9076861041537218084932) (lf 119311441649815) (lf 119311441649815)) (lf 16980549861)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 1130538762373087342) (lf 12953526455) (lf 12953526455)) (lf 16980353181) (lf 1148555360443678910)) (node (node (lf 12953313437) (lf 96767426265100) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 6051207674188580175886) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 3408183)) (node (node (lf 103915728511141) (lf 1130511268676403222) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 7231871364596804927524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999) (lf 3195253))) (node (node (node (lf 13624270987) (lf 116561118134336) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 1107986673805738040) (lf 134702322458773) (lf 134702322458773)) (lf 123709622509781) (lf 17114783987)) (node (node (lf 954848892909928580) (lf 131955757547606) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 792724803009429512) (lf 1466539) (lf 1466539)) (lf 1843297) (lf 3195139)) (node (node (lf 125906229502117) (lf 1107970729880502284) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931077) (lf 792724803412082702) (lf 13758931077) (lf 13758931077)) (lf 16175145191) (lf 3195205)) (node (node (lf 61026049777679) (lf 936838890701586468) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 7231952429390097743908) (lf 62128917192781) (lf 62128917192781)) (lf 1144046262788341934) (lf 3383707))))) (node (node (node (node (node (lf 1161938600137375748) (lf 98966515908636) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11142328850567594819598) (lf 1044925283906158628) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101206733) (lf 7305793448880598712356) (lf 15101206733) (lf 15101206733)) (lf 62129856946257)) (node (node (lf 3020136461) (lf 1671244) (lf 3020136461) (lf 3020136461)) (node (lf 9002857884217955877012) (lf 1130531062973005892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101272277) (lf 17114783927)) (node (node (lf 1237015) (lf 9298239994716249522262) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 936845488643768328) (lf 2056347) (lf 2056347)) (lf 1013431976714764496) (lf 3326211)) (node (node (lf 125356406513796) (lf 1130494775464869902) (lf 125356406513796) (lf 125356406513796)) (node (lf 179227241013254) (lf 882802293517877262) (lf 179227241013254) (lf 179227241013254)) (lf 1974505) (lf 3211591))) (node (node (node (lf 4630814725) (lf 1294366) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 1044926383417786406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610133) (lf 9002947946860493013028) (lf 64327403610133) (lf 64327403610133)) (lf 132507057660081)) (node (node (lf 2080497675) (lf 139652204838996) (lf 2080497675) (lf 2080497675)) (node (lf 101717107957911) (lf 1130538759688732742) (lf 101717107957911) (lf 101717107957911)) (lf 1827019) (lf 15638143161)) (node (node (lf 253979) (lf 828747552714588168) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 792716007184711692) (lf 12685058221) (lf 12685058221)) (lf 7852597349) (lf 3375389)) (node (node (lf 2617548809) (lf 1098963530759962638) (lf 2617548809) (lf 2617548809)) (node (lf 14564335813) (lf 792723704303091732) (lf 14564335813) (lf 14564335813)) (lf 68726792233005) (lf 3277145))) (node (node (node (lf 2617368583) (lf 139649520484396) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 118759068229720) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 9076861025044543668262) (lf 48934106587159) (lf 48934106587159)) (lf 68727329415253)) (node (node (lf 5435924489) (lf 139649520484396) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651925142) (lf 1130534363923857512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241755165) (lf 8389566573)) (node (node (lf 8117414155484147122316) (lf 1098963530357309448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 936845488912203788) (lf 8523341855) (lf 8523341855)) (lf 15369543845) (lf 3375405)) (node (node (lf 1053937981860438154) (lf 1130533258775068692) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 8560027923010472411158) (lf 15772262603) (lf 15772262603)) (lf 139104396091565) (lf 3228009))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (node (lf 93091568025196665124454420) (lf 936849887965347896) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 9076861052532334362712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443416757)) (node (node (lf 46732801187861) (lf 9371909865326282195008) (lf 46732801187861) (lf 46732801187861)) (node (lf 417835) (lf 8559919828922833928200) (lf 417835) (lf 417835)) (lf 6510338079) (lf 8523849825)) (node (node (lf 15033680028) (lf 1130512367516958732) (lf 15033680028) (lf 15033680028)) (node (lf 12953559225) (lf 8559964868217642598414) (lf 12953559225) (lf 12953559225)) (lf 15638257831) (lf 3440955)) (node (node (lf 130304007577741) (lf 1062934734277804054) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 8707610890496253411364) (lf 114912724033677) (lf 114912724033677)) (lf 140203907735787) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 1277980) (lf 1138823) (lf 1138823)) (node (lf 105015240155303) (lf 96768164585510) (lf 105015240155303) (lf 105015240155303)) (node (lf 131956429430988) (lf 8707745998485074772004) (lf 131956429430988) (lf 131956429430988)) (lf 7584194665)) (node (node (lf 81000834017453136196747268) (lf 138552156323916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339772796951) (lf 1130534361507938372) (lf 31339772796951) (lf 31339772796951)) (lf 778333) (lf 140204310421687)) (node (node (lf 10256777044238822162438) (lf 1130480481410842632) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575901) (lf 8560226073697495678984) (lf 4362575901) (lf 4362575901)) (lf 942183) (lf 3244301)) (node (node (lf 3154436103) (lf 828747553117241358) (lf 3154436103) (lf 3154436103)) (node (lf 127008023044231) (lf 1044931880103510030) (lf 127008023044231) (lf 127008023044231)) (lf 15906726091) (lf 3342663))) (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607919) (lf 1071947981182058534) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400632852) (lf 8707908128071660404772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8892402629997261095088)) (node (node (lf 25840603750411) (lf 139652339056726) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802505339063) (lf 1130533262801600592) (lf 135802505339063) (lf 135802505339063)) (lf 2056403) (lf 1108019664322756792)) (node (node (lf 1269907) (lf 891797947497889800) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 7231862344203410636812) (lf 16980091053) (lf 16980091053)) (lf 7315693637) (lf 3490077)) (node (node (lf 7046750217) (lf 747682760227078164) (lf 7046750217) (lf 7046750217)) (node (lf 14564237449) (lf 7969732111551181389844) (lf 14564237449) (lf 14564237449)) (lf 110016824881924623630434348) (lf 3440987))) (node (node (node (lf 4765048839) (lf 112161863598126) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177462849682) (lf 129754184507500) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254295) (lf 1107994371796418630) (lf 65426915254295) (lf 65426915254295)) (lf 13724936101522781798452)) (node (node (lf 1204243) (lf 131953073193006) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1099008061853302892) (lf 1515577) (lf 1515577)) (lf 16980386013) (lf 1139548161054703804)) (node (node (lf 10551960982613777399822) (lf 698136016963354636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 8560181039900245147660) (lf 17114341567) (lf 17114341567)) (lf 7986815079) (lf 3359023)) (node (node (lf 11068532857727317475340) (lf 1130538756333289492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921925) (lf 972874286602321942) (lf 44535388921925) (lf 44535388921925)) (lf 139104127393965) (lf 3244397))) (node (node (node (lf 1138699) (lf 116560447045686) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 1044936279022436408) (lf 134702322573461) (lf 134702322573461)) (lf 9076798001593970114710) (lf 69826975031351)) (node (node (lf 10182981059645553156100) (lf 139651667968076) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548459) (lf 792711608869699592) (lf 1548459) (lf 1548459)) (lf 15101321431) (lf 8523620417)) (node (node (lf 15033958556) (lf 1130522263121756172) (lf 15033958556) (lf 15033958556)) (node (lf 1613893) (lf 7231862345302922264590) (lf 1613893) (lf 1613893)) (lf 16577781959) (lf 3350935)) (node (node (lf 8707709976289488486564) (lf 747687708499165220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 936845490522816548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735727) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (node (lf 131404458762415) (lf 1130504672680280102) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 8560181053094384680996) (lf 14295916691) (lf 14295916691)) (lf 13577312605488510992464)) (node (node (lf 112711552966797) (lf 1835104) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 972886381565771846) (lf 30239992635415) (lf 30239992635415)) (lf 1007699) (lf 16577896665)) (node (node (lf 118209782210711) (lf 1130484879457419272) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 792711609138135052) (lf 8389107765) (lf 8389107765)) (lf 1925349) (lf 3490065)) (node (node (lf 10847144912193109417990) (lf 1130517865209397262) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15637995717) (lf 8781478919489890746382) (lf 15637995717) (lf 15637995717)) (lf 9224444023324234301610) (lf 3244369))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564880044) (lf 101166882185272) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134704470204565) (lf 936845490657034278) (lf 134704470204565) (lf 134704470204565)) (lf 7986913395)) (node (node (lf 86871016292486) (lf 7822338307344378200092) (lf 86871016292486) (lf 86871016292486)) (node (lf 100617327796375) (lf 1130531064315183192) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956932425629850) (lf 1040507)) (node (node (lf 10478164998020038606868) (lf 972862740790706184) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 8560027917512914272268) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3440927)) (node (node (lf 7046897673) (lf 828747553519894548) (lf 7046897673) (lf 7046897673)) (node (lf 15638077577) (lf 9076861015148939018260) (lf 15638077577) (lf 15638077577)) (lf 132507057873069) (lf 3408225))) (node (node (node (lf 13355786375) (lf 131953073193006) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 134152231018612) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 8560226100085774745656) (lf 119311441748119) (lf 119311441748119)) (lf 16980549875)) (node (node (lf 12013707411) (lf 8855392017465150701620) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 1099009161364930670) (lf 4362543157) (lf 4362543157)) (lf 14832803997) (lf 8523800687)) (node (node (lf 12819095695) (lf 738667307118845964) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 6051198666989325418510) (lf 12819226783) (lf 12819226783)) (lf 7449927751) (lf 3391797)) (node (node (lf 97318390292645) (lf 138000521674774) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 9076861016248450646038) (lf 59928820162573) (lf 59928820162573)) (lf 9298240007368015970476) (lf 3285391))) (node (node (node (lf 9597722763) (lf 139650191573046) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 1071957876786708536) (lf 101716973625493) (lf 101716973625493)) (lf 189121973370964) (lf 13798700558169410289718)) (node (node (lf 117108525670533) (lf 9372081008709192351820) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 6789140484234552836104) (lf 1564843) (lf 1564843)) (lf 14967038111) (lf 7584096321)) (node (node (lf 29140078338053) (lf 1130533258238197772) (lf 29140078338053) (lf 29140078338053)) (node (lf 1459221260487139332) (lf 8560027918612425900046) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 1908841) (lf 3473729)) (node (node (lf 8707709976289488437388) (lf 891802896575283236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1071953479344177188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9372026984762366017710) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 98966650126366) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 1130512369261789222) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 7969930278730879074340) (lf 1744981) (lf 1744981)) (lf 132507192074417)) (node (node (lf 918828892453707914) (lf 117661971955796) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 1130533262130511942) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810635) (lf 16577667257)) (node (node (lf 963870385950048390) (lf 747682759421771784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 7674512144379207122956) (lf 12953559221) (lf 12953559221)) (lf 1990891) (lf 3162391)) (node (node (lf 126455515504774) (lf 1062934733740933134) (lf 126455515504774) (lf 126455515504774)) (node (lf 14027382921) (lf 8560262105793049591822) (lf 14027382921) (lf 14027382921)) (lf 68727060930637) (lf 3359063))) (node (node (node (lf 1543577607) (lf 116559775957036) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 108863463579718) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 7674737338654227218470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880243)) (node (node (lf 783713206178758790) (lf 131951999451166) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 1130537661385048152) (lf 135802505322663) (lf 135802505322663)) (lf 6510321693) (lf 2089211)) (node (node (lf 12684861589) (lf 1062934733338279944) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 7674593209172499939340) (lf 4228309023) (lf 4228309023)) (lf 15906676933) (lf 3260711)) (node (node (lf 11745468587) (lf 1130522263658627092) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476048404616) (lf 7231862349700968775702) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 139104396091621) (lf 3195235))) (node (node (node (lf 11208417415) (lf 112162266251316) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 882806692436803640) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 8560226107782356140102) (lf 135804250415255) (lf 135804250415255)) (lf 16980549845)) (node (node (lf 14161436819) (lf 139650191573046) (lf 14161436819) (lf 14161436819)) (node (lf 12953526453) (lf 1130538762775740532) (lf 12953526453) (lf 12953526453)) (lf 9298167940976408625308) (lf 1148555360443547838)) (node (node (lf 15100797085) (lf 138000521592844) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047702584) (lf 6124994650483552600078) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6912794663) (lf 3424567)) (node (node (lf 97318390243469) (lf 891797948437413910) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 7305658340891777351716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826572574767) (lf 3277173))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 1130538758749208632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14564384981) (lf 16577880279)) (node (node (lf 954862087519248530) (lf 139652339056726) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466523) (lf 6789149491433807593480) (lf 1466523) (lf 1466523)) (lf 6510288977) (lf 3219847)) (node (node (lf 125905692565637) (lf 1130538755796418572) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 6789149494732342476814) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1908967) (lf 3227973)) (node (node (lf 11142112669538808283150) (lf 1130517866685792292) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223437) (lf 7305739405685070168100) (lf 6510223437) (lf 6510223437)) (lf 1144045712696983726) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p23640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11842834db5806204f4683816502de132c0aa85069b671b5c33a4db196e603045994daf8efa10943f987a508f536b62c585ac98df162c6374dab827a026a6d4c0d1021d369e09e81649b4b054405b4da381822fbc5b983eb8422337a1f0c3eb07c212da6d0cd5f1b3f30946cec557070d366e2988c269b3319f42904d97808635926cac63b06110afe15c82bf06111efe3f987bf0a25076e2e885d50d96076a33dc55b1a8a114c3c6867b1b271ecc3f547058e0a1e0a6c8c7f10fc5363e2b2869d180206ac5f08d8d83421a341c84d8b80ee02e26c4cb330062361e09e80fc88db0e5c604801f08d9361615981a09b07007c1bb4d818b1a17e26bfc28b034135f638b87349af707141844679872e302233ac6790a1e19d26bcc01f1aa135de09e81029aeb159c6734d73883e10cc1bb8c089ae32f842b381a09adb04f40188d069acb156c22583889abf084c66f4d2f9abe308c01e8d6d15f2015c029805518262f0c69783af183e11346b283889adf183c2bc4d6d984600f40db81af18022fbc5f0836b00be018c5e18c131ada35bc2a885790f861fc43c28d450d3e30a26b7c0631826154402f8bc3007a307c2268d55071135b630086030472084c61241d983c607641844d5f9abe2be46b68063035e2f826b6cd5f1ad715dc1df4d6999361e1a6b3c009002210d413d81009abf01545f081ad1802357c5f74d658c1e35563c68d550af1358e25383ee9abf0dac02a8be100ae304c0298bc31a5e00f46af8c29053635143c687b30e821f2c6b0c1970af207e430082389abf015c2bb869f077535760f3809d079a0fb4604801f06e9356e004800f0a4a356a6acc1e71ab1356e611852903ce30246acc3ed0139355e2b486930a3e17fa6aac7b30f95354e15a8c289aa314c4236c42306ed11ae23584a508d9353e31c85430a41353621283769a9735146a3cd47021d35261b58164821b0e240868d4785121e2a6a2c55b0597114c1c442c985920bd41654d43808a01c40034d418dbe17fa69fc00d0012046269ec00902350a263eb8720850b0a2417682849933018c64c4d3b8a2619c43df87f30fc90486014806d001e027208ec12100220472672c68719c934e62a785270c6e15e43e187f10fc619ca2edc0330301175e2ed85170bad1b8617982eb0dc11d2e3ed874a9a6f22642008886855f06f410242a9855e0aa41844d359046207c16888209a67035408d4d318dd620c2697c5510aa630fa696c0f9050534ae2c685d89a5301dc04e4d278c7e093a0d1c57103450f7e1a583de9a4b132c266837e8ebf1fbc3af4d2380ee026a690c1310256026a20ac4150c85347e3c38d1d8fe61f7268dc077016d34662af83869a2f013c1c44d158fae1f7a689c03901f9115e2b6852081bb037422b841c8f2b34343ca4d11837e088a3cdc7ef0f3518f629086c10c7a12da687c7f10df134363f887849a17128c25a83f09a1314a41ba41db83b60c22334c6690da1341e06a80fc814713e41ad86e0813f027c00580a29a0b0ffc0654d0389a60de41f846918d7e13d434886de9a03161c67fc4090c6933f61a786bf0cfa1b7a369c6bf069e13c436f8569064a133c3698cfb8b1a33ca67cc4f119ed0f7e0df822b044d0f6e1ed849107bd33de35f834f0dc1115622a87090e6d33d626c86d299e71af436886d30c7214f42904cf1845e18b207fc0ff001a0412677c02d0a8a33b613c81868dff001c37f86fc88c701842314ceb8d7e19f436f84a50c8500060008cc288c7118c2b7839099d30d643714ce785620682672c3550db9338e2b9819e82d713f40b54ce18ae21ac266fc567033d3376191816699b7054408d8013016d33660b684d102c9335e126830899ab199c3574cd3848a0b123d3c03902011c0638087a708ed334606a811e8dc71afc3714ccf84223322646c03b0029269644286eb11010016002800119191c6e3f9871a8fa31fc43e847058e0a1f824d1c9a5134612da666c629047132360768c8d08ed332e37f83910f4a111423b4cc982a202ea663c6ed108d32fe0a88cbe998b083c1048308998711dc647837699831f5c3d34cb186960db2399ccb10e6532fe05b8013023132f635f86e0997716342fa4cb98d7e068c2b685710dc532de2b881a0996b035408c4cb39046057c4054cb18ffa1ed2657c0f701e60052656c4d3087532ae45986f1116932a60b081631001329e2b98390994b15cc0d14ca3899a101c1f8470f8fce1c3a650c7d70e391f3e3f387ce993f13341f84c8d991a1c6a64ec6bd0da5326e3f9877c993315cc0d04c978f9e1f9c3bf479f8ffa1e7a64ac7170f6d1e863db87498fee1d22384c7090f41324e4188c91910a057440c4c8186423202647c77d191b1fcc3d24c8b8eb21fbc3954c6f8a2631bc3bd46dd8d7e1b72644c77d0fe61f12643c12d026202da642c5690be9320e28e851f0be91f6628a85170be91c2e38587d8990306fc0f94c7f8d7a0cbc2e786d498fb002c05b45fd866a17f263dc0a518f31c2c38a80ca8e531dcc38bc7f70e511c3638687168eaf1fdc3ab4c77882211523dec2450e7b06fc19383088bfb08fc15045fb8fe21cf205ec5fb0a3617f205dc0bb001e02f237dc6fb0f7a144a3a9c7db0ea51d3e3fe874e98eb035400a4c73882610f23fac7f70fe931c63fe87328e771eec39d47fb8ffa1fea637c7f10f79) (q (ReplayFast.packedGroup 6 0x1f5c390810f051604343c387f30dfa06bc5f0867517dd050e2198bef00d22be40d78be100be06dc60082b1033608445b9820f13fe27ec08f8013001a036c66280c1166607640a18098886701a42bb83c300d22f0c00d8bad15f206dc6008d931ace309c2938011182615440d78be117de27fc4fd8d6b08661e9c1358273198a36846148d4508a618dc3c687b3091a1f2c3f588a91aba15e26d0c2b31b3f15c40ce4d6b9ad601a26c9cd931785366e0d0819f054a3312082c273027e04126c9caf900d206dc6008c13035e2f8466f8c2908a622526c7c2db0201006e0348c130aee006c6c98c291b1e0f0a6c9c06915f206bc5f0805b16e600246a287870fe603043be8d2f1665363e0348af9036e1a7c600401b95f2034400d8069182615440d78be1036e30045f78cdf1852351422987870f1604343f987d70dfa1c84087828b0ceb066c108867516e51e663db87f70f3136162948d4c9abb1bac33847298e520d7a0d1c05f0582068a6adc2131b3d34be5f78af900d2003c6ad8d5d1a5d35de0d68be09ae711341c44d71856632626a9c041007e2f845e18d4b856232626a3c05d0721337e2b88d849843018c65347cd8fe61f323eac5310856194a3e9c7e70fa51d8e0a8811a8e7f002c6d244358ffa1d8c1744069984201a401e843500c6018402e8be117862dcc3ea86a70d3a1a8c60f8c29184e0a6c2ae844f0c6e19dc3f487ed0fae1dbc39f872502811f961b5823a8fab018c5f0805715f206ac600443580d200f46108c13086a1f54029805517862f842af86a70d3a1a8c60f8c29184e11346b2863706cf0a6c1b340ed81a2109401280ec8fab30840348435182627fc4fd8af90faa2f842af86a70d3a1a8c60f8c29184e365c22586370f1a1e143d987f10fd61e8c33b867105161b5c6128bef0c3e1f945d6836b05c209ac1398239042e083418447e5884e11da3f1c14901751f5657c84351826017c5e187d5183e113434e86a3185211ac6138d970ab618dc3c687850b0e1ecc3f888ab0fd61e8c33886eb08f11f563538435982600f4600843500a601540288bc317c22dcc148855f0772307c22683890f1a1e2c3d987d70e821c840a0c141032d10d66008af9086a2be460987d5183e00f40048011001e017c02d8bc316e6030459987e5027a1f8c1de47e5982611346008bad01a21f946148d97052a351a3f2cbad18021a54613828504ba21823f1c0fd06f2026a3eacc010faa017c21a47d5980200f45e1869b0d4230a4613855b08a60a546a2863706cd0afe15f8d728ceb029c003446d8a3e17e2221c453052a352a0a0c0ad022101a6610806915f20e940348af91842304c22183b900da307c00681411aea19d45f0804f0abe0e243c387f30efa11b43518c26828301a457c8c21088601b41d88c09002e304c5e1804d0d46366c0a04443982630043ea844317851f56026806d0fc60ee41d8802b183e30245d6844d0fa91f8e14582911ae11f7e373847488db005c0178d511811110e2bf83b90762307c604846d17c20da46048c1f18022eb421287df18521a54613828504ba218c21fc43f093a110a3efc55f08960a4c3d4446d83420a2c1608c290ab6112c23687a9884a009423b87a50f521fcc3d9877d0fd60ddc28686768fbb11b43eac0d1084a1eae08784770e4a1dbc3d546798d1a11aa33ac4450896354c08f464b8a2e17e2236cbad06d300ac03642b9805201b2153c7f10e3d01a661082b9054e01a43518c270a6219e2034cc0108da300415c82a713fe27ec03481ab17c22fbc6c78cdf1932083c1d08c1f0c960da45e1464b851630a42868509020e113c1638677048a092c3f187ed0fe21dbc3d1872508ee043c20f80d1175a00c46bb42b99826010c153850d0a1219d460f82b90d3a1a8c6148c271aca112c3c687850f661fc43f587a30ce211e423b86ef0dd6192c2c3888105be219215ccc0108da3004609804303562f8415c8bee8ceb0a9c3508c270a620eb4604446d9666368c21ac1ab17c10d9e3c68d930ced0afe21984351b363022156c27304d60c22153c06900d619d4353869d0d46307c6148c270282304c5f7836717c20ab45e182a7166603045b9836b1b6d0a9e03586750d4e307c3518c2700d2050460982bf0d3a30a45f7836717c20ab45e18637054e307c1b582e11b6a09445d684270ca50afe3ef87d70f0211b2156c55d089e0a6c15f42a78d3a30a43538c1f0d46309c1b38be10aba27fc4fd828b05ba0afc2278bc30b0e0ab415381d904750d9e2b28ce71abe06845e18c250516113c2aa82be82831a7461486a3184e18dc3538c1f13fe35942ad844b0f0e1e343c287f30f661fc43be87dd0fd61e8c6a8867108ee11e4604841f084e1bbc37386eb175a193c01c82510b0e220408288b106ce0504368467593fe27ec60081ab17c22fbc2b38da319be0684599820f0cea0da615b8369198919d66008bef03562f846af8c251b462ccc03482b91826363c61485550ace068466f820f0742307c14581f917860b1c227824d057e309c29c85210dae162433a87e90fae1f542f242bf8c6e19dc3f287f30efa11b215cc56703420a2c6af8c2519be08241078da10aae1e343d987eb1b72307c15c8c29089636ca15cc9ff13f60ae415f836983b20da42c3823a9b731a6c3508c29184e1b5c31b86729b6f054466d816d19b2) (ReplayFast.packedGroup 6 0x1a600d81db00360e8c60f806f17c215cc0348399181200040298bad084a1c840fbcccb0ef907c631c869280df07c40008463185201a42a9806f00360e6460485290746307c0298bad0e421ea43c184450f660e443e5856b0af21c94612406f80de2eb40f8c01b03b70b04000406f8516000400d83a3183e0e64604806900a61094390877d0fe61e9423b844503b5000600d806f178600040228b73009a304c2b98bef020b0154108819e8003000436540e983e20bbc0fb40b58d1a1aba000c01b0002307c33a801b0002307c5e1804d0746304a000c069178602d40228b7300de006c02a804d182615cc0cf89ff13f6326415282ab04360c24145826b1852113c1cc80e918122eb429480010056107c08240e980d2153c00d83990f52302205ac06f0036015406e8c99051609ac6148bc3089e0e643ee8c0880df006c5e18be108be01bc5d6802b00960374039c05700d901be02580dd00360e64604872f183e01a42a989fd13f203442128721004a1e0c3bd877d0f021ecc3f887f30fae1d0437c871f0f4a1c7400380ed01d201bc5b9807500e602d40cb80af021502d618a829705320ba43b687790f6211dc23d8449088e12fc24c406f8096037400d83991812034401280690e5e307c390877b0fe21be4003806f0e3e1e0c3d9874100ae154c3c28197021607e40a480b48f0b012c06e801b073230243978c1f00d21c843c087d70e3a03b4128828b17de0dac17047438c0615e2397c01b009619d222fc45f17c11b2e0348c010d9635da392c60900d11b2e00d80dd0d960e6460446cb97de03742b9801b00ae067c1088b7300da1b2c60f8bc3003601a400b802b00522eb459980d11b0a350c687877a8e4300946c246fd80260262365c01b0ceb0e8c06e46739ad20e1a338c3510f79140e39782e90f761daa135c05519bd050e3b7874281bb01a46098143183e006c06e802b0aa227fc4fd85030ce22f0c22683890f1a1e143d987f10f961e8c23b8479083e13f45f7806d0022040413d826b05be309c29385790c0208ec11c873d06ae05b2338c01b05820372281c50308bf117c034450397c2006c02a836901b9050e06e81431825117e0d68c00858300ac13942b5854a0c220a1c01b00560ad45f0814318020b045e1805301aa12142458d8f19a10ad600d805506d109ce029806c81bb0ad41398be101ba2eb4609850308be2f0a281c0690aa211341c487850f161fc43eb87a30e4211dc6d484270536309c34c8c2888bf01a415a8471003615dc02984598776110e017806c86cf01b400580b8856b037460f827317c2304c15a8bc3058301a42a8869f0d4a30a4613863708a60d9c6a242b598262eb406e801b00d215441608c270a4e0ebc604802508560ddc3bd87f10f0a0e2422282bf05160ad461486370a4e1544012842b06ee1e0c3d987cb0fc21fac2bc864d0dca19ca160c6a501b90afe02981da84e703745d680691826154400d805519be30a41398c1f089635943c6878b0f661f5c3e587eb0e420afc14582b11b522f0a15fc01b00aa337c6148069034215b461286090dae15e4286867084e703745d68c130036015466f8c2900d215441398bc301a2114c6a2878d0f161ecc3eb87cb0e42043c14581a10ada0afc6124273803601540348551056206842b68c2504e611141c4878d0f661f2c15fc6a5184e149c304857884e7006c0edc11f001a01b20aac4f519d1037660980dd183e30040348d7700d22eb42a8801b00aa0554614857103b62f0c22683890f161f5c3908d7f1b51076e5d681551852006c02a814483b318e46a785f10d2505562258d650f0a1fc43d18477084a302400d802f003604fe02a806c81bb30040348d77027e2f0c06e8c12828b0b0465b40dd975a07646048bef090a006c029806d001a0ae4599802500d214a42a889ff13f6046c08f835302aa0adc13987870f1a1fcc3d9877d0f960dd41bb8579079a0f6420f842b0c02308c613853d03b6147c2c8858f01ba0c2425b86cb0a06051426f42739ab636740cf856d1849083e0298cda83b30ebc00d413f98022eb4609801b01a2110c614814317c2015409f8bee828706b4034413f9826006c2b8819f0422356c5b987870fe601b437e80170052350c599411198fa01b2035c6ff0f0d006e0348af9036e300400d80431aa6304a00dc06915f206bc5f081b718022fbc2bb89ff13f6006c6a580630ae632645e18cdf1b360a2c614806b183e113c0888bad027e00e41e2413f84e604fc08280fb083e033c3d5411195f201a40db8c01035e2f8400d806319be30a40358c1f1a962f0c2278bef0ae6067c1098c2519320a2c6d487250ede1fb46d9406b97de01a457c81af17c2006c0318573033e084c61281b71802337c6148c9905161a9461386090dae34e200dc01b00d215dc1e1401b80d22be40a181af17c206dc600845900d2304c2a88143088a0e243c387f30efa083c57c806b15f201a400d8bad182615440a1844507121e2c3eb87210f0e1fcc3be81af17c22fbc15f81d9019e04445b980c11b110446222821103360a2c3f18110803701a42bb801b0785083e0348af9035e083c5f0401b95f201a40a181af17c206dc600801b08b32f0c22c845f0562017c6148ce7033615b46748c2508671b5c44e420f8012016c6978db083b301a4609855115f2050c22283890f16))) (q (ReplayFast.packedGroup 6 0xec41d283b90002001c5ef8be3009201d45dc844d070a030c59580290572003c0088bdd17c6000405784d3174901d636a87ea800f178c1d883b90aee019c000800701da042c0618b3500520ae436a800f00222f1400080470da21e1c0618b350fb62814500878f0286326c2af84d3175e009406883730dbe108421480750152029c0cb810d052206e4228873f0931042e00083b901da1b441d8810b018613fc015806d001e004426987af112913fe00086d101da042c00086d1015e1f245d1410b8daa09cc01580c3015e2c62076c0010da21e2c66083b10772302c0618b2f0daa2efc226847909fe302a057c78b19821e1c64d8025084a11ec1ff8372800f178c1d283b1180e0ee400087ab00521b545e082b9001e00440578bff0fe20dac6038c15000e134c5d5400781a210940128047000e0dcc053877b0f020a9c650810b01da0a2c12882e0815f3054603800109a602bc5d544d3827a026407d80fd0136079c26983ef095a199c21c40af852202ba3d5c5e3074a000438ec0c31661178e00087ad0e3a178c5b48b7716ea2dc43dc83af00d22dbc29487ab0f1a2c5436a87c116ba1f0c68681ad1a8a2db434f8b7a8bc71c743d680010fce0eec3fe804913fe1ee436887870f1e030c64d81430bc6303459b80290daa0ae45e3800f002227e461781e7024202641e6813d1762009406883750dfe14c40548c31032e0a443528c0493f30f4c297837106ea107c0128d871761178e02489ff0da234343e187890fa61ee43f98af9035a27e41b588a9181e079c11d82330c0218740fc85791822142c2f14af9809227fc3688d0d0f86030c3dc88a9165d27fe5f28bdd0aa214a41c38d0d0f861f024fec4fd02cd27ee294857893f32ff4454c5290f811ff660b8bdf180e154c02381ad0a522ffc1b580c316621b5415c87c117821f143e187cd193617ec3fe819703f208cc11c81c903ce180460c83d30b62342436380251836359c5d547fd85361a7c60e47e7805e0ebc5f18c2b182a1ee43688d0d00da1f0c00787f3185a35643f347f1879a0f4c09081e718311c763d68471077600bc38e827316ba1f245b847ed9aca112c3f6471d8f5a11c41dd80010e3a2f945ef80490aa20e1c68687c30fe62f9c0618b2b03ce0fb4090471d8f5a11c41dd802f0f721c7460b806d00a62f1c3e4c44d11291c76017806d001e014c38e477d899e111a38ec001018622a43fe87f11662356460c85250c2215e43e387c90e3a3304202847b079a107c04d837f027a150c3be8baa8ffb2f043fe86d10a4a18446aa48a989fe00023fecb231ab22f223fbc5270af1050614881408fe7149430885788fe31b4422687ed8f16330423c47ad8002015c3d68b6905721fae0618b2a8f5b0e6402b80010f5a2ddc5b785530a520ae458a878d19361f142bc860b16f21f8e2b583908f5b015c1d180010f5a1f8c15c87e781862cd23f1c05700021f9c3f6836900ae0ae402387e3178e2ec43f58b368fc7154c29487e319361f142bc80c308061fa458c47e38e421f8a3f6c05706d21fb23f7c27b08711fb602b82b9008e1fbc2a98529018601b458c836b001a1c8408f877b19360a2c2fd87c51ac11f9e1cc805700020ae40618b2e8f5b0e6402b83a300021eb43f387ed05721fbe0618b368fdb01b401585290aa606b45d487210f57326c3e287c0815f034401284250f56011c3d287a319361bfc15385fb06ee042c28480af032d1fae012807107aa001a3f4cdaf0e411f9e60681ad17f9001e0688425000e1dec1b947e38f1a2c623f0c13d083e03fa3eec4cd07dd1f6e1e683d3013a079c616467397e62fac3398b2c8f1b008c3c647d78a620dda3e0c6150af11ef65f8844f17f51eee29686c70ca91ee62a9855f182d1ece25285068ef31de45f4467380461e342a886728f6301543b747af9646113459a47ad980630ac0d68be28f5713fc23d47a789f2056a3cbc4f10a0d1e4e0618b2c8f2315441c3478d87aa34223c2c6b30c721ac23c1c14516f51df62138c1a8ef32fcc0d68bd88edf084c3b6c56d033d07662b481d8821b013408645e38aae178a33dc04d0cf51dae02c8cbe8ed3014403646698d7a19a2369c6d319f11d9e6548cb2826f049409b414b824e052a0a7c127029d1b2635a86c88273049409c413b824a04ea09ac125026917f616885fc829b049c0a646d98d6e1b62398c7790e611d963dd87b88dbf1dbc36f46e18f661b823adc7b30f191c8e3d987228eb31f6c3c947158fb61c523a2c7ef0eb11cfe3f787448df31fdc37c472f8fee1e4238cc7fd0e31034e3fe80d28e4b1ff43ad471f8fae1fa238ec7e70f2d001e3f880068a271f0428944998f5e126238cc7ad09310ba63b582e88e0f1d9c17447038ed20ba237cc76505d1034e38c80d2800f1be400346e18e06001a36fc707000d1b6e0248d9c8dab014c15c44158d821052368c04f1a311b3e27886e08d9b1af467a46cb80be339a070c12f01c1190e36086428d231afc36d46758d7e1b7a0a3c12b028d165e361859688bf1af436844498d7a1b3a223c6bd0d99056e096815a87d71af436a414580be0512160c05f1ae90a6602d83ea852f0d5434840a38d7e028a10dc0631949037626c8c7e80d301240278b6880370bf417b82c4800301a460980dd00360004029804916e61cfc03641db8c0217d2037c50b0bc5) (q (ReplayFast.packedGroup 6 0x6c46198185030e07740eb824506120d5405e47db85ba08e23e4c2110469035606a827702011ee60fc8cc88f5f00dc13e878e8c5332241ba45598422362a1b2c50505330dac0b741e38a7605ee13b818682830f1c2cb4041848a0b1a00ecc6b00422c4456a8ad3003a00240a08c6900822d540198c33034e06c46238c5518b6159c14c8d9b17420d940f187ae808331540a08c690f72311c2ac80211622069c619803b18ba06ac62d8017018e31941b58629199a08ec0fc817b00422c4402083b30d46319c6368d510ef617ec0cb828b05c11ee60108b1105321ee20a0c0090016008458881af036a311c62a8c3300662d540108b1101822e8410880b8803b00740a08b548f7303045d0436183ba09c40c0414180422c4456a8ad3018e31940608ba1028231a40d781b7036a311c62d8c551866016c108819b033e0a941558515030e0614138821583ae0c220a0c02116222b545698c550532311c0d381ab1866316c29d8187030a07740eb8269061208541b08ccc803b31ac0108b1115aa2b4c0a08c33036a069c0d8801d18d2311c62a8c5b0532159c5d087b903c6366c0318c610db61e1c64d80c518ca1a9c3518c6718da35441d48c5c8f73008458881411866069c6238c55036a31a40d887b918b51ebe11d86290f5d1f0627e816e8f730a645d0802116221eb43d7c0c518c91eb631487e48283008458887af18b6050462381af0f591ebe0108b11036e1eb662a8c6903be0d9a0a0cad515a631540a081df030a176c28a851704d2366c662800f033a071c1558308828309c40a047ab805a06123c7c545030d1c7602a83f8888709141a882c686ef126c23443678a7606120f4c02d04e505060f481808043008462a40af8a8e061a010c0af17421c745aa844300420ed4633402186ce311c1d58c5d02822edc38e8b55004202bc5d087b118d60ddc63086db0f0e326c6c283b718d11c761b38c4700aa0ae2339c54703090dde1b38c4700aa1c741cf80af08862e821b3c36718ce05045db867318d20ec462e8025084a0edc1d28c6518c21b443c38c9b06ee0dcc291853507aa30cc5aa802d0f07077c0c2467386ce319c0a08bb70aa606b40d48c5b186633bc0168c6d084e19cc630827317ae1db6269844d0e031c043c5406b81a201c4010806a8ce7015c339406b80d6134a1b3c141176e0ebc1d183b5077231746308c6518d200943688787193634243c683cd16aa04840ef81a91865050e01681808283050c63081410746319a0a1c02b027e311c0a08c67075e31741dc8c69076a31940578ba1009215441c3878719361e345aa802b035a316c0d48c3303be09dc0c04141805605041398bd6828300ac09f8c470282318402b83a50ce631a20a0c02b027e311c2af84d30f163304226814109fa11e20a0c02b027e311c2af836709a61d6c3e5878f02860dac0578ba102da05bc0a0813d0c022d543b6828b05c2161c13d8c690fee31b23b6c045032e07f463586210887030c632436788e2041c1c0846b089a311c62d82c9052221c20a0c107005604fc623855f089a02bc5d0804515aa2b4c1b4801109a61e2c3c782890286050462d836b047205bc11d81f906ae06fc196813d032e056c11481f506120a2c27c8c8304ee093a057c051088601440368367188e005c016802b18662edc29a81a918d20ee41d28c6718c21094057837686cf014410883668e7f01441fc44438886317238fc21901711c7615c8b548ce706a461983f9805a01b21f9c3f3093e0fe210fc5c90c5d01be10f876c800f001c02a806f0ce6329c5b8467380de001c02a800100da005c017802900562dbc58a8b5707aa2dac3b78b790aae19cc5bb83b916ea10941b9877b1a1a0e0c269844b0f062d72339c5570c16178e29480470f19134e0268d72870b195c29041b98c6e354433b871f0f0101be0038055000206e41dc83a50ace0ec40cf81f90572030c3c9836900da2cc45978b35070a2c6400b85570db610943c3878919361f4c1b98377080201ba0dcc0010bc6001c02a81b909a60ebc33946ff8e961c0a339c049057219ca36fc60b17ed178e0dc80490002001c02a84d3075e0ae40618385165e2cdc2a883871a1a1f0c30589fa89ff091413f44d3800e06e41c083bb005e04fa24cc571033d06e60dc83a3000e000402a82b90e3911de0e2852088b3113c33b44518f8a15e20dcc00700aa06e422c44298cce19941bf4421886e0dfa1c2c0550ede0ae459c41b9800e01546534047991215e2003c047000e2daa023c007008e2f62086c5291aaa0e1a023c38507620ee408680010da21e3c0a1878b05121e1c64d855f0092001c0dc8bf117d62eec2268793008e050401482b9174e2fa40078011027a36ac07d80fd079a09ec20f8bf90a620dc21c2c007021a00043688bf31a1a1f0c2af838517e20ebc4548bea870b001c086800103721f245dd41b98daa1e4a086c00717b200040038bed074a015c1cc82b900ae2fcc5f58b2d0aa62fcc3c68c9b0f8a14a42bc860b0fc62fda053c16519b2051a023c55f008e034401286ff014e0432076c1e70c5501a61e98d08800f00042f183b9074a0ec40038b6916ea2dc45b780690abe03b45ae844d07121e2c66084790806161c455410b884a11da076c6d504e62c5400b802b07aa2d5c2128373015f1dec68686d080eb323c1b940078bc6) (ReplayFast.packedGroup 6 0xeac49f83a9158606dc0c3827714e5319e0508aad075624fc1d48c6698c331844ba4c65825a04ac6a44c0981423022630c03507ce3482617c30305e204ac098809b013e00cc0f74673845208d2050cc610ce6028450483b1158630bc02a81a914553186632899f018a24fa623c12f0262018c00a46738142311c4ba83fb06060bc433983fb094612d41f78c4712ea04ac0988c610052026a630c12b025a24fc6308d4914e531860508c6098cb02845048c8700a224fc02d8c648ce707bc25a812b094604c404f8099006a0fba050cc4712ea0fec05081df149d028601984b50256128c09880a10ce60fba623cc47018e24fa633c1b5158502fe10880be98cb069c5154c478186311c4cf4c61836228221d0c2c10ace12ac258806319be0e441d0846898bb33b40c382770879316e276814e98ab28ac0d78ac2817f04c4096805b017d311e0288c869867089405d499580c6338a4b4ccdf08d1253e4a789690182030c4994969921a03144b4494f9222253c0638994986304ac096816498071a9422f4a47825604b40b34a438ac2309251dc58d0ada0be417f8537184a115c34082c692bb046418184ab05f212c4096895d1476262406080c31246290c029805500ae301c4ea8223147e291c233844d117a02b442a4a3b80a2017402c8923018e290c4ea8a3f025612ac258812d02ce300c5238467089a204c2038a3a985f04bc098802f002930b6283816698572a346148a7700422f8456b4c29941629dc0f189c8984f141c095812d02d1309629b82ff0962163429086a30d3a190a611c65708bd2f9e17882ff11522f9c01b8282983f0bc417f856711522f9c0d08661006e307616d8282983719d460cc5610be9305e232811b058d303628f85d8936704bc095803701f90b2e2c6845682330464144c2f102560be4096836d02c904661448a4b025e04b416581190562283c6068be68fdf04bc09584a3096203f43f780fa85972f9c1658289149625744d98a0f181b06a40d789f1005a248a4d9c9b3147e15cc23884ab0962337c2348390936727542388a4b025612ac25883810aa2113426984670f0e326c4d9881307820df451dc089111526ce017802b14761c844d942cb8512292c4ae812d148e2f9c6068a3f0aa2300c491802f005a28ec4f881b30352301c51b8a0f148609ac3c68bff14b61dec4ea8d0d009a0b2a606ca4712ba305c6068922982f0e8c5234c0d87363032601c12b025a031c6018a42982b27c40d48a0e851304bc09882890029304e32f845e851325741448923190e03044c44c1183fa283a606c0c7148523260fe88c885130a2460683b9148d303e28d85d8981b28ec016802b13660bc418181ed12ba04ac25184b108e2109421d83b71486342c1ea883b010e22da144c03b005e00e44f88923136606c40d38a37141e337c16085670342296c4ea828b007e1a9c523844f1b520a243c58d97072e28fa605cc87133d30265568c07825604b4601c50502cd30061ec837493eb27d401d802f123927d6495802d13e92ffe1588d3e97fb00fc6d44bef834e248a5f3c12f02620052334c4d5065619a2380c44b0e0235925f1c0f905c12f8613c818297bf023409c45c18b6a17042904bdd8a7e14f421c4bd789ee1a3408b846897930cc426e8b55193a195c5e347758ebe1dd208ac113022a00525e3c5bf0b661482473c4e309ca239a5e2c4bf1785075604a8146839f075417181ce97870c6404381389783135c32f8b558662117a24ac4dd16a910b61868b5c879f12541e7842c977f0d645dcc68509ea19d25d8c5ef17612ede2788bb186b232f25d7c4cf19392eb6324826497570c9464e4ba982e609825d2c49d08d12e8e02d819a97431d141314b578a820612260c3190982192439887f916ad2dee21a874703992dd63aa820496e715040c14b718d0e19d23aac73b0ea92dbe0c681fe96db15142a083ea96bb06f40e84b578b4e13143644b558662327259cc5ef19c92cde330845e966b170c2db85209667133c19784f106aa327433a8cbd0b762c42595c32f16552cc625383f4965f1d7c39b4b2b899e1c0a591c56d03392c5602d8226962315a46794af9834e30e23cec7310f392b560f68541030d28160c6829e94031d4c3b047038b8e3272249c23f031a1c0c3a9820087bb124c1ee49ff847e10d20e9c25703a5130618984c1011a039c09d49fb879612da4fcc037030122a629d81828ffb022c056814f1a0a1c5439c47f7884a009466147d78a761eaa3d6c05918e91c7e1ad84f90ce9075e2788674804310ac3eb401d83ae00740108b1100de311c0d3871f186501be02d806e8e3f075c00e8021162206ac0d78c5b18d2315429d82190c3e1c7c0c382df04711c7e0eb801d0016002438f446d8a3a11b20ebc02116221eb462d81d70356311a3f8c54503051fae2a3803b03091f9e01981848fcb07e411c47ad80422c440eb8c470f5a06bc63447ad83ae311c0108b110f5a069c61947ad974231540108b11018203145aa8c6503be1eb20ebc1d718a9078e01b81e28fb70c24230c63b049d0d86230839083bb151c01d837e83af00742b6802116222b545698213033e0674007800903ba187c63481b7036a316c61982ab054a0d8418481d70c9716540e341dd803a084c2b6864b003a084c2b6819f001206740108b11003a2b5456987db18b6)))) (q (q (ReplayFast.packedGroup 6 0x40e2b38391125e112c6af894301f71b5c47f404b83fa249c01385670d3624dc17884ab05fe12c4083804b05160b4c14a8c990342252c497846700121a54226827d0502234a025c107004e07f434d8937095612c4091804b03fa03ec48e8107124e189434d8937025e0bc409582f909460bfc16386950d1a1a1c4a3828108be096c12e8103007224ac21188db11b21b9446b425d83fa1a6c49b84a3096210e41cb892f089a234a091c927126e041c17882f909460bfc258891502460b1c34a8947087a0a0c213825d10c5048e0838937095612c4025cc99125e119c438402783fa1a6c49b862505f2128c17f84b1123e009c48c8123122a012c49383b305860694148827d052627d421d842510dd012e48c891501a224dc48f804b0d3a252c2ae829b089e043c391836b0e821f940cb412383fa009c48c891f0d3624dc25582f905fe12c407d83b30d3a11a4166894b0536113c46e402783fa247c0918027076603ee01b827c804f07f434d8937025e04b434e81e3129624742ae87d5051603ec49587ef004e002408d84450d4606e44a340fb825e04ac01c82db01f51f5625584b1025a32d408e806108c9048e0fe869b126e189417884ab05f2128c17f84b1122a048c14983b3123a1a743518287128e10f4213825f11ae19d422f88db0dca2362149c03b04f9048e0fe89150d3624dc49587d50d460ecc13e80090d2a249c48f812f05f20bfc09682c51296048c149855d088a1ea23eac1fd0d3624dc48a8425004a247c3128537128e14c46a8877b0f0234543e4869d1296157431b87d50c9a1bec12f86c50b1225d448e47c983fa0bc417f83b30506078445443b980d631940fe87c9119a0ee44cf48cd924e233449d47c983fa24fc34d817104fa078401b803300121dbc4a786270f9225c44fa8911122a250c49d89370a521c843fb877b088a343436d8ca7125d25c64cd89ad018225c24d6c1b712c303044b0494f927e02fc4a7469b83fa0bc417f8c650d36150413e81e1006e060c14186a1127e02fc4d6493f927e24ec48f81ad124d26b6603869b04fa00cc0fe894e9337266c0db898e91ab07843128c1f0bad1a6e63281fd05e212ac17c82ff076626b448e8927119a24ec312869b0d4226bc371894b0502251c4a186d704b623524d6cc0703fa31941d984ab05f226b44cf8a670c4a1a6c4d78a7d0dc6240453b49ad980e07f463283b309560be40d883b90002189434d89af0dc6283450589018dae183448043b3935a247448f81a5124d04c60958131076526de51781a714151c1638287d4935f15b41098d8092eb07842e9493f927e25d24d6c9ad036206ac4f749ad942a069c4f9499f94de06d44f943b9836e0ee24baca6f035e285249fc1b70356289a466c1b3036e24721dcc93b0362281a1d9c1e7013107ae2a081eb030907f61dc893f00a607f4097812b0956128c09686d50232046c1d981670902141c4668145135924fe0fe897500560ee449f4975877225d2438c44d10e10ee61dc812b0956128c09683b7185925d60fe8975005a267c4d6c9ad14de281c0d28a26935b26b40d981ad13dd26b64f981a91429267e014802d005e12d4251899f135a27644db8a5f12c227045358c0707e226bc53349c1801200a408c87b114ee15340178a5f002e36143bd8d0d054e134c5318ce31932329c108828b088a263c0228da8935b0024014802d005e019c0d989d1135a27d429489c114061fdc222844d194e27da4e0c959096a128c603800107e226be1ea8886933f0bc417f827f138229bc503825910c125d60fe893f927e29bc52583b3140e069409f8a26927f07f44ba893f141e06b451b493f80aa24fa4bac1fd076625d40d981a9027e28524bac9f3035a04fc4f741fd83fa31944ba805313a925d6632893f85720462466c4ab09620e7c1da8464876700b413e41fd83fa00a40048c3106d604620fecc65076601b4028805500ae24fc521869d0956041c258846f05f20c0c1118989147e283c5298a5b03fa114c466493f982a292a1d9c54104fa0ecc0c245358ad217e21d9c1eb12b909f60f08b56814312c4251843b0956041c2338a23143a28644d7844d084a227a035c12d01422ab40358a8904fa28240138535076624fc1da83b7073e2ae45618a9d0aa206a40d98a2b14e625d44f384d30f0e326c6a689c500561fba4bacbff04e50ece13e8a09025604b40d88a731a92293a13ec27d005a24fc004803312ea0304605427d933e1ebc13e8ac301422ab41d98ab9073a2a741db893f0086267c4e2806b1512109434a87010039267e0508aad04fa2b0c1db893f073a2a740358a8907662ae429d82f105fe2b3c6bc877b1a1a365c569899f030e1a74141499f81422ab41d9806b0962128c21c89b284fb01ac0508aad094612c44cf893f076a09f421c89b301422ab44cf893f076a2ae40358a89073e2a742a88529025e04c44e280251a9a1dec68684d313ce014c00a427d81422ab44cf893f073e2a741da8ab900d62a242948cef14e609f44e287f7035a112c2268a2b15a605144f3427d825e04ac13e80fa933f15dc4cf8a9d188e31524cfc0670aee01ac1c08c09078101ae0508aad18c202845568393153a0eac49f804307522b0c2a883a7157204bc0988c671412323463489c518aa016c02f899f00d6279a634cc671412151c01d80a1155a) (q (ReplayFast.packedGroup 6 0x179c0b5419f80be067a49bcc970b5903c607880f5002924ce1aa82450b0e247c67286871232179c22b82c483470ca4696405b834632e402d8156925f0dec438492b81620052493c3c307ca0f02124c2490c851c16382802092470a0414180370309247e124865b19d505563428154923b091c00a49198cca1aaa48ac18d16f9244626d8146921b17bc31948ef90e20024017839107850f1e11288ef044d071e1e383c9038d240623b830886cf00cc1b348ef80b6068246ec5870c65236e124830891b302b40a748d78212052a46ac309038614823f7c3270fdd234e13982cc84d31f0c68686da842b0c9c1348214919b00d41bf4871878a0eec02b839090c701540cd47fd8e3e14d405147ef83de1f9613483088dc713e41ad86e28fab03e40a347c98be6148233dc5a70cf51ea6275814e8f4f0cb404b81f28f0700cc3c1476382121d0e275814c8e53122c07c87288e8313245e1472986f210fa391c5210d36066416246478c8e1efa0fac0e903ea06fc11c469b8d021a2c290467b81160742339c5e90bda1482248c3430ff90f3e24883ce8a67199c29943b989ae0ee2160c4e3058102862a680a080b301643b14129804a3532069c12901a5179618c855c85230cac148428d863a0a322acc05b0ab117862a28be08043009401043618ad60d82137c04d1a89035e13780d6817f150c05f45bd864a2eba2c4c4dd16a915762638bde8aab131c3948bde81ef03dc0a34533848a03e460e44b18d021a2c2e0445589e20d5433a4433899a102c2834421861a0d7a12dc4c704b50ee607c866708790ece2508146874317bc05142ff92de25b425b42f988aa0532160c47318ed0a463308448851b132409c42898802032a13ec5cf0d99097627e816c84b7022409c41fd86b217bc36e41eb8d0636620b5c35b09f2028c33a85eb1b31055e1ad87a682630a340ff41238a7a0b2a08cc15706b202ea081c58b0bc1035e06b846081f714a40238d78817f00e421040a18a4a1d0a035caef171e06bc5be40658b1a15ac2fa404b890a1ac2013c05b1a35005e0358017004e012c032804512b9019652581b513e1012e0fe8922804f0a2434e80270096296a013c1fd004e0114491811900be016405f8a4314a6262408c805905f2017c181822318222142025c9d5004e011408c81fd06060be4096804b0aca159c2b08c3300c9012e0138045023200241b38537030e07f425582f909460bfc258804b08d203ec0f18a4304f219d421e86430a4216f40ee82db05be040c52986d702460174050829b147e114c4704123823212ac2518065073a309a081c30305f2016c113819c81f714dc0138045023200240c381fd12460c0c17c82ff09620b1c05f805b033a089c2c685210cb6190a05fca0f035628da025c027008a04640048537030e1a9c17882ff0d420a0c24589b2808b00cc0f5402783fa248c0fe802713e206c451b804b008a0c0c17c8da1162a337a022c04b14a60b044ea85670a6e0bfc2588a5b07421a8c2aa86d7147e295c32184530c6e14cc022404b8ace3092022cd3b0b121482013ca0f17de27c200bc06b0772011400b81fd18ca0eca00bc027002e177402281e104fa0024312830305f2321c3394027808a07f434e83b30d2a09f401b87c8802f189425582f9002e163460d4017808a009c29b8a2f136e2b6c0d381ab04fa07841498a771852005c0c18a8d17c2094456b8c2b0c6e1c12022c027096a128c02280fb0096018c1cb839d188e0e8453b81b1141600cc1f888d48097011407d81fd0d36048c25a80bf094612ac25889a30096009a07dc5670ede084c02f8a3b0339012e0608978808b14dc2b3869b025e12ac17c82ff096204b4022827d03c200cc14980090306068446a82db1a162f9c1ce8695182d01162b380bf004e011434e804b00c63632025c69b03fa048c0814045808a283417c84ab0bba1b8c219404585f212ac2ee86e30c4a159c013869b096204b40d8804500c60e741c88c4708d22ffc53e890114cd011634d812f095612c40968465008a017c08d40458d3612c4255846505f217743718045152e2a944ef844f01f5011634d8027017e06c40fe812300961a8c0228131135226044d386d70c6e19ea098c043025604b4060812312fa012c4b687ed06d605aa091c12b03ce04c404f803507d20ef2022c567017e009c14581a10012011409189a9018204c44be41238a6e189401385670516067410981a1001209f434d84ab0962326402f8467017e0bc417c84a30d3a1a5422f8cbd0d26147c2e981e70207012c0d8898301822562025c961131d011605f84b509560a2c2b3819d0426068400480270d360be425184b10cda1b8c02289a3018204c44bc40458ace0a2c0d0805f19321b5c25584b108ce012c0228a97089e23fa025c4ab0962119c4f089df089623fa022c45311fd009e29b81fd05fe12c401380bf0ace2444025869d05821a8c4a589190c860114081828b193206744978a4303f2156c6a2852112861e242c486d70fa61792081c1fd00961a744a580270d46251c31b82f9095619d416089190d3612c423489370206018c521892f12861b5c33d404b804e159c0fe869b126e12d425582f9094612c4025891900be05146af81a112961b8c4a1828b0aaa040c2228465072e0e74623892b12661ea448a8031121a0fc41ea86d711dd) (ReplayFast.packedGroup 6 0x2c264528473115922de25f84bb097222da2aac3190aa92bee07e8a2295ef146460647ab8a821eaa572c515181d22e625e84bf097622e246ac32711a922ee25e84bf097222ea466c53f11991a3e1aa868f15c91f96399814c84e309c43f249ef95f62c2457b81a9036a27ba584cafb036e06b44f74af795ee06bc5ed4afb95f62c240d281b113dd2c2661e81a716192bee6028be503562bea57ecb05186a30e40db8afc960b2f8458481ad16092f860d781ab18912f7e48e8308940b0cf45024baf897a12ec25c88f095132ab46be876282970d0c093814a8cb3196454444e189aa13824f3c08d0b46279c2f2455d811a168c2ae4255825a09540ad4b738a7a1752597c1bd040107ee3f58b730bb60fca0a5cc710e4a10d40a581fb053928ae11f8b2e854b0c2415282228bfb11345c4425584aa0c2215dc3311455095615d825482230cd42fe40b780a20442005c00b001202da5d6c5450a411fc62e6865d0891111e3f88b73088d0a8619f82d3047e0a8212ac0db1a4d094e19f82a082770494129825502752446196891081ef135c196809301ed2c3e0a387af03d913a60d48b0e86830d0427448d9868a23625d0c7f116e611225c5c369005600440804b75881e00025b8c32515b70d2456d4a97847e2a5a5aec32515ad2d5e33686a8966319fc5984b558c8a1aa25a3c67f0d122cd2598c6890b8118f62b7863c965f06f418986f88f4f17243d34b17862e1b2227dc4fb096d095e3a486f904ae073258ac1bd0b61283639a87390df21d4c11e8a0d03fd2c461978c2296070cbc18445fd85a217f2552c08115492bfe2a085d0952f0c5454b8aac95f335f44a549d993b23272579c4610173004c00880b893b316ec4ec49ff867a27fa55cc315155a322c55c4aef8c82106c1274ae5849a0b12131c23f04c507c635881f10d65292e009800d0135099e322826689d313a4525427d865e09f256dc2dd06d92b5e26a8c12952f039c54b4ad38b8a111a383c2d115a5172e5d0870681cb13642e540d381ca034a37fc32508bd172e2e586cd8cba111a1c2c4d90d9a117c2dc85cb070916c61a185b08acb159429044e18cbe111a1a9c35309c1095612c82550dfe072a129c31304a515765ae89430ab92b4e19a842080f70c2410e807a84a71c9c39684350e960b9c12981ca959f19143554ac3837a08123bac033041314ec0c34207849a196420a401b8412006a101c20705ca080a256ca53095a340a2fec7750bf92ae60738bac8eeb1dd41af46638cc61aca556c3150986039c09b4763867e1d8a552c1bb03e502be01d80ae89d71cac3a282608543042427582a1165e053254ec22f19612a5e6458264951b0034008806c9513198c29049af89920c744d7828c8cab07cc0f7865180661e3a286c6550a1a194253ec30d03991f262f887c894ef0c340e84a73865628641f54a6f9a0e288a535c283006e0a023f3c13d0fcd299e00780090139298e27683470299297e1a38c5a94b70b7c1b64a5792921b1c4a04a5386f232b2527cb2f0539009e11380270449288e13f8a230309174e2a085d2949719bc36c4a43848a199432d8722947f1b0c6bd49ad863e32c246dc6c111b5068611382230ada0682325c32b166d01ee03d864a87670ae4014800f013103061d989ad018203145a34a2b89ba28ac24a4a3b89b21b342dc89d881eb136c19480f4946f0da415c8146945f106c25b41a38cce068a504c66709ae28223f3ca230fce09fa515c0a30b1a2762513c35516e1288e13f85450505287617488d88b6302b42d84a0981f228222d8c5b111b10ba639d82e894330a042a08922838f071c1844a1586da0d340b34a0f92860742506c18b0589282e0de81ca941311fc6394a078d0e0b1a501c5870d6526260d381fe89c313dc08b815a840b0d0c638874f029e0814270898893ef250c0e541318e6a1ce437c8753026127d60d98c38935f1cc44d749f3869e0db24f8c75503fd27be57f8af303662c0a21dc4af094210ea4f3c72d0e96073a314c3d90c512786393834518e2236217cc41109d60be24eac9d517e62be458449d593aa06bc0da8bd88f8f1f3c3e349df80a2015411149d98e3e2c4405149d595ea06a457e49d1869608ac1b645f78ada17da4e2c97502cd2706007819a826b022409a49b7863a096a4d9c57b0d61092620c867f0cb609224d7c7f90d9126b65778b17018e2e2a4d4c925147206dc52643b395de2b940618b06842b0c9c10a81df04ee0eca4d3c96d0a41267e69f82729337187c051498f848a1a1c16249898bba32f24c1cb231b3e1b72029c05300a2056a4c0c227044615b402a81a092f31a1c38f473d86ae1cf23eac4d70fa919c6004819a8437367c10d819b00be11aa0bec24502fa19c4360897892fb1d2c39c45b18bbe2dd22d7c5c70521142e2d8850b0b5d25e6122867106a21b0c39149758cc216224b8c5c901d10c3e2e3849480b70d6c27c8b2300b61b8a077c5c50d9903ae187825a800703bc00180ea92df126c598496d8d86070c184417d864e05f4332828091b313b446c4911812e244230dc61b03dd258663c87388e1b032c386874c92b308f421a492b8686053a151c1ff05ce0a8a0eac0b3125503d607a81d4929f1b540ad494b815a0d0c3d44947885a250e3a5872c927f10242e4862a843f102410f493b989206a461a416b8146))) (q (ReplayFast.packedGroup 6 0xac60db83b50d2e2532137ca7b036e0ed44a4419781aa065c352826f0d3e2b7a137c19701aa09bc63c8acb0aa22a4c35284a10d7a1afc25785050562273c220842b114e229437388a085630ed44a686a5185a05ec13b89f90a82072400e860f003a2a4c36385790f8a1f3464d850b1b061f844bf426f8d3e065a0fccc2d0aa235520cbc0d518f20e0455b8ac10aa21a6455f84af094210e45428ab70a52065c4df802119361f142bc860f1576174c52441978782040e0168277151a040206acc790702065c300846f02062adc06a83c0820711bc0cb86010ab631e435283b5020607e449e89490a5215e43e287c319363434010826f122e246c0bd8c49083e166a0fcc19708de040c2ad8c7903f205ec13b85230a820ac43dc87c50f86326c6868d8304de107c62480ff13d2006409e8954856305ec2a0852304ee007c56282b113ca09bc3c38c9b1b060dd420f83d901fe04f44b942b1891631220fcc19708de040c3528c7903f22b244e185310c6e008421587811a2a19343638c8883f31a942ad85290f721f143e18c9b1a1a09bc0d786d7004227b45198a590d960ac402f856d0ba614540cd8ad903f22b4236bc1af135626c44da86cb0562017c2b685d30a2a066c4e589c703f31e0c10886db00322542081c3b50d4a18042ad8c79150e24b461685790f8634343e8826f13ba06bc50d8a3d0d960ac402f856d0ba6066c5478a8b03f21b5c08147b98c0215e22cdc5150a821b2c2cd8c7d1291166e29486370af21f1464d8d1d188e0dc4326859b12811e263e280a085ff2aec3c182fe88df065c300855b18f20e04474846f156e14a42bc87c31a1a09bc4f181e9078111be47481970f72180463c8a4d0c422b1c63c8a710ab61b5c23783b5127a26a40d58789145111be538866d070212a417d86bf060212bc4f2846f058e114c14a88e08f1331e42e98ac50a5e007c48387870f12326c3e9837502060f640fc8c1f12e5241e36d8ccf13391ee647481970c02156c63c8529120e1ee42bc87c50f86326c68687d104de276c1da89291352007c0d785d30c42342450b8a7514f20f64081896303f2307a3dcc6010ab631e40db85790f8634343e8826f076a26a448d88f70c42251436d81030f72244a483c907036e0ed44d4862118e9241e36b8a790c420ed44d448e998f22a1c5428a61036e0ed449648e3835a29242fb8a2481ab00b454285290ab612842578cef08722afc2bc87c50f86326c686802104de26fc06a89e2832f31fc63c86bd0d7e065c55b8ac7190e2b1452685f714520ed449e8b0518d61a9456486c7121612342428909120e1bbc33788e905ba238a635cc6b14512c161da893d160a1b1c56486a518d52c1635e86bf116a1bac2468896832f31fc0cb8abd151e2c1456685d314a92c16294855b0c1e15e43e28c9b076a251400f801906ea25ec52a83cd03be103c11d8163013d04364d08a8b009204322fbc6c30d7e084c2fb41978ab61b0c35f80bd0fb217d40fc856d032e1f0c5828a1b0a5215e4634c60f145a174c5094b058ab617ec2bc860f035e23dc58283b514912c162e983b5157523de63b89408bf714a42928c68832f31e40cb85290a4a30b45428a1b15161a941da85d31609065e686826f0bf6156c646804f035a06bc0cb8c1b0cde23dc01683b504e6278a47bc4b309421af435f8939125a249449485d30f061a944a083f7121e295c1ec88f6991b289450d83b51242284c2e98783145a256c3078047003131fe63f8609191905ee01b817a991b1afc36b88b2991729d40db894098ff31e463f4c89958a321e2e98a4c98ff1b5c35f8a4d0ba62b1430288b298fb06bc5194c798a761b0c360857f0a410bfe1ec82fe92ff2a4c00e83d912fd31de2e9892498eb1b5c4a243ef896612841f8804507dd31ce2b28a4c98db12cc2508293183a0fd2635c1ab14e116b62c586030b5931a654585d31479319e0d689288acb14ec2b24c618c4217d262dc1ab145101a600f806897ff1b0c3608bfe8c8f1f3432385a88b37166c3df4c558c162952624c03701a9311e2948d82987b297431b8a588acb1b0c3608564987300cc0ef8d288ba7189c2e940198032149460045d38d861af42e94c378d861af430086031282174e0f085d2986b28840278a9498671b0c36085470a4114b6296842307a60dc2618c5510aa6287a616c5290a4e2a42615c40703b930a616f8a9c984f09dc2ed414b86720c2c11f835f02961dc2612c5c90c612cde19584cf166d308e1a78674983f00cc0ef81850a2a067a328c2790ca130760ef87ea9837157c68b4c17834a2c0221fc0e3087d305626587b30871304e4468843011a2052608c3250891303e2688146981b0c94077498f86b21b7209bc315026d24ce16d898e826b131c09a48d785b624ca394c6670e511fc619787f08a670cfc46b4361865214ca181c06106c10bc618180170b320bc40f94493867a124a605c31902712c1e58381a7186d30262a1837e980f017c2ba4c0580be34ca495c0ad12550266007800901312ffe2b98520919b0fb44664bef828a11925f3c1b5034e310a134c26901410276009800d01392f9626e83ea97c3122c1e1437b877e0dec290427193aa09c4526892517b706bc50947d586521f52472c4bb09722392465c4bb0972232a586c5410bb114e629c853b050121fe43e847310fd) (q (ReplayFast.packedGroup 6 0x4844b540718092006455781c9025201bc55585290d860c1417984a905f61afc040802307b204140f9877f08761c3c51081af035a24d4534802d0e7e265c038808f026609cc0ad8d4883f314a436186bf0a8a29140cb8783155e25ac1ec81050efe1f3c1b381c90b5a2ac421d8a21035e06b40fc43678a8a06142f0802d14d209a60db893483f324d46778a6880df006402483ef00de04360cb8a4480df14ec024812900320e0436186c1155e01bc55885570b1614842b18567156a30d4086896b06ce04860ef8a44821b14bc082877b1a1a1bec6b2863715521a84559406f80920064037861f148901be36185610d7e17d2024c6c30d7e09a402485610b0e17d2024c12902420f4c1ea8049158a01144b94049809204a409083d500de01144af406f84d20124094812107aa01bc2a883d30a121804086404984d204a409083d307aa1424300801907de065c56289770f0630e42a289a103f20122284c01907de1afc2378ac512ee14243ec8782824309a4094801907de04842858a4d08de2b142fb8a290a5e1afc3ec86d10f061e1c4b98c9b0209142e00c812107de1854475450980de1416361830505f61afc2fa80bd0ada088a090c269025200641f7860102421414022819712e614244a8806f80de284c0d7873f12491416090860104d204a400c83ef0d861afc31a843b0a0a14242858c3912b606bc39f890e8a17261c4a881af0216244a284c5290aa2355402445058d7a2b144b987830a8a2b2436388ec8243180400c838101861414090899c8a0b1424094443b842615b42ff4269825209a421d86010a0a2b34022897b0b0e2b1c284c5510bc5141621d860104d2006409483ef0d861b0429783d30a12251400f837519361f142828ac70aa21fca284c12907a614bc2cc843b04d200641f784b3095212842578509158e18bc39f89a300921e1c64d8105021625ea284c6010d861b04282c53b056110ee134843b158e295429d878312f6141406389448a0b14ec3c1897b096612a425084af0e7e030c4d1443b825209a400c83ef08de2b341e9861111d509a600c812907de31e421d826908de2b1430588eb00320fbc094838118f210ec134846f077e0f544bb810b14a111be36186bd15fd10ee63c843b0252011400c83ef032e11bc269c3d512bd11be094801907de065c526852907020efc2698375193611ba269c197008a008c4af446f8aae1e1c1c3803d07f110ee00c8c790c5509a61e9860711d504a600c83ef0d861af40948a870a7609a454585870ba109a60948a8700322a0c36186bf04d218043038c19151d0fde36186c105ff1584290426982522a1c29d801915060fbc36186c105620f5c13442b191d615f42904269947a1e0c4b2412980322a0c1f785510252264c024875b0f9628f40cb87f3151507a60d78a1a832f1b0c35e854103c21762094c57700320e04090c73f077d012602487908217077c090410580463002012c3d307aa271c0228952803300642388c79070200941e040d584f210ec3354025803231e401680250a8a1ebc6778185020a042c29480d5137206b44d889b50ba61ec40ef89c71396254c05080230c51042e63c8019005a00943d78cef020a29840d6813f1435035663c8019005a00943d78cef020a1544294872119361f142bc80d50c1e09a451c40d598f2006401680250f5e15143c78251020a14a42a8872119361f142bc86010ef634342698425030a12cc25080050fd213f406a8a5d0ba6077c1fb840e81ab06b406a8c68820b2a1c4e1842504e62794226876d0a121fda002c44b000a1c02012c01908e231e425084af087200945438ac9020a07a44f24105884611c41c084a9095e041c2268467113d009600c8471095e128421c802d0aa230b40128a91020a134c13989ec820b1e1c3ad8c9b0f9604a44e6810314f606b45198a590ba61ec456880a115b100962a8801908e212bc2508439070212a438e8105004a041c22684d308ce1e2c660819702161af435f8a3d084624143ef8902821730b42a8801909a61d6c3e585790f1633042268471095e128421c85d30206183c545810b138d065e00c855109a61d6c3e584af070212a4238810708ce1b0417d86bf06020b0c3498569032e06b453c8a39014209a62e98a74832f286c211876c804b041438e8019185a11c425784a1087200b4012827313a606b44ed40258aa200b400c86c30d7e065c0f48025020626ac3908c9b0f8a15e40508601190a27aa0cbc27313b9041600c847118f21aa206ac145004a275c30187b113d500964eb85d313d1006606a8197056200645368ac1036e06b449c8a25149215c42e987b1020a2aec55e8269133100661da80250562149c2a8819718f226a42e98c8b0d8e183c2bc87c50f861f3464d8d1d1a1a0064494892d035a00844908917006e0bfc2d4850b0a220724327825103010bfe1e683d9121e077c2ac8a6712261dbc36d8944803300941588527032e06dc0d78a61142e007c00c837512c60f340ef855914ce26443b786db14f10ac60128c790d7a29342e98ac50d8e226a137c6210bed009606a8c79004a2adc5648697159500962fd819705621f1464d826f150a2afc2a287af137e00941ba8a49096612a425084af0ba60bfa158c551032e0ac453685790c0218244718abc8563065c137c26f032e0354158869714fd) (ReplayFast.packedGroup 6 0x2a02085c0191481040e31a8504816b006402383fb07de01c60cb8a408043011c1fd83ef004202d40388941032e2492038c057024207e403881028093011c1fd83ef02150096024802480e304840fb83a303f21b0c566856b0a52011c35f878d19361f140ed80570af2154c0388a2c83f3011c1fd83ef0d861b042a081970a4215ac52a41f78d861b045458a8f0a8206e62b585208243011c1fd83ef02420616545817f832e28f2090c54d008e182c29485790f8a326c3c6805707f60fbc0818045032e257a081c2b912ed02d6010804707f60fbc039cac5032e2932010c073004101c65ff8545193215cc1c880b5095212bc6a5896880df28cc25086bd095e10e40378a24804301c402386c30d8224f44a2892d0a4a18442b583d30a4215144a48103121e04843f987c50f86326c6c8852d00420dc449c89170c8e14440bf8921124a077c2ed827718cd05fe2b58c9900c60a2c1c8844508b619dc4a64121927a154c2a78921129a018c3b78cdf1351040e30885250f1a326c3e285790aa62484031876f124901c60238073127a24b42a6892500e2243c047c78d19361f143f94071808e24b41e985dd07f60fbc18282fb0f0630e428a8545122625240388939090a0e44031892104522322039c02d00e501c60c2852c80df108c36388f0808f0064037804700e2040c0478a9a820715941db893080e3011c037807100321b0c360810315022a6c297853b0242078c06a89bb154600843bd85210253152c2b0856315422a9c2c586370df5048600c8a6502421b04361853b0a4104862b381ab143d040e023806f0aca2a1c0818a71035628a4090856517fe151456480630ae635e421181f6820701bc0388565008e040c563858b150e14bc06a8ac907362adc6bc84230efe1e043e78d150c0a1b1c2d485ab0a1a0f640e482510bb625ca090c39b156d040e023856500de04a4526404780de0064023810315022a3c0948a3c8207011c037812100e2183c2bb8019020606e45508a65035a05fa0dcc39f128a04a44d4410382060e7c4a281291249040e0388525003224c40818c9b0f8a15e42a78c3104d62a9a090c04700de00640908aa1035e05fe520826f143d0486023806f00e2048406a817f15b2183c0dc81af146106e664c82b315ba153c07d839b157905fe09483808243011c0378121025206dc53c41298d861afc2b58c608243019c090404780de15dc0dc817f135201bc038804702fe180c2a681b902521e2464d81b700e21494179830114c2007c0828d0903f2258a094c0710a4a114449680710a4a166464d8d1d020a243c0ef87830bb6151409482511292108c52b850c82ff011c0dc854d00e2180c29283670f8a326c1da80d502fe11044968949020a0084487842b122d110606a8c9b00e214940d78a1b14660414010895b136210ae0ef8c2681ab1b0435e85450f5e03521dac925070305fc5ed436780e214942bc40478372153403886030a4a00645408a4112620d9c023810512ce077c32885db154609dc01089ba86cf06dc53241f9879a077c04f87e70bb506e6038852500320e7c5408a41076a2a6405087c519363474082872112ce26ec0ef87af0bb62a8c12884230f75061664d878882ff12a425785731932018c6a582b307220e6c2344129873624e2090c5771351040e00c8a81094212bc6778aa3004226ec08183b5087101c600c8071153e174c520410d98322a82038c56500e23222047c39f127901c636186c10d7e01c42b585210bea15043108a5080e301c42e98a8b159a15342e9839f1282007c36186c1191606bc516857319321b2c5d6828b056627a4568801d07362aec22781b880e301c45ff854114a101c650981af073e23da037c3ef00de0434557406f80de2a0c00c8a950aca2aac2948071156202843e28c9b020a023a038c07114d2006454a8565030a2aaa038c019152a1594555807115662a0c0908a211932018c1598ab502522ac43b78a448253153c31b85290b1602843df87c48243006454a8071156601bc541812102fe159455581af00e624d2090c5651556154c29486c309661b0418384a9094218f40bd8521156a26f42b58637004231bc558407180322a542b28aab0d821af42a287af17fe01c406ac6a501a901c651081ad14d101be00c8a950aca2aac1f7806f12d604a4557807106ce2aca038ca8307b2048453486c700e106160db81ad148a24d43d88a2080e301c40db83a3126904a636186bd16190486541852907b2041464d87c50d8e01c434f8ab50a9e35ba038c6451506128435e84af155210e421188f080df006454a856515562a0c02280330bb62abc0c282510a8a2acc0378277137a183c024406f80322a542b28aab07de0e02024c52900421c1464d850f08a1006600c83ef025201240378aab0a5207e4559810d00e204844b580330bb606141c08277137a00843bd8c9b1a1a1f1452285510d7e30e44cb86db15621ee43ec438194d206dc49a810b1489048600c83ef025201240378aab03f204340388aaf0a52154436186bf020a326c3e2812113f209dc53481ad14422914050843b15610486294810519361f141ec8ab309421af425789bd088210ac46188f10b4215e2038c1c902520064024806f155614a455780711562162c301812112d60f6449b81048243012400c812080e3012400c8071011f))))) (q (q (q (ReplayFast.packedGroup 6 0x1be3448464800b094420f81b7035a245c4988921000a15c44a6406980320eac0168019015e015413c802118660ea40348ce1145101a60d5893c805b0064057805504f2013c01683a914e1013e1d58018805b0064057805504f2151c494804f14ca2ffc016404f80aa006405782791252019c2a386c30d82010c0278a7f1b2e1c043ad841f0f9607740d783e5142e322c22b80a114f1013e02a8019015e09e40278c3280cf008400c80af00aa09e453683ab075224e40db8ab680ab00643f5802100aa151c0bd84a1095e10f461581dd12220f9c1f2830505e60a640f940558042006461983ab07520154538893d00ce316a02ac01907520eac0108c3300aa24a40d6892100cf15c43574055803230cc01083a9036e1abc027c571005b06bc50b402180320e9c016801d00422aaa016c3ad00310086010801d14d200641d78268804b0a4c5224021803a00640578279005a2acc0128c33004215c455a85270c6e1b0c360854708ae2ac42a582510c1215e43e28d1d0ca6012620f804783ba31b4522402d874e0062012c019186600842b3801d074e2aaa010c01d003200841d38a44804300643538025074e0082012c019015e0c1c17d87eb042a00741b28aaa8043006400e8a21075e06bc49a401d803200841d7802d003a00646198025008e15c40244047808e0064057802d0aee009466a4049809e0a4c024404f945a06b453a4025808e008400c8547094212bc6778024808f00b400c854700420e641d783fb03ba31b461980470ae21b0c3608457095212bc2328c550fd615dc10f8054808f0fec00c81dd18da151c01083af005a15dc3f5804718aa087c5098a49035a28e447c8cef02f6296421389b4808f0fec00c81dd18da00841d78a490032151c619856907f60774636802d008e019c4da817b0091011e00c802107320ebc619856907f60774636802d0aee02bc128804f008d019e00c8021075e0fec0ee8c6d005a15dc2138a59009f33bc3584049947206b4509404794b2149c5208a1314ba013c01dc6371aca347c329402d8042007400c83b1158a0a4c5264021803a0064010829312820064149801d183a031c4bb4021803a24945288045018e257a00ec02d003a24940108599005a00ec1fd873f0205008600c87eb0b320c14179802d03e600ec1fd84a905f60084317873f044e233c4c680ad129e22fa01dc019005a00741d88924805b00741fd80191866151c36186c1183a31b401683b10ac2243c4a283d70c0e0ac2016c02d003202bc60e83fb18da077400e80470076199c35940478b321af41d78431121e24f41eb861114ae23d2016c019015e30741fd8c6d03ba1f543f58231005a121c0b7402d87f600642cc8c33005a15a4315402d80320fec63681dd00763354057401d8b320fec00c8c33015e151c36184b3060e12a42508067003a00b40238c6d0afa07741e1803b0c7a3352023c019186615ec1fd8634805b007403383fb003230cc016804718e601241e184a9095e158c23280559492290452e844b11f901263038a4d0ac22952023c01d00320fec63681dd007600b461985470afe019c1e18bff18d500b62bb801d00ce0fec00c80af0a8e0f0c5ff8047183a00b2023c4a90032151c25086c309660c1c03383fb0aee00741e1863d0b3202bc1fa81dd19aa00ee00c8547007612842578c5c804b05ec21e401d80ce0fec00c83ad072a009400c801d186615b41d680af005b019c182830705f609c44d4401d80320e541d6806707f60074012cc6d17c20772010c6110c0e2b1a00ec019075a16643f5830505e607cc1ca80671866152c057830705f6290452a8a4d0086162c2928387135209c43c386510ae230f43df4019808e0fec01080670032159400e857300c60e4424283c4803b008400c8565003a2f6c526401d803a00642b28021008e0fec1f780c5018e267461c8972803b00840f48047003a00841fd83ef07a601a464d87c5035e06dc50b80d50fe6153c51a869f00dd007600c856500420124562801d035e28b200ec0490032007456680630ede00b200ec02d00922a2c02380190aca2b14305854d004201545168bff0a8a2b4407d8abb00c632642b98995003a0f544bb803303be06041c8825108ba116c22182770049015602480190aca2b140d780208093007402383fb07de01140cb84d3008e0fec1f7817e803b011c1fd83ef030a00642b2804707f60fbc0398021003e019c00c8565008e0fec1e285291a12326c3e280190042011c1fd83ef005a06dc0d7819714ea28b434f80630ede0074566854f0c1615e2016c0190aca00845268a51035e15045ff8a128033011c1fd83ef003200b40388a9e805b0064540802d1536011c01086c30d7e01a464d81af0f8a290450f843b01422a82016c02100322a0400f80470a7600b454f852f07a60dd43bf87cf0092072402a83f7154101563038dac809300645408047005a2a7c1e98021003e14bc1ba877b0a761b0c36088a90a42159c0948a1f154606ac13c8a64805b011c1fd83ef0b0e11ba010c0190042159452080210032159449887d703922a0429d804707f60fbc36186bf032e1e0c54f89670a5e0f4c082877f0f9e00b43008607021900b636186c11b5a0bfc5504021803200844988a9b005a01244b3806d003202d454f80551862023a024c0490215023e0238019011e) (q (ReplayFast.packedGroup 6 0x181e20686068c530224065411b8dfa046a08fc6350b3212c408f45f5846217d2308c48d140516ae19085aa8c1f08c44f9460b881a028227ac1bd09e9182626684070c0f12343cb46058b92025c4b743dd877615bc43840cb815a032c388871318e21cbc1ee892a8ab70de4245855a895308b42544603812e25c22fdc23f1409174611585d08bef08c40fc45f58b9234022f0c2b1180a0aca2edc4dd0219174e2cc852e823f2b3c36440db891210ca02fc0db00be047a2e8c2df135916b614c85870c6a1e143198569166903ce0798a528b5708c456d447f8ade11fa2aec5bf182111fe1c8846300ba055a1f5c6ab0b020fac29042078cb21aac2c082070a410d9632582910656198424e849b0b7e16cc1d781eb05ea190c1b2869085db138423f82ed0b7e16cc1e7c6890cfe1482182c0191b010c060568304822b13dc08a815a812b0cc41808385179216341e740918122025400a453f8bd60c020fac4f903e90c160de855c80730cc426e8305020a00e405f837f0a7e143a2d4c6570ce516861ac83b68b37133c28345118a22141a147c28f0df110ae266842a8b1f021c2d189e70bca2d2c396836b0e2a2d340d880cc8acb06fc11686548abb0cf45b7455b8b0e10241e24559811606f438684f483eb0d3c19284d903e9155e16f8b5d01fd116631b84588a9714f42c785208a8f365422f4545857605b229dc6a317f114c627783908a5f02344a385e48a5b13bc24184328a4f1234219452599322fba20ac32507090af6319858d0c690ade15e82b706110b1e340824d058d0bb626a865f09c216fc2d9845f0d520bb42bd84150a41148e2c286628a2313cc0b2450f86622f92286c00d0012047a068c0d1052a043a282c6ef09b71b9c44144cb85b614121aac4db06a91106096873c87c7132c220411389ee044a17dc32113a10ace1a482b285e7132c17d40fb85b603ea03cc3e300f109ae179826a82770c6409d4131867a04c2152c35105490a8e19e82a28a170d443914509865a2c3a282c35114850446185811089eb0c6c33d417d85b605f2269c32f13b10fae126864283eb0fac67b40dd866203742e7809712221ebc0fa44c3932a0b22254c1bf0f4d128635e8b02893f0d641844491862605cc16b81cb05ca1552243c4e7092111f618a825a88df0f94056896088bb2e94283445b95f21d0222ac69f0d2e0a120a3c411028d114639385e488871364569444189de11f4283443b8d3e1c7a082c4dd02090a6e5be8b9305362d82129c66f04a510c620688dc885f132c24485068857101c283442781ce10860b98b18880b1624002816487fb13c45d843f78b660fdc65e849b094e3274177859687ef0bac17b8c9d07e7127c2cb43f185a22a5a1f7c40311310b2e44c83fd110d088e11382cb0445003e007800901350fae1c086748227106c089846884af095c58b43e589ce24aa1ecc087141e2f121ebc473082214043cc842e87a713c461143cf89ba12542c4839b16e50ede27884cf0cea0e0465e41478986039c0a343b58eaa080a1d7c45f093607ac33a43ad880a1e543c843a780ee00c43d643a38fd61eac1f9439b865e2c443f88c9d072b16ec29043818ad233ec64e43718d0e11520dcc58d03710d9e24685870d510d962f58bc686ab0df404a83f0860f139c3f28500860b00d4466837f0a860faa03cc58f00f20f2a180c4f50d0a1a4217fc499058e066a021c0430fd90bee209847d08710b0e0b981ce856b003469e42b186920ac2159c2d919a508561a7821485630b6402042ab8ef224ec0d289f48533161c3584293824e1adc1a38a1c850725641844279869e1b72135c30504d509de583800084e30f3c38c426f82e62cb2135c00303dd09a618c855c843f000c18282f3045607ba10ac32506d9053e4b0814e808f08ac02341f9863e296a0fbc245144507a61ad8bb883b731c43b141ad8e661402080cad70201065e2e28494830b0cbc2e3844883030cbc381417f82e62fa20a3caad0f3a10ba094c773084101ee127807a82431354086c5c71755042e1a78bb8820b0cc40a340d5863e0352081c4d90c9503ee1228355140d035612282d9050502d612282d906920b0a050c5870c69023e31080a280e719b4235407186aa24ca034c22b1901019e277846480ab133c3cb404f8cd61aca010c021189901262778466808f0d2c688403b82de00b618f8c28804b15a430e8d808043314c2298bce803b0aac15a40198a2a146c2ea4005899e1bfa001c019003a00140248005003a008455480191866000c55585650ac6159c0124003800a00740108aa9003230cc0018ab10ad615b42b48025952a30d43808ab4800700740028a45003a001401287af137a006405782510fd6072460e829312d62abc292860301421f143e6871b1b5a02240014025800a00740108aa9003230cc05782511566149c0168ab1007602840128aae807700740028019186602bc1288ab30a4e00ec53487c51a3a194c31b8ab50ae206b4510403b804200740028019015e151c25084af04f205ec21e8046805b15ac2b68569152a30d401d8ab4800b00640168393000900b602780690aee0064057805504f20a4c4d44005809e01a40168067003202bc02a82790f5e30cc3f581c90a8e1b0c18286c105e600140ee83cd07ce07cc64581b7035a14944908457128a30dc05087c71b59) (ReplayFast.packedGroup 6 0x21b41688860861f1bbc37a829f83d222d20c4c54502dd044e12486650a4100ce0c480370066041200bc01702260bc2029ca0902cd004e5d180128057014c0154277805e0dfa009c3531382004a0bdc911012e05ea049c1bf13be06fc3888092833b067459185670c59086e13583210fde0db20f9c56b0e7907b65b58b8f03522df2099c3490c6d04be173829e822b005c4ae81138b3230ba032c49b1ac500ae1b483f90509004e1a9867102290036099832109fa042c0158013037e1744115834b05f62b6c0b3812d09ee1c14006869f00ca0f7c023864f02b617b436540658ed611a2006c321037e08ac56d85d1069604b438284f7001a01943b584690bea2d1c03486dd03dd019627b834b008e14940ad400d864206fc2e8834b025a1c1427b822b021607b43b5846908ce1a241e387d900ca0c3c0f7800d030d004e242802b02660c8427e81f3142a004c3f881f302660c8416f812f022604342e38185093a126c32a86570d4611940e185210ad618b2089c1330642004c09781f315b6086c16f827d09fa0b2c20781130d46117c24e849b06ee11941d2876b01821dd413b4113802604cc190812f0d52195c08580bd09fa07cc56d821b05be1fc4015816702660c84096834d022611844b68521071615d2097c67f0729004e0f9802b02660c8427e8013142901be05688d080271c6c09981f3005613f416f812f02ce104c2c3832115b6042c09684f7069a004c03783cf07e5004e009800d01720452097c71b03e604cc2fa858705be0c8456d802b021613f4370839f09be04b427b834d083209ac31683f30bfe164c09744198b6e170c5a38b3508321aa4360863b096e0c240e083ca87e709ac31685ff0a3e145c18743cf8b6e2d1c32c86a8876b267c69f86d0872b1a2434c839484130eec10483c283e707cc01589fc871b0e3458581a718750e360d88c16841300bc60441b3800208240d981a51885082662b81a9187507ce099823102160c841a6870d03e602f4104857f071a19fc34a8395872a11221c6c57f073612745eb812d0d5a044c330865708c21b32104c7f10d621e1434483cf072a0e6c0e183f283e704cc118871283db08ac1a9864e81ef08ac0df832115aa01a2049c3f903d901ae0c683b4805704cc0358b5d04fa162426e8039092a1b6c32b839b0b761214357838b078200ac235406b82661c6c0ae82310b5612142c3806b005a03dc3b58093168e1aa423583770a120e3468d4093869606fc190806903de024c3888d1b00ba082207bc34b037e08c419081a107be00244ef838d0786082430d406b82661c6c242823102ba042c190806b05be17dc2d6829905ee0fec5a381f301021c8c237848e80d704cc38d8587090a08c4190806b06da0a6435982f7168e1952035c1330e36057405d8587090a08c42d5810b04360e7c26b80f700d6104c2c3848504e601b402b846b168e1a6421c8634875712f425d888e873f121410d80bb0b0e1114370806b17161cf41cf83ab0e461ccc5ac8b8f17122e1c5c68b7d0e4235a460d473d8c660af42ff406b80d61c8c399c0ad104d06b627381ad07c9013e3c2804e8e5f21d437388768e47216c38ec6e710b11c6e099871382160892327c34b06420f7c023864f19061f6451f84568c9f0d2c0df81a107be0044327438f871e12143578c0708d505ee0f6854102f51c464ef82b88a8307cc2a081ec8e1b0dac0994705895e2bbc18444db905a1bc4417441988322bbc4d3430f879e349c4b641338e1a0c3c12e87c10e0a1c4426d813319211c463868711061f0c3c3e047118dde1bd438288b48e1b1c3438289a48e1f1bac442470d8dde1bdc459870589fa07a40b64703877600bc1e147018c6618c42bd8b348dfb19942c086b28df715bc2b183c280df0e2c03746e18a3a1454344866b0d511b760198d228d4f2244434847d103104be0978a2e893f1afc0df849e8a3f147c3538d408a3f147428f8d408db71374344839a805700ac13946d7865a04ac184896d037e17fa1bbc49d06ed1b461bf83c08d9b25b435743c9879232ba104c209015e0f0213fc2870d3209fa364c6a904f61ac2357c57f0b0a1482353c24f12d911a624284688057024c01581048837004c20d89fa81bb12a406e4677897219da34bc3ff110d19ee0df822d03d919de25d88f2843f2cd410f41558bde0552247c8310dce20ba21cc3ab08710896655814f8dce1bac45840cb829e123c065401d803a18dc339822489f716245e486a30bda18ca03cc07909f519d60f585eb04f1142611581bf0a11035e26e80d68cc722ac37588ae8ca708d45b8405580aa1c7c0b586970b7e1df22b2c32f0b8e15940c2465192fa23621fbc5ef07ee2ec424d81fd0d0619f40bc8bc70d99105e3f881ea82f307ac4c7417782ee05e428943858fe2028c20b871e81af19441ac833102561af44ba83850b12125432b865d00321f244808ce501ae093c2e6c09d02090e16198858901ca0e1432b85cc8ca31fc41cd8b110b9b1f24341898e882f19f43e44101866225d408040f3882e03ca1cac5cd072915c62b886928c9f320c1274139862a04e2326c00f1a35192e205896e8c8f1004065464389ce22f2289c6e10a2518f60c6820305461774336827885c727844db425b8de2225a102c7110e26081438b82e304b50b5616a835e8c6f1b0466b462f99b2))) (q (ReplayFast.packedGroup 6 0x2022102c4010b4601ac3b987770e921c5438581cf0c2e06d406641db866216840c94119823222620d0c6ed1121046608c887b03271bb444e414b909a1bb442d412f8bbe227208cc00f065e168411c800f065e133c64e85bb08be14f426983b70b422ccc2788b37073607ac08c86910ada15ac4288861029604bc43d414b904234d43998b8517262df45c48c0303261fb45c6412f90da1ccc14d898b020e052a007c89705aa226c007812f111a20ec372889102c60dc4085880d10d6222c3a081610e4e076c412412f85aa003c2eb889b11321b940b1809f025e211c40c84010b1d04be2cf816300d60584262835d025e08140d086470ecd068613481a0840b058c0b082a91039068640d8833080218a2097ccf90b3e058c035809f1696084c1b58b43169a203c41e81a513cd01ae04580891005003e44d812f001e0584412400f82922234372889119f2003c1b8810b0bba213c435888b015a01aa097c89911361b940b181a1040a04bc0b08830825f10041e9866d19f217742cf835d02c21d9c40e89b701120dc4393872d10421d3c39287150e160cf40c680cd0c2e08040db812e840b058400788308343167c2628289040a06840448818840b33e41a785dd0552081405683710216202444a806b80d61d8a154c805136e0dc408587271096076c42a42898292167c190822b001e206420089b70ba22b6c04487270e5a21a443b89af18e21d6432487630c8a0f6c45388af06de0bca0d0c64710b5003e0b182fb0456005c0df834b06421afc67c83d3093e17c42f982a90c7e14842a0800f0c9a0682102c0ad0112081414442d5913621ec379889881d703ac38b877305a9032e05680ca871f16042904169940205a200dc2d90d0e2b6c672801b0b2a0e3a1c2c30d066e0d7a0e1c0a30e3e15a427c83250d7a0d3409689790616105c1c28d81038625b46088af304a911862d3831b03a5112627e8188875f19742ae43ab8642183a1a0c73b0ffe0d021c7c5350bf215b4159432785b213fa187c49509ba1bfc29e841917910c2e193866105221fc42dd83ae84c30c2c0b98a7d05ce0982176cbdd08ed07a627188fe80fb0c3418588c08027221c1d5801300fa07a40aac1550dee1c3a0aac8b30dde220203ec01302162264375889c8073210c3758846802701f41d5801302aa0c3c17684fd02de12542c484dd06622f2401c85b30cae17b42bd8689090a0e2c1c78a3707810c3e282830f110901f6006801307560d5c0ae809f089201f4117832506da0b3c5b8802d0aae2e84230808b07bf11942f2872b0e8a0f7a232c26f100d11864018835107e02240738b1a889305541a9c3531139106e2ee85e90db219645ab407d8d7a13dc09684d500fa2eac2d9841a87ef2ee411243b58dce205a1d5c013177e227400684fd0dde1bac1d5822507fe210c4408325138a21945d0817316e90eae27e816d002613f411783ab076a0d4a1efc31910da2184449823f01ce2ea2039c845100620d45ae83f6808f0d1c63887fb14c6297c08380a507be011c2ee8c9900e61b6221ac8430bca2052213c17310c10fde556883e876b2d741928167153a137424a8bc909f6300c2df86230d120ed21d5ccdd15b50bc62f683f6803b06fc33d82f10a82000c00e4169867a063459740138026042c0b440138026213c00983ab0797216c3758856875705a41d583cb16ba004c00688330116109c0ae8495179216fc2bd868908d5109e5ae8853109220cc192809f01fe20145d0842687571c8c009c013097212ec0b483ab16ba22221d5c3ab002705a408580131139074e2f2808d141d045e18d85a70d6a179404687270e5a26bc21a874b03a501fe242846480271bac009888d002605a422483cb022e01fc230815d104911860b4801308920f2c08b84c3037a0d1435b886b10be203411f8313029d1086043842080ff003441d812710d6217c03f88d8822f05a4009846f104a045c24284608987003441d446f889205a45b882dd0d1a13f40a48167092a189402544498026104e373888e829f04942818bc280ff01fc39a401382d211240a7800d0dd608d4237834d02ba027c5b8801310e6304c209446f88920034375882d090e210a224c44906a62f24344857b092a16fc0b48b5d02ba11ae2428465076b0e2c1da846a889305a41a983cb101e003441e81bd011a179418c872d0e9611a443043cb8cc2092414882df07961122209c18d16750f2e5e386250d121aaa1a9c6e7113501fe1a286b7145501f619286bd09ee0d3409684130cd2135464e845f096e16cc1e5807d00fe0d4c3ed446982e6072a233c46711711196346846488cf2d7445b446585ba0a62230c68d05ba130c33c4449864a198414885af03f20b7c17a8a188873198416f86ac87ef15f4319432d868a20720bdc32d02f50f5e27183d681af0fdc06b44198a3619d21fcc5af0ac90fc6006889482970b440a543d789720f5a1ecc31907b10a7e25f850082d3221c1ff829f10f605a4175c6f5113505a637b8169052f1bbc44e416982d22ee41758ad70d0a139c14b88990a7e0d945e488b707f21404449847110da218440783f10b0e2d521fcc7b70e2e224c4308aad101d05a627e882d0a7e2f240b443cf897612e4444429f90f61bd4377829f10f61bbc1e7889c87e720cc2f28804879f0aec3e0439f83a20e563d0850086ef) (q (ReplayFast.packedGroup 6 0x4d60f08501050a1edc071871702690226009889509c6089400984bf02761adc1a286e70a0a223c18f812b05be0ffc044884518160c640de814f0e2e01f411e87b702e20a7c1408667161104ee4488885116a04ac42385a7022104ce0818352825f11cc37588a282570d342fb412988e6229a08cc6f70dea22c208bc4e3112904460de83d8821b1bdc37a835d021a219442b88b1065619840aa82910b120d6c51d830b0b322054446852f108504361ae84fd0dde226c086818910d104361b289750b5e040c148885b108e20642e9889081fb1a1c67286ab0bce17ac32c40f7835e2da206ac109149e14ca066c23f031a1d8c0848a4e81970c5c35a87f504ad02f62b4852080230b6412280d514d6341c07e80b50562004424c40098022002457d40738eaa0aba023c49b02b500ce19884dd16da00ca013c18f0322144a00ec73310a1005e1a3832c801f20040848808801717bc0fe8683078d00160058897001e0014443816100e6058c17d8017104e058c1fe889d09da21b4407808901960a343938c710ec622542418046802f08c400b81bf06960c8400e81330c9a009c15285ed043d01ce4438161165601cc0b1882711362144171880e80e7058441381631656226c40789b70e4e31c4428889d1296042c44a405590ea19bc4564005801e225c0058887107a01540b1800500e600b4117834b101e02f4064c161104d02f62f287310ff21c9c3fd8c71098e049404f84ed068e297c052889b10c2169c2608b17022e224c32281bb0912089c2f6840d083603041d88c14800b01540168163013e08bc1928b5d000a2dc454e864517420b3c05e80c9101a217c4448a9710d5032603583de817b200c41a883f152e20da039c0cd00ab221c0b1805500e602f4088810d037a0d740b0876708c220ba05ec07302c2206c05e881c80e701cc42884ed01ee200c171884480e701ac3628b370b7a1664039883307e621244a182c280e70d1c276806b01922784039411182c2206a05ec5bd0b320d740de80bd0ecd04360b0881c81ef24ac39a87170e92179427a8816819306f4056892b0e6a1ce43a487150ea6073c4c480c8817b0c640e94055821a058c07b80bd00d60d3c4078055051a1cb43a5885109ea20f205ec84710b6206445a83190b4e02f2086c35d02c2058c3b3881b103a03dc18c81bd105e169c0e94055908a015422840f78da616f4423885b1032166418c80bd837a074a02ac8b510b221140568ac2801f225c005800f00aa21ec05e80cc81d70d043b1405580aa221a06cc5810b8618d202ac87b112e002c00780bd1656015406c885b10b220741b8815f0622212c402833501d5036602a8b2b1136209c188815f113a0cdc1b8880f01d621b202ac14902ca134402a40cb9656226a05ecb2b01ed0156303889c801f225c005800f07fa032c43c883b112202f402a84cf01b102f643c83fd11220cec02a830d166e125442f859905ae02f41af80810ee604143a4875701c60982065c87b0196033407bc6e9113503361fe889c819720f426780cb019a0366246840d0a21033659b84950b32022c19d80bd10c1032e59b83fd10d2022c06588190d4e1cb43a584908197022c59b83fd10d2057c24a88310b320ce405ec2c305ae1d240944095847e094a007c8970016003c44340558dd2223a007c85110f6015400786e91139003e41e8095113606f419b8055166e227435b880f001e218204ac15f107a0154413808b113612542cc842d0e8e31c446c889c80ab221c428887b00aa025441e85a70a5e203a02ac62f081a015444d409589a2181a046c1bf069608c4190810d0b8e0614251821b0ca901f604689f70bc9003e263808d02761552005c897001e01f444c8b5d02c62cdc07f8095001616f43698161017a02ec428812f0e6621845ad8b9103c20dac5bc8259172d002e00285bd0a7a0c9426786bd069608ac0df82fb002e12842a3816102c609b4111864d001603da04ac8990b7a001429e85d50b22163436983250d7a2cdc5ae809502c603fc065883b109e2244406885f111206f42ef83450d6e049418c8aad01ce2ed439389c906c60a0a065cb3716ba03fc369809f00d6032c4198847100620d441f85df01ce2c82065c85104d2203a04acb5d166e00142de853d0306058c07f809f012a20ec406885f1112039c21040958b7a0064002853d0baa16342c880cb02c6027c59b818316ba1b1404a806b01fe200c0398835107e100439680e70e2a2c64066836b03622c72065c34b16e20f1a04ac163166e203c21389e680fb003c08c889900fa025443c884d107209a42d1880b0662036415d83b710460ccc200808b0195036643c884d04d2202c0de888502be16c4411409580fa036441d884f166e217c376889106e221ac16883850ee21dcc6388717012a2034556888915ae138418286ce812b0dc4435815f092a209400c80950ec6222a06cc83d00fa168c06c8111046e01ac04f8b4b02ca00646c080a28223036403e814b04d21bb440c40d9899e1af40958bc10b12125432b80190a96064c2788095096e107406c85cc80fb21ec59b81db1076217c03e81a1101a021c376889106e20d640eb886b1a6e19b419a82d1022205941af81070eee31ec0ab41a181ae06820edc1db107a2cdc2d1830d03260dc45db85dd040a084c0e982e506ee0d7a109c8070e0e) (ReplayFast.packedGroup 6 0xc9454e41038a2a106206fc0df029503d60de87b50f6e1c643a481cd07a2282a070c31302e60382078cc9913a903861698262803717bc486801b0a6e05e205ac2d702fd02ce58f825f16a102c62b78d4680ff2f34628844d1895009628a802480f711b403d407788ee165a029c4b50221006e2f7863080232b94315400384a2004400d80030ba20972023c129115d00b641484731055006e00d8251002213f4001802d02d9006e023807f008e014c2eb8013000613f403b888d105a210c45888ab0b4e0b2c112801b023a21cc207810917a901de023805f8de2226a029c00309fa05b41288011008e014c1a583f7044a225400d805f0de2226202fc3ef0006136c43a833f02121ca409988a509720c1a029c00313f9011e00184fd138900ee271864280570ad4511400384a2004400185d100560e841fc80548057094400880030ba20d5c0aa830b00fd000e001866904a20044015866906ae01fc11282df0146247c3e4848b0a4500ae1d0802d00a900660a7829e80070944008805309fa05bc12880110076011c34b8013022e22dc1ab8149025a13f41ae802d063e0b7c1b6840f0422082c10c800302b2236c05182250cc20a440158019071a1a4c21c84710a021edc38b813b0dd6324c44889e7108d011e1288011007602cc0588103008e0ca407a815d01e2075448e815101c212bc03b80a300a9011e27e816f04a2004401d8357005a0c7c16f836d0432028c0c5403b84a2004401d804700a725d40ae8188808f13f40b7801306ae04b427e802d063e0b7c001804709f2308c67e815700a6028c2f8840f03d6161405a82bf026a1aca023c4fd025a0d5c16f831f000600b400982250cc2117c1488047021a126c00c8cbb0452017c0ad403b82f6094400881030076057411d83a100ab14140be403b84a2004427e803b09fa05bc08188bb04a200441ab812d09fa0b7c0018055112a138c0c584f9184633f40ab8053014617c42f9866d03d6161405a8107057e1acc238837b07f614043da879f0582228c12d88a48317040c112405584a20044081805482f70944008835703f205ec4ba81898a0a01fc1d0817d916a1bd4442417b84a200441ab81f90f81053627281e8821b248c08680fb123102d6332814c808f198417782fd1432143c53980b5008d05363e480a280ef0d5c09680b1016608745ef400385b609140be816f063e0db451f84cb016a0a040018076823306fc0bd410d8a72248a05aca6b14dd02261c5892680ef091418f8cc5016901561ab83f680a70184086401180a6138c428801109fa062403b8089068604644e280550b56059c1b0818f031602d415981070cda053439b87090582229437388a6831f0d0c0c886e7031e211a0c8c343108a063e05683e5037a27c202ac119011213f44e2872f021211141f287390e6e1d4c3af818f046206340c886e700aa02b415141918602211a0c7c4fd138a0b7c18f844503f2285417a81a3031e2c243738128831f0b7c18f84fd142a07e417a81a30112271439781090686063c373889c831f111445a88a500aa0be208cc4fd138a089207cc8730dd621da044c4fd138a123a03bc1890022214402982df088a13f41a7801b023a271404485f701761ccc4c1807707ca1cdc3af87390ea621b4084863c80ef2084417881b067a1ad40c681bd063601dc5bf898516be0a3c3a84089802221440c4805309fa271426d834f03f20b7c0b380890cce1f5407c828503be08d2044c44502660f9463887b509c6022425e83ef0a0102264528089097206b207dc5190a2a1a4a044c4031161006e18f86bf11ae006a03fc1190111014e44a818f03120644428801109fa014c05d800d0216004c606819301f601fa0c9c4e712561ce43a980ad00260d0c23882df03421b9c423858708120a640c982ae8343004c098cc0d113501fe273892b0e721d4c0568343024e06b41fd82df03421ad437388c700fe12140de831b11be04c45ca41a1981a231415784850b0e0a640c9c5dd166218aa0c8c10b044a040c0094141828214820c7c1890022063c373810b1061063e0098103105d01de0de8b6e802b01dc00a40fb897a12e447d4071867e0424183401b81f6289c038801b09560ada0c4c01104b9057e17f80b4829f32545e24011802221420a5c641049d050e155814315f9004600888608257219c3738868821b11fc3f186e2811f20543788816804b160c49740118022043405184f91846023c095835b03f20094148814a825f096c44d408f89f2308c051835b03f20094148812f011e052e27e889b04b6226209dc4351119023e0ae835b03f2042c27c8c2308fe0b7c18f816b0dfa023c4cd86650056122c09ac3bf03ba0a0422a82471a2504be1ad81f9025e08d2099c4fd08e62c2412d88a2825f0d6c0fc80a3021613e4611847f0d0633f416f816b0bce023c4cd866500560dea086c10d10f5022644186f111010046044810d025e0d3418f81330cd2057440c86eb102a198414882df03f2303409580110c4e1894406809f10121aac1ff806b031a367c59f4133829205741da8c92825f0434044880b110a25d428241118966071a044c10d0266022409785af05221664088883c825f19a400984bf059605543308291069a0b7c2cc81f9022204ec27286eb111a22ac421812f026904ee00984bf112222bc42384e30252)))) (q (q (ReplayFast.packedGroup 6 0xec11881210bb606142e383f10c8a16ac0ce880f0b56051c032886d0cde229a01dc05b006e2d7401d84950b32004c088889500be0ffc035883f08e606b40ae881a80d70ffc2718313037a121c04581d10e9a1d94280815d0059017e41d8313037a05cc0e6874718e205741f288248077016c5ae832504a22e84005803708ce027c009803b10062064406881110260c4c04581730d6e13941ff847300d500ee009801b0e4e1cb439587170e961e6c3db805f00de0494423883f10821adc27280e7007501be0de817300f9017e18a805f1075006e23e8bc5003501ae4ab841101ea140202dc00b0e46016c0ae805b069a002c01b88b900d60c8411883f106da138c0a78149059e0b741ff847d0e5e1c9c38b823f067a063439287b702f20a74227850080d700dc005814f029201ac23e405b8016094402d83f10b5604aa02dc00b02b2002c01b814f090e123a01bc03700e201ba01bc05b0646002c12882310b9224443d3860304d600dc17e82f706da078c31686d70a2a061a038c05b02ba30340058071112a05640398c0d037a0c4c005848f116a049c1a183e5015a1ad40ad872f06920b743468a0c80e301c4039c6e7026101c6606800b091e056445a812712960d0c0568313037a05cc35a84bd0e6a1ce403987490df2032c3a98a0b0482090c2c585a503fe020c042802680b7002c606814900b601be606871d0016216a02dc5f5181a016c035c72d0e96002c0ac831500bf06f4043846880b712fc0058bc302b100ee239841104e2140201ac5b5096226cc103400b80e2112401d80a30bba1c7c27c8cfd12f20574096810b069e002c35f825109fa00d419081c300be096c03584f90d7e19b4128887510b20cf40c681790ec21d4c02d820080bf002c01d815d12f200d40e183210146177438f84f919fa04b4085834f0d7e094445886b5062e017c035c2fb045606fc24f87c9027610ec34e80930a82037c1278a4b07c20f0202fc66d04a2215c40a8873031a05e4092876109261d4c02dc1bb0406029412a4035807613e467e80a302ba002c12884fd006a1f24038832516ba07d432e80ff013e34dc2078ba1000202cc0358173107500d601d8979069e002c1288035064a028c38f84f9025a1afc3fe859504aa02e403d40358076028c2ee897902ba002c27e805b04b621d442c808f006a211202dc87310ae023c01a88428077042c4fe8895001613f404d805b080600ec08e805f01ae137424a827d0fe22c4405d85bb081e07ac13c81b9003a2e745b284531731017e08589fd0076047427e805b04b6100c04d8895069e002c02f82fb045604642078875105e04245e6405f8016260c05d84db00de21d40848b5f031a216201dc05b013627f400582dd19ca1a1c17d846d00be162424a81230075026e4fe800b04a2026c03880d70b1200cc05d834f046a260c10a86a3003a07b2039c3e5015a0d0c039409b93fa002c03880d70ca501c627e812f00b7002c44c403b82160d3c5b882dd058a079c164824b020a0ad40804035867a08fc18a8125178a021c0de87270e5a27fc3a7874b092e1ae435d82af0402072c05280a9015606540ab8177020e034a005c17b001605ac1d7817b00160e844bc805b02d6160438f866d02ba00ec19082310756170c09982cf08761a6401a880f097e01944258859047e2ae40388852806b07bc0748549038200d41f3809a80e30c541288171015e10fc09b4065897e08c4190886d067a08fc18a812502f206343ae8a1100e100ee0bd800b12f2028c2ee871f0cda0e840ae80651006202401d880480cb002c4bc80a30bba1c7c33683a101c220cc4258bc50e5a1cac3a5874500c9038641e803b10d901c638b86f9154a04e2032c087058603843638858807705a40bc400b82f613f4005830f02cd006e55688c2801727f40bd8323069e040c00d84d700ca00ec0fe85ef176208bc54e867d0d3a33c4252800b0d3e0bb201dc17b02160c8c00d8065023a22541a7803b130601c440e80bb003a212c169810916c20dac5b1407182fe02ec00e882f1042206c18b818d130a056a032cce505ba2b6c30f80fc807705ec05d810b112a0d3c11885ab13060074428817f02f9006e0bd810b007622541a78323020601940fe85ef167208bc54e866d0cfa1a74678801b0b820fec5d780710a0211cc01682a110dd01c63da8c7102a2209a032c85100e205ec08588950646045c032882702ff03344364065869e040c6728a2705ba1a1c56d85e70c42187430f84a507d601944b78303033e1b54347837a822f225408b8baf003a05fc0d68473112505fe41788250ab2206a038c17b021622541a782310b56260c2fa8117175e05fc429884b00e220720bfc0bb112a045c5d7801d02fa06b423980cd10dd05f648a882080e311cc038417b889205ea00cc47307fe00620bdc2eb10f505e616985fa82db228c37588a6826f13ac09b415b82e606f435a833d047e0b4c5bd86c70b95051e2398146819b0b4c0664159908e1b9c422412b8e5e123c09582d3012a033442d414b8b82052a0a8c76310d903361a180cc81ab063406a401b9672006c0e2800a829f104c448414b8c6218d42f3838e8293205c3738818827711fc38f406580820b1c33585c10a86019209acd31105904ce06c816a81ab0cfc06a407d863201f208bc697000904461e78004821b) (q (ReplayFast.packedGroup 6 0x141a004c005181a22540138045002600342058161046208bc0078349010a091418f82d900a600ac03980350106002403d8281086e327a015c027046208bc03e8099005502164338849100e116c41a400f808a00146068027001a102c0b08231045e02ec08e8895001e0dac5b28b63010a02040638ae90746001c43181a516bd021658983b30132066c042400f8212003c43a884b08b620da042cae916be0dac0d58b6281070ad404c811a803b00340b0822f003901ce08e82b51a6607da022c0c9001900ae18f8005001a102c0b084cd046208bc1a482450056014c25883f4806b1fac3ee8045193d009e0b1800c802708bc1188005181a00340b08013004e20bc0b1884510ea216440b81730626021c1b880951169009e002800d02c214b40098c0d045e225441780cd10b1004e0068161062e00d4041801302c601ca009c035010606f4002800d0a5a009c44a80ad08b6004c0b188088107001400681610a5a102c013811d006a2254118825103f608bc041884b02e60b4c084836b1779020e0068161045e2072013c027045e2142013c00d006a001429688950106116c0de816306e220640b98026810700d40068163062e0584039c80102e6032a01ac005001a14b444a8161046208bc03982dd02c6200c419881b12961cd438b8aad051a20fc04080db091200d43254073846208bc4198005001a14b444a81610462206c03982d3106d01ce0568837047e0352013c0ad06860c5c04a829314be0214041824304821cd439c87490ea601cc0e681ff0b3a009a065c0871416250c3a040af8d661ac40578632817b003405cc431091a1844305858d015e0a62059c48d085502be31c80bc81572ca45a7844d16a502a65a48b27089a2d1203ec2d900f901e6116807880270cfc009402588120092051cb370019027e00c88d4813b2e342fe8b6080430274010844d08962f4204ecbcb0042113c627409b837e0c841a58308812f15cc031853080370b1c00d40958ca2282a049c3cd0009024624e87b2811f13bc22e408b8df623ba037c06f0b8a0012037c49500de0014606808b0c56102c0b7408b8af61604037844301de195c177814080df003404785c5011a133c045850709e6101432f865700de2f1a047c4cf0b7a125404685110117022c30c86a10ef9022e04584430009022e045808f0c3a16f45958232811f023432b865d0d4a2cac59b82bd08ae050a046c00d08160012045c65d0b5102260368057077501f6122834902bd01ee18f832680bb01743f1407981b219cc3804073863605d42d281cc80e31b7c5f9406f8b0e10342b5856904120d9a035c54d0aa2154c620406989de120c2cd406590ca1bb4434405f80be2bc45c181a716ed017e02f8aed03522baa02fc1b501ed01060008be709d22c02015c34905ba0c7c12285e10056010202dc4070009000e00183ac8087000c021405580061fa2023c00308f100ee00184748073000c23d40338006228200dc67308ee089a00cc6c10d861482002c0030009005e00186090009004e09383170d6a08fc1748532801b000c44b400b812e03742e780688007000c430800b002e0554019801b0032005c0058055007212e4006827d02ba198c0a68d37026a004c239803b0a020bec3da82dd18e21d8c07c40138972005c00580131a6e04d402386628067015425c8019003612542cc85890c8a005c0058033002634dc331814d08e60f5c28080e30f6e04143a48081058500ce0b9805504a2006c00c81c900661624322849516ba105402d840300020fa408280e317160f5c44a857f090a022202dc017113100ee00b800b0795006e00d8019002e002c01d84bf00aa2ab438b87b7007200341f8827d029a11cc69b85008073005c005803880ab00645ae8017001605b200dc31300322d7400b800b0076021c5e2872d0e561d2c3a2801b01ce05b201dc017001620543758818805b1da4003401b82e60b0c0e5859905ce099c6084017802e002c14b887a802f006400b800b021a303404682cf002605345ae82dd022200b442388371076210441f809507fe11cc40d850102ba1edc4018717003500b600c832504a2005c046810d174230345ae811105ba002c009814d09fa291c167822f0076162424a815d112a13ec32b83fb00aa1edc280802d08e604a404a886e80ab0fec3228013112a137418986bd09fa1d5c02a80e3020a027420e807880ab0f5c132823f10dd00ee117809f00762034045826e8077021c137401980160d4a00bc01907e2002c00b86ef007606142e381810c8a125426a8819028e229a00bc01907e2005c01d81850b8e0604322849509aa202c0a3887c808f11cc0d640198016011c377801910b5011e00c80171099006600b800b003220e437788468033006400581bd00aa1bbc01d8bc1032e125433b80131122166444a804707fe022c271839514ed01560de83130032005c005803b1782065c24a88e5002621e42cc88e710fe0ffc045839e8077005c0058054806f161c204855b06f2122c07983bb00ae024468183c9095900663e0801780b600ec00b81210bb606141f88645100a051c42940178076016c005803700322d74465801310b6213c429889509ca0ffc23985010f6a0574638881d002e00743d440198076016c005803716ba004c402883310b6213c429885509ca006201dc05b0016) (ReplayFast.packedGroup 6 0x474023803b007100be0158587011a00d4028805b005e0f0c03d804d06fa001203dc587011a07cc00d404d80560234028805300b6150c0238039007600d40048165046600240158543008e00e4302842905c100be0298543011a00ac0318399005e009c0238895007200ec08e8021001201340b2405b8b0e00ac04683bb00b615ac039801b0c5608cc2e4800480b7161c046802b07760f1402b805100a600d439e83910012319400a805b19b208cc170815304921994136809e80a3014403ac065000901462c3802b011a03ec1ee80510076012402c827701160dfa028cd57003602342c3807300560f7407d80350d32018c66c81650072013437d88ef00a224fc119405186fe2f8c21e404d8056018c11982e10c0a0ee413b40358b0e00ac04680550d6200d400a803901f6355c1ee803b003e01cc0b280510465000e026844d00062e7a028c62b00e6181403a81e5017e014201fcc6318be11345e94015808600fc01c40018002005203bc00919fd01d6076823880e700243194015802a0b5201ac0350009017e290867300ed010611982bc8047010402f80c3018a2b9c57081a915c50036011800c80e302cc00640698a4e0032033c09700190196296800c80c70244006405b811e003202cc42f00190156308800c80a70d9c0064051981e0032024c4330019011e692800c808b328c006404389de003201fc481001900ee279800c8073141c0064035899a0032019c3e30019009e033800c8017002c013800509520b52018c0570fc5002e005800480530234050402380120b7c24686fd0171007e15e80ae8037023446e4015803e00140068023113a001400f800d02c2102c0b18895101e006c41e8005181a226c264831d104e0d1c004845b17862144393873118e21fe4531802905ba047c2bd85810029006e0028161104e00242058c250bba03ac00d886c803f007c44c86e50002226a016c161001900a64368109104d008e1e9868309e233f420580090295007e44e801d800a1824006401b86422b6a000c00d000a101c006848d001a01a400d806f0002001413e82350696105428e85bd0b721b4c19280a309b2111c072836b003e226401186b1070215c42b7801d13de1c0c01640238a3a1aba00fc51d0a161a2c0cc82fd04961ac4164856100b208a200dc00504fa0004037823a8003003400280a300de09f407281830002008c00f82e106e20194002827d00de00a400d88428053006c6634023800a0394051827d03062d745b8816102c6016c03488610046006c401883f106e2a2440d402380362102000c00501ca028c13e818300de00045ae832516e20584369816306da0d2c44c80ff004621a441a881f162a2122011c01b100620fc41b80e705a62eca000c00501ca028c13e818300de007c01186090001008e43280b51085000600280e5014609f40c180010dda211c0b98868803f20e442e801b82e6000200bc6fb0d3a351c1e1401586a21ea43a180a5020e006a000c02315ea007c5f48045003e2fa40118af500522eec01f802b17e2005c5fd87bd00860a545f68047073a1e8c00082a7035603440878bd9174e033c06380c500c62cb45b580310029005e2b1802b17e2008c57a80291776161c34a8bf900fa00345f5801707520e5c000809117da012422688ab0c1a184c5fb8cbb17e9007e0118af500762fb40158bf100a2008c01d8bed00522eec015801f010a1ef200fc02315ea007c5d3803b17da00a45dd802b17e2011c3d182a700722ff200fc03b17da008c57a8029177600ac5f8805517e600cc1c98beb003e14a401a87bd008e014c3d2403580aa008c01d808517d900ce011803b17da015400080850066107c0118af500aa00ec5f6807117f209ec07f813d006901c6011802b17e22fcc0148bbb0f7a011c3d18d9117f6153c22c8039851603c2019c02315ea00ac5f8805517e600ec5f680390f4a326c6238beb072600141bc8033099a008c0158507012e275202ac03b17da008c57a802b17e201461cb8beb00fa14ea01dc02315ea00a45dd803f00562fc42268043008e2fec3d18d0d0712154434e8bf28053008c014802b00a201cc1de402980462bd401d8bf3073a000401a802b17e2008c57a805117d6007c01480390f4a326c0498372805300ac0148bf080a300ec5f9802315ea0e5c5f6805117b206ac5f480550d3a2fea02ac02315ea00ac0218bf080a300ec5f9839717da008c57a802b17e2051403d403b80462bd40158bf10aee27540db814517d22fec6a5804317d9008e011839917da0ec45f9855100aa00ac0288bf08053107c2128d6d174d008e02a802b17e2008c596803b17da00a4028c05100e21e2a028c055070500a60118b2d00762fb4014855f027e2f6201dc0570571008e5f5805500e600040158bf100460f540408b6b00a200ec2128369174d00ee03a803a810301cc00080810f2501c6660804680ab01cc2228007000200ac5f8808317da0e941cc805d17e62fac5fb807100aa15342f18ba7165a0e9c5dd83dd0f79020e0398445000e00ac0418bf0810b35c44ea4083889a083c5dd407d884635e4647803880f7010c5fd407380b60032029cc9b01260dd2022c1b717e500d60638b2c80571234006401d8366183430a8c59034a3112009c0b71301003e04483c480130074002800d0816133400484ef0902))) (q (q (ReplayFast.packedGroup 4 0x272005c58700560234017800f002a0f7407d806300de002c00680110052006c17886731a560064477863f06fe11041dc81648023002c2c3802b011a00bc007801507ba03ec031806f045a00440f8869900321a4c4778af7008e0dfc3158039087a085c10684ab055900462f680108017161c015808d005e003c00a83dd01f601bc005822d006601540f881d90021002e2c3802b011a0f7403780290036045415e82f10bb219cc00c88ef001618fc023809b007200ec0b240158b0e00ac04680530d6200542a1802711de011c01c84a700423024214865900660af2010c02700a6150c01585870d622254046802d0cb600c41f68033003600d402e8020806b03041cc80208067002417040318b0e01dc170402d8b82017a013c02b0b0e1ac4029806f011a14742f6807900e618ac57282e100d20fb413a86c90076029a00ac58700de00ac04683c5077621c402b80310a3a18ac03c82b915ca01a42538044801f00bc2c3802b011a0054286811d0076012402c802700a63024007402781f600d41ee40158b0e00ac046801508c61c0c13983c2802b023401580630b0e012c0298027071600cc1e2899f011a0054251802c806700ac0468063004e0e2c029858700960054251803300ca302469f802d805a0d5c170811304ea09b451f40358a1a) (ReplayFast.packedGroup 3 0xac0468601112a005407d83dd00160f34034837906fa00ec0068009045a1fac0088013073201b409f8007007a005c00c896f0c3a006c001806b003d000e01f80c31736000c5b3401f8a5615e40d487c31a1a0e1c5c080c3187d006e05581a916822cf42268b24803305941948da7119a09fc315863f0ce5005e037802b0066013a009c08d0056161c017800f002a0f74005837d01f60034008822d0fd601a401d800902ca0f0c37d8c2103e21a6434980330c7e0ca41438da700450046058876907850036034803b0b0e00ac046801507ba2254014801b003e0fb4006821d0442004c00b400d81820e6403f80a90186)) (q (ReplayFast.packedGroup 2 0x74001800700120b7401480550a7a02f2003c007011a016401d8165006e0012003c0050006161c037802b011a01940348025094e00ec0b2860506aa001c02986b105b619ac28e824d00160d4400683c3027e234a006c06707220184166400b84661cf2003c6810d161a6c0168040800701d4007802f0b0e) (ReplayFast.packedGroup 0 0x1400180430001001603880048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23640 : (runProg 6 (evenMask 217) (s23640,get4 s23640 0) p23640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h64 h72 h76 h80 h84 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have u8 := (R (R (R (R (R Z4743 u12 12) u39 39) u72 72) u76 76) u103 103)
  have good : Claims4 f s23640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4904 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1170 u24 24),Z6373,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u8 Z2046 8),Z7514,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2840⟩,⟨⟨Z247,(R (R Z5008 u12 12) u76 76),Z247,Z247⟩,⟨Z1355,Z6536,Z1355,Z1355⟩,(R u100 Z2273 100),(R u124 Z3029 124)⟩,⟨⟨(R Z509 u76 76),(R (R Z5834 u39 39) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),Z6810,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2457 u16 16),Z3324⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6106,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1765,Z7098,Z1765,Z1765⟩,(R u124 Z2665 124),Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4925 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,Z6420,Z1194,Z1194⟩,⟨Z2145,Z7540,Z2145,Z2145⟩,Z2876⟩,⟨⟨Z298,(R (R Z5037 u12 12) u76 76),Z298,Z298⟩,⟨Z1383,Z6588,Z1383,Z1383⟩,(R u109 Z2316 109),(R u124 Z3092 124)⟩,⟨⟨(R Z563 u76 76),Z5980,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1528 93),Z6913,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3427⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6152,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u100 Z1852 100),Z7165,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2749,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4960 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1260 29),(R Z6460 u24 24),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2187,Z7601,Z2187,Z2187⟩,(R u113 Z2939 113)⟩,⟨⟨(R u8 Z354 8),Z5434,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1406,Z6648,Z1406,Z1406⟩,(R u45 Z2334 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z710 80),Z6012,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),Z6964,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2555 113),Z3505⟩,⟨⟨(R u93 Z1076 93),Z6210,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1868 100),Z7311,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2772,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,Z6496,Z1328,Z1328⟩,⟨Z2233,Z7789,Z2233,Z2233⟩,(R u124 Z2985 124)⟩,⟨⟨Z455,Z5697,Z455,Z455⟩,⟨(R (R Z1460 u76 76) u84 84),Z6717,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,Z2382,(R Z3261 u128 128)⟩,⟨⟨(R u80 Z813 80),Z6058,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1637,(R Z7056 u24 24),Z1637,Z1637⟩,(R u113 Z2602 113),Z3577⟩,⟨⟨Z1134,Z6266,Z1134,Z1134⟩,⟨Z1957,Z7493,Z1957,Z1957⟩,Z2809,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4909 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1175,Z6382,Z1175,Z1175⟩,⟨(R u100 Z2068 100),Z7523,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u64 Z2845 64)⟩,⟨⟨(R u8 Z262 8),(R (R Z5022 u12 12) u76 76),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1359,Z6550,Z1359,Z1359⟩,(R u124 Z2280 124),(R u124 Z3033 124)⟩,⟨⟨Z531,Z5864,Z531,Z531⟩,⟨(R u93 Z1499 93),(R Z6823 u24 24),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2490 49),Z3333⟩,⟨⟨(R Z934 u81 81),(R Z6122 u24 24),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7109 u24 24),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2681,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4930 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z6428,Z1200,Z1200⟩,⟨Z2154,Z7544,Z2154,Z2154⟩,Z2885⟩,⟨⟨(R u8 Z303 8),(R (R Z5042 u12 12) u76 76),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1390,Z6604,Z1390,Z1390⟩,(R u109 Z2320 109),(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5988,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1532 93),Z6926,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2525 49),Z3452⟩,⟨⟨(R u20 Z993 20),Z6162,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1856 100),Z7204,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2755,Z3730⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4966 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R Z6468 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2196,(R Z7637 u24 24),Z2196,Z2196⟩,Z2965⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5551 u39 39) u103 103),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1410,Z6664,Z1410,Z1410⟩,(R u45 Z2339 45),Z3183⟩,⟨⟨Z724,Z6020,Z724,Z724⟩,⟨(R u93 Z1580 93),(R Z6975 u24 24),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2574,Z3528⟩,⟨⟨Z1095,Z6218,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z7315,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2776,Z3797⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),(R (R Z4990 u12 12) u76 76),(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨Z1335,Z6504,Z1335,Z1335⟩,⟨Z2238,Z7835,Z2238,Z2238⟩,Z2991⟩,⟨⟨(R Z481 u12 12),Z5748,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1483 29),Z6732,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2394 45),(R u64 Z3268 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6070,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u80 Z1646 80),Z7082,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u113 Z2612 113),Z3594⟩,⟨⟨Z1138,Z6276,Z1138,Z1138⟩,⟨Z1966,(R Z7501 u24 24),Z1966,Z1966⟩,Z2817,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4914 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1180,(R Z6403 u24 24),Z1180,Z1180⟩,⟨(R u45 Z2084 45),Z7527,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2852⟩,⟨⟨Z282,(R (R Z5028 u12 12) u76 76),Z282,Z282⟩,⟨Z1368,Z6560,Z1368,Z1368⟩,(R u45 Z2299 45),Z3044⟩,⟨⟨(R Z537 u12 12),Z5958,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1504 29),Z6876,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2499 49),Z3392⟩,⟨⟨(R u20 Z943 20),Z6128,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7114 u24 24),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2714 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4936 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1242,Z6436,Z1242,Z1242⟩,⟨Z2176,Z7554,Z2176,Z2176⟩,(R Z2890 u128 128)⟩,⟨⟨Z340,(R (R Z5052 u12 12) u76 76),Z340,Z340⟩,⟨Z1394,Z6616,Z1394,Z1394⟩,(R u109 Z2324 109),(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5996,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z6950,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2530 49),Z3458⟩,⟨⟨(R u20 Z1003 20),Z6184,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z1860 100),Z7209,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2760,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R Z6476 u24 24),Z1307,Z1307⟩,⟨Z2207,(R Z7660 u24 24),Z2207,Z2207⟩,(R Z2969 u60 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z5564 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z6680,Z1414,Z1414⟩,(R u109 Z2359 109),(R Z3207 u128 128)⟩,⟨⟨(R u80 Z755 80),Z6032,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z7013,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2578 49),Z3538⟩,⟨⟨(R Z1119 u24 24),Z6238,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1934,(R Z7341 u24 24),Z1934,Z1934⟩,Z2781,Z3818⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4996 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z6512,Z1344,Z1344⟩,Z2242,(R Z3020 u60 60)⟩,⟨⟨Z491,Z5800,Z491,Z491⟩,⟨(R u93 Z1487 93),Z6742,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2411 109),(R u64 Z3278 64)⟩,⟨⟨Z883,Z6078,Z883,Z883⟩,⟨(R (R Z1733 u33 33) u36 36),Z7086,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,(R u113 Z2616 113),Z3614⟩,⟨⟨Z1144,(R Z6354 u24 24),Z1144,Z1144⟩,⟨Z1972,(R Z7505 u24 24),Z1972,Z1972⟩,Z2828,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4920 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,Z6410,Z1184,Z1184⟩,⟨(R u109 Z2121 109),Z7534,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2867⟩,⟨⟨(R Z294 u72 72),(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1377,Z6576,Z1377,Z1377⟩,(R u45 Z2312 45),(R u124 Z3082 124)⟩,⟨⟨(R Z559 u76 76),Z5966,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),Z6903,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2508 113),Z3401⟩,⟨⟨Z980,Z6144,Z980,Z980⟩,⟨(R u100 Z1848 100),Z7137,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2734,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4955 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z6452 u24 24),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2183,(R Z7572 u24 24),Z2183,Z2183⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5163,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,Z6634,Z1401,Z1401⟩,(R u45 Z2330 45),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z695 u16 16),Z6004,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z6955,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2550 113),Z3464⟩,⟨⟨(R (R u20 Z1015 20) u24 24),Z6192,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R u100 Z1864 100),Z7307,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2768,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4977 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R Z6484 u24 24),Z1321,Z1321⟩,⟨Z2222,Z7719,Z2222,Z2222⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z441 65),Z5636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,Z6692,Z1440,Z1440⟩,(R u109 Z2363 109),Z3237⟩,⟨⟨(R u80 Z759 80),Z6046,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1594 93),(R Z7041 u24 24),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2588 49),Z3566⟩,⟨⟨Z1124,Z6250,Z1124,Z1124⟩,⟨Z1943,(R Z7489 u24 24),Z1943,Z1943⟩,Z2785,Z3829⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5003 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z6520,Z1348,Z1348⟩,(R (R (R Z2267 u12 12) u36 36) u60 60),(R Z3024 u60 60)⟩,⟨⟨Z504,(R (R Z5819 u39 39) u103 103),Z504,Z504⟩,⟨(R u93 Z1491 93),Z6798,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2424 109),Z3317⟩,⟨⟨Z901,Z6086,Z901,Z901⟩,⟨(R u100 Z1749 100),Z7091,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2649 u36 36) u60 60),Z3620⟩,⟨⟨Z1148,Z6369,Z1148,Z1148⟩,⟨Z1976,(R Z7509 u24 24),Z1976,Z1976⟩,(R Z2836 u103 103),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4906 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1171 u24 24),Z6374,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u8 Z2050 8),Z7515,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2841⟩,⟨⟨(R u8 Z250 8),(R (R Z5010 u12 12) u76 76),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1356,Z6540,Z1356,Z1356⟩,(R u124 Z2274 124),(R u124 Z3030 124)⟩,⟨⟨Z510,Z5841,Z510,Z510⟩,⟨(R u93 Z1496 93),Z6812,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u80 Z2474 80),Z3325⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6114,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z7101,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,(R u100 Z2666 100),Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4926 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1195,Z6422,Z1195,Z1195⟩,⟨Z2150,Z7541,Z2150,Z2150⟩,Z2878⟩,⟨⟨(R Z299 u72 72),(R (R Z5038 u12 12) u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1386,Z6592,Z1386,Z1386⟩,(R u109 Z2317 109),(R u124 Z3093 124)⟩,⟨⟨Z564,(R Z5982 u24 24),Z564,Z564⟩,⟨(R u93 Z1529 93),Z6918,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2522,Z3428⟩,⟨⟨(R Z988 u81 81),Z6154,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u100 Z1853 100),Z7174,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2750,Z3725⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4962 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1261 29),(R Z6462 u24 24),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2188,Z7606,Z2188,Z2188⟩,Z2942⟩,⟨⟨(R u8 Z357 8),Z5474,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1407,Z6654,Z1407,Z1407⟩,(R u45 Z2336 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z711 80),Z6014,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1567 29),Z6966,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2556 113),Z3506⟩,⟨⟨(R u93 Z1077 93),Z6212,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1869 100),Z7312,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2773,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4984 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,Z6498,Z1329,Z1329⟩,⟨Z2235,Z7797,Z2235,Z2235⟩,(R u124 Z2986 124)⟩,⟨⟨Z459,Z5703,Z459,Z459⟩,⟨(R u29 Z1470 29),Z6718,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2383 45),Z3263⟩,⟨⟨(R u80 Z819 80),Z6060,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1640 80),Z7057,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2603 113),Z3589⟩,⟨⟨Z1135,Z6268,Z1135,Z1135⟩,⟨Z1960,Z7494,Z1960,Z1960⟩,(R Z2810 u39 39),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4910 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,Z6386,Z1177,Z1177⟩,⟨Z2070,Z7524,Z2070,Z2070⟩,Z2846⟩,⟨⟨(R u8 Z263 8),(R (R Z5023 u12 12) u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1360,Z6552,Z1360,Z1360⟩,(R u124 (R u100 Z2282 100) 124),(R u124 Z3034 124)⟩,⟨⟨(R Z533 u12 12),Z5871,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1501 29),Z6831,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2491 49),Z3335⟩,⟨⟨Z936,(R Z6123 u24 24),Z936,Z936⟩,⟨(R u100 Z1799 100),(R Z7110 u24 24),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u49 Z2682 49),Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4931 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1229,Z6430,Z1229,Z1229⟩,⟨Z2156,Z7546,Z2156,Z2156⟩,(R Z2887 u128 128)⟩,⟨⟨(R u8 Z306 8),(R (R Z5043 u12 12) u76 76),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1391,Z6608,Z1391,Z1391⟩,(R u109 Z2321 109),(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5990,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z6946,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2526 49),Z3454⟩,⟨⟨(R u20 Z997 20),Z6172,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1857 100),Z7206,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2756,Z3732⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4967 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z6470 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R Z7652 u24 24),Z2197,Z2197⟩,Z2966⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z5552,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1411,Z6668,Z1411,Z1411⟩,(R u109 Z2356 109),Z3202⟩,⟨⟨(R Z745 u16 16),Z6022,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),(R Z6977 u24 24),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2575,Z3531⟩,⟨⟨(R Z1116 u24 24),Z6220,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7334 u24 24),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2777,Z3799⟩⟩,⟨⟨⟨(R u20 (R u8 Z153 8) 20),(R (R Z4993 u12 12) u76 76),(R u20 (R u8 Z153 8) 20),(R u20 (R u8 Z153 8) 20)⟩,⟨Z1336,Z6506,Z1336,Z1336⟩,⟨Z2239,Z7844,Z2239,Z2239⟩,Z2997⟩,⟨⟨(R Z482 u12 12),(R (R Z5792 u39 39) u103 103),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1484 93),Z6734,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2395 45),(R u64 Z3272 64)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6072,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1649 80),(R Z7083 u24 24),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2613 113),Z3595⟩,⟨⟨Z1140,Z6280,Z1140,Z1140⟩,⟨Z1968,(R Z7502 u24 24),Z1968,Z1968⟩,Z2818,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4915 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,(R Z6404 u24 24),Z1181,Z1181⟩,⟨(R u109 Z2110 109),Z7531,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u64 Z2854 64)⟩,⟨⟨Z290,(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),Z290,Z290⟩,⟨Z1369,Z6564,Z1369,Z1369⟩,(R u45 Z2303 45),Z3051⟩,⟨⟨Z551,Z5960,Z551,Z551⟩,⟨(R u29 Z1505 29),Z6885,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3393⟩,⟨⟨Z953,Z6132,Z953,Z953⟩,⟨(R u100 Z1845 100),(R Z7116 u24 24),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u113 Z2719 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4952 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6440,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2177,Z7559,Z2177,Z2177⟩,(R Z2891 u128 128)⟩,⟨⟨Z343,(R (R Z5053 u12 12) u76 76),Z343,Z343⟩,⟨Z1395,Z6620,Z1395,Z1395⟩,(R u109 Z2325 109),(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z671,Z5998,Z671,Z671⟩,⟨Z1553,Z6951,Z1553,Z1553⟩,(R u49 Z2531 49),Z3460⟩,⟨⟨(R u20 Z1004 20),(R Z6186 u24 24),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u100 Z1861 100),(R Z7227 u24 24),(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2762,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4972 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1309,(R Z6478 u24 24),Z1309,Z1309⟩,⟨Z2209,(R Z7671 u24 24),Z2209,Z2209⟩,(R Z2970 u60 60)⟩,⟨⟨Z429,(R (R Z5626 u39 39) u103 103),Z429,Z429⟩,⟨(R u20 Z1415 20),Z6682,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2360 109),(R Z3208 u128 128)⟩,⟨⟨(R u80 Z756 80),Z6036,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1591 93),Z7016,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2579 49),Z3540⟩,⟨⟨Z1120,Z6244,Z1120,Z1120⟩,⟨Z1936,Z7371,Z1936,Z1936⟩,Z2782,Z3821⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4998 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1345,Z6514,Z1345,Z1345⟩,Z2243,(R Z3021 u60 60)⟩,⟨⟨Z492,Z5801,Z492,Z492⟩,⟨(R u93 Z1488 93),Z6793,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2412 109),(R u64 Z3279 64)⟩,⟨⟨(R u20 Z894 20),Z6080,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1734 u33 33) u36 36),Z7087,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R u113 Z2617 113),Z3615⟩,⟨⟨Z1145,Z6358,Z1145,Z1145⟩,⟨Z1973,(R Z7506 u24 24),Z1973,Z1973⟩,Z2831,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4922 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,Z6412,Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z7536,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2869⟩,⟨⟨(R Z295 u72 72),(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,Z6580,Z1380,Z1380⟩,(R u109 Z2313 109),(R u124 Z3086 124)⟩,⟨⟨(R Z560 u76 76),Z5968,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1509 29),(R Z6905 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2511 113),Z3413⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6146,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u100 Z1849 100),Z7139,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2742,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4957 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z6454 u24 24),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2184,Z7580,Z2184,Z2184⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5176,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1402,Z6636,Z1402,Z1402⟩,(R u45 Z2331 45),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z696,Z6006,Z696,Z696⟩,⟨(R u29 Z1557 29),(R Z6959 u24 24),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2552 113),Z3465⟩,⟨⟨Z1042,Z6200,Z1042,Z1042⟩,⟨(R u100 Z1865 100),(R Z7308 u24 24),(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2769,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4978 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R Z6486 u24 24),Z1322,Z1322⟩,⟨Z2223,Z7725,Z2223,Z2223⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z446 65),Z5637,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1443 124),Z6694,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2364 109),(R Z3258 u128 128)⟩,⟨⟨Z776,Z6052,Z776,Z776⟩,⟨(R u93 Z1595 93),Z7049,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2589 49),Z3572⟩,⟨⟨Z1125,Z6252,Z1125,Z1125⟩,⟨Z1947,Z7490,Z1947,Z1947⟩,Z2786,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z6524,Z1349,Z1349⟩,(R (R (R Z2268 u12 12) u36 36) u60 60),Z3025⟩,⟨⟨(R Z506 u76 76),(R (R Z5821 u39 39) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),Z6800,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2433 u103 103),Z3318⟩,⟨⟨Z926,Z6088,Z926,Z926⟩,⟨(R u100 Z1750 100),Z7093,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u124 Z2659 124),Z3632⟩,⟨⟨Z1160,Z6370,Z1160,Z1160⟩,⟨Z2030,(R Z7510 u24 24),Z2030,Z2030⟩,(R Z2837 u103 103),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4907 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1172 u24 24),Z6375,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2051 u36 36) u39 39),Z7516,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,(R u64 Z2842 64)⟩,⟨⟨(R u8 Z259 8),(R (R Z5011 u12 12) u76 76),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1357,Z6544,Z1357,Z1357⟩,(R u124 (R u100 Z2276 100) 124),(R u124 Z3031 124)⟩,⟨⟨(R Z511 u76 76),Z5842,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1497 93),(R Z6818 u24 24),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u80 Z2479 80),Z3326⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6117,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R Z7107 u24 24),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,(R u124 (R u100 Z2668 100) 124),Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4928 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1196,Z6424,Z1196,Z1196⟩,⟨Z2151,Z7542,Z2151,Z2151⟩,Z2879⟩,⟨⟨Z300,(R (R Z5040 u12 12) u76 76),Z300,Z300⟩,⟨Z1388,Z6594,Z1388,Z1388⟩,(R u109 Z2318 109),(R u124 Z3094 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5984 u24 24),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),Z6919,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2523 49),Z3430⟩,⟨⟨(R u20 Z991 20),Z6156,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1854 100),Z7202,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2752,Z3726⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4964 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R Z6464 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z7619,Z2189,Z2189⟩,Z2946⟩,⟨⟨(R u8 Z360 8),(R (R Z5486 u39 39) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1408,Z6656,Z1408,Z1408⟩,(R u45 Z2337 45),Z3158⟩,⟨⟨(R u80 Z713 80),Z6016,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1568 29),(R Z6973 u24 24),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2557 113),Z3510⟩,⟨⟨(R u93 Z1083 93),Z6214,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1870 100),Z7313,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2774,Z3794⟩⟩,⟨⟨⟨Z139,(R (R Z4987 u12 12) u76 76),Z139,Z139⟩,⟨Z1330,Z6500,Z1330,Z1330⟩,⟨Z2236,Z7810,Z2236,Z2236⟩,(R u124 Z2987 124)⟩,⟨⟨Z465,Z5718,Z465,Z465⟩,⟨(R u29 Z1474 29),(R Z6719 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2385 45),(R u64 Z3266 64)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6064,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1643,Z7060,Z1643,Z1643⟩,(R u113 Z2604 113),Z3591⟩,⟨⟨Z1136,Z6272,Z1136,Z1136⟩,⟨Z1962,Z7495,Z1962,Z1962⟩,(R Z2813 u39 39),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4912 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1178,Z6394,Z1178,Z1178⟩,⟨(R u100 Z2073 100),Z7525,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u64 Z2848 64)⟩,⟨⟨Z267,(R (R Z5025 u12 12) u76 76),Z267,Z267⟩,⟨Z1362,Z6554,Z1362,Z1362⟩,(R u124 (R u100 Z2285 100) 124),(R u124 Z3035 124)⟩,⟨⟨(R Z534 u12 12),Z5954,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1502 29),Z6833,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2492 49),Z3337⟩,⟨⟨(R u20 Z941 20),(R Z6124 u24 24),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1800 100),(R Z7111 u24 24),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2708 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4933 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1231,Z6432,Z1231,Z1231⟩,⟨Z2158,Z7547,Z2158,Z2158⟩,(R Z2888 u128 128)⟩,⟨⟨(R u8 Z308 8),(R (R Z5045 u12 12) u76 76),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1392,Z6610,Z1392,Z1392⟩,(R u109 Z2322 109),(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5992,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R Z6947 u24 24),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2527 49),Z3455⟩,⟨⟨(R u20 Z998 20),Z6178,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1858 100),Z7207,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2757,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4968 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R Z6472 u24 24),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R Z7653 u24 24),Z2198,Z2198⟩,(R Z2967 u60 60)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5560 u39 39) u103 103),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1412,Z6676,Z1412,Z1412⟩,(R u109 Z2357 109),(R Z3205 u128 128)⟩,⟨⟨(R Z747 u16 16),Z6024,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z6987,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2576 49),Z3533⟩,⟨⟨(R Z1117 u24 24),Z6224,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,(R Z7335 u24 24),Z1924,Z1924⟩,Z2778,Z3811⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1337,Z6508,Z1337,Z1337⟩,⟨Z2240,Z7846,Z2240,Z2240⟩,Z2999⟩,⟨⟨(R Z483 u12 12),(R (R Z5794 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),Z6735,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2398 45),(R u64 Z3273 64)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6074,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1654 u128 128),Z7084,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2614 113),Z3596⟩,⟨⟨Z1142,Z6284,Z1142,Z1142⟩,⟨Z1969,(R Z7503 u24 24),Z1969,Z1969⟩,Z2820,Z3857⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4917 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1182,Z6406,Z1182,Z1182⟩,⟨(R u109 Z2115 109),Z7532,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u64 Z2857 64)⟩,⟨⟨Z291,(R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103),Z291,Z291⟩,⟨Z1370,Z6572,Z1370,Z1370⟩,(R u45 Z2306 45),(R u124 Z3080 124)⟩,⟨⟨Z556,Z5962,Z556,Z556⟩,⟨(R u29 Z1506 29),Z6887,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2506 113),Z3395⟩,⟨⟨Z954,Z6138,Z954,Z954⟩,⟨(R u100 Z1846 100),Z7121,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u113 Z2720 113),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4953 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6444,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2178,(R Z7567 u24 24),Z2178,Z2178⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z347 u72 72),(R (R Z5056 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1396,Z6624,Z1396,Z1396⟩,(R u109 Z2326 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z693 u16 16),Z6000,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),Z6952,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),Z3462⟩,⟨⟨(R u20 Z1005 20),(R Z6188 u24 24),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1862 100),(R Z7234 u24 24),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2763,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4973 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1310,(R Z6480 u24 24),Z1310,Z1310⟩,⟨Z2212,(R Z7680 u24 24),Z2212,Z2212⟩,(R Z2972 u60 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5631 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1418 20),Z6684,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2361 109),Z3209⟩,⟨⟨(R u80 Z757 80),Z6040,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1592 93),Z7029,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2586 49),Z3542⟩,⟨⟨(R Z1121 u24 24),(R Z6246 u24 24),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1937,Z7372,Z1937,Z1937⟩,Z2783,Z3822⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5000 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1346,Z6516,Z1346,Z1346⟩,(R (R Z2263 u36 36) u60 60),(R Z3022 u60 60)⟩,⟨⟨Z502,Z5812,Z502,Z502⟩,⟨(R u93 Z1489 93),(R Z6794 u24 24),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2420 109),(R u64 Z3280 64)⟩,⟨⟨(R u20 Z896 20),Z6082,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R (R Z1735 u33 33) u36 36),Z7088,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,Z2626,Z3616⟩,⟨⟨Z1146,Z6362,Z1146,Z1146⟩,⟨Z1974,(R Z7507 u24 24),Z1974,Z1974⟩,(R Z2834 u103 103),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4923 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,Z6414,Z1190,Z1190⟩,⟨(R Z2133 u97 97),Z7537,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2870⟩,⟨⟨(R Z296 u72 72),(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1381,Z6582,Z1381,Z1381⟩,(R u109 Z2314 109),(R u124 Z3087 124)⟩,⟨⟨(R Z561 u76 76),Z5974,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1510 29),Z6906,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2512 113),Z3417⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6148,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u100 Z1850 100),Z7150,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2743,Z3715⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),Z88,Z88⟩,⟨Z1254,(R Z6456 u24 24),Z1254,Z1254⟩,⟨Z2185,Z7582,Z2185,Z2185⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5286 u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1403,Z6640,Z1403,Z1403⟩,(R u45 Z2332 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z708 80),Z6008,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),Z6962,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2553 113),Z3498⟩,⟨⟨(R u29 Z1044 29),Z6204,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1866 100),Z7309,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2770,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4980 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R Z6488 u24 24),Z1323,Z1323⟩,⟨Z2224,Z7761,Z2224,Z2224⟩,(R u124 Z2983 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5681 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1446 124),Z6696,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2365 109),(R Z3259 u128 128)⟩,⟨⟨(R u80 Z806 80),(R Z6054 u24 24),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,Z7054,Z1606,Z1606⟩,(R u49 Z2590 49),Z3574⟩,⟨⟨Z1132,Z6256,Z1132,Z1132⟩,⟨Z1948,Z7491,Z1948,Z1948⟩,Z2787,Z3843⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5005 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,Z6526,Z1353,Z1353⟩,Z2269,(R u124 Z3026 124)⟩,⟨⟨(R Z507 u76 76),(R (R Z5824 u39 39) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),(R Z6806 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2435,Z3319⟩,⟨⟨Z927,Z6094,Z927,Z927⟩,⟨(R u100 Z1751 100),(R Z7095 u24 24),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u100 Z2660 100),Z3633⟩,⟨⟨Z1167,Z6371,Z1167,Z1167⟩,⟨Z2044,Z7512,Z2044,Z2044⟩,(R Z2838 u103 103),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4908 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1173 u24 24),Z6378,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u100 Z2067 100),Z7522,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2843⟩,⟨⟨(R u8 Z261 8),(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1358,Z6548,Z1358,Z1358⟩,(R u100 Z2279 100),(R u124 Z3032 124)⟩,⟨⟨Z512,Z5858,Z512,Z512⟩,⟨(R u93 Z1498 93),(R Z6821 u24 24),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2482 u128 128),Z3327⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6120,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R Z7108 u24 24),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,(R u124 (R u100 Z2671 100) 124),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,Z6426,Z1198,Z1198⟩,⟨Z2152,Z7543,Z2152,Z2152⟩,Z2882⟩,⟨⟨(R u8 Z302 8),(R (R Z5041 u12 12) u76 76),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1389,Z6596,Z1389,Z1389⟩,(R u109 Z2319 109),(R u124 Z3098 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5986,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R Z6920 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2524 49),Z3451⟩,⟨⟨(R u20 Z992 20),Z6158,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1855 100),(R Z7203 u24 24),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2754,Z3729⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4965 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R Z6466 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2193,Z7625,Z2193,Z2193⟩,Z2952⟩,⟨⟨(R u8 Z366 8),(R (R Z5487 u39 39) u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1409,Z6660,Z1409,Z1409⟩,(R u45 Z2338 45),(R u64 Z3169 64)⟩,⟨⟨Z722,Z6018,Z722,Z722⟩,⟨(R u29 Z1569 29),(R Z6974 u24 24),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2558 113),Z3527⟩,⟨⟨(R Z1091 u81 81),Z6216,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1905 109),Z7314,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2775,Z3795⟩⟩,⟨⟨⟨Z141,(R (R Z4989 u12 12) u76 76),Z141,Z141⟩,⟨Z1332,Z6502,Z1332,Z1332⟩,⟨Z2237,Z7825,Z2237,Z2237⟩,(R u124 Z2988 124)⟩,⟨⟨Z478,Z5742,Z478,Z478⟩,⟨(R u29 Z1477 29),Z6725,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2386 45),(R u64 Z3267 64)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6068,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u80 Z1644 80),Z7062,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2605 113),Z3593⟩,⟨⟨Z1137,Z6274,Z1137,Z1137⟩,⟨Z1963,Z7496,Z1963,Z1963⟩,Z2815,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1179,(R Z6402 u24 24),Z1179,Z1179⟩,⟨(R (R Z2080 u72 72) u103 103),Z7526,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u64 Z2851 64)⟩,⟨⟨Z272,(R (R Z5027 u12 12) u76 76),Z272,Z272⟩,⟨Z1363,Z6556,Z1363,Z1363⟩,(R u45 Z2297 45),Z3038⟩,⟨⟨(R Z536 u12 12),Z5956,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1503 29),Z6857,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2496 49),Z3375⟩,⟨⟨(R u20 Z942 20),Z6126,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1811,(R Z7112 u24 24),Z1811,Z1811⟩,(R u113 Z2713 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4935 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1236,Z6434,Z1236,Z1236⟩,⟨Z2159,Z7552,Z2159,Z2159⟩,Z2889⟩,⟨⟨Z314,(R (R Z5046 u12 12) u76 76),Z314,Z314⟩,⟨Z1393,Z6612,Z1393,Z1393⟩,(R u109 Z2323 109),(R u124 Z3102 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5994,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z6949,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2528 49),Z3456⟩,⟨⟨(R u20 Z999 20),Z6182,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1859 100),Z7208,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2758,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4970 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1304 u81 81),(R Z6474 u24 24),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2199,(R Z7658 u24 24),Z2199,Z2199⟩,(R Z2968 u60 60)⟩,⟨⟨Z406,(R (R Z5562 u39 39) u103 103),Z406,Z406⟩,⟨Z1413,Z6678,Z1413,Z1413⟩,(R u109 Z2358 109),(R Z3206 u128 128)⟩,⟨⟨(R Z748 u16 16),Z6030,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z7003,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2577 49),Z3536⟩,⟨⟨(R Z1118 u24 24),Z6228,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1925,(R Z7336 u24 24),Z1925,Z1925⟩,Z2780,Z3813⟩⟩,⟨⟨⟨Z194,(R (R Z4995 u12 12) u76 76),Z194,Z194⟩,⟨Z1343,Z6510,Z1343,Z1343⟩,Z2241,Z3018⟩,⟨⟨(R Z485 u12 12),(R (R Z5795 u39 39) u103 103),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1486 93),(R Z6736 u24 24),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2409 109),(R u64 Z3274 64)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6076,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1712,Z7085,Z1712,Z1712⟩,(R u113 Z2615 113),Z3613⟩,⟨⟨Z1143,Z6350,Z1143,Z1143⟩,⟨Z1971,(R Z7504 u24 24),Z1971,Z1971⟩,Z2822,Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4919 u12 12) u76 76),Z35,Z35⟩,⟨Z1183,Z6408,Z1183,Z1183⟩,⟨(R u109 Z2116 109),Z7533,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2863 u24 24)⟩,⟨⟨Z293,(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),Z293,Z293⟩,⟨Z1374,Z6574,Z1374,Z1374⟩,(R u45 Z2307 45),(R u124 Z3081 124)⟩,⟨⟨Z557,Z5964,Z557,Z557⟩,⟨(R u29 Z1507 29),(R Z6889 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2507 113),Z3397⟩,⟨⟨(R Z962 u17 17),Z6140,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u100 Z1847 100),Z7124,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2731,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4954 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1251 u72 72),(R Z6450 u24 24),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2182,(R Z7570 u24 24),Z2182,Z2182⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5158,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1400,Z6632,Z1400,Z1400⟩,(R u109 Z2328 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z694 u16 16),Z6002,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z6953,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3463⟩,⟨⟨(R u20 Z1009 20),Z6190,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u100 Z1863 100),Z7285,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2764,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4975 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R Z6482 u24 24),Z1316,Z1316⟩,⟨Z2219,Z7706,Z2219,Z2219⟩,(R u124 Z2973 124)⟩,⟨⟨(R u65 Z440 65),Z5634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1424 20),Z6690,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2362 109),(R u64 Z3216 64)⟩,⟨⟨(R u80 Z758 80),Z6045,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),Z7039,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2587 49),Z3564⟩,⟨⟨Z1122,(R Z6248 u24 24),Z1122,Z1122⟩,⟨Z1940,Z7390,Z1940,Z1940⟩,Z2784,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5001 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z6518,Z1347,Z1347⟩,(R (R (R Z2266 u12 12) u36 36) u60 60),(R Z3023 u60 60)⟩,⟨⟨Z503,Z5816,Z503,Z503⟩,⟨(R u93 Z1490 93),Z6795,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2421 109),(R u64 Z3284 64)⟩,⟨⟨Z900,Z6084,Z900,Z900⟩,⟨(R (R Z1736 u33 33) u36 36),Z7089,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2628,Z3617⟩,⟨⟨Z1147,Z6366,Z1147,Z1147⟩,⟨Z1975,(R Z7508 u24 24),Z1975,Z1975⟩,Z2835,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4924 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z6416,Z1193,Z1193⟩,⟨Z2136,Z7539,Z2136,Z2136⟩,Z2873⟩,⟨⟨(R Z297 u72 72),(R (R Z5036 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1382,Z6584,Z1382,Z1382⟩,(R u109 Z2315 109),(R u124 Z3088 124)⟩,⟨⟨(R Z562 u76 76),Z5978,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),Z6909,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2515 113),Z3422⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6150,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u100 Z1851 100),Z7152,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2748,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4959 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z6458 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2186,Z7597,Z2186,Z2186⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z5288 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1404,Z6644,Z1404,Z1404⟩,(R u45 Z2333 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z709 80),Z6010,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),Z6963,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2554 113),Z3503⟩,⟨⟨(R u93 Z1070 93),Z6208,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1867 100),Z7310,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2771,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4982 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,Z6494,Z1327,Z1327⟩,⟨Z2225,Z7770,Z2225,Z2225⟩,(R u124 Z2984 124)⟩,⟨⟨(R u65 Z452 65),(R (R Z5686 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1452 124),Z6704,(R u124 Z1452 124),(R u124 Z1452 124)⟩,Z2381,(R Z3260 u128 128)⟩,⟨⟨(R u80 Z807 80),(R Z6056 u24 24),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7055,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2591 49),Z3575⟩,⟨⟨Z1133,Z6258,Z1133,Z1133⟩,⟨Z1950,Z7492,Z1950,Z1950⟩,Z2796,Z3847⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5006 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1354,Z6528,Z1354,Z1354⟩,(R u124 Z2271 124),(R u124 Z3028 124)⟩,⟨⟨(R Z508 u76 76),(R (R Z5827 u39 39) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1494 93),Z6807,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u64 Z2452 64),Z3320⟩,⟨⟨Z928,Z6096,Z928,Z928⟩,⟨(R Z1763 u97 97),Z7096,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u124 (R u100 Z2662 100) 124),Z3635⟩,⟨⟨(R Z1169 u24 24),Z6372,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u8 Z2045 8),Z7513,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z2839 u103 103),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23640 ok23640)
