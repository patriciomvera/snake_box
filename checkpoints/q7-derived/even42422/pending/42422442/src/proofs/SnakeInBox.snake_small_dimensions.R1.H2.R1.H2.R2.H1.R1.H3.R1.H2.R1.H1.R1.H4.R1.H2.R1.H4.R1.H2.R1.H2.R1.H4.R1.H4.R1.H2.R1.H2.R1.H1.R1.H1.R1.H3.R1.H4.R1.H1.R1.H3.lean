import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099733975230) (lf 1130517868833275972) (lf 57349)) (node (lf 2080612377) (lf 13087522846) (lf 7305739396888977145876) (lf 2080612377)) (node (lf 12819292335) (lf 98966515908636) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 112162266251316) (lf 6241820701) (lf 6241820701))) (node (node (lf 2751537159) (lf 3309863) (lf 9076428662987640897544) (lf 2751537159)) (node (lf 11745452171) (lf 963875879145463872) (lf 9076843009546522525732) (lf 11745452171)) (node (lf 57730333745223) (lf 783713201815928862) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 123158187999296) (lf 1990851) (lf 1990851))) (node (node (lf 663561) (lf 3539285) (lf 9076842994153359736840) (lf 663561)) (node (lf 93091568025198314593337364) (lf 702645107438092312) (lf 1062957271447437380) (lf 93091568025198314593337364)) (node (lf 8707854109071898132620) (lf 1144014369366392872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 138002668584987) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782210711) (lf 3383707) (lf 1062926485121859596) (lf 118209782210711)) (node (lf 106115288719513) (lf 10201186328) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232775720983) (lf 954857684640317484) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664576181) (lf 882786895388696596) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1335435) (lf 141304224555201) (lf 1153059506604736582) (lf 1335435)) (node (lf 6510092313) (lf 900814488306475052) (lf 7674584207470803320854) (lf 6510092313)) (node (lf 581699) (lf 918820091125661724) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 9372080995515052818484) (lf 6510338135) (lf 6510338135))) (node (node (lf 2885804043) (lf 3473717) (lf 666607517547266056) (lf 2885804043)) (node (lf 15906218149) (lf 1144024264971190339) (lf 8560172046994641551398) (lf 15906218149)) (node (lf 110514274869385) (lf 7527136360068471586846) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 9298113886230101524552) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 9076437672385918910476) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 7895918115857467949080) (lf 9076861042636729712710) (lf 9002857884217955877012)) (node (lf 44535523156041) (lf 954875276826345512) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906480301) (lf 137997836812296) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677893641) (lf 900803493190197272) (lf 6789140487533087719438) (lf 1677893641)) (node (lf 94905178124558540946620442) (lf 6641539521041959993372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951430) (lf 98967723868206) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13798700558169410289718) (lf 1130517865746268182) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 138005084799064) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 11677491246) (lf 9002758795676143108132) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 9298113862040845713436) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 1008906378532208694) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049483) (lf 3408193) (lf 8707610875103090622472) (lf 95118293049483)) (node (lf 11745452175) (lf 1597518) (lf 9076897053841562697766) (lf 11745452175)) (node (lf 5302214667) (lf 10603839518) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 9371900864724097204300) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626117) (lf 3260777) (lf 9445471633052583362572) (lf 99516339626117)) (node (lf 135802102669491) (lf 783709903281045528) (lf 1153056753127964760) (lf 135802102669491)) (node (lf 14430150867) (lf 6715398563727063498796) (lf 14430150867) (lf 14430150867)) (node (lf 17248936169) (lf 1130512367516958732) (lf 17248936169) (lf 17248936169))) (node (node (lf 101165338640532) (lf 774708756574732316) (lf 828740402667782158) (lf 101165338640532)) (node (lf 4362575917) (lf 900805692213231644) (lf 4362575917) (lf 4362575917)) (node (lf 103971162662587912732344344) (lf 109962840309806) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 936838892849070116) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 1130538762373087342) (lf 2617368583)) (node (lf 1035927981061849222) (lf 900819985864613942) (lf 8560181053094384680996) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 1008893184392364062) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 112163071557696) (lf 942183) (lf 942183))) (node (node (lf 96217938911371) (lf 3457353) (lf 891787498916200456) (lf 96217938911371)) (node (lf 3691421747) (lf 1144031961552699459) (lf 1044936275599753272) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 954857684640038952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731139051561) (lf 16912449614) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 84023517546408279848181778) (lf 3162487) (lf 9445561705045130936332) (lf 84023517546408279848181778)) (node (lf 9076653869361651925142) (lf 864774696573861912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974708232082422267924) (lf 864785691690139692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153052362330144976) (lf 1130511268139532302) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 121506572181645) (lf 1144003926019784732) (lf 1107963581578280974) (lf 121506572181645)) (node (lf 16980091037) (lf 7895981168451274506268) (lf 16980091037) (lf 16980091037)) (node (lf 1810587) (lf 123156980039726) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 1130534359494672422) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 548871) (lf 70927023841377) (lf 1130534361507938372) (lf 548871)) (node (lf 253977) (lf 1144021518340046878) (lf 8560172037099036901396) (lf 253977)) (node (lf 17114325167) (lf 7822239228152575868956) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 12080234548) (lf 15101305045) (lf 15101305045))) (node (node (lf 4899282953) (lf 3391789) (lf 6789041405042750504968) (lf 4899282953)) (node (lf 59926403915789) (lf 12886237248) (lf 9445831934216913190948) (lf 59926403915789)) (node (lf 57729796874309) (lf 9371729702649489375262) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 139650862661696) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3473751) (lf 9445831918823750402056) (lf 10134659219)) (node (lf 134702322573461) (lf 702645109988229144) (lf 9076843027138708570180) (lf 134702322573461)) (node (lf 61028331806791) (lf 1008911876090232872) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788191944845590604) (lf 1130484879457419272) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7896026205551489900678) (lf 3506559) (lf 9076842996352382992396) (lf 7896026205551489900678)) (node (lf 105565532897432) (lf 116558433779736) (lf 105565532897432) (lf 105565532897432)) (node (lf 65426781003799) (lf 8265096202707324796972) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980628) (lf 1130517865612050452) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1044949473161969744) (lf 7158066364012550996100)) (node (lf 319523) (lf 1008900885470511148) (lf 7674728322658879438870) (lf 319523)) (node (lf 1630403) (lf 112160655638556) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 9298023804341949300790) (lf 6376054863) (lf 6376054863))) (node (node (lf 13624254603) (lf 3473719) (lf 6789140484234552836104) (lf 13624254603)) (node (lf 130303739076749) (lf 963882476215304259) (lf 936839987864404006) (lf 130303739076749)) (node (lf 128107132035269) (lf 105563719991326) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 9298167929425630068808) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321931657363) (lf 3473761) (lf 8559955859918876213260) (lf 86321931657363)) (node (lf 65424767508519) (lf 9371657641756916432920) (lf 1153035862406791248) (lf 65424767508519)) (node (lf 6510223439) (lf 639016) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 1130534357481406472) (lf 1957999) (lf 1957999))) (node (node (lf 48929945329673) (lf 963853888912908312) (lf 738668410120208398) (lf 48929945329673)) (node (lf 1548443) (lf 711654508266242076) (lf 1548443) (lf 1548443)) (node (lf 1108007568553853078) (lf 7822239238048180518958) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323415) (lf 1130534358420930582) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 1130534363923857512) (lf 10000375941)) (node (lf 1026915284114751620) (lf 918833285130903604) (lf 7305739405685070168100) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 9298167905236374257692) (lf 125908377247941) (lf 125908377247941)) (node (lf 8657838169) (lf 8265105215404137693238) (lf 8657838169) (lf 8657838169))) (node (node (lf 112711552966797) (lf 3195205) (lf 7305739390291907379208) (lf 112711552966797)) (node (lf 12819226767) (lf 1008922871206674499) (lf 882806687940509752) (lf 12819226767)) (node (lf 1679437) (lf 116558836432926) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 9298167931624653324364) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957885309074) (lf 3244397) (lf 8560036924712169029644) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 9371729699350954491928) (lf 9445840978799563292776) (lf 101717107859607)) (node (lf 14430134419) (lf 7084360466799689891884) (lf 14430134419) (lf 14430134419)) (node (lf 2105583) (lf 1130531059214909452) (lf 2105583) (lf 2105583))) (node (node (lf 237595) (lf 864776894858919964) (lf 882783598196326414) (lf 237595)) (node (lf 8389107765) (lf 1008892084880736284) (lf 8389107765) (lf 8389107765)) (node (lf 12691792317210304249880) (lf 9298077843139431333934) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056427) (lf 1130531060825522212) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 1153059509825962102) (lf 4765048839)) (node (lf 57727112241189) (lf 13087719478) (lf 936838888352776228) (lf 57727112241189)) (node (lf 963880284776317062) (lf 6420241643651337650206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892581) (lf 963875879145553984) (lf 1892581) (lf 1892581))) (node (node (lf 95667109314694) (lf 3457357) (lf 936823495189987336) (lf 95667109314694)) (node (lf 12282388627) (lf 1135030262339436640) (lf 9003056044246666379320) (lf 12282388627)) (node (lf 112713566560397) (lf 819754091852234792) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282128667113555558440) (lf 9371909876321398472788) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834835) (lf 3342711) (lf 8560172032700990390284) (lf 100615582834835)) (node (lf 1515577) (lf 9298023787849274884120) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 105564659515436) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 1130531059349127182) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651873420) (lf 819741998096760862) (lf 9445840929321540042766) (lf 990895282651873420)) (node (lf 4362592303) (lf 6715398554930970476572) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 139649654702126) (lf 1728715) (lf 1728715)) (node (lf 69826975227999) (lf 1130511270958104632) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1204357) (lf 17249067261) (lf 1153059506470518852) (lf 1204357)) (node (lf 794655) (lf 112163272884264) (lf 936830092259754004) (lf 794655)) (node (lf 11806492703664705601592) (lf 7527136358968959959068) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 14832804045) (lf 9298113875234985246772) (lf 14832804045) (lf 14832804045))) (node (node (lf 83572078723204) (lf 3359023) (lf 8559928836122088685576) (lf 83572078723204)) (node (lf 11068532865973856059404) (lf 1144019869408149568) (lf 7674674288259443916838) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 98966650126366) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 112163608428616) (lf 7047258149) (lf 7047258149))) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 6124958620587021942796) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 9371648634557661675544) (lf 936857580050448454) (lf 101716973625493)) (node (lf 61028197523471) (lf 109956397858856) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726093) (lf 747672307484549128) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759301653) (lf 878288798956634136) (lf 9445840928222028414988) (lf 31337759301653)) (node (lf 1007677) (lf 9298167903037351002136) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151126) (lf 117659287601196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 1130534358286712852) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 1130537660848177232) (lf 2483101701)) (node (lf 1368227) (lf 1135001672419401772) (lf 936831191771381782) (lf 1368227)) (node (lf 46734412161093) (lf 963856087936253980) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 109963377180726) (lf 6375989279) (lf 6375989279))) (node (node (lf 1155085) (lf 3359035) (lf 8560027915313891016712) (lf 1155085)) (node (lf 61026049810471) (lf 1135019264605519939) (lf 9445669805729839185958) (lf 61026049810471)) (node (lf 1044949476249747652) (lf 109961766567966) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15369543845) (lf 954875276826361932) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525670547) (lf 3162467) (lf 6125057699778824273932) (lf 117108525670547)) (node (lf 34638307581975) (lf 7084324427007554584600) (lf 9076861048134287851600) (lf 34638307581975)) (node (lf 6510223433) (lf 1135023662652096552) (lf 6510223433) (lf 6510223433)) (node (lf 13503584176538450182190) (lf 1130481581190922252) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5973155865) (lf 10939990040) (lf 9076536752677232869390) (lf 5973155865)) (node (lf 2056383) (lf 86871887822876) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 864786791201767470) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050111280365782) (lf 747687700647411739) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 1130534364192292972) (lf 13221666949)) (node (lf 30239724216359) (lf 1008905283517022260) (lf 9002839860469435924516) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9372080982320913285148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095056) (lf 138550679928886) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 918828892453707914) (lf 3342661) (lf 8707691939896383438856) (lf 918828892453707914)) (node (lf 131403384938639) (lf 1135023662652096579) (lf 891813887195267128) (lf 131403384938639)) (node (lf 59928820162629) (lf 9298167906335885885470) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 9372081008709192351820) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 3285391) (lf 7231952416195958210572) (lf 1237015)) (node (lf 135801968418983) (lf 810731501045317656) (lf 9445840985396633059444) (lf 135801968418983)) (node (lf 64327403610181) (lf 98967589650476) (lf 64327403610181) (lf 64327403610181)) (node (lf 1941737) (lf 1130538755796418572) (lf 1941737) (lf 1941737))) (node (node (lf 1269907) (lf 954848888547205148) (lf 8560181040999756775438) (lf 1269907)) (node (lf 12953559221) (lf 6420241642551826022428) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 11677581358) (lf 778323) (lf 778323)) (node (lf 114852675792889672658419772) (lf 1153059504323035172) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 6789032397843495747592) (lf 13355786375)) (node (lf 31338833158153) (lf 900825483422752832) (lf 9002947946860493013028) (lf 31338833158153)) (node (lf 1646665) (lf 774706002561171486) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1144019866924728384) (lf 1876131) (lf 1876131))) (node (node (lf 122893) (lf 3457359) (lf 9076734907762302648328) (lf 122893)) (node (lf 64325255864371) (lf 16912769148) (lf 7674737355146901635140) (lf 64325255864371)) (node (lf 121510062301325) (lf 1008905279020367912) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542600) (lf 9372081013107238862932) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171548823) (lf 3375485) (lf 9002902897670079692812) (lf 118208171548823)) (node (lf 35737953558569) (lf 918817892102406168) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364932) (lf 8265042159511796252716) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 1130537656418992142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572064459407374) (lf 918821190502998046) (lf 7674584206371291693076) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 8264925057125391384604) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 864790089736650804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186097745982) (lf 1130531062167699512) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 1130533262130511942) (lf 1204359)) (node (lf 794653) (lf 548904) (lf 9076843000750429503508) (lf 794653)) (node (lf 17248559293) (lf 105563585773596) (lf 17248559293) (lf 17248559293)) (node (lf 14832738461) (lf 123157382692916) (lf 14832738461) (lf 14832738461))) (node (node (lf 109961364447366) (lf 3522863) (lf 9076437670186895654920) (lf 109961364447366)) (node (lf 15906218155) (lf 963880277192015939) (lf 8781478932684030279718) (lf 15906218155)) (node (lf 57730333745161) (lf 8264961087021922041886) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 1144024264971239496) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190542357) (lf 3391835) (lf 639588118806249484) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 6641539518842936737816) (lf 1098987168514900038) (lf 6936804533563976614036)) (node (lf 100949364644900102929465358) (lf 13422362664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 1130512367248523272) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972893719) (lf 810731500307120152) (lf 7674521152677973508110) (lf 5972893719)) (node (lf 417835) (lf 9372080980121890029592) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 138550008840236) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975162455) (lf 1130494776001740822) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 138004279394392) (lf 4630618117)) (node (lf 29140078370853) (lf 954858784151855150) (lf 7305658340891777351716) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 1144000075715428380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321375) (lf 112162400469046) (lf 15101321375) (lf 15101321375))) (node (node (lf 3020136461) (lf 3506491) (lf 7305658325498614562824) (lf 3020136461)) (node (lf 11142328842320922066958) (lf 117653516173379) (lf 8707908129171172032550) (lf 11142328842320922066958)) (node (lf 1044949476249747592) (lf 112160789856286) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047274567) (lf 1144026463994495052) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525703317) (lf 3342691) (lf 738667310608580620) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 9297933715856727310360) (lf 1108013059601662040) (lf 93696104730989123407855638)) (node (lf 15101206733) (lf 1144037459110920232) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 747674506507804684) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715094462601) (lf 1134990677303123992) (lf 7674593210272011567118) (lf 101715094462601)) (node (lf 2056347) (lf 783712100156768284) (lf 2056347) (lf 2056347)) (node (lf 53332287332425) (lf 9298023799943902789678) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050110474928310) (lf 1130511269615927332) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 1108015258960576620) (lf 1543577607)) (node (lf 100617059360903) (lf 1135006073083625524) (lf 8560172045895129923620) (lf 100617059360903)) (node (lf 47834058006599) (lf 864777994169024542) (lf 47834058006599) (lf 47834058006599)) (node (lf 140752589652176) (lf 109964048269376) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 5301854223) (lf 3260743) (lf 7674728314962298044424) (lf 5301854223)) (node (lf 1581231) (lf 14362001443) (lf 8560226100085774745656) (lf 1581231)) (node (lf 59928551661581) (lf 9372080983420424912926) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1144031961552699470) (lf 16577781927) (lf 16577781927))) (node (node (lf 47830836371463) (lf 3178869) (lf 8560117989505461846028) (lf 47830836371463)) (node (lf 135802505322647) (lf 7084369463003828371480) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135043605) (lf 7822239236948668891180) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248886993) (lf 1130493675953225742) (lf 17248886993) (lf 17248886993))) (node (node (lf 4093878293) (lf 10469531676) (lf 9002947934765865107470) (lf 4093878293)) (node (lf 12685058205) (lf 7379472334386467536924) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 116559910174766) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 1130517866820010022) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 8559919828922833928200) (lf 11208417415)) (node (lf 10920724715757726105608) (lf 105558351306816) (lf 1098968476817227812) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 9371720695450234617886) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 9371900858127027437632) (lf 1892515) (lf 1892515))) (node (node (lf 663567) (lf 3375445) (lf 1107960283043397640) (lf 663567)) (node (lf 64325255864341) (lf 17046683715) (lf 9445624786226239815748) (lf 64325255864341)) (node (lf 130305886822541) (lf 100060793061416) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 138553498501216) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488019) (lf 3473789) (lf 9002947933666353479692) (lf 100615985488019)) (node (lf 11511056563710617518104) (lf 9298077831044803428376) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002017000365523092) (lf 7896125292435443646508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781667380) (lf 1130485979774369812) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 999886538786652302) (lf 1008895937332641822) (lf 7305658332095684329492) (lf 999886538786652302)) (node (lf 8523341855) (lf 7527082315773431414812) (lf 8523341855) (lf 8523341855)) (node (lf 8389402717) (lf 8265042163909842763828) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388959) (lf 1130538758749208632) (lf 140204310388959) (lf 140204310388959)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099197104318) (lf 138001863344196) (lf 155653)) (node (lf 253981) (lf 1134996726899245086) (lf 828743701202665492) (lf 253981)) (node (lf 12819292319) (lf 9371756723147742019612) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 9371864822732938641460) (lf 8389369933) (lf 8389369933))) (node (node (lf 2751537157) (lf 3326247) (lf 9445363544462503018504) (lf 2751537157)) (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 9445777891021384646692) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 8264925058224903012382) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 9298167925027583557696) (lf 1990819) (lf 1990819))) (node (node (lf 1225023080049508360) (lf 3359063) (lf 9445777875628221857800) (lf 1225023080049508360)) (node (lf 93091568025198314593222676) (lf 6346382606463792283672) (lf 1107993268392230980) (lf 93091568025198314593222676)) (node (lf 8707854107422429315212) (lf 900825483422728232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 16845045787) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 1098955282677694476) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 1134990677303214104) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426915254343) (lf 1008900880974069804) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 1130511268542185492) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597579) (lf 17248821441) (lf 114355115524123) (lf 1597579)) (node (lf 794689) (lf 94563235029036) (lf 738672808166719510) (lf 794689)) (node (lf 614467) (lf 7822338307344378200092) (lf 614467) (lf 614467)) (node (lf 6510338127) (lf 7527136373262611120182) (lf 6510338127) (lf 6510338127))) (node (node (lf 5033287691) (lf 3522869) (lf 6124994647185017716744) (lf 5033287691)) (node (lf 12684992653) (lf 112155421147203) (lf 7674737338654227218470) (lf 12684992653)) (node (lf 128107132035271) (lf 864777995108745246) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 8265105225299742343240) (lf 15638241477) (lf 15638241477))) (node (node (lf 83418980840616371656237074) (lf 3375457) (lf 7305577262904345001996) (lf 83418980840616371656237074)) (node (lf 9002857885867424645268) (lf 8264852997332330070040) (lf 1044949469739286608) (lf 9002857885867424645268)) (node (lf 53331750412365) (lf 1008918473160097832) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 1044920334828765192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410069) (lf 918817891968114712) (lf 7231862345302922264590) (lf 3825410069)) (node (lf 1564861) (lf 6715326497336932417564) (lf 1564861) (lf 1564861)) (node (lf 999917328870719638) (lf 7084369475098456277038) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421719) (lf 137998776336406) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 138005219033176) (lf 10000343173)) (node (lf 125905692565637) (lf 1135002771931029550) (lf 9076545771971115532324) (lf 125905692565637)) (node (lf 125907840344261) (lf 117658213859356) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338137) (lf 12214452278) (lf 6510338137) (lf 6510338137))) (node (node (lf 112710479093899) (lf 3522881) (lf 9002758780282980319240) (lf 112710479093899)) (node (lf 12819226791) (lf 138549404860494) (lf 9445840942515679576102) (lf 12819226791)) (node (lf 15772262603) (lf 1134993975838097438) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 8265105227498765598796) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670533) (lf 3309929) (lf 7231871351402665394188) (lf 117108525670533)) (node (lf 105015777091751) (lf 8264925054926368129048) (lf 9076861061328427384936) (lf 105015777091751)) (node (lf 16309199059) (lf 783720898397323308) (lf 16309199059) (lf 16309199059)) (node (lf 16040927441) (lf 1130517865075179532) (lf 16040927441) (lf 16040927441))) (node (node (lf 828746454143238280) (lf 774704902311346204) (lf 8560117990604973473806) (lf 828746454143238280)) (node (lf 8389140541) (lf 918820090991149084) (lf 8389140541) (lf 8389140541)) (node (lf 12691792317210438565912) (lf 918829986730311726) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2072827) (lf 936838890701586468) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 1153059509289091182) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 918834384642531382) (lf 9002902910864219226148) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 10603528222) (lf 127008023060679) (lf 127008023060679)) (node (lf 843843) (lf 9298077853035035983936) (lf 843843) (lf 843843))) (node (node (lf 96217938911367) (lf 3375437) (lf 8560181037701221892104) (lf 96217938911367)) (node (lf 12282405043) (lf 15033720928) (lf 1098979471933505592) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 1008900880973791272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621353597059760200) (lf 17046683726) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 7305793435686459179020) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 7822284261949826400280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726246480931749908) (lf 7822284272944942678060) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 1130512367651176462) (lf 1990771) (lf 1990771))) (node (node (lf 846763051944411276) (lf 1144000075715338268) (lf 8781695092272004923406) (lf 846763051944411276)) (node (lf 9298023808193998979228) (lf 8264916049926136627228) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827027) (lf 9298167915131978907694) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 1130537658029604902) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841345) (lf 1098986069003108379) (lf 77978150488493595035746308)) (node (lf 4362330137) (lf 105564055535656) (lf 9076680871163843870740) (lf 4362330137)) (node (lf 17114325151) (lf 8264961085922410414108) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1144013269854961716) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869319544422404) (lf 3440941) (lf 7305550239107557474312) (lf 79791760605869319544422404)) (node (lf 11068316684945203691532) (lf 12885450816) (lf 9445840941416167948324) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 7084360459103108497438) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 9372081002112122585152) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013707411) (lf 3490135) (lf 9445840926023005159432) (lf 12013707411)) (node (lf 103916265447589) (lf 7822122132363240767512) (lf 9076861041537218084932) (lf 103916265447589)) (node (lf 44535523106831) (lf 12885426216) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788191944845590572) (lf 1130485978969063432) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7896026205551422750854) (lf 3539327) (lf 9003074034455920082956) (lf 7896026205551422750854)) (node (lf 105565532881048) (lf 8265105198911463276568) (lf 105565532881048) (lf 105565532881048)) (node (lf 65426780905495) (lf 116559775957036) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 137998642118676) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1089541) (lf 3195139) (lf 1130531063778312272) (lf 1089541)) (node (lf 352291) (lf 1008900880973979692) (lf 8560172038198548529174) (lf 352291)) (node (lf 1663171) (lf 9298077833243826683932) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 9371810780636921724982) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 3178809) (lf 7305649318299359805448) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1008918473160097859) (lf 8560226090190170095654) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 9298023791147809767454) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 9371954905720602493000) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190675) (lf 3490145) (lf 9002677717688710758412) (lf 99516071190675)) (node (lf 65424767508503) (lf 1008889885857480728) (lf 8707908152260916215888) (lf 65424767508503)) (node (lf 53331750395977) (lf 139646433083432) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 1130537656016338952) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 48932092846101) (lf 1008895936929988632) (lf 8560027918612425900046) (lf 48932092846101)) (node (lf 2056381) (lf 7822131141761518780444) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 8264961095818015064110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 1130537656955863062) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 1130537662458789992) (lf 11074117765)) (node (lf 1026919682161262724) (lf 98961281540148) (lf 7674674287159932289060) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 9371954881531346681884) (lf 117111747289221) (lf 117111747289221)) (node (lf 8657838161) (lf 117659958689846) (lf 8657838161) (lf 8657838161))) (node (node (lf 774704907278172292) (lf 3227973) (lf 7674674271766769500168) (lf 774704907278172292)) (node (lf 16040452239) (lf 14228414548) (lf 8560172056890246201400) (lf 16040452239)) (node (lf 59928551710789) (lf 117658348077086) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 9371954907919625748556) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230218758660702340) (lf 3260781) (lf 8781397853597086302220) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 7084360455804573614104) (lf 9076870070726705397868) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 7527082324569524437036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958097) (lf 1130533258238197772) (lf 1958097) (lf 1958097))) (node (node (lf 253979) (lf 900805692213452828) (lf 8560172033800502018062) (lf 253979)) (node (lf 4094009373) (lf 10469310492) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 954858784151945262) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 1130534359360454692) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 5239505895649074839560) (lf 9597689991)) (node (lf 31338833174537) (lf 1135007172595253302) (lf 8560226089090658467876) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 6715389548831227346974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925349) (lf 1008911876090347584) (lf 1925349) (lf 1925349))) (node (node (lf 95668115988618) (lf 3490125) (lf 8560226073697495678984) (lf 95668115988618)) (node (lf 16308953267) (lf 1135030259721961539) (lf 9076861034940148318264) (lf 16308953267)) (node (lf 130305886871693) (lf 900818886352863272) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621353597059530792) (lf 123159530176596) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 118207768879251) (lf 3449251) (lf 9002893890470824935436) (lf 118207768879251)) (node (lf 35737953558581) (lf 9371810764144247308312) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206597) (lf 9298023798844391161900) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 1130533258372415502) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414155484147122316) (lf 864780749256523806) (lf 6125057704176870785044) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 7084333436405832597532) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 7896026217641687826484) (lf 2056403) (lf 2056403)) (node (lf 69826975227967) (lf 1130512370469748792) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1130517868967493702) (lf 1335429)) (node (lf 6510092319) (lf 116561319460904) (lf 8560226080294565445652) (lf 6510092319)) (node (lf 12953575609) (lf 864776895597117468) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 8265105214304626065460) (lf 16980353237) (lf 16980353237))) (node (node (lf 900803497552822404) (lf 3408175) (lf 8707502788712033533960) (lf 900803497552822404)) (node (lf 11068532865973856010252) (lf 1144019866924638272) (lf 828753596807315494) (lf 11068532865973856010252)) (node (lf 57730333810761) (lf 7084369466302363254814) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852630117) (lf 9371864833728054919240) (lf 7852630117) (lf 7852630117))) (node (node (lf 1220629) (lf 3293529) (lf 6789041407241773760524) (lf 1220629)) (node (lf 134702591025317) (lf 711652306692849688) (lf 8560226107782356140102) (lf 134702591025317)) (node (lf 100949364644900102929465414) (lf 954873077803057192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726061) (lf 1130494775062216712) (lf 15906726061) (lf 15906726061))) (node (node (lf 48929945346069) (lf 89620398538776) (lf 6051198666989325418510) (lf 48929945346069)) (node (lf 516147) (lf 9371954879332323426328) (lf 516147) (lf 516147)) (node (lf 103367511405016791359471638) (lf 123156845821996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041811574325428) (lf 1130537656821645332) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1130538760359821392) (lf 4630585349)) (node (lf 1400995) (lf 1144008871808360492) (lf 9076861016248450646038) (lf 1400995)) (node (lf 55531042086981) (lf 1008892084881047580) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523603999) (lf 918834384776822838) (lf 8523603999) (lf 8523603999))) (node (node (lf 3020005387) (lf 3391803) (lf 9002749773083725561864) (lf 3020005387)) (node (lf 61026049777679) (lf 1135019269370642508) (lf 1044926379995103270) (lf 61026049777679)) (node (lf 936859236700815496) (lf 918821190637289502) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1892455) (lf 1008918473160114252) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283283) (lf 3195235) (lf 6789140486433576091660) (lf 117110136283283)) (node (lf 65424633159703) (lf 7527046284777389129752) (lf 9445831958406169002064) (lf 65424633159703)) (node (lf 12396644407632502292552) (lf 1008923970718318632) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13503516619794991923246) (lf 1130484879725854732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48932092846089) (lf 10201096216) (lf 9445471634152094990350) (lf 48932092846089)) (node (lf 1466539) (lf 9297870667660967264284) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 7822284274044454305838) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365750) (lf 747687706351681572) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221798021) (lf 3293461) (lf 1130537662727225452) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1008905279020490804) (lf 9445561718239270469668) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 774706000279437342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668572) (lf 139650191573046) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 918828892453707908) (lf 3162439) (lf 9002839845076273135624) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 1135023667417153620) (lf 8560181064089500958776) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 9371954882630858309662) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1008922871206674510) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 3309935) (lf 7305739392490930634764) (lf 47830836387863)) (node (lf 135801968418967) (lf 7822230218754297856024) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972254741) (lf 9371756731943835041836) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248919761) (lf 1153059502712422412) (lf 17248919761) (lf 17248919761))) (node (node (lf 1269899) (lf 963856087936163868) (lf 9076689875064563744782) (lf 1269899)) (node (lf 12953559197) (lf 6641602571436743295004) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 1135002771931119662) (lf 778315) (lf 778315)) (node (lf 114852675792889672658288700) (lf 1130504672680280102) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 7231754255613330292744) (lf 10134610055)) (node (lf 57728185999397) (lf 918839888039215168) (lf 9076734923155465437220) (lf 57728185999397)) (node (lf 44535120453701) (lf 7895981169550786134046) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 8265096213702441074752) (lf 1925351) (lf 1925351))) (node (node (lf 5435940877) (lf 3490127) (lf 9445669789237164769288) (lf 5435940877)) (node (lf 29140480991253) (lf 16912449603) (lf 891820484265033796) (lf 29140480991253)) (node (lf 130306155323533) (lf 12080021544) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 123159664394326) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 3391869) (lf 936825694213242892) (lf 100615582834823)) (node (lf 35737953542185) (lf 7822338305145354944536) (lf 35737953542185) (lf 35737953542185)) (node (lf 990909030104334484) (lf 109962706092076) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 1130538755930636302) (lf 2007157) (lf 2007157))) (node (node (lf 105014031999119) (lf 86866653634590) (lf 738671708655091732) (lf 105014031999119)) (node (lf 8523341879) (lf 95667980976156) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 8265006135112823734324) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 1130533261190987832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 141304358772929) (lf 1130534361642156102) (lf 1335431)) (node (lf 6510092317) (lf 1597480) (lf 9076861015148939018260) (lf 6510092317)) (node (lf 17248559289) (lf 9298023790048298139676) (lf 17248559289) (lf 17248559289)) (node (lf 16980353181) (lf 9371954894725486215220) (lf 16980353181) (lf 16980353181))) (node (node (lf 109961364447364) (lf 3375413) (lf 9445372551661757775880) (lf 109961364447364)) (node (lf 130303739125901) (lf 13422362691) (lf 9445561719338782097446) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 100066161770526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 7896161336625625464904) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801155093) (lf 3440987) (lf 8559928838321111941132) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 7526983234382605828120) (lf 1107994367903858758) (lf 9002857885867424759972)) (node (lf 100949364644900102929432590) (lf 1135017065582231592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 936833943771676680) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301641) (lf 819738699561877528) (lf 9076473702282449567758) (lf 31337759301641)) (node (lf 417819) (lf 711654505716105244) (lf 417819) (lf 417819)) (node (lf 135804653068487) (lf 139649520484396) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 1130504671606538262) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 138004547862616) (lf 2483200005)) (node (lf 29140078338053) (lf 963865983540813870) (lf 7674593222366639472676) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 7896161312436369653788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 9298077847537477845046) (lf 17114587351) (lf 17114587351))) (node (node (lf 5167620109) (lf 3522875) (lf 7674593206973476683784) (lf 5167620109)) (node (lf 11142328850567594852366) (lf 123156241842254) (lf 9003056034351061729318) (lf 11142328850567594852366)) (node (lf 1044949476249731208) (lf 9298077834343338311710) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274535) (lf 8265096220299510841420) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190661) (lf 3178857) (lf 8560027917512914272268) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 9371720692151699734552) (lf 1099008059235991640) (lf 93696104730988573316399126)) (node (lf 15101206729) (lf 16912449576) (lf 15101206729) (lf 15101206729)) (node (lf 1144045712696983726) (lf 1130494775330652172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715094446217) (lf 1143997876692082712) (lf 8560036925811680657422) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 810733698323644444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287332377) (lf 9371810776238875213870) (lf 53332287332377) (lf 53332287332377)) (node (lf 9372058511608756486326) (lf 891802896575283236) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 1130538762238869612) (lf 2617319431)) (node (lf 819750800901554310) (lf 1135006070465912884) (lf 9076680879959936892964) (lf 819750800901554310)) (node (lf 98531217821735768226848834) (lf 918821190502776862) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843877) (lf 918839882334961728) (lf 843877) (lf 843877))) (node (node (lf 5301985295) (lf 3293511) (lf 882780299661443080) (lf 5301985295)) (node (lf 1581229) (lf 14362001475) (lf 8707800052675719594040) (lf 1581229)) (node (lf 100344827939109294114947140) (lf 810742494416699432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 15033172046) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447049751) (lf 3195253) (lf 8707691942095406694412) (lf 47832447049751)) (node (lf 135801968320663) (lf 8264961083723387158552) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632900) (lf 8264961094718503436332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105577) (lf 1130494775464869902) (lf 2105577) (lf 2105577))) (node (node (lf 6241361941) (lf 13087506460) (lf 9076734911060837531662) (lf 6241361941)) (node (lf 16980091061) (lf 7527046286976412385308) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 9298113871936450363438) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 137999850078246) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 8707493781512778776584) (lf 13355901063)) (node (lf 3154485291) (lf 954868685058244672) (lf 1107975676206186532) (lf 3154485291)) (node (lf 48933703852103) (lf 6715398556030482104350) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 117660629778496) (lf 1990891) (lf 1990891))) (node (node (lf 106505) (lf 3391829) (lf 1152996279988191240) (lf 106505)) (node (lf 64324987297813) (lf 17047249022) (lf 936856480538820676) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 963870381587218472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 139653010145376) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532435) (lf 3506557) (lf 9076734909961325903884) (lf 118208171532435)) (node (lf 11511056563710483300376) (lf 9371864807339775852568) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1098999269653250196) (lf 8265060173910305767468) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724904574675183108148) (lf 1130493676355878932) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999903581552459926) (lf 1008893184392585246) (lf 747678907909849108) (lf 999903581552459926)) (node (lf 12953575607) (lf 810733700068573212) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 109963242962996) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388927) (lf 1153059505665212472) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 286725) (lf 9408965512754617893054) (lf 1130531062973005892) (lf 286725)) (node (lf 4362330141) (lf 1134993975838007326) (lf 8560117993903508357140) (lf 4362330141)) (node (lf 17114325175) (lf 7084369465202851627036) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 954862082686828596) (lf 6241755165) (lf 6241755165))) (node (node (lf 2751668233) (lf 3375401) (lf 6051171642093026263048) (lf 2751668233)) (node (lf 1417261) (lf 1008911876090257472) (lf 9076861023945032040484) (lf 1417261)) (node (lf 57729259986953) (lf 95668115193886) (lf 57729259986953) (lf 57729259986953)) (node (lf 1597603) (lf 9371954901322555981888) (lf 1597603) (lf 1597603))) (node (node (lf 1204243) (lf 3408215) (lf 9076861008551869251592) (lf 1204243)) (node (lf 101716973740197) (lf 6420169582758764707864) (lf 8707908145663846449220) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 918839882200645672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 1130480481410842632) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7896026205551489900690) (lf 3441023) (lf 8707908114877520871436) (lf 7896026205551489900690)) (node (lf 105565532897460) (lf 1143997876692172824) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106488855) (lf 1135001672419491884) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 1130512368053829652) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335443) (lf 1157564759124213952) (lf 114359611883600) (lf 1335443)) (node (lf 10625756967207314882584) (lf 954857684640227372) (lf 9076536757075279380502) (lf 10625756967207314882584)) (node (lf 680003) (lf 7896125283639350624284) (lf 680003) (lf 680003)) (node (lf 8523620447) (lf 8265006136212335362102) (lf 8523620447) (lf 8523620447))) (node (node (lf 9597722763) (lf 3359031) (lf 9076473698983914684424) (lf 9597722763)) (node (lf 15906218125) (lf 112163272900684) (lf 891803991590617126) (lf 15906218125)) (node (lf 114912455614601) (lf 7822284265248361283614) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 117661166649416) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980840614172431630340) (lf 3408225) (lf 7674512144379207122956) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 86871619387416) (lf 1062963868517204048) (lf 1499191)) (node (lf 5436465229) (lf 13690830888) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 1130531058946473992) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972893717) (lf 83568118751256) (lf 7305649321597894688782) (lf 5972893717)) (node (lf 1548467) (lf 7084261378811794538524) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 7527091332868290822190) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421687) (lf 1130531059885998102) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 140754333728856) (lf 11074084997)) (node (lf 810742502000967812) (lf 864790095440904244) (lf 9445480653445977653284) (lf 810742502000967812)) (node (lf 112713432342661) (lf 9371909845535072895004) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321753) (lf 1144014369366589494) (lf 6510321753) (lf 6510321753))) (node (node (lf 95118293049477) (lf 3547567) (lf 9445480638052814864392) (lf 95118293049477)) (node (lf 11745419407) (lf 138546787237955) (lf 7305793459875714990136) (lf 11745419407)) (node (lf 13758980235) (lf 1144001175227056158) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 117661435084876) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136348821) (lf 3342697) (lf 7305658327697637818380) (lf 117110136348821)) (node (lf 105015777091735) (lf 95667712540696) (lf 9076897090125446414440) (lf 105015777091735)) (node (lf 14295916691) (lf 7822203208151649861676) (lf 14295916691) (lf 14295916691)) (node (lf 1958121) (lf 85221547114508) (lf 1958121) (lf 1958121))) (node (node (lf 101165338640520) (lf 783715955829489692) (lf 9002839848374808018958) (lf 101165338640520)) (node (lf 4094074925) (lf 85767141785628) (lf 4094074925) (lf 4094074925)) (node (lf 12691760790363645214744) (lf 7822338317239982850094) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089211) (lf 1130517866685792292) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 1153059509691744372) (lf 2617434119)) (node (lf 31338833174565) (lf 1008906383028650038) (lf 9076689887159191650340) (lf 31338833174565)) (node (lf 118210990497927) (lf 1134993975837786142) (lf 118210990497927) (lf 118210990497927)) (node (lf 942147) (lf 9371864829330008408128) (lf 942147) (lf 942147))) (node (node (lf 783713206178758790) (lf 3391821) (lf 9076689871766028861448) (lf 783713206178758790)) (node (lf 12148170899) (lf 15033172035) (lf 1107986671322464312) (lf 12148170899)) (node (lf 114912724082829) (lf 95662746484776) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621353597059760168) (lf 1144052852273938510) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 84023517546408279848181766) (lf 3277175) (lf 7674728317161321299980) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 8265006119719660945432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400518164) (lf 7896071249239915102252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913395) (lf 1130517865209397262) (lf 7986913395) (lf 7986913395))) (node (node (lf 990878240020267148) (lf 774706001822973982) (lf 9076861011850404134926) (lf 990878240020267148)) (node (lf 1564735) (lf 94568469331996) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 9371954891426951331886) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 1130538757541249062) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 70927023611969) (lf 1130537660042870852) (lf 1106053)) (node (lf 6509813785) (lf 109962102112296) (lf 891794095985967124) (lf 6509813785)) (node (lf 1581121) (lf 100066027552796) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 8265096207105371308084) (lf 16980386013) (lf 16980386013))) (node (node (lf 110511187370119) (lf 3457325) (lf 7674485120582419595272) (lf 110511187370119)) (node (lf 11068532865973856059428) (lf 13087801408) (lf 7231952430489609371686) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 7896017198347805163550) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 918844280381472840) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3178841) (lf 5534662810227242549260) (lf 12013723795)) (node (lf 103916265447573) (lf 8264843990133075312664) (lf 9445831951809099235396) (lf 103916265447573)) (node (lf 61028331806735) (lf 1144019866924613672) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 738665108095590408) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1253401) (lf 702645109250031640) (lf 9076861010750892507148) (lf 1253401)) (node (lf 499755) (lf 117657945423896) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151174) (lf 9371900847131911159852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513849524) (lf 1130531059751780372) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 872488965) (lf 3260675) (lf 1130533262801600592) (lf 872488965)) (node (lf 417827) (lf 11544059948) (lf 891795195497594902) (lf 417827)) (node (lf 1728707) (lf 9371864809538799108124) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 7896107283534492270646) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3211577) (lf 7674584199774221926408) (lf 13624270987)) (node (lf 1433647) (lf 13690830915) (lf 9002947947960004640806) (lf 1433647)) (node (lf 128106595131529) (lf 9371810767442782191646) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 138551887888456) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235091) (lf 3514795) (lf 7231799293808627335180) (lf 117108257235091)) (node (lf 30239992635415) (lf 10200875032) (lf 9003056057440805912656) (lf 30239992635415)) (node (lf 5436448841) (lf 963886874261880872) (lf 5436448841) (lf 5436448841)) (node (lf 69826438094895) (lf 1130538755527983112) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3825410057) (lf 1008889885857701912) (lf 8781388847497343172622) (lf 3825410057)) (node (lf 1564851) (lf 7895918118056491204636) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 100067235512366) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 1130538756467507222) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 1130538761970434152) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 954862087988478004) (lf 828752497295687716) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 138548935098396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194929471084095537232) (lf 123157516910646) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 918820095354028164) (lf 3260741) (lf 828737104132898824) (lf 918820095354028164)) (node (lf 96218744414351) (lf 14227767363) (lf 8707746009480191049784) (lf 96218744414351)) (node (lf 42336231399437) (lf 9298122870339612098590) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 138552156323916) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 9002758782482003574796) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 7379508360984463310872) (lf 9076897092324469669996) (lf 135802102669463)) (node (lf 1744981) (lf 7822230229749414133804) (lf 1744981) (lf 1744981)) (node (lf 17248919785) (lf 1130534357749841932) (lf 17248919785) (lf 17248919785))) (node (node (lf 1286299) (lf 918820090991370268) (lf 7674737325460087685134) (lf 1286299)) (node (lf 8389107757) (lf 1134992876326158364) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 963865983540903982) (lf 761931) (lf 761931)) (node (lf 70926889558125) (lf 1098968476816801819) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 6051162634893771505672) (lf 10134560903)) (node (lf 57728185999399) (lf 1144014369366499382) (lf 8707800041680603316260) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 7084324430306089467934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 12885540928) (lf 1990885) (lf 1990885))) (node (node (lf 95668115988614) (lf 3359055) (lf 8707800026287440527368) (lf 95668115988614)) (node (lf 8929043885775664726162) (lf 1144037461594194016) (lf 9076897063737167347768) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 918833285130780712) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621353596925313064) (lf 138552693194836) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 87421443301511) (lf 3187075) (lf 891789697939456012) (lf 87421443301511)) (node (lf 31339772813353) (lf 7822320290746845429784) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510330671253) (lf 9371810775139363586092) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 1071941932995690510) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302559) (lf 864777994370547742) (lf 7231862348601457147924) (lf 1302559)) (node (lf 8523358271) (lf 783712102304301084) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 8264961099116549947444) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634747998) (lf 1130517868027969592) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 138001997561926) (lf 1597573)) (node (lf 237593) (lf 123156241842216) (lf 1098959680724205588) (lf 237593)) (node (lf 17248559295) (lf 7822284264148849655836) (lf 17248559295) (lf 17248559295)) (node (lf 14832803997) (lf 117659824472116) (lf 14832803997) (lf 14832803997))) (node (node (lf 109960357789828) (lf 3457327) (lf 8781289765007005958152) (lf 109960357789828)) (node (lf 11611234469) (lf 918844280247222339) (lf 8560118003799113007142) (lf 11611234469)) (node (lf 48933703852041) (lf 7527091324072197799966) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693637) (lf 963880277192065096) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801122323) (lf 3342681) (lf 7305550241306580729868) (lf 46732801122323)) (node (lf 134702591025301) (lf 6346391613663047041048) (lf 9445669823322025230406) (lf 134702591025301)) (node (lf 100948774286038799349235726) (lf 963880277192015912) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 1130504670667014152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677910025) (lf 774702703288090648) (lf 6051207674188580175886) (lf 1677910025)) (node (lf 516139) (lf 138548666662936) (lf 516139) (lf 516139)) (node (lf 103367511432038389123694614) (lf 9298167914032467279916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1153002877057458196) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1153059507275825232) (lf 1409392645)) (node (lf 1466531) (lf 864786796906020910) (lf 6789149506826970382372) (lf 1466531)) (node (lf 46734412128261) (lf 10469621788) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321431) (lf 7822338321638029361206) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143932939) (lf 3440955) (lf 9445471630853560107016) (lf 42333143932939)) (node (lf 11142112669538808283150) (lf 1144026463994478659) (lf 1107976775717814310) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 7896125284738862252062) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 13690847308) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657349) (lf 3228003) (lf 7231862344203410636812) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 8264916047727113371672) (lf 9445840965605423759440) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 14362001448) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718443) (lf 675616911731638284) (lf 17114718443) (lf 17114718443))) (node (node (lf 84122774184073) (lf 13087473688) (lf 6789149494732342476814) (lf 84122774184073)) (node (lf 2056371) (lf 9371657643955939688476) (lf 2056371) (lf 2056371)) (node (lf 53332287348761) (lf 8265006131814288850990) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280234678) (lf 1130494776941264932) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1105927) (lf 3162391) (lf 1108015258624950299) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 12080930868) (lf 7305793448880598712356) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 783713199668396062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942032) (lf 9372080996614564446262) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171471) (lf 3211591) (lf 9445561702846107680776) (lf 1171471)) (node (lf 12953444525) (lf 1144030862041055299) (lf 9002902921859335503928) (lf 12953444525)) (node (lf 59928820162573) (lf 138549069316126) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 14227767374) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447000599) (lf 3342703) (lf 7674674273965792755724) (lf 47832447000599)) (node (lf 105015642742935) (lf 8264952076524132401176) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610133) (lf 7084369473998944649260) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105581) (lf 1130485979371716622) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 1008895937198424092) (lf 8560226076996030562318) (lf 1286173)) (node (lf 16980123837) (lf 6715389547731715719196) (lf 16980123837) (lf 16980123837)) (node (lf 680011) (lf 1144009971320078382) (lf 680011) (lf 680011)) (node (lf 114852675792889672121417788) (lf 1130511269750145062) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 7305541231908302716936) (lf 11208351879)) (node (lf 57727112224777) (lf 918839882200670272) (lf 9445669804630327558180) (lf 57727112224777)) (node (lf 48933166964805) (lf 8264916051025648255006) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 116561118134336) (lf 1990887) (lf 1990887))) (node (node (lf 122889) (lf 3539279) (lf 1044909887320686600) (lf 122889)) (node (lf 31339638464533) (lf 16913031292) (lf 8560181070686570725444) (lf 31339638464533)) (node (lf 130306960629957) (lf 1135006070465789992) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 138552827412566) (lf 7449960523) (lf 7449960523))) (node (node (lf 118207768879239) (lf 3416479) (lf 8560226075896518934540) (lf 118207768879239)) (node (lf 11511056563710617616408) (lf 8265060162915189489688) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1098999269653364884) (lf 918828887218683948) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 1152999578523361294) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 122606218043535) (lf 954849988058832926) (lf 8560027921910960783380) (lf 122606218043535)) (node (lf 4228243487) (lf 9297942725255005323292) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 105565196386356) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953183) (lf 1130534360702631992) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 1130537660177088582) (lf 1597575)) (node (lf 532505) (lf 864785697394393132) (lf 6789140491931134230550) (lf 532505)) (node (lf 1153027620231151800) (lf 9371810766343270563868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9298167940976408625308) (lf 138550545711156) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1138699) (lf 3391797) (lf 6789068426640514777096) (lf 1138699)) (node (lf 12684992677) (lf 13423370312) (lf 7305793449980110340134) (lf 12684992677)) (node (lf 114912455614661) (lf 9297978755151535980574) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 8265096218100487585864) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801187861) (lf 3473755) (lf 8707502790911056789516) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 711652309242986520) (lf 9003056051943247773766) (lf 9002857885867424759956)) (node (lf 100949364644899552838074382) (lf 1144024264971190312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 1130517864806744072) (lf 16980484301) (lf 16980484301))) (node (node (lf 48929945346057) (lf 864780748853870616) (lf 9445408583757311688718) (lf 48929945346057)) (node (lf 352283) (lf 6346391615862070296604) (lf 352283) (lf 352283)) (node (lf 122609976533143) (lf 9372080991117006307372) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386390102) (lf 1130511268676403222) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 138004682096728) (lf 4630683653)) (node (lf 55528894341157) (lf 1008901984982138926) (lf 747687704002871332) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 8265096193911231774748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 954863182198456374) (lf 14967038111) (lf 14967038111))) (node (node (lf 5167751181) (lf 3350935) (lf 747672310840082440) (lf 5167751181)) (node (lf 11142328850567594819598) (lf 123151745400899) (lf 9445777892120896274470) (lf 11142328850567594819598)) (node (lf 1663051) (lf 9371864810638310735902) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 116561923440716) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108257235077) (lf 3211625) (lf 8781388846397831544844) (lf 117108257235077)) (node (lf 101717107957927) (lf 7084333434206809341976) (lf 1108015258624950360) (lf 101717107957927)) (node (lf 123159329734856) (lf 17046683688) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040960233) (lf 1130504670935449612) (lf 16040960233) (lf 16040960233))) (node (node (lf 828746454143238280) (lf 711654507528044572) (lf 9002758783581515202574) (lf 828746454143238280)) (node (lf 1548349) (lf 819740897712603164) (lf 1548349) (lf 1548349)) (node (lf 48933972287513) (lf 900815588220796974) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056315) (lf 1130512369127571492) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 1153059509154873452) (lf 4764803079)) (node (lf 1035927981531652258) (lf 1144013269854871604) (lf 7674737337554715590692) (lf 1035927981531652258)) (node (lf 98531217785703672605851654) (lf 86866653413406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 7822338327135587500096) (lf 942181) (lf 942181))) (node (node (lf 43433863667727) (lf 3342663) (lf 8560172030501967134728) (lf 43433863667727)) (node (lf 12886327468) (lf 14362894422) (lf 9002947957855609290808) (lf 12886327468)) (node (lf 100344237589254090412032012) (lf 900814488306286632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 1135030259721961550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84022336846697872777953286) (lf 3277173) (lf 9002839847275296391180) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 100065759117336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 100067101294636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1908945) (lf 1130504671069667342) (lf 1908945) (lf 1908945))) (node (node (lf 85837127663780156267462668) (lf 1134996726765027356) (lf 1044913185855569934) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 774704903049543708) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 9371900848231422787630) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 1130531060959739942) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 8781280757807751200776) (lf 13356032135)) (node (lf 11745468587) (lf 954868679756505152) (lf 1153011673150980132) (lf 11745468587)) (node (lf 57729796874311) (lf 7084333437505344225310) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 9298122889031309770816) (lf 1925315) (lf 1925315))) (node (node (lf 5435924489) (lf 3424597) (lf 8707908112678497615880) (lf 5435924489)) (node (lf 93089501971846011145191444) (lf 1144052852273938499) (lf 8560226106682844512324) (lf 93089501971846011145191444)) (node (lf 8117504253868195217548) (lf 1008906378532012072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 9372081019704308629600) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488007) (lf 3539325) (lf 9445669791436188024844) (lf 100615985488007)) (node (lf 106115288719541) (lf 963853888912998424) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 112161729380396) (lf 1761367) (lf 1761367)) (node (lf 13724936101521842143284) (lf 1130494775867523092) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 999903581552459918) (lf 10940039198) (lf 8560036929110215540756) (lf 999903581552459918)) (node (lf 12953575583) (lf 7822230220953321111580) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 918833285265195060) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 891820483057057819) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155655) (lf 2105473) (lf 1130533261996294212) (lf 155655)) (node (lf 6509813789) (lf 1144001175226966046) (lf 7305793440084505690132) (lf 6509813789)) (node (lf 12819226783) (lf 7527091322972686172188) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1008905279020580916) (lf 8389369885) (lf 8389369885))) (node (node (lf 4899151881) (lf 3375405) (lf 6124958618387998687240) (lf 4899151881)) (node (lf 59926403964965) (lf 12885426211) (lf 9076897052742051069988) (lf 59926403964965)) (node (lf 48933703852101) (lf 9297942726354516951070) (lf 48933703852101) (lf 48933703852101)) (node (lf 8929278100447367282850) (lf 138551351017536) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1543675923) (lf 3424599) (lf 9076897037348888281096) (lf 1543675923)) (node (lf 101716973740181) (lf 7526974227183351070744) (lf 9003056050843736145988) (lf 101716973740181)) (node (lf 61028331806795) (lf 105558351282216) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792233005) (lf 1130481580922486792) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 9003056020057410568204) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 8265096191712208519192) (lf 101717040857240) (lf 101717040857240)) (node (lf 65426915254295) (lf 1144008871808450604) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 936830091722448916) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597587) (lf 3162371) (lf 138002668650576) (lf 1597587)) (node (lf 303139) (lf 963864884029186092) (lf 7305793441184017317910) (lf 303139)) (node (lf 1614019) (lf 8265060165114212745244) (lf 1614019) (lf 1614019)) (node (lf 6510338079) (lf 105565330604086) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476770955) (lf 3424567) (lf 6125057697579801018376) (lf 11476770955)) (node (lf 103915460010125) (lf 954875276826345539) (lf 8560181054193896308774) (lf 103915460010125)) (node (lf 128106595147913) (lf 8265006123018195828766) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 123158724870216) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371656237060) (lf 3440993) (lf 666609716570521612) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 9297870665461944008728) (lf 1098992666073038928) (lf 31339772698647)) (node (lf 5436465225) (lf 123151745400872) (lf 5436465225) (lf 5436465225)) (node (lf 9298226494919463764140) (lf 1130533257969762312) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759285257) (lf 954846689523949592) (lf 7674584203072756809742) (lf 31337759285257)) (node (lf 1548459) (lf 7526983236581629083676) (lf 1548459) (lf 1548459)) (node (lf 1108003719927611542) (lf 819750794927980590) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805995245751) (lf 1130533258909286422) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 1130533264412213352) (lf 13221568645)) (node (lf 1026919682631049378) (lf 864790088998453300) (lf 7231952429390097743908) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 123155772080156) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510288977) (lf 116560447045686) (lf 6510288977) (lf 6510288977))) (node (node (lf 112710479093893) (lf 3178821) (lf 7231952413996934955016) (lf 112710479093893)) (node (lf 16040452263) (lf 139646433083459) (lf 7674728341350577111096) (lf 16040452263)) (node (lf 1053954476615417994) (lf 8265096195010743402526) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 123158993305676) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822122132367603810436) (lf 3195245) (lf 7674593209172499939340) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 9297942723055982067736) (lf 9445831971600308535400) (lf 135802505339063)) (node (lf 16309215443) (lf 8264925065921484406828) (lf 16309215443) (lf 16309215443)) (node (lf 17248936145) (lf 137998105247756) (lf 17248936145) (lf 17248936145))) (node (node (lf 101165338624136) (lf 864780749122306076) (lf 7305793436785970806798) (lf 101165338624136)) (node (lf 4094074909) (lf 954848888546983964) (lf 4094074909) (lf 4094074909)) (node (lf 12691792317210438467608) (lf 112161863598126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056435) (lf 137999715860516) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 1153056753127964699) (lf 4764917767)) (node (lf 22542605918217) (lf 12214362166) (lf 9445624768634053771300) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 1144001175226744862) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106994141370981130044981282) (lf 954868679756595264) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86871016292486) (lf 3440973) (lf 9445624753240890982408) (lf 86871016292486)) (node (lf 16308936883) (lf 15033983072) (lf 8707908139066776682552) (lf 16308936883)) (node (lf 130305886871749) (lf 1008901980485435432) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282128667113555558440) (lf 117661971955796) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87421443301523) (lf 3309943) (lf 882782498684698636) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 105563317338136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319301) (lf 8265006130714777223212) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 137998239465486) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873428) (lf 810734798842003486) (lf 9445804900524521013262) (lf 990895282651873428)) (node (lf 4362592311) (lf 9371720694350722990108) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 138550143057966) (lf 2056415) (lf 2056415)) (node (lf 70927023792239) (lf 1153059504457252902) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1138821) (lf 70926889394241) (lf 1130538759554515012) (lf 1138821)) (node (lf 532511) (lf 109964249595944) (lf 8560181044298291658772) (lf 532511)) (node (lf 8657575993) (lf 7379562406379015110684) (lf 8657575993) (lf 8657575993)) (node (lf 15101304989) (lf 116560312827956) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370117) (lf 3506477) (lf 639585919782993928) (lf 110511187370117)) (node (lf 11068532857727317475340) (lf 1135012667535679552) (lf 7305739406784581795878) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 8264952079822667284510) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 7822338331533634011208) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161207443) (lf 3211609) (lf 6051171644292049518604) (lf 14161207443)) (node (lf 134702859493557) (lf 85772107743256) (lf 9445840959008353992772) (lf 134702859493557)) (node (lf 61028197556295) (lf 918844280247222312) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484331) (lf 1130493675550572552) (lf 16980484331) (lf 16980484331))) (node (node (lf 13745439023113) (lf 711652308504789016) (lf 9445831921022773657612) (lf 13745439023113)) (node (lf 499739) (lf 123155503644696) (lf 499739) (lf 499739)) (node (lf 103366625961301253300994070) (lf 8265105209906579554348) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 1130533258775068692) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 1130534362313244752) (lf 1409359877)) (node (lf 1351843) (lf 1135001675037114412) (lf 8560181045397803286550) (lf 1351843)) (node (lf 1613893) (lf 954848888547295260) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 8265042165009354391606) (lf 8523604047) (lf 8523604047))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 738665111585325064) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 13691805772) (lf 9076734924254977064998) (lf 25841409253391)) (node (lf 128107132035209) (lf 7896107270340352737310) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 139651399532616) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626131) (lf 3539297) (lf 7305586270103599759372) (lf 99516339626131)) (node (lf 65424633258007) (lf 6420241640352802766872) (lf 9076843033735778336848) (lf 65424633258007)) (node (lf 6510223437) (lf 14227767336) (lf 6510223437) (lf 6510223437)) (node (lf 13503584176538450182222) (lf 1153059502443986952) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5972893705) (lf 1008913529116033048) (lf 9002749776382260445198) (lf 5972893705)) (node (lf 1564843) (lf 8264852999531353325596) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 7527136368864564609070) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805189939383) (lf 1153059503383511062) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 1153059508886437992) (lf 11074183301)) (node (lf 1368103) (lf 963869282075697204) (lf 8560118002699601379364) (lf 1368103)) (node (lf 7822338331541218279556) (lf 139648446742556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942032) (lf 9371954895824997842998) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828891447050372) (lf 3293509) (lf 8560117987306438590472) (lf 918828891447050372)) (node (lf 131403384971407) (lf 14228676692) (lf 7674737348549831868472) (lf 131403384971407)) (node (lf 59928551710733) (lf 123155906297886) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 139651667968076) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309060) (lf 3162479) (lf 9076545758776975998988) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 7527082313574408159256) (lf 9076897093423981297774) (lf 100617327796375)) (node (lf 46734814781461) (lf 8264952087519248678956) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906709713) (lf 1130537656284774412) (lf 15906709713) (lf 15906709713))) (node (node (lf 1302683) (lf 89620667285532) (lf 891790797451083790) (lf 1302683)) (node (lf 8389107741) (lf 1144000075715117084) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 1008901980485697582) (lf 761883) (lf 761883)) (node (lf 68727329366077) (lf 1130537657895387172) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208302727) (lf 3293473) (lf 6124949611188743929864) (lf 11208302727)) (node (lf 57727112241161) (lf 900825489529700416) (lf 8781587017975575740452) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 7527046288075924013086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 1135012667535769664) (lf 1876163) (lf 1876163))) (node (node (lf 1006739465) (lf 3408207) (lf 9002947931467330224136) (lf 1006739465)) (node (lf 1482805) (lf 1144037459110920259) (lf 9445831945212029468728) (lf 1482805)) (node (lf 114912724033677) (lf 954862082686615592) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 139652204838996) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985504407) (lf 3219847) (lf 8560181039900245147660) (lf 100615985504407)) (node (lf 31339772813337) (lf 109961363914776) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470204565) (lf 7527172396562072010796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 1130534357884059662) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563215) (lf 900806791725080606) (lf 7305649324896429572116) (lf 2080563215)) (node (lf 4228309039) (lf 7822203199355556839452) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 100067638165556) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634616894) (lf 138001058037816) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1138823) (lf 17249067233) (lf 1130531063107223622) (lf 1138823)) (node (lf 532509) (lf 1335336) (lf 1107966880113164308) (lf 532509)) (node (lf 12953559225) (lf 8265006121918684200988) (lf 12953559225) (lf 12953559225)) (node (lf 16980353229) (lf 9371909858729212428340) (lf 16980353229) (lf 16980353229))) (node (node (lf 900803497552822404) (lf 3506479) (lf 9002650693891923230728) (lf 900803497552822404)) (node (lf 11611234445) (lf 963880282359513160) (lf 8707691956389057855526) (lf 11611234445)) (node (lf 57729796874249) (lf 7896026205547059920926) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 13422411848) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004497941) (lf 3359067) (lf 7674485122781442850828) (lf 29139004497941)) (node (lf 134702322458773) (lf 6420178589958019465240) (lf 1044943972181147718) (lf 134702322458773)) (node (lf 100949364581849158054887438) (lf 1008916274136809512) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 1130511267736879112) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410071) (lf 783709902542848024) (lf 7305586271203111387150) (lf 3825410071)) (node (lf 516123) (lf 139648178307096) (lf 516123) (lf 516123)) (node (lf 135804116164807) (lf 9371954890327439704108) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 1153059503249293332) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 127553751547992) (lf 2483134469)) (node (lf 1351717) (lf 918829986596020270) (lf 7231871364596804927524) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 1134992876326469660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17114603743) (lf 8265060179407863906358) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217674763) (lf 3473723) (lf 6789149491433807593480) (lf 42334217674763)) (node (lf 11142328850567594852390) (lf 116553870327875) (lf 1153012772662607910) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 8265060166213724373022) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986815079) (lf 1135019264605536332) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339658901) (lf 3309923) (lf 7674584201973245181964) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 94568200896536) (lf 1062977062656868440) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 15033172008) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 738667312957390860) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715094462613) (lf 1134996726496591896) (lf 7305658328797149446158) (lf 101715094462613)) (node (lf 2056363) (lf 774704900767809564) (lf 2056363) (lf 2056363)) (node (lf 48934106505241) (lf 105564793733166) (lf 48934106505241) (lf 48934106505241)) (node (lf 1112522164304265398) (lf 1130504672546062372) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 1108015261108060268) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 12080144436) (lf 7674728330355460833316) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 819741997224230942) (lf 1630279) (lf 1630279)) (node (lf 140752589668560) (lf 8265042170506912530496) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 3154370575) (lf 3227975) (lf 7305793433487435923464) (lf 3154370575)) (node (lf 1433773) (lf 1008923970718318659) (lf 936849883469054008) (lf 1433773)) (node (lf 59929625468997) (lf 139648580960286) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781959) (lf 14362001486) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836371475) (lf 3482023) (lf 828739303156154380) (lf 47830836371475)) (node (lf 135802505322663) (lf 98966247473176) (lf 135802505322663) (lf 135802505322663)) (node (lf 51132995510293) (lf 7527091331768779194412) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941713) (lf 738675560569667598) (lf 1941713) (lf 1941713))) (node (node (lf 1946329101) (lf 10940022812) (lf 8707800029585975410702) (lf 1946329101)) (node (lf 12685058221) (lf 7084324429206577840156) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 8265096203806836424750) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 1130512369261789222) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 7674476113383164837896) (lf 13355835527)) (node (lf 57728185999369) (lf 105564055650368) (lf 1044925280483475492) (lf 57728185999369)) (node (lf 57729259987013) (lf 94568603549726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 9298113881832055013440) (lf 1892547) (lf 1892547))) (node (node (lf 5435940873) (lf 3244369) (lf 1098953083654438920) (lf 5435940873)) (node (lf 64325255864357) (lf 17046986878) (lf 9076689904751377694788) (lf 64325255864357)) (node (lf 121509793800333) (lf 900819985864507432) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 139652339056726) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782161559) (lf 3441021) (lf 8781587004781436207116) (lf 118209782161559)) (node (lf 11511025036863824265240) (lf 112160387203096) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1098995421161226388) (lf 7822338316140471222316) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 1153059502846640142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 855771350710796430) (lf 963857187447791646) (lf 7231871355800711905300) (lf 855771350710796430)) (node (lf 8523341871) (lf 7084360458003596869660) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 9371810779537410097204) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953151) (lf 1130537659237564472) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1204363) (lf 17249050817) (lf 1130538759688732742) (lf 1204363)) (node (lf 794649) (lf 864785690951942188) (lf 7305649325995941199894) (lf 794649)) (node (lf 565315) (lf 109961632350236) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 139650057355316) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3424565) (lf 7305577260705321746440) (lf 1006739467)) (node (lf 11611185293) (lf 1135017065582231619) (lf 7674728331454972461094) (lf 11611185293)) (node (lf 128106595147973) (lf 9371765731446508404766) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 116561655005256) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801122309) (lf 3490139) (lf 8781289767206029213708) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 7822131139562495524888) (lf 9076843028238220197958) (lf 9002839869819446395028)) (node (lf 1712209) (lf 112155421147176) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 85221278679048) (lf 16980484269) (lf 16980484269))) (node (node (lf 48932092846103) (lf 864774695835664408) (lf 6125057700878335901710) (lf 48932092846103)) (node (lf 1007659) (lf 6420178592157042720796) (lf 1007659) (lf 1007659)) (node (lf 135804116066455) (lf 8264952088618760306734) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390070) (lf 1130512368188047382) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 134148203937819) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 11678277678) (lf 8560036937906308562980) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 116558702215196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114587295) (lf 963870381587415094) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217805837) (lf 3375425) (lf 8560036922513145774088) (lf 42334217805837)) (node (lf 11745452199) (lf 639043) (lf 9076861025044543668262) (lf 11745452199)) (node (lf 5302231115) (lf 1008893184392675358) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 9298113888429124780108) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136316053) (lf 3228009) (lf 9076536751577721241612) (lf 117110136316053)) (node (lf 101717107957911) (lf 7527055291976643887128) (lf 1153055653616320600) (lf 101717107957911)) (node (lf 5839167571) (lf 1144052852273938472) (lf 5839167571) (lf 5839167571)) (node (lf 1958125) (lf 1130511268005314572) (lf 1958125) (lf 1958125))) (node (node (lf 84122707067016) (lf 878288799225069596) (lf 7305739393590442262542) (lf 84122707067016)) (node (lf 4362575925) (lf 864776894657396764) (lf 4362575925) (lf 4362575925)) (node (lf 53332287234073) (lf 7896107279136445759534) (lf 53332287234073) (lf 53332287234073)) (node (lf 1024123) (lf 936838887815544859) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1130537662861443182) (lf 1543626759)) (node (lf 1035923583015338118) (lf 900819991971561526) (lf 891802892078989348) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 963857187447570462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827427) (lf 8265060184905422045248) (lf 827427) (lf 827427))) (node (node (lf 81605370723245044522893318) (lf 3375433) (lf 7674737322161552801800) (lf 81605370723245044522893318)) (node (lf 1466419) (lf 1135024762163740739) (lf 9076734934150581715000) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 918828887084204072) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 1144037459110920270) (lf 1908841) (lf 1908841))) (node (node (lf 84023517438318590189256710) (lf 3309941) (lf 9076626823570268815372) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 7527136356769936703512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 9371765739143089799212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105553) (lf 882783600545136654) (lf 2105553) (lf 2105553))) (node (node (lf 103914386137229) (lf 1134992876326379548) (lf 1071934784022446094) (lf 103914386137229)) (node (lf 16980091053) (lf 7822194192156302082076) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 117659421818926) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 1130533259983028262) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122313) (lf 3260711) (lf 9002641686692668473352) (lf 1122313)) (node (lf 11611234443) (lf 963875884313002048) (lf 9003056033251550101540) (lf 11611234443)) (node (lf 44535120453641) (lf 7379481342685233922078) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 9371909865326282195008) (lf 1925283) (lf 1925283))) (node (node (lf 663565) (lf 3473749) (lf 9003056017858387312648) (lf 663565)) (node (lf 93091568025198314593337380) (lf 5829873772398985314328) (lf 1044942872669519940) (lf 93091568025198314593337380)) (node (lf 8707800064226900869260) (lf 12214255656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 139654889193596) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532423) (lf 3359103) (lf 1044912086343942156) (lf 118208171532423)) (node (lf 101717107974297) (lf 1008889885857792024) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106587159) (lf 9298077842039919706156) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664576213) (lf 1130504671472320532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140077751713934) (lf 10603749406) (lf 7231952420594004721684) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 8264952078723155656732) (lf 17114341567) (lf 17114341567)) (node (lf 8389369941) (lf 7822338320538517733428) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 1130512371275055172) (lf 9445881521099734106302) (lf 9445881521099734106302)))))))
set_option maxRecDepth 524288 in
private def p35036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac412645698ad217c2a5ec0a5019552ee3b3878aa9731d9c356878a87530ea41d1863903f952de201840704c552d621386b1049a04bc0a2802901861152a59c40106b9060e0848182a96323944ba88eea95f084458b536f85761f049b754ad917a2512951c6b90d764a8a11fc227006e0a2411f54ab8212052aa54c0a501d1529e05280e4a94b029406754a38f8a1f0c41247b98ece1e3a3dac7b50cea1ee2a48c1312921524e36c8262a90b524c10f9484a943528458782031649528610482151761527e111821f16cd527621386090c1611524cec21f1339196632c898b843e0874740465996ce088c5c746578cb2176432b48bb93160e8446288ba86730ce4a4dc985114f25ac4535499884e1ab422a86150ade4d4aa3bd477292f087c10c8b0ea92b082410a8baea92752141048ccea92318549a953fd884e1ac49fe813108a9523e104821f043a329aa46c7b30f620d6c2d1548b869a168aa44d485290f082410e8ca8a90b2c941088b8ea907520410a821d18315206587821716cd07a60e681e8a8ff18e43284b6596ca51f6111947b84323062a3ccaff28ef311c10a8b8ea8eb0294066547391aa256e4b7895aa8e30294073546f846609fc014546d86520952a35c01b0d0d51a6363946788421172a32c10122f5518e04e80e8a8c31084034845ea8bf21d44aec95112b9517617183baa8b703e4848545984621b54343545792de20faa2ad3711275514e469896d107951467fb82f51f25513e2ad944d92ee23f64b588fca897011c22954498d0e1f1c3b685f0a88f2f0410c8d16a88b0fa42085443883e10ea22dc42108b551064b688d2a87f0ca467b543d844e08fa3e8c7bf0fa11da63e38768a877107c347848908751da63b485f0a8730bd4348803b048150de347848d0dd150d61bb887b12da22aaa19c7870fbd50c60848146a85f05c431e81fe81a718fc205880281a3034400780d2a6eb100c9ba47838f8a18ec3d688008eff1e0c3bf86868fc30f3438387d483f7073c0fd45cd8f8a0ffc31b881b10021b441ea860d0fc21bdc0a744e38c6e50ba26fc4df0b9a138aa17c7c5103650b61ff8802a85720d44334aff843e08641088afe96cb50ac586821716c950ae10a821d182d50a630b87e0829f1f0c3ef87e10ece1a9c3434149829200440a75427845e011435783130495026e04d800d013150960368098a847014422754218dfa131aa0fc0a909ca033aa0ec07b28394fa64bf89228003002400093e8a83b10a42cf941b8dae11baa0cc691047d505e118834904c1214e20293a6906320c442954158ace15ac2f854138d9e0982a08c2310d9e097aa07c6b50dd550363d0865d0dd10bae17583baa8171844280540980a215bc0a5540790e622b2a02c01f0305500e4b6893a824b001c000812506ed35f66be8c29017a2f92a00c109030d20163e28804a7ff254445753fd884e08bc0298028a7f715042f84125824a4fdc45653f98d5213d422a53f5a7ea1ba2451c0070002228a9fbc96f109d253e4b6894e92bf20c44af4f6d9ede3db42f853f590e624f29f9c6b100a611429f8c921119d228e09288a30b894fbe487887392de21ca9f6c7670f6d128e2518b6d8d9a4f7a43cc55316d920ce4198878815f074c05753eb85860afc1dd53e98b8a4eb421e53e792824f964a88910a7c70be470753e1885211a29efc42908d54f6e21493daa6db145441b886891e34db447853dd8f8a098c36a86d910094f6e36d846aa7b31b6413045358a6a19429acc60f26b14f5e1ee81e691db23b44c08922a7ab050c0988028827b04b409e802883cf18540f353d38c2215ca9e8c42908dd4f3e21486db08dd4ed60e693b4a79b08c436d8262a797204440c8e82a793185409c857aa76707349d953c7930223b29e2c8cd2787254442853c188764ee4384494992c625229d5c7670f11228e9d5884e907720ec45153bf8f861f829dec96f11914eee36d8260a77325244b188ca92072604481489b9136240a41bc83711e122264ba8888a76f25cc492490b925a242a41ac835120d4e8e0e693a2a76b18649d9c3d303d14ec6467892110ed4ebe2e293ad91924eae4b7890ea6b718649ad535d8cce4d7446353a982e207129d1c61b27454e9e3e287fea74b23244b7893ca7470f840f453a1913e25ac4bb489b9302226a9cfc6690f654e7636887b2a73725fc4b85399818e07a29cbc233046a0eea9bcc7bf26f14e560df830703894e4e0358095001e039a9bdc3e726f5216e4ba885aa7234e0c208538f81c607f29c6c8c1113b25d444e538b885610b42f853898a7e16429c3c2e3270b09f41eb83baa70725cc460538187b24dfe09b9352a6fb07a40f283d902954dee1708338a6f3181c3e95377827e071a9bac1cf02de07ea9b9c6ad08a54dc64b6887a81d703ac00b80ec9263262c20888c39076230a44cc83b113120a641489310ccd4dbe9b487f0a6db255c4c3536b85764da64c3889592ae22529b3ce59041e32c2448c98111214d960848028a6c7073c0fe497392ea25ca431c98110c54d864c4886b925a21aa4bfc98112fd4d7e2e68518a6bb25b4498535b839a03249acc3dd03d1217e3118627198120e641c885e9afb02e405d8d7ca6af19ec33583e10c364d4c0f387e3026e1e3a0f3c1cd0272079a9aac67b0ce6073c0fd817102de1eda9a9c1cd03cd) (ReplayFast.packedGroup 6 0x161422f88d511b625bc490893312a654cc39787b2a7831dbc3d995790f6d0c3e1ec830f01a2032c93884c9009a1f349e0925690fb15f43da4347814a3f147e0832506820d1c14b887d082e0eec16080e890fb1b2c3638421045221f24aac26b24960e24192838b05c61b1c21082291f8a3f043658751068e49b414b887d85ba0ab412b887d110625bc45e893311ba2554a99845f0e5e5502aa4d53704bd198e0f6947083e707cc02d80572afa48ea1a8c0fb226d07ce0f9925d2a920d44939954b24761b141149269035e022c421892111020954194924b0cc656063a8926caa931b3421480332a9155f68d39405858a50420f9c05d06a249ccaa5923b2afa4884a87835124e60174aa5923b2afa488411486c31f8a3f0407a80fb234e44dc0529583011606340d681a1249647c4024950b021207ccac088da83e7108422f94050afa07cc07481870582561619f83baab0708a4421958192422204129957f855a03a2a02c42108be15f4a0280e6aafb108419994f32a7a54a6a9488daaa975044a9bc2c52a310d463a88350893f13e42284351a4da0d4491d805b2a6e4974934849f2a96492c0d786630115127e21486cb1f8a3f04015803329f2495c351849f08da11442cb859b2af713dc27485f0aa9749a402d81b3011620fc421896f12422324440954b00b608a412a86c10e8a49baa9bc3512476016c93686c724d254dc07a80fb035e469c89b808b0006543c3dcd2210b0a53dc0f6820f04221d6ca53865705b234221a8c6cb1f8a3f04118957b24ba49a412f82612ac60d2c1a8835b24ae492c910841f006606cc02c808b107e25bc46487b92a1210f4938854d0d421d9c3c483db27d555ee11886cb00ba097c130832506960d6c9259221033655ec045800324d216140b1885712a22364a97557b80ba211445e953f91ba54bea97953f24de1afca3355798c76200aabbc6490b8d0a66160829901560a0aabac1b7070d1e763ad874524ea49bc93487e72a62160c46d95670f3955ce0bb81c4aae3139c2f8556f80ba54c2ab6c76b07750d5e1a88357077555ae2be846e8fff195c93a87ff0c921f9c77d556992de24cc33355679242259aab2c23104c1257e4af88ce92c325b44b055638d9a127cab0c6a30de1557e05381df077555760d79268a89715bc18a878e8e5f1f947e2875b0e8a49bc37980d30e5e1444a2555338ec6199c3a29532aab7192493a55598452016ca36c6c528d9555e1a58260aaab107c019843ca80306dca0055538ece1f643c44663907e25bc464866316da127c92b841f006610f421d95090aa6553c2a684d924e247c49399137062a0ccc0249221036e52aaaa7c41f2a9d55462ce85f08cc7016c114883f108625bc49088c91102095433186c524e62db424f92572a9f00cc21e95090aa61ee4938831523e1552e19283272a9655362cf9220aa971b34214846d0f6e127c3b392572a8a49c2aa4d257093e11aaa2bd4571191551e0bb8b6eaa8b00cca8447b9806610f4a84854d24e21a843dc554383de469aaa0c57d0f6154fea9782c524de14448d3553d84521b1c12a553b8d9e505aa9cc21318c554de36586c70452108441f8845108625bc45e89210e8a24cc46e888124de54dc37987630ccd54de21082290d8e095422f83250afa1edaa9ac8db2a52094aa99c6f324dd54c621086c30b06117aa97c2c728214a8e951952f215a01c492e848124d154be07a8485234e01dc92e52a380aa54bc856807100da01bc92e92212546108493485852a4a117aa97c05501ea469c03a807700e648ec951925d04de54bc4b6893b0dcd54be2108229244221ec46994dd04a653f422f8325055a49cc2be80eb0f6a54b6205863f03f5530e11494c2aa57250c37454fba9f6220a151c6bb064e538ca2a951e852f0a8c14b83baaa5324844405527831a06ec93491f10b0a041ca7b552591b6544ea8986e2aa47179427d5521801a005c345926d0d1e0a9492b84f9019d547e34586e8aa3b42b4a8dc0732a3303d48d355178da21eeca8ac67b0e75544e4908942aa230d34939550f805e47c4084803324ae109ca7c802b1f8a3f0407a91a7014a00a411a82332a160eec0f9950d8592529aa85c2a303be52f2a84c41f0d32154421e544ba8e2469a2d4c4290942512a2d3c5a70bc616a2a83c07d27b554162a085a4aa071d9c3568686aa03154c21e54f5a9e653d40b15373884e4dcaa7fc05902c6000c04554fd8666538aa7dc8bd128a1b92a7cc031005a44daa7bc42108be057ca7ad4db11b153ce361858b08bd53c6a62805d29df250ca76c08b29d7248442143658dae01c4236436386c60eb41b254e980825292a73c05f03de057aa72c6a10de150e61139438a9c708a4a6e54e184520ca4136825529bf515437554dd8d76019412a44678852119a0c8c229020e0644193825502c621fca6dc95110ad0c8e03b846a863f0c8c1d2831ea9b31824a6bc6350ca14eee03e93baa9ab05c431e85a4a9a704e430a8574a9a3177c2ec8405100106260208091002e033a0c2c189003206123cfc6b70d1a1d94371893b12da25843cf54cf845e012c12254cd8eee30fa3c9c6090ca11e363c9866d0f194df600f80c326f9532e40e8654a9931efc30180bd0fc21c1c14894c792f222364ab888ca98b1ae437454c390f6234c12980db28d1530613d82baa97f)) (q (ReplayFast.packedGroup 6 0x254e040926b2b0242b492e895324ae11d49345581a4ba02042419268928f25bc4a3446184ae54a4230557d8d3215643bd556784d60ca4a1a8340aac74974040847124d2120c23a90ad24ae547602380949163205c31b86549083260445883a08ff7215c4a88840810302043fd8071215a4f0603b95188ff7020402a926b1f82497421087fb278201b4037806b244248ec8d386c72a3a49a42c2845f11b2254442b81ef033205941928389082607dc592551d83de549a9e0d26b010254748569221032a53d4910925d24761b1c2108055278155763b387b0a78349a42c293c108bd54fe0f680eaa9eb0d6485647fba4ba53d4037923b0d8e08a4925806d24420c9c03591a708420154934819f0b0a117c46d88d91242254444088570ff6095aa7ad24b24ba0154856926929ea48ec04c951b244102662c28098a9eb497485694f524d201d48d3924b03661d1493785111701543635f851128cd53d6a8e81c4a7c754648564099884202624a6c58b065653d204cc26b01311fee06b81648e631f34756435980ea546204cc6c72a1a0c9ca9e4081a4d60204856954f013102d69e295328167010c0494099810242b4935925d084202cc1ac8099012249a425680110056010c020925723e244dc2a980b52a761fec91d80690d8e117c46a896f119210e426c9580816b0204856926b01660d64048804323e20264256925724d248840c980b486b349ac04090ad016606340dc8731012a12b41ac4731810242b493580b3037206340238359816a495a059d25d249602cc3989221013202442568011008649a492b91f10356154caae923b00d21b1cabe857d0b06061c93993e306b21b2cab1473180ce0264048894d095a010c934925723e2067c2c2953e8167497405984ad0e6206d40c6926924ae47c4aae923b0d8e01a42a9957d0b06559c3659272aafb108422f957991a625b448685c4aacf49a42be858324e64f8c3b387b706b2558a9f1d26924ae47c42a9924b24e20c7c2bb93e2aac749a492b91f10aa63f143b387b10e8a1d6c40192750cae178c2ec86490ae63baaab0cd2f28da2f2aaaec42104621b3c130832506b649cc36185832a811cc6925925d24422534934858500ce0634210873124761b1c22f88d311b225b44a8890d10ae0594a09c2110b8d1cc69259221129a4974934858500ce1cc24a6c325064e504a059c0b3244206d493491f1012a011c02092570aa647c489b81d71f82307ca368e9e8167025402191f1020e010489b804724ae00ac033842101e2469c3a88745280a49b4937923b09b21a5437982290876233c463892112da2534413870d0166002aaa7c4290d9a129c235554d84624eeaaa5c1b5012d504e91d8231282515ee02180908aef15dc2ed857aaa83154c01e85c5121e244c4b789211192259c21e865d0f410d460348350aa7f041c2a981630b8a216445e8914aa230244021884f834a47c23fdc57d0b0654440c340b5a4d20204856925d0842488403385850ff608a4363845f11aa25bc464882b109e54fc048802b008601048f89137020e154c0058121016a10e2a9fc5850842019c22f88d312da243446a896f109e06eca9391f1020e00f42a98121040e17023fdd25d24d248842c2806724d60204856842124761fec11886cf04c206ec192834b23e249cc08394f4aa6700e4083855303ae04823fdd25d24d248842c2926b247608c436782610696169c5c641fd8ff61fe40fe552f884e114aa86d52908bd51b630a81e48e631cc4a0288d9234e25440f7885702c95046a5391a6a72b07dc0f78b24a6bb010404a4953895a55823dcc03d0aa6041c21e8163118e0d1e4b68854810349ac04083470ea2558c3dc465f8cbe196c3ffc32704a9127e213804d093d1e7646d95670f410d1eaae83468cc714443994347a4ba02041a3954b247609ac92580f501f6469c89b86630f3a49ca331d26924ba0174344865b00fe3f1436587510de249b4259875b0e8a1a4c9388767289647c43319221069a1ecc3db863b01a6543440142c185820eea3cec05d0cba196c3ce47b98f7249b2331c585020e198ca7b47b98d2a495a1a3d25d00ba020432d8347000653e493480f52a1e1ee48d34307861a0c1c1dd4731aa5e50421a3c05d0102196c0458347108a48ec45e953f28210d46a98952906810d1e02e808b107a25b4a6191a72b0602941a84341845251b2187c329064e553493942c99192154c4b7890f0b910206040835083e71bcc3864081810203d48d380a501d249a49398fc505920b2c937875b0ffd020e379935c810307cc1a3956324ae552c91d826b2496020c040807f0ea249b4934954f119e248449b888112a654643668fc51f820c3c20b841329520ab416582c124de0eec36086f306821dbc39887e50f650c3e052956324ae107c366822929520ab416482cb058249bc36086f32a66095c192838507121edc187859f27290d1e0f9954b2476020c042808124ba03d48d3834724e649a4a9885832783234c4b6890d2aee1d6c93a472f855a07b4a534347814a4974135924b0ea249b493483470eb61d14397895585b203a2499c76f07751cbe3a8926d24de1bcc135924b069a1b2c05284211f8a25541c2872f05920b049e0830f9f8a3f0414b83bb0eb60c3c93a472fa94e05c43ad874501a61ed21a3c6cb0d8e10841149221068e) (q (ReplayFast.packedGroup 6 0x8c413b924b254642b40ca8359215a020404c925d0d72108424288590afa117c46c895110ae09bc91d95190afa08c4162825b064a54fc0b24359810242b404c826f06b248ea951d221069201e412d82c527c5216642c8081215a0264137923b00f208c413b924b069254dc12d48fb84620d2c36c825c90b342b4040809904de48eca7a9221010242b492e8485013209bc91d827724961b7c22992730b1612e475248438462098412f833d27d51fee30c937c88a708c4aab4099a15a020404c849924d1098e4ba88fa813342b4131923b00b60204131923b0d76114c214809924d242b43fd91f110b248842cc859d2812495c95189431242210c0d7950ea81302040d7940e90b3098c91d80810d761bac04090ad24d20264131923b0d760674114857d1276250c4b6892110aa21ec421825301160ab400194f92822057a3fdd0ad24d2098c91d80810d765382131c45304c602642be926929fe42b2237c41f0d1e5402229c0990afa49a485680810dbe497425c84210d72017422f88db11a624844b68943107a560cac8927123e25314a1b868924ae109c028845284c70264856924b08de1fec02a805b00b2015c91d9221234e08c436d82c504c6060407d94a7226d1fee925846f085249a485681b3010202643fd88590b32167c2ce92730d6e503c92b92a312862484421950ea54701440408fc51f821ba4a8f86890d1a49b4938856f08aa4fe4ab84859a49611bc04c885908ca346242cc08124d2492c23790ad244221649398a170dae1fec21481b32546502432d86eca8130204a07871524ad4a8e04090ad24d248840d9893b128625b4490887b10861ffc04595a524751fee925846f24d242b404080990afa47c4ac88845108622f449088810ff6167c9398341281a48ec192954c8ff702642be9269215a492c0d9808123e2564441e896d10aa210c490888108de488442c87ff0ff6041c939923b064a057c118807d29260b14aa1446fa4d242b40d98081013215f436f925d0972108435c805d08be503c46d88d324ae24844b68943107a1ba4a8f808b0d1249b424f94f8813349a48568081013211bc95192730d6e52b40db81092a3601ecac4940124760c94114805b04aa220c45e89452811546e04092a324e649a436f925d097253be2c18ea4a95b4a8c939846f013249a485691f1295a4974ac4923b00b642b493492a324e647c404086b729c35484ac854ad80ba54c4a299590a54711bc04c90ad069a4a8c8f8951b28014a8e04c846f069a49a485680812546497436b807b27da505c938923b0d1a1aec02d86e9295a5642951c05d2b325642237d269215a0204910805929de48ec23792730b0e0cccaca446fa44242b4934819d01320164a77923b29c2022ca7c92a301024884ac686d729de48ec35d90ad24d201640ce940f24ae109c237558da4d2020436f925d0972161475254e181021aec4228843117a24844a288810dd253f4346927329c249c2a77d2690132020436f959324ba12e42c28d14a9c302044c9923b0d76211442188bd1242237444094e3064a4fb436b925d29bf1084ac649938db20d2c9f64099a4d242b4040924b0366026421494df00f6566c91d86bb00b6264ca7092730dae53baa70d0ad00b6020435d94e0a9df0204934940f24ae53bc4a189211086563aa77ca170e29503e01994ef286d264e856959b2476016c04086bb013210a4934924b036647c4ac88845108622f44908945110250dc1a0925724e61b5ca0781c7132504967e28fc10a9a049417c941524e1043e3b485f1021e152aa6fd0ad2496020491080592b3648ec35d94df0ffd21662c38858ab4b53e485680f5234e568e16294a8ab37026403e93cea81f211445e894501021ba4a8f868d24da49c4a8186f70adb503c93745698ada15a238ac05101021ba4a8f86890d1a49b493887670ade540c22a87150f11026693490ad249606cc92e805d01324884acc950f8116546ca8753d980f20d6e118835b27b10266856925d00ba020436f84b924d206cc04c85852476566c6df82c5058e469c93785111d292166195819b281a22f442c540d8d6e5032ad0c41f0879567e34686e8ab3b08a412a47ff84521aec3ff42998df60a62acdc2ad01021ae421090ad00ba117c469896d107a022c00194f929ee504695181ed01ae5042a9ac2292a1a0acca9a559981021ae4a90c845117a251437552a38102548495155978d4e554aacac6bb0452095444188bd281b25144b4940ca9ff020424c8231277656241929595244222f40ce8859908a2164a7f559592d225140408325069649cc35b940c8ff70164ac887fb2b015026a1b86e924ae1a349388315281156261189588ab2708c49dd834b24e6161c69a5591805e06a4045558faa1e022aac6c58508bd562e02d958b046248ea483c90712d6246aac5c05b00b248ec910958986924eeaac3c0a90be1560e34694c4a8971d9c356944aaaaf1b64aab54ada95a2112a2bd45701155606083819302c502ce0dd80b2aac711c49ef53c1885201ec2cf846ca4d718442ba49538d9a118621493c08103118493586cd010211c42148953278301c423544538ade114a4a9d0ad08c24f04230808108e22db49354461aac6015492e842124d65604856806d00de01ac910923b234e08a436389530d921b2c9379273056614442c5833308c1) (ReplayFast.packedGroup 6 0x37c03786db04be028405191a71f8207bc1ac8b2481470b1404e40a1813a026411880df27760c9403786db03fa49cc9108587010206ec8f8835724ae12849ef409da44249a40cc8099244248ec16180a123e2010c04e806501be01c404840a180ca037c04c9269013a01c404c80b501210276040806501be026415f84a124ae107c238926900e210a435d82291f863efc0dd91f1020e154c38a803d119e231c466892112da2544440882710aa214400595330242027489b81db03b202848d380a301ce0ccca0d927281cf019411482570e5e0572051c57d02be07b407340a180ca07bca7380a3014205742c0857f065a0cc41bcc5d70742153c48f42bfa4d2026415f81bb23e202d403280df00e2025205ac099008e01041bc9257016a44da1bcc099010200ac0239257091a11ba15fc09900ca037c03882bf066649cc1b2c6d727bd0afe032926901be0afc04c8071010202cc04b91f1008e495c1abc41f0d1e12343dc42c3a44248ec03280df0102492c0ef826d064e11c4a71887b10fe25b44a888ab10ae49a40cf8379057e083c0b242bf88520afc04c41dfa4d2488406f842901320204925819f03be48ec11486bb04da0c9ca6e8883117a24544a294370dd2495c34484a10b5215342e282bf8afa161c1b2927283bf026406f80710db64f7c04080df0132128492b868f04621b6c038825f058e49bc35a82c5234e4eec19292692442492c0cf81df24e6161c0f7816510ae25444a086e283bf037c04c87ff04621b6c038825f057e0b1416193bb1f8a3f041ab81c1234e48847e081f703de03c489b81df1762085c10c8ca9199e106432b47ff8462037c36d809900e2097c16282c324d2492c8d39221033e3f049ca47f5aad6171238ac03d08dd15b636993de8ad701c49ed40df81be49a4427856b2442037c04c8043031a04521c4c6b90712500ca62456ba4d2066406f449f8d52127a2b3c401270d153e49688b886b70bbc0a541fd80de114a0c2c8bd1105037e06f808124ba1ae4210809924d212040c281bb036a492c910858508be236c490888103fa48ec130c26d0ffd07f604c806f0462020492e86b9084249a424080df030a06d4910858508be23644a8885703fa1b64130825f064a0b14aa1816483fb0264934808124ba120406f8185036a48842c286b90842117c469896d121a171c46c895110ae06ec9259273065608440b2418581024974934848101be1ae421086df06b62dbc258818503fa48842c2845f171a236c2d389212896250c938868d0dc507f60fe8098830b26c44da80810902492c136835124e6153c49d896d10f61ffc0c292208a9f020424086b90e2a1b442b6440f8bb616821c4c229084221ec469825508be0c942be818686b7026491d806f0af6037a0fec043022906463aa82aa81bf020492e92690902037c35c8421013206440dc92210b0a549c22f88d312da2434a09419181024974934848101be47c435c84210dbe2dbc25881912442161422f88d311b225b44a8890d10ae171cac083250712106caad41918132047e023811580da024206fd1f10102497435c924b24d2037c91d826d03220204925826d24d212041a892730d72108408a845f11b6234c490896d1286243437495832a3e17142e3868924e249b42a686492aa649d208ac081249609b4934848123e207f404086b924d2120413686eb010249a424086b9127625b4136822910f6094c1568255064a25044a889110afa026403691f10aae495c1a892731f8a3f0408a85c90c9249d43da8d2f298608643fa85670ad6469cab085f1015203a208ac08124d2120435c8421127625b4136822910f6094c1568255064a25044a888af127a25bc415855724ae1ab42be835124e615342d6835b24ea103c1bd94c3022a047c8d3946300150d6e3b387890f6a204c69b41fda4e2560c17c855512822544457891106f6088c2e440dfa4ba02049259269090247c435c8421013208c403780df2442041c2c2885908be49cc46c86d927c5037e04c806f24ba07f4040924b24d212048f886b90a9e0d6c93985832a62236c46988d7124225b44b1894312ce243442385c50b8e55dc2a685550aa649d493892570d5a109c023845501be0c943d0865d0dc5037e04c8047084e01bc118925d04c2096c36a82ad058a49bc8d38511120e05ac014809d0422037a483ce3f06e203c410c8e69226e30c420c84f726a5153e04c806f010249a424086b906b649cca9888db1242250c3754191a44216140c841fd810249a4925854f247609b45964185813201b411480810d72108443d88d304aa094c22f8325055a15f40c28187003e07f407491a683fb020435c8fc101aa54d493781fd2a2d153e040848123e21ae42108099046201bc2a792730db2241c910858508be23649f1c95110ae56041928260920f47c42a79273013201bc1ad4557807a50dc9d2846e8a9f020424085832a62234c4b6890d0b8a154c92b8099008e11760378090887b01bc04a443b807a108449e893b12de25b446488d3087610f422f845d0aae153c31484bf0b23175c4838590a6fb09b41a092a3a8aa1ba2856c2c5129b024400780e890b310844a64359846252dc0fb41958bd216aa04cc081215a026413b924b032a0174ac5925c832b0264856808104de48ec0ca807d04621b6caa44195810242b404c826f2476)))) (q (q (ReplayFast.packedGroup 6 0x15ca9bec6bb064a56749b8893b0cb54dee20593798c7e4d8a9acc60b09f54d5e49d94c4a4eb0c940c346ed8dda026a4b3c03912cd49ce34c95a0a4e30e8c1b3526f8d460a62936c6bb0d8e4982751c6cb0de138fe1e99352923b0ff40fb46eda15a49748d28e3f232a46a42c286ed123a00043238ea30cae3a543a0892c8ddb42b448e818d1c7e000492e919523561bb48d452698b1649ea911d2230b064892932c45f11b24f942e3496b85ca044248ec00124ba24748d2847b23512476038891d12d537366e6815b1b4d497607c8000a4af18640f2524b8ae617a427e523b8bca1942910c06f125548762c2858724c947c60f2861906b11bb68d286eb80ce161435c845f11b24f9432385c68cb71bb432d86eaa34f18e40fc51378ade4dca856c07127c13f16038891c9f8718fc0ff4fc1898a02ba7ddcfbb1f7a17c2005d4db00153efe0f7921c9cd3196ca334e3f8002255c020893493034e944b644e9815213a4215497592da1a3c01e893d277a56824b7c6b928cd25b634786e692d746a424991aa92d354a4397496789a650ea4b2c6a90531258e9ec91b092af01b404a49518212060c0c38403128b18e49b14939864a1eea49bc60f03c924d607c80ff221d24b62858509235924ae16389218daa097a48fc6db06192476366830c8f73064c3dc410fa716043a48dc6d92919246603394f6922f1214a784913845e52d2488c6bb26f9241e35f95348cc71afc33148f780b6559a479c1a52a650a8e13682a291d70f34a6448e980a64ff2472c23127b923863e493568103109c04048db8082024246bc06b0121234e24095828cbf019432f48cf884e540a464c42129e523161139418917b087ca4a47e18f7e1f8245cc7c3286517362e684e2916f205c9e548b58c324e623ebc7bf0fad0906113824083bb07240ee4437883e10da21cc41f087110fe20f843e91670dac9bd41f1839607c222fc42108bd094e1148252915f101c9c747f38f821fca3f7c7c10fdd1fb63e087ec8fa71efc3e947d58f7e1f523f8c7c10fe11c56246871490db23144364861918a2182400c92d10012296496892a913f24b44794883925a23aa422c8bd10891f7e49087de90ff2484489487b9242236a437c92110dd21664ab88e890af255c470485592d6227a3ffc9750ffd1fd64ba87f490a325d447248039302200a427c9811149211e4a88964905f258c47b47e392da1f8a333c9390ccd20b649b8666905724d433345d79236175a413c91d0bad200e48b85d69003247c2eb47ff9232175a1d0c8b507411ff645b83a08feb22cc1d0400b905a002a3f1c82700151f7e417800a8fbb1b1c034850b28cd1f6e0e6946c8f07018ca8647718c1e51fa397c0692a791c06241956e864710a419145a9846252da2cec22f297d08fe34b823e8b0301a4a34457f839e50ba215c42b2841153e3e194288a9709cca1c44c7884e508a237c7c5285911b621393f888d701e4a0b4469839a4d62088c1d1022111563e38770850708cc14144518f8a1ff2227c7c5100111363e2880284bf08c412f425d846209721c5c42b098d078e0e681e283cb07340f241eb839a07aa126c22f0499092e117824a848f08bc1234249845e092212dc23104b50d66213844e86af109c22a43418f921c02198c7c30fbd0cb63e187dc861f1f0c3ed430d885211b2176c23505d90b36216854a848b08bc12241f9839e07e20ffc1cf03fd07de0e781f685871f0c3f142bf879e4de214cc42708a1095e213844c84ab1b5c9e041df80f254ea0edc2330531049603a9404823f10143c140d38f8a034a06fc07d279902d621393f28133018c034919e810313bc22840018102497406f806924760264000806d016a018c85691a681db0b1407440b58102497406f80692476000404c8063234e01b4162823101da05bc12d409d82ce00a2040c001013249a4040818d00da5442040c0b50132000403693db016a0264000808124d2027492581b9023e495c2468b6e823f026400081b9023d027600080b5013201b4934808124761aec13681db03be48ec05a8429013200040368469061e02041369269013a000404c81b523e202d4214806d08d205ac23586690cf2167402385a908a200a4262812483bf48ec05a8429013200040368469061e0204136857d283a49cc35d8341110622f44a289690f42197437241db8126011c021925723e207662468556813b495c246809c82bb06e4a1240b5813202d4000812180da010c08ac1b5012102d604c9269016a48ec36d80810942495c2388429000201b48f885530e2a23244b7890f0fe902d604c84a124ae49a423880b50132010c000809d0229039e35d82292546095205ac4710102026425092570d1e1aec93491f101471c54050d513119d027604086bb000202640da81b923e2492c13685568003026404e92210002017c8d3806724ba1b6c004c06f04620b1412f40018002026404e806f01be077c36d9562800349a4910819901024884050805f234e027404c823100de019c92e86db04be3f147e093bb067a0d0c16683bb064a00240fe92730b0e02d49ef84710942028c92b91f10d1e0004186854d02920f4c1c540b5813a026411892210142019c92e93bb064a01bc36d800903fa49cc2c381bb23e24f7c051c0810d6e026423884a12a82495a050d2210332488404c809d0462) (ReplayFast.packedGroup 6 0x45699e804309e248cc03681148f7321cc12046eb894a4652278c29d266213c427bc75d268513c627893210b0a05442d3829d266202dc8f281ef09021ae49ca887b128613dc255930b0d1e1b8a27bccaf03ee101c74a80db1b7d13c614e9331008601c48d444a380e2129c04a445ba64210fe038954e853b02dc07c91e4816f01ac05b930b23624d0c22d8cfb23190576162825a816f01ac0ae8471053a4bac25192bf016e02440dd81b924364cf491984f111aa10fc46693c311e6463422d9343094e4c843639394887f0a74975806b016e02440dd921b267a154c01e815d08e21c54ad093430d3a10fc94244f1853a4bac03580b7012206e4919933d0376486c0ae8471277a4fdc93a88f3231902de25192bf02ba11c405b806b001e00ac0228043250a486c34e82692686129c257933d26424cc42a995a1118e51042c0850901d20b2c9a544a3853a4bac0ae847100d6049400482c526861b6c12d868f26420c941a49233129a019c20f81bb24364cf42c287b8853b02dc035905b20ae128c9428045087e4d0c13692bf00120b14334825b0492092c171829d052a0eec20180ea887f01140ae84af0d4a4cc4124829f2345057605b806b012a00ac022804300824a1490d918d0d3a10fc0ae92eb094709cc1329343024a4afa0aec15d267a48cc2a988f3278a568221fc06b087e4d0c99e848708ea4cc42519320887f123499e40b780d64cf4375921b235a4d0c09292bf23624c2c01e855309ee003c0228041250a463434e84f10136063405b92eb05ea090443a93c303ae049a05bc69d0aa600f420f822902ba48cc083806511e6213441893c30fc621dc466943d016e10fa278c06b08e2129cad084f1264113de035809508e213da8d8c047095a02528d6c45b231a488c99e86eb243601ac0ec930b19f7011c04a84ab01fe4cc2375c06b008602540488471031a06d427b9233261612ac25084ad26624c84375934289ef01ac46b84f72686049495f8095094e12bc990933d236202944b188c724ea486c0da92330b4e16148d6836906c60c9c67d5275807a154c21c95a109921a74a74829f250913de27b933ca4471acc35d8009257d13de22d84f72363468c99844f789ee4c8403591a9894a025227bc8d70d7246c4a209395235248ca278c963118d116e91180a5008201ac04a847127964a14348845b2616109c250933d26421ae4373893b2882258c9ca92bf246608c416284f704b5116e9e5928500d6010404a8471244613c4998845b24ea4afc3598008a79701ac020809508e2488c2789331014a0a7c06782490cd2110c004930b08b64afa911c0a5008201ac9118091250a0a7ca6780cf01964d5e09b83d924d318649a944f1814a010403592690122488c942829f299e033c065813707b213c49a9522380d609a4911526980d601049348094a4eb00fc34886e7127a4ef44399443287a132414294e8a4d302940358471094a12ac990930b2362258c911d5a3257d46c63479356a35b06ec97551a9836a076490d445b8d76116c048896d127a24ec9de9371267a1c5490d81bb036a4bac1309232a34703fc8c6445b8082116c8c6435b807e5684120854d06b546568f280f92661464e0dd809096eb1aec13782528a0b016c137959089ff13fc2ee850493034dc44b1872f003e49d24b1c6c700d24dc4abf8252925b0b4449046eda446161493444f7805205e4072445b9302259a0ccc6b9127a24ec9de944128761494a334099813201bc92e8199279e46920ccd25d01321bb4238800112c646a491091ad125a1afc22d91950b0a4e5446c93e50331116e0dc93d9234246c42c18b7509ee116a4b1d25d013201bc37684710002024401580470082010c8d1910f2326134c49591ad125a1afc8d485530872231ca20845b272a160c4b19194a75b1a3c9e5539580ce537a9bec7652a121e8442388cc8df70eec14dc29b0df62542932c2e30631487636c825e9eb315bc18d4f57a74a196a761d52528cd39a62b7835696eb06c432385830b8d26be37f8951814e0a0a2e2d21d243d13a630c8e3e83071344a1d40998dda13a4253925d233e469404c86c703050d162a981930b89060e37684a7234a46a42388001030646542c2819909ee117a0c1c0010dda46a432384ad2346129c8d2847100da39a446d910f0072134c4d781b1034a46848c99401068a060c4a8834d26c646c42ec85e50b0613f476149af80da3d5c7ac854d0aa6464c02189510212051c4d589af16ea1fec0144f598b924eb421c4e69831a06d48c98e690e8a24b2734c03d0aa61724487890d277a510473495a08333191c0cc85c689d313a492e91a88ff310141dd44e9a72a1bb4258925d233e46ac8d2926d01321bb423880010c8e13a48ca81990b0a499227bd3e511b113a600086471eb23d5c02386ed08e201b449a8091031a06e40da91a1232609b41a891b126fa196c49d894126e251049f282530b021724156892d0a9a1554a8b84e9235e1fe4356810f09ee0d5a9ccc68b0dc54e569ca800101f2467a9cac6ed094201c4238800124ba46ac8d491a30d761a3c9cc91a1272a236c88793cb8142259a9e0c93d0dc54eee19f8186a72b06ec9ca9192a7331aec136943703b224f449d9193277a4dc44b3910f11b606d48ca826180ca09829cac647034a0b261648714a71f1b4c9e853878c12)) (q (ReplayFast.packedGroup 6 0x12fc9e553cf8ed21e3a9e6c72d0fe14db6318815b08b24db40f853a1a7420c029e5c7f111e214629e2c14526a54e6e9cd87d2a78723f42ad48bb91761fca9d8c62f08b21e6c2d7853f0b194d963078e3ea69b1e6c3f7534b85c221029a1c6350ca502fe1e285fd017e4cf608e81dc9133226447a490b92162622998c6d708c14c86441897aa6171abc12352eb809e091295fc6a5048d4a1630793b2a4eb091c1228669001a097a939c60f03d148ce03d93e0a4470fec1c0841ca437016c24186c70116514c22f51e58aa617249f2803d119a058a8d8c1ab0aa600f49d795a0a35b1a948cac04504913f162538fc492333a5417b8918a20b00fc74a93b12a110786024814d039a07842f8505b80e64d9282cc6c704a50de629f837890eb1fd444982ba8017002c43a5057806606cca2b9508a0ab1564939492d80ea24b2657c6bb0dd1258e35d943691e72104443829091d3012c124400b8e96002a02ac6b100a92346027919486b71a741ad48438c7a4d8a3b5c76b05d91bfe02786af062e092a2b7c9050b190d0e0268358852b1ac40298356831f1bfc141415f8066022a082c67b0cd61e3a076c1090622052a05bc31304950156029952e80170d0c65793430016441402a8499267901560059105016e015c8f2805b257e0154ad140b791e632bc9a180ed250a1a440c7934b0d6a02dc0059105011653aca9540ed816e002c88288d1243603b48f280570ade564499e40ed91a2486c025822f031e03b49908429195e4d0c05b800b220a029403b8029020a51c40f6829511d2022c41e9371068e210c2be817b02be48ca474c00b220a016402d9233257e05ec9e748d181da4c8446888e923c9210e03b800b220a03a49e882ad0db6210a474c04b085208bc03b80a50052042c82d905728e203a4203950b0581234600580f5220915be02594eb128615ba21dc2b316e9063e0769321001644140188033250a4c2c3588875093a0202076c00b220a01749a58caf26861ad405b905520b203b4015804d00924c2c90d868f0dce25d44a1855329d610ec0c7808a90872dd495f40ed8016441407688428adf4d2c65793430d6a02dc14f82490d121ba2076d34b195e4d0c35a800b220a029407693310ade23440188033005e4a14985921b09de51d4474933d00e64e5491948d18ade029499e800b220a01749a58caf26861ad405b81af272a022c919883d00e603a44b182c5257d15be07693310016441402e80b711ba21ec42289430ade2344045456f995e4d0c05b800b220a00c4019802f250a4c2c90d86b109de0d5c2b7933d11a64d3289bc051226d02060268080a35313848d1c859104d4656352918d8622092a74ac2f71d292db603d8b6c9d2b1a6c1204dbf835e022a1a1c343231933ee1718360995f1d7443a4919a80e0dda479c00b220a23460d7933c918b0c9c67b4875a66203b60058101220902de0059105016e03b49a18343231a012c942826710ea4afa1a1c00b01f6441214ac00b220a06a499e40ed801a003c005910504de09d495f928500964634005910501de03b48f240b7816e0a548c6433d8db6097a14ac00b220a416c82b80fd266203bc8f2875d268609bc13b8275257e4bac9428075058a096c12f833d068619a4125824906160a541dd40b78016441405b928504ce4afc13a93430016441443ac125108703d48f240b78016441443a92eb016e4afc137884290eb002c882827710874d0c14f82f2816f416c82b80b7053e0924a6786690cd60c1442193eb002e09741418343077502de18580b6909b0c9c67f47e3807a0bd4120406580ca0c9cace47dd91fa175a2ccc6af04950abe01f8477055e090227bc7b9127910e62ec85a486f705ac088409780da06e404b42f38d4a0922157c873127a5312153c5e30ca10a7601f869d02c60bd446888330481064e9ff837a82c7154cad041158b325542083c2f50a96501c1bd40b7854e091201ac6b10495002e0c992bf00de002c01a809f26164cf424684f68017002c8c680b701e2479204fc04709560252005c0b723ca064c95f92212696002c990878311aa4ef403781152436010404a8035095e12ac9a1933d0e2a4c2a02fc6b1049100d605b91948017064c95f9221269601bc08a921b0016463402080950942129c985933d26861ad434780a28017064c95f954d064a01bc08a921b016e479404f8035053a129448f8095013615f40238045031a05dc98592852466107c113805f020e002c0b1429d816e4794079933083274cf414e8115243602dc8f282af2686064c03691b1261600f42a982f3095e129c99893210fba23549de95a108721a2434e84d3250a4634022845b853e0922179c19300da02dc3f191e483270abc9a1923308b6045490d933d0326041c14e80b723ca1b1c2c281ef12310abe99e829d022a486c05b86bb055e09b413492eb250a509c022934d0aaa0bcc99084f12466064c375d3950b0a55e2278c06d03720242179c0710dd60252157c6bb267a0a7405b91e5022a486c1579285008a076498586b104920a7c27842af8d76018482a905900761a4442688c504820f1417986e912764dc4ace825307de0acc157934b10821d2c443933101fe0a42426c6bb27e920c60228244853b11c499e829d268612042469321261601c4a8e47e3812a0104278c0f123190a7614e875d2661) (q (ReplayFast.packedGroup 6 0x21e2ac7c6bb2b1d555e0e69556aae3016cab84e9389063a4a157c69d055d0b2624682c88ff7003c3fd491380a2244a12bc6ad04ad573631095ccabc71ad49cc546780ba519aaf0c5412a31554e2919552a6df18bc9b7540587b25012152c3df0549258e13689628a0b1264282443b80b610ea0b1c03d02c54eee08693baa69b0fcc9a655a380ea568a82cc06920b1091e3578246a85f17fca1754e187aa5382aefc48f2a89415601e9054a8c70f34a3153c58c2a4f12a0dc60d2835232603388c8abbb0ff44a248b5839a22d2457c1cf115d0c261e981e682170c240854e698d5a39a202fc05300bd503e1ea940eaa53186ca94491f80fa247a2cec0530b39576e31f80d32b964dd436887b6abb30ff4a9d55d78c72194aaeac1e929be033aae9d35303d202949ea534d8c564d32a9ac637080a113a12bc2570c3254d2a0cc3dd2831574640c846e9e8b3d1c7a285f0ab9f18e44118654ab9b16b49c455cb8c7e102c22755c982de100c1ae55c7a6c64d9a7e1c0510ad250a2392c7250a9d13d62058fc289cf139c27a85f0ab8b00cc34789170d721a3ca628033127a24ec9de94412b4216c4ac145a98b5207ea1c8c391071e209aa9fc6290a7e54fc2c755c380621a4448b410b82161daa5bac05b16e9570634780a12a890d6e9de887306b539a60288e6892a712b44a955bf80da04240da8186a9db0bbc3c652a3a546094a483c069120d51ae00e946a8fc71f8c0d394ed10ed21e60d488788fc71a743f155bd8d1e510aaddc49d2b7313b405a42a980960aa2adbc04f2b5556d62848ed6ab67014cad5557f92ba1deaabec07d0db65624229957e92bf257cabe55b182ee0702154c6ab05520922ad7c1cd039e1c62103cae313ae081c4fe4dcd856614446e68c80ab5b0114ad5c2a1299102de35780b6ab530994ad3c32718ad519e23c9466ab4b0104066559b859603aa2f0c5ef039a17840e980d10196013427d559980f20d2412d5595816e092cac9c3110ae9563e345826f0dcd0cf603e833caaef1aa402384ab2aed56360d382f516990c5e0278316ab170054343558380ba117aabfc5a527a155e635b86e8aaef13b414c4e9380ba09c4749557184d63a4e0d9808a90671f9c74946679066199aab7ce1d2ad7202c70f5567865233a2ab1c58324355586238865aaab7136424894429173184c1ed88b8974b160cabc95308e33088c5d242478626091a388c7110e321a1aaabc615015a02942f883ab03d1537e9d1804927f905fe0bd817f00510c5e18b94deaaa717dca1e55518e2e1c3c34347818f021e14343536f84f6036c9b7554f880618f40c081faaa9319d4334878eaa87100c0b781f6aa8318f40b881f8aa7f1454a9ec837121154ee31e817103f54dbe1fb872d26dd54de201817d03ed54d635691372a5e0e3606381ea852717a42f285a4851f0a4c1c6828e974b08641088ba4aa6708644e3552ba5fa43ac23c9312aa530f8419854578c36515a9fec61b27f9549e1e09468a9bf1abc12654dd8c36537a3edc1390fb54fd61ec94dc8fc317dc9f587e0a6cf4fd49b355218a7e200aa8ec8172a271ce4a89551b8aa23a7aa8cc1390ae5545e0ba81c48ad70d8c2b585a69f7f3efc8d0551388121132a88c60f2701537e09b93fca97f183431b88130ca94ff61f0935289e70f849d184f30a9d0aee39682baa7eb32c49fe83d327e952de1ff881b29e5503e30694bea7fb32c49fe93f4a6d71cb49b587f2a7fb503c65894b727fa208ca6f85390cad537e3079353026e044c94280b11046488ca8894bf0e06537c6b955119d5a35cc68c8dfb1c623a4438394b4aa1f221c44882b49117222c145550d8db20972a85c0b103c5537e6fd94df1c6123ae13d88eaaa071ddc18055018a920442a7fc043012953e61ea8821244553de1ea93bea6c318cc1fc879b26c153d6307881b29cd53ce1e88383083953c603a825a856f09ec12882b68e371c6c4bb54e78c6e194aa71c85505fd53861ff88150839537ea5a8d18a9bb04dc0f154c98d560922a61c2bb11321462430c3cb017e1ddc430897d28c552fe41093be859b1db4166536182b61fcc9b081f0a96f2dbc1048cb0851b2104443828ca96b0f14170836d04720bf44458292a9671aac123540784a20fc40e583a10ffa229c44a9406a95b229c1d0549584a20ad2a49c6092685523608981e2a8db1abc35582c2a8d309ec14854638e0e180c3eb545787c24efaa2ac6030fc1507e38b941f279d514e1f081e6a8970a44180888b90aa222a9d0c777274150f625f84e0a87318d432a471b91fa157a12cc25929651c4e38d87130d0d50ce1f687eea3cf1cb48f3542f87921ddc3e9540fa81e32c2a04c3df281150b62f28500a8531aa4a975423a7221f4aa10d32109b550663079418a83718dc4098652a83311a49a98049018204a401453a187924e843e95417914e219aa04c60d2811504e3568298a8231b5412e540f85b6083c72c540d8a8a0442a04c81d27e5501e19a81ef05690a969d1861b054a4efaa02c1370639500e2a085a2866f094419b53fd84223a9a9fcd23b0a014fd61018c1e9153225445453f38e3e4efa9f5c97b114a19329f1c3150f194f7631c937491eb0b8412887fd1177225415b486d8f821e6c17088ba8b13037431887c10e5a146447788f5106e1ffc436898703e216243f953db8c5e) (ReplayFast.packedGroup 6 0x46ab66d2eb2d995c1e98594b306595c1600c814aae070b14aa14301877e0c02b80c0c703c95bfea6f8454a8931b5ca24561f8bca587ab7ec8652df709ec1e287f4adf31cb4b7a47d787921f5ab7bc27b1b251c961ef8724856b008400d80e4849f0e6416f824f05695b0600f801901d154169e994b90ae94d2e1f7934aa9c71eb4a8247799d02538c72642ff85c20bfa19cc3f302c21e6c0aa833882cb1de472641618c565b02003c165000e058208dc11b18795bd625f85250a315bce0aa96e8ade31aecace54e386d638621d0d4e307415bbe3b387b2acb31014b2c56ed8d9a1a1a0c0c40303015bae3b395490f650b3e42a83a0831f0b3c0c756e987e61e6c19c934cacdf2064b2355c9aa8605bcb3795c8857b1a9412542b9857a0e5415c56258a6e5892b73c27123555b963a280d2806b014c01a56e380d603a2b70c011003202422ccc04b0b315b7e25285a2adbb008400980ccadb7012c0248318adb30f6cb46841cadaf2044b23477d9c9a3bec3bcc79b1de519763be865d0ef15b561e08290ada7005c00680ceada30f6c3c3861305855b3e020843cad9b184428185e90af15b2eaa182c52b914c861ec9320ad875b0c0228318a64304dc47493f489bf137c9909454ad933cac3e68f268fa30a040618fc0850f0a1c3e856c78cf619cc3db56c588824f4a12cc17d04b1505e735963b1cbd0cd6a0b8334ad870c64b588248ad831e6c3f956bf82fa05e401456078f8e581ab5ec04900960c7a9fdc61127f55aee00680e8ad1b5a34a94418f8156063ab28d6511df15a2e30d81cd28ae5a2c37b80d2871b18641ec838caca33bec4058e80a74f11bc9d3867b0ce65942b5cc767273e1e22127c24f06b95866af583d9039a18649ab88b50ff65864af248e9ad6223a418c56b79ace3a14b5ad36f1cd55ace6c98efb26de3b6ab58c3190d5e0c72b57c3f701b61cb43178525097e530ab56c3cd0522531c3eb55ed85c657b29b5c62f26d50a3e05e8707051d5aaea0283ad29e5130e26183baad2f09ecb4b56a9ad2e3b1ab53c6170e3a0b0ab52c27b05155a8e1ff96a1903253ca15dc3f701b60aeab4fc81f08395a763db95f2ad370ff49b156998c2213eab4bc3cd28c6531caf441818c7a06040ff56958dae1ecab49c3ef07ee393ab37d66f06c142fe1fa83f719a542deafb83baa14f42dc8538273217d5a462f585df0ae55a3e31f938aaceb1b24b3a568d862a4ff29edc52527b54f2e31793ca927f252449f568b8f86572c069863f0da25932b44c3fd083902be2f280c1015d42963cd815521495a1e2ef95e4ad0b11dc86f509b85c60d72849d09321355a0e0fd807326c50f5e1eb8141018a078a46dc09111b6010c0f1568192e225fc9a6567f84ce34dab3ec5e303f559eea5481f6acf318f4b1a56778f120c6ab3ac6cb1009024e0208092a207035c0ad919aa18b440c86240c98c2a0322844d085211209cc84856739ff6413c1398fd0ace33fec82782771e5d59be36c807504bd59a60359669012159b636587b2acd701ac04a9669801e0392b33c06b29515996797826b1fcd424e84b87cd21252536035894cacc74a6c8628271248959860368186aa1b0ffc20e5411a82254349d3521d80de4872b17c63f2c5d597e0379564acbb11c437453898b624e22b2dc72d2cb5037ea8680df04b601e42d35103a16a09a4881565b81b60af2472c63f08162392b2cc7ad1009595e23886e2acab05c40e056538e060a42b28c63b0f6d593e09b93fd1df159369c5814eac971b64af9454f8e3a153a9e6c7290f2a57ca093c62f2799048e0358073037d000e0938003024559262ed85e90a05591e39c80d2a6ff0f5c20393f526fe030406285d90bbe22bc0e88028ac8b1364963542d8bb250b204ec16d0139590e0358094a6f3102c06a9378ac83059ca06563f8a4e116428a563d838e255e4ab81c0a70b1504a6941d183a20b949c2433b856a0e6419d445581c61152b1dd455264257ba1c6c141071958e6b1a93f4ac6f094469b54a7a94e0034a525635a6c60294b0156338c7e4dd230ec61d0be158c677985b11dd558be1dd93632c5b02acb01562b8f120c729dcd3b90e1958a609781410051589e3aa8500ac4b110427f5623863e017c2bb55ef8c061c1caf7562187d20fac641561f898a580a472c8e500ea4de222ac0e100510b9e173845492bf257c82a561d86360c740278248a87b0b9401441458c2211040a28570910709ec1e686030e0e02f4af4888f110650f4735561b815a029427e55f18f5657c29e2c61907b24f1445a9353115e1fecb0cc12f0051130e26184c50505585e02684baac1b4d4cb0681e8ac2b0fac1f38c98ac27012c1795611809652f2b07c0752ac9583602480ceac1707a49a9804929495826a358687004603a2b03c2e70775581633686690f6d580e0fd936300e603a2b00c93b28821e0aaffc04d06ad57f600f81868edb1db434355fb80de096aafcc44109f557de0558282abeb11042bb4305860a0eeaaf9c63f08162012af8c7a50d0d574e30a95d2abdf02f4a1ec525287957a638395e8abdb100c1dd5527911a549a22dc04b08b557ae1ec93c4828b17a427d40c987ae051406481ea8eeb1dd4ab455e9817a0a42af3c883111d57961ec9352a6db0fc49b6419988e60662aedd5d92bb5571623b95c4ab831264ae04879891e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc7b490051e923e34039829f122652f24b4c96928c15bb63e487c708525bb2bf1c4c92fc3012c14f94a4922f06b448b57df835a057abeec7c90bda0ee42f385df201e3ffc2149448afb71a3c34590110eaa401a1c4c02d090a245c0c681b3071203bc0398f66afb31f1c3e18788834f06cc0d38f8aafaf01cc1c457d5890a016c49d937104a60ab43a58ff5120e3d7403994a901f63cf2469c8d31fdd556e016868b2ab55f4e26c9442afa303ec7a457cf9fb23f547eb95bb1fbd057e248815eaf9b12142488ffeaf971a2c37257c9a072121479057c7a02211e479757c5af8a3c8480a847920055f16be28f1709063ffabe2c475091e3c62b36c7c70f8a59b2be0d7c12006122481357c39fde12047f557c1891a124c80057bf841e080c60c4c178e32305abded7bd08fa12247ff57bda02611dc80057bbaf7611dc2409002af7740542468ffeaf731abc3c457b79fd601a47e957b59fb201a480957b38ca2528abd8c1b529555ebe3e487c7045e109c35886868d271a4c2a884d1086d5eb681d9577204d5eae80b900508f23c92bd4c68f0d1a40329dbc3d5276d42f603790bc828f051ca79814caf4f1a3c23b94c4af4b0f4c0f157a38aa21a643bd57a18b061b0c3d0572585f2257ab31c311299d4a8e35d92a2aa9737ec11c8d7298b307ec9b348ad8c720ff40fd48ab98b25c922ccc3130b31197e03680432a9501961938377115601949b8865e80cb22b4455895b26e20192a1ad4350e5d42d6b31826b04ca42d2bcfc55519dd5e7619293710e5d5e6e14f805eac270a7cb0954618d8e5182032c77b0cc20192a2fd45f048142ee13290ba9a9713641448d4aaf335df49ae57978c2215c2bcac06f04bd4ede4108330857f181c32693b7057d5bce17096f2af27101c31f937b03f6059c22a57918e3a2044187578f87aa207c2a7578d86d61042bc5c6cd08cd1c6ea1787770e3546861fc81f0a11342248d0568b87c25a2ab55c3832d55546630a9518ab8709d4ae14e9380623a4a3fdc1cd0ff55cb61f8972caf130f4cb445641825a5902093c3f7024d260630495d6871301a41c448f587de23d2436c07313010fce1f9886c8b130fe42c45687839a0c44b4383049b470fcc6d15787aed25d1cbc2d0db091243d2bc1c31b226e0c62649cc93269a32b2172c12b05c95e063568356a133040407c9098aeff43c407a91daaefb005c00680caabff1b6c3434e7d9cee16b473e44f989f257fa864d3d90b41431e863847721915dee965847925a55806b0095e2aed75da486d976b21e95de61d683a306355dde00f8011019d5dd630d82c2aee7484c0eb9174aee3124497d55ed839e57b2bb7d62926a55da6bb492ff08f24c5abb6d76921b65dae23b90e0aed3121424892f2aecf17dc2fa8e5caecb1aac39356bdad7a5292172c54905c95d8e30d93a3014a5752bb0d61d0cea1e22bafc6a10d4a0c6a580c21f04322c02baec6a32a5d5d6e18a96a6aeb31e6c73d5757983a02ec73257558bf617dc2fa8c22aea733242d68ccaaea33bdc2d68eee99ff0ca467f414187b2050402681e2ae9f186427d56ad81762e721bdc27b2d590b96172837aae9b086c5d840e5801e00340724c0f84460864607574b844608645df57498bf217ec2fa8c40ac8b591496d5747a6224c8c24290e8abff1aa4aff529589b235ba927c071217b011404a50b1817a02e45d3430b808a590a182c30b06091fe63e282e30ff1301610c8c04a15306d40fd50a7a16242f4854826904ea429a85ed0b104ee09b485350a9a15209bc91a50b1a16242f41328271214d42f694a8267219d42c6927923f04d642c2857d747215e09a413a90bca15f42bc137923cae8f49dc87a826725655d163208b64ae875cd45c685ad17110ece1d983a706415ce6b9c8e7aae8305c42d1509b80e601d484d573f8bf217dc731543d87b207349cb943d07755cf633a86690f1154e611782350d0619c4b3b4c59aa72084462c5293a5264b84134826f249a0114866433787de0cdab9dc5f90bee17d475f57398b5a39d2b9bc641291158aeb58962aae6b16d42dd8ee6ae6714c42978e90ae6318842c655fd802e57f2b97c019001a0532b96c62d02b607c28acd15903ae4812b95c05f2966533c27f572985c25beab93c20f191d5c96684820f18c15c8ea6792eb03c559360e6964cae43079c3c7564d8c365932b8fc6af0f155c76b868e80abc31e2c33493ecaa1b1854af047e380661f8a8e1c3d32a190ad615a91c30d0d5c6e2ce824d0d5613eab8cc10d077555d620581cd0f8a0f849cb968a86a7031409a81e2821b0d4c0864297ab960f4cb44840b0c7e07ec1a6937b01a607343e2810d0776063c14b957503c55c5e4ea821715055aee00796baadcf06e40fd538b808a02423b6d38b0eda17c28e1d46b00460392844d08904ee5b9a8d0d1a1238609d484456f9a36a468413491c2ab1702dc357958a85db0bb41dd410d821a526e3b782eca67b18bc06d96f882c30fcc3cd816129360cda1e3c3c726795bfe9fe81292dfe550ab8ac2391a114cf6300933cae27096cafd807903795c466238203199d5c3e0e481cb175d5c361078cceae031a9c3c853838c3204d4b804c17982e085c1078bae982f305c1018ca6926324c49a65369a706511215cd36905715c2e0ba806b03895c261b98e8082370fcc0b04117822e) (ReplayFast.packedGroup 6 0x2ccbfd97cd20063fbc821859104ee09b47908fdb0db21d5c9108009207640f4b008f668b233fbc8218f030d1a1ae422b87c70f7a179c3e285eb2b3e24f449d8943277a4dc4a2094eb2fca16447c58f21300e01a413080e728c23e8c192857d2b7d143e28788028e631f0c7fd87311fe5347626c8d248b231ae401995552fda560ca3394430a7e18a425f85fd0b21283ea2093710f921f1c3e28a0f1a3a1a1c36c86d11faa40242c0872d20b156ee2f685e70bbe17ac3ab95ba964f084459357b18f8e1f1436c834b0f6523eebd486b92a4902ce488875d08ae40e482186b910da41048019039016e5ec4c0280b31f1623ec790580792363f6a47dc0b70bbe1f0c2f586ff06224bac2b890412e0a09bc7ed82d711f55c1668d8d130eee33aa059d003016e177c2f58045284e15c482098051f1602cc18881bb2e09601634797feaf63400c81c868f016e177c2f584b7284e15c482096e12ffe3e2ab70c045062206ec67bd6e1029524463ae8457122233dc81c97b1096d600e1378d18b00302dc37157ff81424152bfec5e70762316267bc6c30eba02dc81c90030d1e33dc7d19525119133de801875d20722444bd88f2100661a3c05b8cf72ffa510c3ab874b277a40ec81e8d15927a578a67bc5e708ae1e542f585a10d861f144b68d1d1a2a24ec3cd93710e5e33dc1a48fdaaffb17b42f385df0bd609bc7ed846b0eae19a4addd03b08b656ea488c6c30eba115c05b900320723fbc34789110dc63f6c49e893b277a51044648fa300f25ff468c8277217a3c82bfec0b7096e4e2c0da8f8b20aa5fee82082bd8d5e0af2bfcc35f04d650fabf9cfd51fd224460348910af630114801868f0d8602dc2ef85eb284e15c482086e3127a24ec9de94412fca23247c58fa306225ec2761cf6b200e018c3478ec2a31b013c8c657cf9fe609dc79357cd8eba40e2be2c757208d245e13b8033122d5ef61378fe2af5b17ac2ef85710bce115c2d09053200e40ec67c800aaab309acaac55bb89b23d12aa2d011208a55148324cf98aa21c862c18ee6857b1f1c3e186ff2d221e2205bc2bd08e21c8405a80b72f891c8667c95bb00be0a7c39055bb99f255fe93585ed0bbe1d5cb098502a4d717b42ef84fd055213ea390c5ed0bbe1c8402f84fd0e9e140a390c5ed0bbe1c843ae850099f333e415e80b71b9b3c9480b84832f9133e605b82bd19f23c642408f2099f3121424c901492975f3478c84771e2d0af605b804512960af401a8cf92f76405a67cc0b7129600d402282bd048a49ac035829f19f211dc7b480f11e9133e6bdd900492970ec4935806b0bce01b40ff806f016e11c41db83b50bd633e4abf959312961a94751874506ce16ac16995bb08e63d947ec8fa11b9a40baaddc3b707620b4c2f381ff1faa3d847ce8dcd2011564e37080b492975ef44a5557f99f202dcabf86a50d625ef480b557f816e49ac0358f6319f2404c0228249053e03cc7a04cf988e2026c05b957f19f21d7480b4cf9a4d601b405b8f9f00de3f5c0358f630bce0ec41da959303fe0da4136832706ba315c06c8cf8aaff49ac0c682ef00da01bcabf84812b263f6c7d1832704da50d2ac9c0b708e2177c2f597bb2f860154a139592aaff49ac1d8806b00da01bc1db875d2afe1d2c169557f8e963e947ee8f690762179c0ff90490a220acc0f78c80a4d70114238809492974014239902a8ccb405481c847d2f5902de23880b7249e1992370c5ed0bbe56ccbcd8500816f02dcbf897f3200a179c214822f0bbe1f242f683b90d62512482695ff1fba11c402a80b5006a40e44a586e12095252e17786ff06263e347f8882b835223da370c2ef0bd61dcc93583111fe2021c47b40b7afe611c424b84990dc220ac13b826f016e541c7ea40b78852115c3e485ed0772179c2ef822f00a6017c35880352f5e02d402a82852bfe512417786d309921534be78fd31fca3f8405b81f31fc6252c3b2957e9057400cbd786d3207a5ebc359882b2f96486ead9903a905702d4264805f050a24f44a381f31056244ead9902c905756ec81d46e1afe610a422b87c90bda0ee42f385df045e1a24370868b2bfe5124be7882b20021d5c803482b87620ed401a891306260d7c7f78cff20851996bf997f108e23c9478b805f016a199434587211e4d1996bf88f252b2220ac33297f31e2e5ebc11786b12bfe3c4c23880550a9a1acc01a82ef2fe23c94bfc894b128e257449e86e504da1dec78a83131e5520ae11797f31e2e1ac4aff8f1304525ebc3698f290bce10a42ef87c90bda0ee4a248f2d0d6600d4177847100a65fc4792921b1e3a56ecbfc8f271296252437993ff10561d9479586ff016e3c54784826d06520ddc0d58f20aff35ebc3698f29016a132402f82852b7607cc79357f3afe61244238848d249e3c82bfbc7571e4d5fd63af8f2eafe75fc4bf78f2508e2493abf8c22f0d4a5bb2bf7c48f20715fb602c819b02bd5c968259005209a3e343b29724afd700cc0c155ff8f921f1c21495fe8eeb251c3ba8708afd33cac2b8951a81db013c07657e79eae577ab4ac7c70f8a5a52bf2c47720a9564678e921b89263c82489c68b0d1a414c81895bb203921b63e387c310d921f641e944110fa5182436c3132e3d00b681c89071ed2016c7c69591107a071c436402b8afa40e40d984832436241c0158033005a)) (q (ReplayFast.packedGroup 6 0x2cc05180b70f8e1f0c11781c3205a1aac1a2902b0d7225d42a685590f1240c21a2c7c90f8e10cc68c41c3857a02cc08996910146115c05b81c30dbe12c468985530ab241020e1c0b302265a44051926b08ae02dc1a281c30ab2344c50984b1086a1f243e3822f05521aac7a486e98dde1a1a1a2c4d31a42156482983450e7a412a34cc6b912d9070e82982a91e9d06662688d24816702cc37f85eb0bbe15c405980a324d606640e186991e86013cad58d1d20591a6605182a90d3240b2219c6ef08651a66051926b08ae02dc3e1845b053e1a9425a8d1b1a1e1c1c66e41c3833202cc02780a324d6070c7a1829f048a06241bac13701a1070e0cc80a3016656dc81684d9038500e601c97d2833302cc0e184d109a60dd40cc44358d4a116c7a54375809e1a9422d83748867286c3434375ab563d2a0ccc4d309a202dc1ba85911a2610cc21a86990dd23d24782805d03325e9a374c2a91fe6411c48b8f268d3302dc2f383b10cbe31622c8c0a308ae12c21bbc29f03110dd637f80a308ae02dc3e1918d06221aac82997052dc212d21a2d05f0a12347a0e1c0a301d902ce0518f89016603b69358d24816713442698f8f05523cca051c2bd01da1ae405180b30eba115c05b87c70bbe1f0c3e285eb045e15c4bd48345201a1ba449d894128824ffc9ca8f9d038615547c18591096e3c5cb8287012b060bbc188900f0afa16c47f48a0f06ee19a449c41c3a01a17ac2ef8571016e0eac1da8d13096e01142c88f8309e2070c7f4434581da028c05995c50d7202dc1a285510aa63cac7c98591286e3eac49d944127290d162f585df0ae2028c69740ed814602cc3ae8457016e179c2ef85eb200a0af42b8904b0aa2344c25b80ed068a16442d18fa50b0a34b21a2cff120960eac1da8f8d03870c7417c8cee814702cc3ae8457016e1f1c3e180a3096e0d148028f2500ba0dd435786ff2d223e343c888790352154c18981c3174a3fc4826826b27b23f721bac75d068a401405180b308ae12dc05b85df0bd615c4a8d904a868b1ae405180b3016e0d1478b826f1faa1d2c3ab9009200e578c49d94410e024e5480793d91f390d161a286b90eba02cc22b80a3096e1f1c3e183750d321abc37f83132d221e4234cc75701661ae4051869920a657047934699816617ac2ef85710eba028c22b84b70d721a6438697bd1e551c3605b87c30aa23a843e695c12fe91a6605985eb0bbe15c43ae8457096e02dc3e1874b0d323cac2a88ea10d8f5b24bfa46998bd6177c2b880b70d32417caf1893d12764ef4a20955b0f063d3cad18f708d3302dca8d43759e2a1d5cbe783752b823fda1bac0b70bda177c35786ff08b65a447bf850306ea3cf21a2c75d0166115c05184b7016e17b42ef82771e2e5fdc3ab83450d5e1bfc22d96911e12140c78283758aa6136474743459e2e115c25b85df0bd65fa2051c2bd0145092e0d5858311462e92051c04501661d7405b87c70756177c3e283b50bd615c4051900520961a640768ff1068a3e942c8831d1f1a5c941258163035646c417c8669119a47942be87bb27fe0c9411183748b2301b422ec1b527150d167f88551033e1b1c35f8fdd24424122076c699016e5b847c68163119a4f944888fa50b0a0d12051c0b30bd6177c2b88045016e1ae4bd480a3201a03b49ca8fab09e2028c05980b70d7217ac2ef85712f52403407693951f5601147fb826d1fc64f643ab922120a61174386905e81db02dc46a887b277a250c0b18f932dc23fdc1368fe30eae488482995e320bd028e05985eb0bbe15c422b85e70b221c8405181510b0a168c78180b3016e1ae49ca887b128617ac22b85e702a2168c3e383b10f8a0ed41ae87bb0da203b41368ff52bc61d5c7f940ed9fa63f542a8819e8147164405997a90bd6177c2b8804507560ed407680a3108e01b467c8fd3012206d418e93531efa091417c829f17fa075c79d4cf980da01142f683ab0bbe0ed41368fe90eae3fcc04881b5063a3dfc9a98245053e140c79e84d903ae308a423cf9904da3e6a051c6b9008a02cc05b884712225b840518f7892230114278484789e23e72076c5510aaa3e747ea8f8304da06d40768fe88e431644bd480b30bd6177c2b880b7108e1c842a88555201e3e747c197f3037203b2390c591108e179c22b80b30bd616842ef8571008a244439084f11f5924462f384570bd616842ef857119f23b9c13685831fc9211e05985eb0d72177c2b880b7272a236442389110aa23d52488d00f1faa1d9419997a08b2302ccbd486b90bd6177c2b880b70b2224449ca88d9108e3d542a88555201e3e0c3b297a1064a0cacb2f8fe90cd246327aac5850bce115c2f585a11dcd24462f38457016617ac2ef85712f5216442d08045122213c47d685831e071f0c77a8ee70eee15442aa8e1506223e0a488c5e708ae02cc2f585df0ae25ea42c885a1016e1d5c9108f032f5a21ec4a195e3122133e62f384570bd616847fc8cf91fd13c0e05985e708ae17ac2d085df0ae201143ab92212f5a11743868911a0c233e4804470daf52011405b83ab076a578c3c186f3127a251c48881b5063a092c1228669050a0a7c004870d1e6213647b0491187620ed41b08f55058a57ea2c8c6b9016602dc36c93d90b224e5491080091f521e0c7aa45918d7202dca92419f833e1baa059c0b71222) (q (ReplayFast.packedGroup 6 0x414c005903b0b0e4df2051c4a5249d020e9358083038640b2041c0a32002002480997f120561a3c05b850b0146002480997f12056020c7f682cb20021a3c05b83750cb5020e00490132fe240ac059903101460a148008f01016e1ef40418fd92a9a01f4192834b206608ac495902e84571adc3b2868f083e1bccaf1879f127a24ec3f587e9128e4ef4ab4896103e61c2c1158005045a1e8426584d70f9e0de4ad040838012404c0599031014640040418243068a0a82285d02f06ea578a1a2d7f120561a3c05b834506eb24f49de80390a650d16657826f1e3a01c48c942a1afe240ac35d868f016e5ffc7c44083afe240ac35d82290d1e107c21480b70f9217b43e383b90bce177c1179449231a1a1c8198f890da61d9482a8083205d02ce00490132fe240ac21490010f921f1c11786af0dfe57fc3438f890d6621b47ec8fed04da076481340a3a002002480997f120561a3c93580b707560ed411780a31e860a848168039277a24f405990310d5e1bfc123930b2bfe5b0c7ec958f1e390b2e13b826d1e3a48847ec42a18f921f0cbb240b3a0021f0c26c8ecd20021a3c01c93bd127a578c81787cd0e9240d2051c00920265fc48159001016e012ca67824905de1abc81880b30622028c7c440b38012404cbf8902b0096092435782a9205a49ac1ba80b281e71c1441440b3a06240042ef87c30bd6409c2b885511a4233843838d3081471a3c82a895f277a19849e04009814649ac05982a100120b2c815868f0a1640c40e180f3068a3d0ca67837506223e24bf293bd127a1ae4c00437580960924a6783ab076a3fb4b5882771e3a0dd41bb4345814649ac1508009059640ac0e1902d0d7202dc34780a1007103ce14282a101460024165902b0d1e02dc8168345205e1bcc14f80f2868b002405183450a670a7c7a143458012028c165902b0166115c3e487c5058e3f641378f1d068a03c47b2450b8d1e02dc3e487c50d5e070c22d902d1e86136401c88cb129214cc14281f3205e0b1c7ec826f04da142a299c6af0492091c0228fed04ee3c72285cf1d284e3fb2165c0a324d6070c35280090542028c93580b70f921f1c117902d0e8a40bc35f86f305961a1c36586cf20663f6428596131e85142e114869508421f1426c8039118e510441494610f2e3b3a165c009014640b43a2902f0de60a8434a86a5016e0054179828508b603ce7a184d900c74ee401c400980121d1415080f309a2134c051926b016e070c8238f4b08b65f843578f6b11f6018a079c0a324d6070c004874901e6002415080b3014649ac22b80b70f921f1416382cb0a1614ccbf08f3b04de0d147824533876e0ec47ad8f3104da0a7c7ae94cf2d0e0342285c68f0d72549403142cb8f86411c8278f4900960a7c22d94a50d5e3da4825850b0f9a3ada079c009054202dc3e487c501e614cc1638581208e3da47ee869500720b2c03488c728821cec368904d2a6240e22c0c2a1016e1602163c2c70daa1cea299c0a308a749ac0e140098542028c93580b70f921f0c117800908a6414415486ab0e4e3d3426985332092160635c93ac8a671f1c55787130dde3a42229c009054202dc34a84d108a63ca40199443277a24f429986a508b603f47a64533a0921ae49cc44538542134400480a324d617b42f385df0bd614cc22980f91ed9114e22990488a6702dc3e487c7045e1a948d684350a163dbc16b96090dde0c2a229c6df0146115c1a24433853e0ddc122938101a10026051926b0386028c93582a108ae10cc28480b70f861f143b080090cd2116c22990471e96134c4b38e8d119612d441780450a66092432082db1049114e28482a1014649ac22b80b708a5002628482a1014649ac22b80b70012114e26884b11d19002628482a1014649ac22b80b7208e114c7a584d312ce3a3446384b52882018c2c08f6b00123f7a229c5090d7e028c93580b700960a7ca528ec2886714243e487c7045e1a942298509016e1bbc74b42a1814602dc3e487c70f8a08bc80082a1200a1a9421990070e7a1d3480490110a122b0434386cb0dde403c3f38e988867028c800859120121424219459185421d1480244338542401435280a3200249ac05b87c90f8e08bc21a84d50865114e5608686886b3a3455286e88867116c79f42a18146400493580b70d720a847b0806310f6250c0e19399200d070e3e487c303850a8605985e705423fa413b826d1e2e3f5403582c5271657ec9ba80ea85430a8435c86df0166028c22b80b70f8a0d1478b84b500ba09bc4b78fd510f601d4229892d1286403c8048e990fce5f6c3714345808a01ac25880948543028c80080b30bce0ec4284850b20123d844968fd504da09bc7f48f17008a235cb73959a83331cec804406380c6142c4b740b3814602cc93587c90f86066480381c38d560a843934199814602cc800926b016e1f0c0cc8d1b1a1e1c1c26a8cdd053e3cfa0ccc5910d4a02dc11783448167028c93581c3033210cc35280b30226028c05b822f086a5a44bec443582261f243e385df0bd615e48188d190ab2284c3744433838602cc01e8113014649ac05b85df0bd610cc3578579086a1ae434c90310ab225d234cc183274a1a6221ad02b209613442ac8d208867070c059803d014649ac05b845b0866066481544338d2a1ae4373893d277a060c01c8f428387) (ReplayFast.packedGroup 6 0x70c82340058852015c28f926b0f921f1c2ef85eb045e001403e803d200a412426886d30d0e1abc82590390ae2154481c851f0bce177c32886471d7500f601e9009045e1f1c3e484290da61a1c357900d0d1601c405b85df0bd6400c2b892211faa1aec371894127ca028c7f4826d05463e7422e8fe907560ed47c196b105f25e7a051c057016e5b847c186470aaa06942e4403d80ae01c428f926b0bbe17ac11784d1007a57fc35785711256417c041903c807b00f402b851f24d603e407f8f6f2fc23d3201ec05709a21a2c214851f24d61f243e3822f0da61a1c357803d01433f8c2ef87c30bd615c47ed85511d7e1d243e68fe6807b015c28f926b0d7600f4048c26d1a4900f611787c70f9210a436986870d5e015c05b803d014250ea01ec0b7007a028405b84370a9a02442a88f932dc20de2048cfef2dc23e2a03ec0050852015c05b87c90f8e08bc7928f291e2e1b4c34386af1e5601f49cc893d277a1a4c790407d9e4a1aec789807d1255001602b80b7000a3c9478b86b501223c1409289668123015c78b84d10a3e49acbf08f070a1a3ad2031c0a528ea0244014812926a5001603186b500ae1bcc28f926b016e0014af1893b129e028c7b097e101fe3cfa051c50d0e660ab4159833d1fa9001605b80b30d5e018c35a80a3016e015c002815f0bd6177c2b884d10d16011428f926b076a251c9de81f312ce1c541428f4f1f2609141bb96e1280a03420afc2bd0d25001602b84d10d6a1a2c05b9041000a10dc092d3bd01450016268841f0d6a1a2c37980b72bc624f49de8775000a060a059c063008a092414f804504920a143458057016e02cc79f84d52bc624fc0f940b3808a092414286b50d16015c05b84d103e6251c051c93d2731018e02280570de602dc802869509a2028c124845b050a018c7a440a38d5e412c02b900509a2147c93585df0bd640e42b880838aa23af202bc0090106057c02b80b3202e028c79240b3afe23c6425787430542406a02bc15f010602cc00480b70f921f1c2ef87c30bd608bc02b8fff202e107c34a86a5024a23444368f850af2407482a8559118e08a43438ad30f9a1d6481042298d661b2436586cf2036407c7eb86f30eca08a4414412580120ec41da8feb024a1b2c367901f1fae0d7c1358cfe824b00247f586a501661f243e3822f0d0e049435280091ffe55fc22d8a1109b23d02092c6a5001209ac7eb812508b63d8c0778f40845b3fac1d883b50d961b3c80f97f91fad015e0af97f100ae08b47f8826b1fba5fc419e82c501ea3da2116c08301665fc40af822d20921bcc802869510da412c81c95df0aa2232c466894912ba1d7c82787cd0e121c2c32e84d9050a0bbca678f4880af057cbf89005010602cc02b886d209640142ef87c30bd640e42b885511a621f343af904e80af00cc34a97f1016e3fc402b8fdd00b640e4ab89057107e412c9de86af0dfe00e40b1845b2251015ebf88ff1016e08bc19e95ff058a1abc7b4904b00ae415c81c422d8e96020a0afc08302be08b43a59008845b057c041822d00120b2c051874b1e5108b60af8083045a0024165c74b203508b60af8083045a21b43a5905f05a63f8435d82ca85a755341a590610d6e0b2eae0903c848709bc02d92a2845b057c041874b1fea09dc214903d016e1f243e3822f045a1abc37f86871f221acc2ab422da07a5f9c82f415f8106090c18882cb0d6a02cc1698345277a0dd4059868b001202dc117837904ee1b9c49d894326e253ac0af900d0d5e57fcbee95591fa9057e34580b7006600e4ade815f20821abcadd415f816e00ccade84c904ee06cc38a957102be015c1168f4f2fc23dc2116c22f0d5e1bfc11643799fd23fbc7fb87150dfe3dfa1bac0830166090c35a82cb05a60d149de80b706ea3fa4aef8fee86eb1f0c13b8d3b0ee64ef43e6875f2a890d1635a868b016e4f02169c0b30d1602dc9e08f1701661a2c38180b7277a256c01c8f05053e116ca6786af1e420bbc79585510d8e1972121c31105961ad4059868b016e0d1449e893b277a4dc4436824305a63c5c795803920aa3c141ba8f0885a721b49de80b30d1602dc169843b1faa3f8c01c90551e763df41bac29f2cc50b4e0598729277a0b4c43686b50d1602dc1bc84a5045209bc02d8b752b3a0c941ba44a59faa3d6c01c807729523cea169c68b016e0edc1d882ad05a62dd47ea803900663cecbf195bc86f31a2c7f18379055a2dd21bcd00d1ee200e403b94a91e9d0dd615686b50de65a549de868b06ea1d9450c956886eb403c7b9803900ee52a47a8434581661a2cc00431185961ad4059868b001202dc7ff8f19068a028405b80391e820a7c2cc94cf203a0c4482a8f84868b00cc35a868b016e3fac13b896d127a250c9de94eb007256f47a084c92fc23d8c02b97de859702cc3458009016e028c7ff90152bc624f49de895b00721c547a08f85053e1bfca67901d05de154432e87cd0ebe408215ed3bd1a290a860228729016e0edc2f383b1217a590c04a8fd71ec60b4c03682b31b7a07fc06c8c7e8487179c2f5957c845b57fc7be40b3801202cc3ab901881675fc4be2874b0eae401c82886b501463c9c01980b3200e02dc81d822b057a414a115d509274a50da059c75701463c9c01980b70f921f1c11797cf04de3f7c36d954d08d6562c192834b1f4e)))) (q (q (ReplayFast.packedGroup 6 0x346475688090ebe413c3679664805f0324002803500fa0c4c37f97af016e3dfc0318f15005e06a47f897f10d961b3c254822d1ff25edc02a854d1749018e0648005006a01f418997af0d66014c05b84ab0136493c04a8055031a3fac036854d0dd63e6a017c005006a01f418986b1016e08bc78a802f1fd657fc24e98031fa500be03e86ff000a00d41898f7f1e2a00bc06481a90d62109c05b87c90f8e01740318ff90e022e9446e887b0a9a21144a182950a0a022c2768fd32f9e5164af18ff480c701f437f8005006a0c4c7bf80c92f5e02dc3e28062816b001429c80b481ef4ddc59640638db23f4c282826f00c503260648539026502d629d80b4819301f4002803501ee1dcc004805f016e04cc0648124826701f437f8f8b000a00d41898fef016e02d425584a9093a3c8481c9015034e00bc13b805d011653ac4a1865a824b1f0c3e28441183e3a9c7578ead0c4a202415f40f7800a00d403e83130dfe1f1c1d587c3076a58aa03ec0050d62177c2f5807d231a15d405940f3afa23c9203ec00500fa02ce02a8537052901f600297af0d6600d417780b70a9a01f425584a9093a02cc78a8ff11fde3fdc7f5868d00ba02847fc86d91fa609bc469893b28825f54076d3951f3502ce002807d093a12a425583ab006a0ed418e8133027e1534bd786b3016e02cc36886d92f3603b40798f2b1e423c647948f130d1a067c13689071e165f5c78340f384ee1b6459681b30336410480a8fdb1e8e3e8c346838881db0014bd786d920723c947ee81b304d62cb2059c00500fa127425484ab006a0eac1da831d027e02cc2f385eb0b4240e47929017209a06cc2c18b8c8167001401a807d0882127425583ab076a0c7409f854d016609dc0d68b2c8167179c2f585a1000a5ebc359803505de1f0cbfb8f2b1e5a3c8478c868b0eca10842c1877b1d8a2b6477a80f312b101f6002803507560ed418e813f016e1f0cadc809b0eba01f40598d191d5a09dcb64875f2ce102ce7fb875f0e6101f61d583b5063a04fc7f890391e4a06cc5b74057abc6244a01ec54d006500260048057000a5ebc01e807d0db203b469480052f5e01f436886d700ae56cc80c850920a101f600297af016e179c2f580b300fa34d468c84630b4101f6059800500fa015c28f85e70bd603dcac995b30942406482885a12b6903de01e800900ae0014bd786d501db56cc7ef826d1fe502ce059857d01ee03b2059c00500ae486a01ec0b300fa001435885df0bd6509c01e40f780fa001425090ac81db015c00295b32032160c00540b38a3e00cc00240a18eca54c4a39877a801301f402b8005001212b405040a3800a128492740a1ab66411a03ec057000a5e6cad98f2701fa3d2a031c83d2f3a21f202bc07d0a3e0014bd786b1016e1f243e3822f2b265e6c3708057095a5fc43648f191e0a3ca426a85090869015e002805f05b6147c38187c90bce177c3e28057058e018a02bc51f000a017c16d87032f5e015c36887610123179c2ef97b280af001428f86e1052a015c048979b2f5e02dc2f685e70bbe17ac36e87490c9e028426a8f411e923cec7a88f451e7a09b41a840a19d8e14a475a4091800a147c37082952f36564c03e86b1045e57fc2508f1300ae3c147928f1509aa024203ec7030a3e0014bd7805f0bce177c03f959305b61bbc25c86d300c75ecc3b04057800a1ac402985df0bd6565201ed18d0ae900ce37082948013147cac9800580ae147c002807f00125fc401984bb2a0d00ce01980092fe2001402b851f24d603dc07e8f692fc23d22019c033000a015c28f926b016e1f243e2868b007a3f54137958f048624ec156937100c6135479f845b2fc219a47b0843b0331018e02b851f01d900f602b8033000a147c93580b709a25fac9de893d2b1e00f413b8fd310da4e6435a80a11fc100f605b80050066015c7ab97ea806702cc02b8033200e134c7a580050a3e49ac07b97e11ed500ce002807f00125fc402b851f09760024bf8800500ae147c93580b71a1e070c823826f2a0e3f7a004c0570a3e49ac004803303864062019c0091ffe00cc80b80570a3e001403f84b524d602dc3e487c509a25fac68793bd04de24f47eb82c72bc6406a019c00500123ffc01980570a3e49ac05b822f0d4a00f480c869509a2510c465894900fa0a140f98063203501f60048fff00ae00f480c84d1000a00cc05b86952886231c9b886a5083e1f243e3822f257e0bcc00a86870d961b3c114901f1fae4074aac83131fd5018e3e487c70d922abc343403d80125fc47ff86a500ae147c93580b70f921f1c3e2822f05521cf47a0874d2036134c8108aaf0d0e1b2c3778833203d001600280092fe23c648d682851ffe1a9402b851f24d602dc0e1845b20323d0434a84d10072232c4a481f30e8a406a002c0570012001478c807d01fe3d02002c0570a3e49ac002803d00c6070c79340638166018c7a5807d808a015c28f926b0bbe10ca031c063014602cc81d822f0f8e1f2421490510da61a1c35790530aa201f402b851f24d6134c75e40b380ae147c22940a388521f243e3822f200e402435586d30d0d018e02b851f24d6018c0e1900680c702dc35a80570d1e1b8c49e93bd12ce01c402284290a3e49ac11781c30756177c7a5806301f23daa03ec5df0bd65a4437f8570807b001402b851f24d6) (ReplayFast.packedGroup 6 0x3fec13882651e5e3f9c021843c885b00540028fd10f921f1c2168f2f04ea099c8278fe70462077c36786870d461d7480885e7076240d42458c58885b06ec04d4427a02241740028fd1076e17b41d585df1ea60aac281828925290e5e82e9035000a3f441db85ed0756177c2808f53055613541448d6e87130e241cb917309a2459a1cbc4d509b24bea1c4d3252302134c9804055880605bc1bf8cfa802b0154573822300290dd647e88e685db18ac3e0853f0bea1934491897f12061fbc3f6858d072e143a12fc58b20d1005600a8a8c849318fc0e1402787f6009a00ac2db0029070e40a846e804f0df467d4023a18a099c13a92bc803b4eec1dd401586ea19dc00e82ed002a10d412f401585da576401386770d0200543d88436802b009c17695d9002a19bc124805515ce008c1c4830903850e265738453071219dc34087bb25ca49ec95a82651435008e01382ed2bb20e2433b86810f76007401189552bb20ff402a8ae7002a109c216891d26c613c40db85d90ae610ec229cacf0b5a2b7221dd0f901ea478221bc38102de0d8a21ac677003a5c0cab242ed80aa0bb4573402780aa009c57344338372169a1bac05506ea2b9a214d0f304ce4ac21dcc3f70e5a036c9e5438994d22bec3cd8adc86f3134c8c24375843e26d21a2c94b2f550bb61088a00838708644ed41ab890a436203ec8591251009e0138685038601f4408968b035501f601381c300fa073430c82ec80fb2abc1ba8ac1004e070c0e6807d05db0d140d5407d804e01f40d5c213140101f60e184bf0a46009c20586150bb2188c0d5822126f607ec06a89b5159e4dd4a9d807d15ba1ca42d6851911da19320e1c0270436276a013c379151a084440c867d00460b6c16c82830432009c10f8990804f0ffc3e287e5004e1a044df81c3039a0f4c1c1838105d90de6546840b0c7e008c40c96472c050dde38e945686eb17e42fb8ab286a3036cb7a434b86fa10721a2c7c52d1d0c4630d83e128ae0bce2a782f286170f7c38f832c85fb0f7c9f942f38e3e575215ec2bd2ef6433a169c81f059f1c7ca7b42cb859e0bf2163c3e103d5092e1e8824a857f102ca9d42bda18e121424892c485530f0ca1142a387924e44a1742a18c7a5d02125c2e306fa0c72116c2e306fa0fec1ae42298a461f820f9c74b01a5070e4df91c3141106ae4078af483531fbc0d3d3e90c99067e074937a80ab015429d86571046067c3078a8d042e276a0cfc0550a7651fc50080550a76195c411820f1519066eaeb9366833312fc2928588832718d42d1405580aa2a720afc3fd108504ce31c81258c1e194a07bc60d287103ce203953a81cf17649a94055802a0074238809500a90326bb484830932123c97a40b58c7617c2051c4750902437202ac427014602d4241847500aa12043ae90dc816f123487140b58146015405a8429084e1264247875d25e902d621484270146015486b848d0eba438a051c0a3016a10a4213875d2ed102d621484272eda43d43ae80a38852109c05190db21c211cc87440a38852109c051847f09164bca051c429084e4bec23c931080fb19dc34081712d39015602a8429084e01f2050c4912d0901f603190d708f64362031c48708ea437a02ac48f00a9015e42e88fd0ab901562148427092a120c97840538082585a001c1d70346000a01ec69b007e517cbd140358d221b9a019c3d32ba500be35387d9297500ae01f95a0801318349db4005800a00ac01e802b001200cc7f69027000a5ebc359803505de02dc2f383b1076a17ac017902b2fe21b2c3679013206616841af97b5033e2e941258fa103663e24adf8f1c805f00ac00480331fda409c00297af016e00bc37f8f890356014c81786d30daa1b4480997b5174a40ca029c0090056409c0198fed005e1bfc7c481ab000a00d417780b72f3656cc7a1902d2bc624f49fb81d7000500be0158009204e0014bd7803505de02dc818868d005e40bc02b8009005602dc00297af006a0bbc81390310d1a0eac01983b5063a1b7c7f686b3127a24ec4ad94410ef61d9481986d70db2404c7ec97b5033e09b407394611f420c942be95bf0972564a019c02b000a00d435885df0bd60c4c8c68575006500be36986d50da2404cbda80a1206500ae0028055005e1274015402fab660012015c053005600bc05a80c9000a00d403e83130dfe5ebc05b87c707561f0c1da962b0d660bbc3e187c50a9a018c69b8d3d1a76202405181a701ed028e7848f271e5e06aca8f94a3128210340c9406384ee09b47848f191e26092c36c8f2c80ab014c015802f016a02dc3e187c51d4e3abc68c8ead0ebe09dc4048f2e80a700ac002803500fa0c4c02980b70bce0ec41da84ab061642f4927809500aa01b468c940306ba211c0ff8ea51c62056c658402b816a03240028053016e179c3e187c5005612ac051809500aa01b47538eaf1d5a500c3af88091d4a4084016c5851f5d00ae01780c9000a00d403e83130dfe0bbcbd786b1084e02dc3e485ed0772179c2ef822f005600b4bf895ff28923e347928fdd10564132016cf19202e12a4116402b800a00ac02a8295095213bc079402b805e0324002803500fa0c4c37f97af0d660bbc05b854d033e018c2548f8d1e4a3e94125904d0da21b648248fdd04d600ac0164063805e02d400297af016e1f0c3e28ea71d5e)) (q (ReplayFast.packedGroup 6 0xec414e822a807b01e411880051f923c940188ff104e21f0c80b805d1b9a06cc0c6808b107e4ef44398e952096097c802869d007a555212fc0050f8e0eac3e183b504a744dc35683190f1506ce7f88dcd1e4a094c0028fc91fe20eac1da825f226e0c6c82582f7169a06cc81c425f800a3f247f883ab076a0c64ac68f8c84a70054792901700ba00147e482710bce0ec480283450fc608ae7c6810901f63d240248029014a571a0cec02d01221d7c81580051f923fc42f683ab0bbe0ed43aa9047033a590c021804700820c647c69353200a13ec7a482f503ae13445fc419da05603e47b4416381ea03ec7b48f49064619a40404091805a1d7c016841b0121025e00286910d1a3f3a034d591092e12648134067a092142480b4061800a3f2c13a8f2880b7350c06c8c6880b315343c6403d84821534a7640358eb600b60028fd100b24084016904f00c210b47cb805b20221a74822847502c6231ca2080351fce01a4a3095310afa019c8344035807a0164810802d209e0184822842d1f2e00147e8805b20221a7423a8163118e510404b8f2f0aa617ac2ef857303be00d40fe8faf04be3a6a04bc0051fa2099c3808fe72f6241a202dc01500b24084016904f00c200f43518ea320d21b0c2168f97000a3f443e487c70bce17ac82285a10b06067402d8a9711b21a1ca6d86cf1fce099c0348f2f008e025c7d783332b010676822802d209e0164810847b0eba40d2030c02d209e016401e85e70bd60184b36948b00cd018602c85e70bd616840308d3480cf1f1c3e286cb0f61018602c90211a32116469440358bce17ac01a405ba8c2117c7f3806703be3eba01ac1df2f6216aa016c0592042179c2f590450902016c01e80051fa200b413482751fce07f4797402d80b240848228481007a1f14bd88fe7006a1ed4192834d005a25a201ac0592042411424086b90afa00d4a30405ba0d21684a774035800a3f4443d8943006901660028fd100b2016c8278269072d016e02c842d1f2e00147e883ab0bbe0ed42f586cd29ca419419082fb00b640442bc85591c1d016e00a8f97000a3f4483282fb076a0eac19087c90f8e177c2f586a30d0e41142ba855514990166822805920d2179c1d883b50bd6016c80880611f5e16942c3891f1fce0d9c1998e2d091a123c8278fc51e5d018602d805920d201845b6904e80c300147e890110d3a00fc01e87c70f861adc246822b03b250dc8328f97127a0c5408481b7277a0d6c01580490a9a5c04213405b80b200f403086db0d9a413c0ce805b0932094c797405b80b2018436d86cd033a3f9c02d82b31e5d06768348fe70bce0ec41da85eb1f5e16941b385870666392a030c05920d200147e885e70bd60674827869100c255e449d9371061a3ebc2d294fd123e3f9a186c059033a018401e82b31e5e016c2358fe680b700147e89069209e1a44abc8031128653ac02d8dbe856700f4129c047012d018602c9069033a413c35b803d0bce17ac24c84931e5e40d4038856d2aee0c8c186906320ba3ddc2d297cb2b1224ec7f3937105660184129419d8f921f1c351946b27bd01662f383b104aa316402c904f208a1b5c1b287c90f8e01c4a358f2f0d46123c80840598dae01642308f2e80b309547d7803d208a00147e8803104ea01640ce8499011620f49b897b12d2a3f9c19296f0872f541c7f3403d9ff60e5c7978435007a413c229843d000a11747e84453a0d200f48278435072e3cbc7fd80051fa2114c810954d1ff600147e88f2f04e233fc7f344538d2209c401884852b865314718836f09ed00f67fd80051fa20e5c797827107560ed482281b308a641a4237906506360bdc3b28dfb14aa23dc01e84831fce404481086a32bfd11be00a845320d20e5c7978ffb208a06cc0028fd104e200c43e487c70d4211bc34396ed0d9e4084ab18fe688df114c83483971e5e3fec82281b3086a00147e882311fce0ca447b8a5f05ea123c7cb91372021114eb368435872e3cbc237904f086a08c422990212bfe00147e88ffb006209c4192849d1232419435690110922247c2f383b12a8e316224ec3971e5e3fec0d9904488df10d41188453204257fc7fd80051fa20e5c797827100621a84351906520223a5443b93f12bbe4112229c015086a08c43e487c708de413c36784530d0d11be0028fd1072e3cbc7fd845d835a570a21ac3251ff600147e883971e5e09c41d883b51fce0d7c1ae825520421cbc21a888088a73fec0028fd1072e3cbc13883ab076a1a84351975f20ca5f1c17b8cea887b5a548104435a9d63a4c8224397887a3f9c1cb8ffb0bce0ec41da843500d601b47bb8faf06ba07fc19381ef18ad10d61cb8ffb000a3f441d585df076a4d7421a8094887b0e5c7fd80051fa20eac2ef83b52d9e10f421acf5300863e5c18c81eb05ea075c5dd4397872e3fec0028fd1076e17b41d585df076a10b4b3982651f2e0c647f382f52d9e01bc3a88f53013e417415585031a9640421cbc005086a0e5cb3990350bce177c32790450c8e345a1cbc015086a3fec0028fd10f921f1c1d585df0f860ed42f583971fce0994506843720d21b2c34386a12ebe1a8c83285712e0910de1d883b50f2a0d7ca1f4397ad9e1d441cb4435a06a10d48088487208910d681a8435008e411423d84a3204110d68278493208910b60028fd1085a) (q (ReplayFast.packedGroup 6 0x684901439592f225f444688c32daa0e54208446b8c164fe222fc1512dd1009600980250c12183c0a64453839618c4229445d8026008406587252db9115637685c524bd114e25f91a888a307343e183e1272d10f60098021019649a4067443790124dba21aca89101e2bc21a0c70f086a11342ec85e5277e0e9c1a0443587460ebc9df85dd068110b60768852884f1ea41a243b78e722012031c0c92f0e018c1dac0a321ad033600b800d0199076e1fe86392d0622b4aee81cf0f860f54a078821083a076c00e43ab8f7e17fc3ff439789ba17542ae4365880e25121afc6290a4e116428d4015880e00521aec27525110bde17b844e8333072c0cc435b87a6183c939835b26a502669b19683013100e63d487a300710d6e456830d2bb90d3631b881b07fe113a1a2c63b08a1005631c8945002a07ea199c60f29cd0c96365876f00710c6e047808d00510c36052804900290bee9b183a303d10be6306863907c24d4c93994df128a07ec052801485ef1b449df86f700790ace03b93e0855f4264bbf429d8a7e18842c7425f9192162c3ce42558f6e1fe43d84253809a13e41ab86ad0585090637c80a90715005600a905a80670054019423f802a5e4a115c0152edd076600a943c83670054b144197802a5afa04ec0150139060e00a96fe82ff0054b0c415d802a4f120a7c01508a904f600a937e81db0054af84099802a574a04bc0152831024600a817e8117005409e4081802a5542034c0150e21019e00a878080cb00549ea4061802a51ba02cc0150efd00fe00a85cc807b00540a74039802a1a1a014c015005100d629f80318bfe1c6a016c04706b100ae0158091000a1f1c1d587c3076a094c01e87c51d5e00b40188035012200143e383ab0bce0ec41da85eb0636025c6fd80672a0e3a5c48d85a11d4a00fc1b08038807f1f1475786df000a17b42f385df0bd601e432f892b00c21ad4396872b0dc6370449d82d7058a253caa590890cc63eea01cce310f360db47fc402d807a3462015c03d006200d4048802d0072400ca8380051f8e00fc7f782730d221f1c3e19015055e531417781b3127a4ef4015854d0f221a9c81d81830ebe409a01cc03d006200d4048802d00ca01a434880391fd23ffc13986b9298a24f449d894310e65104a75854b272a3a4c7c18f9d0cbe3c5a01cc5e7076200e47f5805904ea3c54037809b26ce571c9ba815c80b31ae434895c5298a076478a893d12763dfc040944101d900e634887c70bce1f142f58273220a00e402c95c5203a026401f86910f8e1f0c9de8873005609042a682ef0f221a9c80c81830ebe404a02cc6910f863c6479582af298a0bbc49e93bd00b200aa01cc2730d221f1c2f387c50bd600e40458099927a55e448d901e81170a740458f84807309cc14e91050d220abca6282ef127a4ef4015854d01165b3c01c408b8bce0ec40408c5880731f1c3e18f931e661e4401c86a71f1d020608481b500860d6a034c0050bda179c2ef85eb1f723eec34780051f6e179c1d88c5926ce571c48b82c51e1e50949ba95fa80cb541c018403d806200d401e8091006a00c4032800500d23f1c13995070dbe405435c97c90cca0204439893d2f95020680a86df2f9200147e385ed0bce177c2f5823f2d9e3d12034c065000a126424084932a0e3ef478c901304e655dc80c874b20361ad4be5893d10e608fcb678f4080cb541cbe1403daa0e5eea018c035012200b400283b707560ed404c8065032e01a401e808b006209547878f211e56123478b86ad226e1d4c04083191e123c9c78282ab0455095600283b70bda0eac2f385df076a17ac24c84911f8e410480186ad226e1d4c04083191f1640ec1558f4504570bd41448cda81173fbc24c8f14807b3c4c24c8fda806300141da83ab0ee60c6c04c83b100623c3c79082f70902022c78c825506ba3c2c1938ce8806300141da83ab0ee60c6c04c8499090a3f1c80a803103663a5401e887104aa4dc41308fa2832f00d404880991a310196016875f012200d404c83ab0bce177c32880652ffa197c9a994468133001404c81971f6d0266002827304da3ed2032d7c1008e08ac32f9137012a00142f385eb00e201ac2d18065013108ae02389570135089e99885a2833b1e34a5c8572832f09cc1348fd280cb179c2f585a307620ed41ae800507560c6cbe18273033a01947ed90151f46065c193943480cb12040d8901d1fae3e7c03283270b5e37aa0cec1b3090206720d9cfef05ee41020ced01d05ee3faa0b1c0051fee3f3c1328fe2807b0ed41d8835f1fde3f6c01e904281173cb40028f0f1e2a0ec41da8f1306be00f61329566806b00d401e4067800a019c7db8fcf05f23dea033d45105ee0bec7bf405d99760f34637403d805a0674792803d00ba1d7c815403d8122067401e8fdd000a3fc47e48f2504e20ec41da8437209a019c12a8fa506ba2312033c0911fe200b40ce80051f923c94138875f0e9240ac0338d10807b179c1d8803d18b23c946e6808b2fde4012045c1632056017624a9038807b08c40028fc91e4a00c47f88271044e0eac1da8079007a0954aff904d0d1240e402e848f092a401481586ad0d521d2c18d904b208e412417b8e950eca295c35e86f30ccd01767f89039000a3f241d583b500ba4014356831b20960bdc6fd405d802a00147e482710bce) (ReplayFast.packedGroup 6 0x21c24d46b3a7fa2bca357c62f15711aae3ee855c8d4b19c454d44e589ca0d62338c53b0ce119de10e89b28ce319dc35282170ce11a964ff877113b11a6eaec89a48d331174482858e828b1dcc3ea870302891a56131855c8d27208c32b468d8c5e27ca345ca0706b6278a343c35b13b1195631c860f0ca91a16410860d2bad1a0e10a89ba8d03468c26e45cb8c5a072c21284230b620eac2e5467f884a10843cd85948cfb14eca6b46798186031c03880288b9724142e54677841e19c629d865710462a2a29ac60b0a6919be10289d88ccf1eb42d346658c6218cc5634663864e4a92330c4c50115197630386031399196e210842301b21452327c2091365158620f80090ee6158408993652f1e27322f5c62d0416098c0e5841f084a11743df8ad1151e1574100811326ca277a2f4d3c30bad172e212842102a6163a2e4c7730011171631e94028acb0f44a2e45618ac2172c2b24505aca21414407880d1dfd1416b2885051d0d14260a781fe8a0b202474444f78e3e2044a2b446f87de525222ec423084a1ffa034c4410c2204e4a8c8231249615142a1806901860c6c37784ba887b386477587771df110de1f09762886b1c0c4039456885b09ecb57441984f657bcaf3855685ef0b849d0401380260bda186c01306191056009842c8637004c18d4039802600e200ac01300290266009809886b7004c1ad4033802600ca11fc013047d08ae009822a8727004c3b641b3802606ca179c0130725065e0098196813b004c04e41838026060a0bfc01302fd0576009815c829f004c0a7413d802604f2076c01301d9024600980908117004c045408180260202034c01300d1019e009806680cb004c03240978026025a167c013119d01660098058807f004c01f403d802600f2014c01300510ad6ab68330846704fc118c49d0bd25b12117c5d903f5081e29d865683b3183ca6b41b1aef242a418f41af8eb65b920cfc75b02c71d44a2b4025a16a4a6c929826721a9008e95b927d04ce43ea010c023218a49141379282803702148434013835e19c411886830042009416d8013100e106c20c84150eaa006c0e693970bbe17b4015960d093a54e43c8846f02c6285a00dc013004a105420c882305b2008410381cf272e179cb014013804a004c179801300362bda009c0130a09006e01282d9147e00941e987c1035e004c50b82db003628bc501827b039608441048ae9136e54449118ac314b229ac39683c511e9006e01282db145a004c4fe802500261a0c338867f05b219e415a8a170422082406b83d3045e26c457183092a2214240d88a55047246ba009c02505b60b640d783fd039e19fc33c8013003608bc010819f01d2580c39d89450bce4e5c1e883d30196076451e8a1514522aec5768a5113aa1cb411c80b92279076610c89dd138a27044f08437139d00960d78679003600942e481d904660b3c22e84f7044629dc2948435033e171416b840714162874a9d963b14fe4f44539843d045e000493384590a6e29ba2e2ca9114ee19fc33c801b004228d439d80e901b6479a0cfc01b0042591c0cf44098bf24faca174233804a2b8a0ecc02515c6088c01281af104a006c01081d905ae08ca0ecca1d004a528c0d788250ebe006c117802114ee54cc294800103b208ce074937b09ed07660098233003600842048a0b03b2171221ec43d0b8b08e452244fb8c1e13ea012c0251362087454444fba8fe1d7c0994025804a544427d4025951200942e245cd8c6a535c276c75f0ca500963388683035e1e2c2f2846f0b9a182c30780252dba13b452a89c714f629cc08e80bb2255179630485e48b9b18e42e695d68bcb18e44c085cd8ebe1942179c1cd07a60bca2e4c1af15e1171610789fc887b0f6409b843d27e9166602f804f0aed0d56aa690c8869f0d541a783ba81cf039c0fd44e5801a4f8226fc70709bd10ae05484e5085516461f097748b130e043da4587802200340c345839a1616065e5820518c515e608981dc868318ec1a0449d8c22127214ec5ad0539028e24180a281431224050445186de5bca1a0c17729c50c964088340846b08d419242f988a20be21dbc409076d15c635094ba89d718cc8d0424189d609021c9c7c32c99093e1c9824e82bb4d5c0ae433b87de0cea1f9c62b07e508ae1ec822a8adb18a4b1f4557879a57a2299c3f72cb514361fb936a860b001418242f78c760f541ff881505ee070a285c8110a9d140eb1a87da895f57ac14b445d895e267454142f3846608d43e283ff077506be0108503274606bc403845d07c2186c17941af835e2a242818451035e142c27b84af0446101c201840b29ba294451e8a6515da0efc1b59445117e25fc286450f86d60b8418042cfae2e088ca9941af8a1600840d78207103e5e3c1ea861b059e583222ed45708b9143655d81271479142e010860d0a060f84a04881d0a9e5752284c6710d065444b9045038a0614164fe820313ad140e27d81af839e1f0c0d744fb89da2a2227bc4f713d6088c4fc44f78422083c54144f183721692276c21713ad135e29d947e899718dca8e44af843a088c4d544a982a2163a252c6172f210b1e30d82c689471cb406e9360893b14dcafc446f95e206c652a8777159506be1fe83d5272d06963ab86568347068c0d281af036242720d1c46f219a068c850446f835a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108421185170c6203549bd89f6807f037431786bd004e2b8401f8adf09c61ca40e486c903b610942108423075623bc2898ab881bb009c06e862d03360804125836102a626ea1b0c6bd004e03740cd82010c5a092c0ad8a6d07f605440ed860103921a0c1c0922329f20e9457e869b06c1092e0ed860103921af420f84250842163c34c89050f7e098c57e85c90ab5080631681db0c02072435e854d083e1094210803f069a1e542c6856f120a1efc13185eb13721574a5b811d14b5066e0ed86710b5e2a6a06ec6711536076c01386c90d7a16bc06e80270d921af40ed84210846577445680d502a254fc56386bd2bba03540ed84210d92108c45681512a7e180420f8425069a1e542c9890504c6157408c811d134a52dc52540dd940e138c1a687290f2a193c4f940278d7a076c20f84250f8216dc31580dd0392180410588f9004e066c2d7868d0ade15742ad81510f36044c08e8773115a27a412589e6833718ac3e0845d120a1af40ed867113de22b40a8868d0cfe16c453093dd1341009e33881ed26ce03742db862b0f82076c30081c90402082c47c88df03aa1b2435e841f084a10842d7849b0d1a15bc2ae807f02a2056c3ca8113023a009c0de838314ad03764ec84a90c1603742db862b0d061b2435e81db0ce2107c212835b1c7e044c0cd89ef0b5e1b4c2ae898f0b7a23fa0cdc6bd0952182c71f81130d0603742db81db0ce2107c21281cb041623e40cd855c895303742db862b0d061b2435e81db0ce213cc2b084a9152a27342d7860f06b61b4c4f885cb134512a606e85b70c561af40ed8671083e109435781cb0cb6238c473890311fa12a4307835b1c7e27bc08985af0ab912a635e81db0ce2109421089cb137a16bc25488ac8cb71b2435e841f0846196a357c0dd0b6e1b2435e841f0846082c471865b89b6137438380b1250a0b6c4e145618d7a107c2118ab113be4a141ad80b1140a13740e5820b11c513ce2db86830d92076c338860d09e6066e2d7819a89e71af40048773281e1c0c31581db083e109421084230ab623e447f8903041621642c781cb09b6054445689f081bb16dc27981db0bfe17f431586bd0842108c32d86af139a2ac41ad82d90ac227c451b88f901ba1cb49e3851c8d5f1af40ed85fd0bfe196c2f985b70c561b24211978f0a72277cae7935b05b228145188a4307f20364396827b2985196e562978f154513ce0ed85ff0bfa1a0c33885af0cae2a7c4e584f3152916de3e086830d7a076c31786af13a616dc32d85fd0bfe2aa456f86d989e6195a32dc62f0d7a0d6c4fb81cb0d921174477865b15711abe3e086c90d7a076c31784210846072430086af08ba23bc55c85130e5a0b6451d46af8c5e1aba364c6830d911b4e35e81db083e10942108e3f07a6044c911855d11f2240c105858d03961e6c4f446c98a3e195a013c6bd03b626344cd811d004e266234dc7bf0f2a15ba343c62f15b5082e21284230f8218ac40141db84162a2c0ed8acd15f2206c30494e68ccb0d343ca84e30e522afc327c4250842108c31485132a7a16322b7c425084215ba0edc6bd03b6199456683090c9e27fa0edc1db13b119960ed86870d79181630186988b6f18bc315863313a60d6c4fb41db83b61af43f287c10cca208c32b851f0a72181455641db83b61af431788ad27ba05445668adb14ce2604315867f100e20d44c2934c83b71af40e487c10c5e19c454d8adb136616dc315820113fe22b40ed815115e6181c34c468d8f8218ac34c46818bfa0dd626e83750ab9196e318865a8c0b181420f84250846072405d86808c5f18d4317860f0ca61a0e41186bc8ccb19944ff465d883e108c301942128a918be3648635041619c420f84250846197434187c10d1a27245388a75039214b405d84dd11c6200c3178a788d1b1a0c31a86c90cba27640e4821504061b4c05d87c1083e1094211868d1046209c32b88590a3e1372346c62f0d361a32369c9f12bb2268a341c20b0da61a0c36ac81b0cae1d2c271468393c61a0c10195d9140d1b4e4e48a93042a080c4cf82bf13d91b3e30688210ca519762f986530416197441089c90c0a29d232ec65d13be181455846c98c6a1b1e30585390ca11a0e34189e28d7b082c5454699884a108434c46b7a97e204c279466f811600a422585728417082c3648aad0c1614e4a3f45bd90ae1ada26fc46727c219a400682988417082c40b86cf0416205c19984de89db205c19944df842e19bc4de420b84161b2431c8676841713b426f89ff041626ca26fc4ed0b7a2be435e87db27ae02c45798671083e202c36389ef13ca137c29089f28d8f180c3e08671083e109421181cb0c662004413897b10b2515426e8a210a42288a346c6330d1916de56d85b713650c8e2d186d7064513b631c85bd0c1213b43c945bd8d9216f456a86c70c1e085c4e846c78c7219dc568880b0846194428f8ab7042e58ec1dc89d1144a28e400ac3dd08d203049a980c5002919de30686c68b7b1b24367881d0d9216f436788070cee17f410b8af30d4a2764a888a568d9f04cc35e46a5883e1094a178777289d16f63648acd0d4a19c42118af90b7a1b3410b852d2a762764203813314822afc40383b88d9b16bc56d45bd953616f44d946c9841e27fa363c81d0ca51afe3ca858c8d7b085c4ec456f88ba15ba35bc41f0842) (ReplayFast.packedGroup 6 0x55041d183e5080e0cac289807701d202940f485db07625352289c8090c4a169c1d8c7950fde260c4b9942f0446291a091c0a5037e048c0208028865755040b8813727ea0b940df80a506362a6a17dd42f14ad050e03e89b30b762b3410689ff0c7a0eac11041318c7a1504098814305f6555c048802908ca171217dc63d0a8218540e681f926c60bec04883b12b0d054e383865c80fb054c4ec832b01ba144c56d821f00fa1524108898e8a9301f42fc88090c4a18f4111899f07fa057c1d5968301aa269c2e4899902fe268c297864d12464f1c0ed89a480fb2024312821113fe5764a9d83a303ce088c2fc841f084629f42e48a4727ea4d5c058854900fa29d22a4c52f14e9144e0a98adb0a2603744ec859315e612a44ff820d13651476028913728521642289c9d90d66144c545815315b60cac3e080dd0c4a044c4ec81392bb22b344ff81cb0b61144e11180dc89f313e42c8432b82a60caa279d453136512be40894572a521c3c02c84278e6e109a254c63d02be0ff49d193fd09370c340fd432b86562b6a114c62304510cae57c80dd04220caa1cdca570f1a1ddc805432b81ba0cac54589ff2bb2087c4d9432b804e088c107821d15ae27ec15f89ac854b108421186230a250a769b49454840315240bd812f12d5076e21084230c4614520a9c9d901ba076c2db815304024ff43108153083e10942108113027217ac553855d11f2098c48189250b1e054424d864d100e088c1088a7513e20a9421b891c8403076c2db81530a5e4ff40898139274602c41008acc82a713cc0a9829d01ba1884317841f0846088c53a852f0656072c1cd864d0fc2249450f885107ba542c26e439b93da201c404867115261e540698a790e52193a195c6210f7e11742b789250f2a19341088670853b03740a997a5061213cc31787bf065618bc14e839b093714a4551439b873608444f8439b9c7e1764210842304960ff49b1815101aa54fc551429d8c425e9405887bf083e109421084230a5e137447188e710a2240c40188fd124a0a740e5855b0c9a05443b98777100e092cb5589e686571884058841f084a10842118aa70a5e137447189031006163c0e581510a39054e279862f0f7e107c2128423022604e409b8153093602c42de862106562a9c29784dd11c621444018925039619344fa84a9095d0cae2de862107a618bc3df841f084a10842ae85b111f2098c1c7839b12062494b98829d06561a94326852f14910cae20f862f084a1574480883b100e192c911820114c6292419595028b7b009c5648aab0402149455e4153826e04e401385e91592294c54285c9100e202c577815313f6072c31685bc8bd304e409b8605022618bc31085e90cfe1a061118a7c8cff188420f84250842157447c826312062494b9887950ce214bc3264671900e203c40489ed2b962a4a302c027155629d455386051491126e09b8139022613cc3df802709362aac5538a490c4217242d888071012072c55a829713e1126e09b8139022618bc013841f084a126c5648a530aba1ddc47e897728c60b6c515449ba7661764310852f0936199610889fe89370ff40fd8151036e126cbc4875f204513ce013841f084a10845588aeb0a5e18842fb8665022604e4568855d040223e405880bd120628c42c783dd02a2088c10881e9151e13cc5024665804e2bac33297a50c6119960138aeb0bee1884297841f084a108421180b109ba238c481858f02a2088c1088a8f04962812317c0270bf2180c55545eb804e17ac56485fd1555181640785c88bd717d42fb8aa68b7b009c56485bd14a517a60e582130bd116de0ed85b70bd6181418480dd0c5e196e11189ec8c5f0c24013841f0842079c9c187db074a0e8c0619641013a00a4a9681f700ee01ac412850525f2439c27781012629181606e85eb0c3218144fa935b270628941118a7d1c7e4ecc09480c3156e0274a9685cb15aa12bc9b78a388c0b037431085eb0c5e17e43108619083e1094210842326ae4e0c111865b148e279c71f93b30226030c3028a4a8cb718842de87770f1a40fa317ca0515a218bc318c223151d18be9c185f50c32107c2128421084638fc9d9811301862b14302c55d013a14a447c891d278e035428a45eb842203722f4ca7d0b7a291a2e5c407029e07da2e4c5ff0d4916f63df841f084a108c2ff87770bd116debc785928b63107c21284230bea1aaa2c9c02715ca16361118a8a8ac3030c2a6c09d2a59076e0ed89b284430884545451d849627d203ec07d0c9913ce1fe822e80fb01f426e44af95a2202456a44a9900e12bc566449b8f7e18121d5c3d307fa0262129c3e10c36094c16380511cd20d5c354859086c3065cadf424b87fa08bc71f41db843e03720cdc40b0c7e58d4bd2415381a61ca4ae58795004e10942108423157a18a42c68909106e4de428e40dd804e2b9201fd52d27464ff4186937a804f1a1c06e803f004e1a0c36486bd03b619c4210842303362a844f1868b07a62b1c06c936d2a7e29b40a992231375080620f842508461a020cdc0dd0d92199435e40dd807e009c34181db0ce21a1c2d78aa10666272a01fc1db0c5e19c406e8a990d9a0374013862f15c2066c0ed8601083e109434a803e83371af40ed862f023204744d494b7149d00fe01f80dd0c5e1af40138ae109c61ca436488ef1572)) (q (ReplayFast.packedGroup 6 0x19ec33987b08abb1574779414b803200340a54595808633da19fc41f0c360be49d98e3f07fa07341ea87c32f1e207c1698311086e5b4c20e80a7123a0eec19f940085f316c417c85948b1b207418842f9883e0be42c64559a2fa45dc3f3917a893b45e48b2855922490be640e8132847b101c17c4231ac4a1274118977d0cc108ee0628028804f08ec11e80268aaf08646214425842208645d640af880e09f41ee835301ce172c0a7809d015e4d8a073c1670252039a180d38d0601107e77a841f0b7a16da20fc5a5083e0aac20f85a5104616dc0ea842507fa0b6c4c094f301a2155c2b1878d0cae1d5c8c58d910e0e3b122dec203199516de2d282d9083e16942db85bb8a721a4a2dbcc43083e10942d283092a22158c6ef8ec505b65a5c6c845a59cf6085c2d245b5889615da2d2ce7b083e169427d8c428b6339ec2d2c20f1995014e029947489bb10c426e45959cf6085c621441f8b1a103416c841e8ac7158c70a458d9de6088c73d435387ba0d4a2b7c3d30b29107e73d841f1de5108e1288239233d107e10c8c430422332c10c82db084a0c241fe819b083e16349da93572c6a187c2118ddf0ade3b5c9b78d908b2b4dd42ad95428b27031c9da458d9bbe3b144758d908adf385cba884091dd1158e3bb8ee68a9b2064a8940278a9a009a2b0c619276a4e0c71f80c3025202742e5441f883e066c621455d8422332a2adc5d92c15155e2ab80bd01762f822abcd7901723092212c42517190bae3e382ea802b183c00a4027804e20b22a6c0270fbd15262238576884b08745c68425042a310a28ec5ff0eee1f5a289c27b0aad10962128209199513e61a184c7126d1096212835b1cf513ce0a787d0866f0b8419b4425884a3bca26dd33d11e2049a24dc62316f9117629787e084ab581c12a4425843e2e32211c5291dad107e4048ef6877b188c76c4145828a1f4a1dcc211043e2c821d8c40b0f86073c1ea8249102a576c0c789332b950e6e17196ca87230b8cae4438fa9e2096c03c891c86cb101c1b281fb02ce053a192d3fd061a4e8a187c3d727ea029404e42fb8c360b4a155c60b0a72573a152d3fd02524e8ca6f85cb018602720cdd37b0c7e102c3e281cf10320b6cae89789052e591c0c78307033509fe122930b0b31037636b827e804f037410c802680b3184c02c830e84ff4f44a0e807709e9082eaf3946883ff1cd419241db8a8218fc2d240658f5a0eda013c02700ca2b9209ec3fd0c7a126c0af40918c7a02440ff4131a71a143a03ed42b0b2901964ec807d0262082c03e8065026204f40ed821113fe12a42c641db95a217d42dd85ad13722b7c56286250f8214a413f845d11de0a940ed872d01b2290c0798a0484ff072c50295d90c6104f609e8af884af13bc129413d80fa04c4105813d057e1992110c3e10a3a095c27c82c6818f030c0638028841b1a8434f859082a7079c1d1953a82630194579807d00ca054ca2989b30b7e2a6c10693fd026227fa0a9caf315b616d4279414389ea171403b80ad029e03a2032c07d00ca050c11089b2828704f430a8e3f136616fc2da8a9b15b604c410689fe827b26cc2dd8acc80cb088c2fc8423084a1efc03e864300ca054c4b88803039604f40a183090fb609fc53a89ed270615820a9c13d0c9217e40a9830903ce04e41de87d30ee64e141118a75150257d42d98a7084ff088c5494153827a088c0a1413d8c8e192432185f90f7e107c212842302a60aac09e880311c61374058839a827b04f432186490c8e0aac2fc83b10e06054c26481cb05f60e4457c81cb05f6192413f804d01820e3c2a689f4871f17e4324838f0fa6191ca17855514ae04dc7ca875f1f0d0e465128a3313ca16b415f8a2685f74f5c1848223143d04f632186490c8e0aac2fc81530f7e107c2128423077202c426e88e310b2200c1c887d30ee64f2457c841f03960bec09b93811f0217642aa8a2513ea0304205813d2c050bee17d8acc8773190c32486470556054c1cdd3f505f61f6c51282db0d010aae2fc83b10e06054c26487bf083e1094211897112f2200c42c81cb09ba02c43ed93f5077209fc1cd82ab13e90e6e20f87cb073509fe3ed829504fd0ee656a8a5d077228ca13fd3f50fb6072c2fc827f055627944f383b987ba52341dc42ab881654ec105427f8fb628944fa83dd055654b40f1827f026a0272210c04d29310ee620f84250eee50bc195d44d0ac5050e1058af9057e050c31389fe82872a2c15f8acd0bf21efc20f8425084627fc55681cb0c324d5c4018e3f14ae23e426d406580fa050c032420b95b616b4566406595b6019410585ad1012191c195822314fa29d49eb8153143d0cae1848acc841716d44d940698a6e01a2032cadb0b5a16d41118211041601944f6832b0612263a105d3b524ae29f409c899e80cb2b6c2da85b30b5a088c323935b0c3220242fc841f0842108c06380c30a26269c4cf89a1132a0f4c71f83ab08820f34a4880650bc62694bcb83b90ee6265c3e985cb12e201ec7fe820a8a27030c063809d159a0c240f3813914e20e8cb3e96c489b7044c3bb85628763107c212842309b621644bc83910fa90cae4fb85ad13e9050e0a188090c4a17e43df842508460cac18481e7270a0e8c1de87732a761f4c4b888030396196a195c1431012189403e8acd0b721994aec81712a76) (q (ReplayFast.packedGroup 6 0x2e523dec7070f7a51523eed68128a91ef6a938978802b00543de47d98c525482290c20f164913762fe84bf0a421372299d33d113214ca3ebcb47085a2e0a0d2c1a528ad1f561d382812c191f3e40b81328f93202c5cb47bd968a136c5c047a5842e2c3a247d2fd2646123c87543b5aed603241da476fa9ea2e5a389c0bd01762c0a385c76f2b950ade45482b6882b20440ff87130cd21052076c7a501da020438544158e6e10521c3c81f05f60e1a3ddc2d91b8d1e8e05c8d568edf1edc06987352c8e572c20581cf0f8a1d9c3b7830b07760a0cafb87a28f6705543cd93888f6351a46dd438787c2186c0e687c307fa5e24b6c84372c1a4e8c1c3891d014e56123d4cc4d1012313a3d1d5fd09e91e7e31f840b2c5a4dea124c37d24c9007631f840b2d0654b49bd81cf0f8a0f5412494e1031e00723cec2810e851e46bac8e268f131cfc3a494568f0b148c38247838f360bb23c0d34d17d2049c61a477f924625fc6db8e89024e39b23bdc72d18690ef631083bc8ee332143968cc08e471c8c126c77b100e093434a821f172e1dec10f87708ef7189c31e824d0b56087c2039363166e1dec21b8b812c762e523bdc64105b22d923bad5531cd91dc6126880d05b22d9a3b6c0d91cd91d4e6cd88091b311d0e200945c8e7b02f45ea473b9c3a51546a8472f98c608e463b424d849a1c8e10f8b768d4b087c5a2424d849a1c8c352819b292d1c8e12686a5292e1c8c2d5863b0e86087c39d8b270e0e5744075852f0e7e1d2c35491d683870ffc31d81fb02be073c3e283d5102a070c227818f0f520eec01c810c856f0fbc15b46a58d4a1cf4397821f167d1cf6352821f16f51cbe352824d0b561cbc10f8b3304322c1c2548b7910124dbc5b8472f8422087c58d46a5849a1cbc352873d09521d0e10f94ae8e7b087c10c8b048d4b1cbc2d5821f168e1a94597963b16811cee1088b148e5f093439786270952525a399c21916211cc610c8b028e5f16ac10f8701172a23ac59b472b885a2c22393c3f70f825ca2392c0bd01762f92391c61b00251c8640c811e8e3702f4b5646db817602f45e8456580a21b6a1e0c71b1cd90e561fd8564865b0f041ca42ed8b5a0bb2179c2731231041e139810685cf0f84179415d839a0572161c3df0e3e0b0a033c3e907da0fac6444039902207fc1ed871300ce176c1968717010200e4173471b901e3b82389c3db00ce0cc2388c6410a091c3671494551aa91c2e1ed878506591c261e09444849b088c126429d87860a72382c1a7024d09362d597372e8a093410f8b5f167a2cc45b0842d08322dacaba8b68849b09342d588072e8a087c111843716622d7c59e88eb16d109362d5880704990b1e1638e6e849b5cdc9bd824c858f396c4758d60849b087c1118b6b16622cf49b78b60809f0934027804b058d0d2e1fd834a80c3526c0304701972a20245cb46fd8c2211242b946f99bd220246f346f79a7a202469d45478a8e169a379c69f1ba2036464246eda73a1b44a8a46eb87f60baa374d3bf065a184caa446e781b63172333c33d01be05dc33340b58f8a02d2371c5d92a451b8631d96588cdb19b49cf46dd8a5214c468845478a8e1eca36dc965226e0b0a36bc047008615ca369c06d00e2500a366c5290a5e37f2364d50726620d8a357c0d70d5d1a8636480d70d411b2666280db19111b0e064908f0146422a00fc01f00225b040484271800209c48658267252109c613890ba8d7b011cbc046b380021acc139826525551ace96c826925211abe06c8dd28d5717e42fb8b788d53035c06d8b1c8d4b2d244048b468d4303646ea469f81b6035c660469b88ca12e234cc499091a436234ac63b2a251a3636b86cb0971188e2978c208a2b188c25f85230a29097e361825e8d1714a470446878f5a0d8a032c63b00c91a0e2fa8c3e8c0b181466a41f38ebe07ca191c1710c7a0c8ca6a46819cc202ec60c467f888e12da339c04700a206fa32ec17502d61972056c6fd015a0e2a338cdd301b2321a332d5cb0e9257ca330cdf51d0e1ddc73a465d84764e8a27ec4fd2a1910e62ed843889fb504c9c241ab89fa3f0c28040a1aa5602840d592f08cb70fb41fb8da28c9314a43244509880e14222f5c1750bd508ee060823a8c9f05d42d18071037d19262978eb88c871c7c2c8417b8c7a101c9b181fb02f6053a318c5290a5e396a317c5290a5e3ad2313c641290918166648777192117ae0b580288bd3335c4048cd48b9305ac09481c08b570b6c2d5406180c20eea2e2c0290636545a2d5c5ab0b7f088c2dec211195116de26d8ca28b570b5c16d85aa8b631ddc5c445aba93e55040b885b1044616f40a982bf0c7a19042df85ab2a82553c0a982bf0c7a19042db882527465c2ca5445b78b6e1e3473a8e271bea342c743877706da4bba2d5d53b075a0d4caa0817102a60afc1ee954f0c7a16aa2dfc8070b6e14122d5c385040253749c0813727ea176c060802900ee16acb5c829f064116f6100813702464fd22dbc1cf0c364e8ca2b952904821c8c9e742b98e5a0ae409345b1a8fa5764a4b455d883e0be4410833f0aae3bca19fc41f05f20f5430d833f0b624e049d993fd0162044c2ae94f724461c0c16981a50b6e08447098d8f1c9252d469945b798be325c63994b51919157620f82f910420cfc2ae45b1867e332c1048b8c8b4b) (ReplayFast.packedGroup 6 0x20b6010862719724d5c3dec2191761189e01086268e7718942fc85290e0900e617c8211004220ec39d880d104e00e466b473b90761cec3598021043620b45d88723197216ac1ec813703c602c43de8c76905b3354416974c90770084654482da9ba1c8a415c27b2929209e654880f19a91cee010973726ae1c62359c02104223212109cc85042636da049c093038d1a966db880f1bcd1a2e2948db0834f069c9a64021844600843458da11b6e08644138bf2872b5b041ca468b80421a922b7c21917e5153e4c1845592e61cec700402190ae00820bfc79b1bdd00860bf88530042201c415817f108e066c1e99789105a153c9fe8437036e2472010c17f10a600840bf822310750086010817f04322182138c75f0eb61aca010c82b10ba0ff41e9802127fa207c18893a32d12005c0db967a80432174415817f04e21b342b783d30d165c8c22a838f0852106c0104429837206ec1254021804210a43ae80008d170f4cbc4875f0eb65c8c22a838f0d65115666d8cf511d633b2138c82b10ba57641e983fd01ce05fc30c9383276a38fc06180c706c2027448e807700ea1a2caec833f07a609c42c4972308aa33cc20d842980421d74214427187a65e243af972304e233ca430cbd318064dbc5fd485d82fe088c6fb8d4926de37c242bc2db108d214e10c8c00908f05fc1118df49077066c6fa482b82fe20aa1c3d78f070d20b670f88091c391fe610f8b4a86c30d843cfd66712391c3603a9536835303749c795f282ff06a40bf870d08165a82386c223035205fc31f840b2c7251ea0c3c391112d05fe0bf81a9030e525a1cac0ab0051061e1e8863f08161f140e7937b105a54b4b41879f2d820e540c3455d843230ba0bfc1a90c7e102c0e7952d2d061e7cb01974507b205fc3fc87232bf908ce73d85b31cb106a641d8223043206a202ac79500aa1e420d4c1a9104e08cc6274391914a227c9af864c84670b6c119435f8b5a30fa119c3fd29e6207c41383fd29e6201caec855d07061d541c887811306261c4c48889106e2294386835f046631345f2851318510d7e61a872d26de036c1af8bd88e1b2054386482787fa4e042ec96388e1b1884ba4864d104e16b49b78bde835319040d4850529ba30620d4cc191d1204dcaf285d926ea53749ab973f07b2079c31283f70e1a16acb9c86310f2206a2386c1372bca17649ba94dd26ae0f640f3870d27e9211608080f9221653a48f4470d8c4a5cfc31888132a820be4b9c870d0c99210e9b78c128e1b248c492897f12e64d343868e22907f1e6c606483d879a2f9241dc2191076201ca4f821f0e022c3c1fe96d89077087c5cb8b0f105e20ce5c084db16ed20be9ad8b8126de2cda416c13d0e4517b61fe837d213654da09ec6191c7e04f40f444c38bda130a415c21f16ad20a64068e1e90370f6c40d449b8c42126a413cc310b5a30ba40dc7872d4d20562948c348c4714a431146838bf61a0a409d6bb2949201610c8c36900314bc5bb40c5826e4fd4af280c50182176404e81f92dc606f23f6d3572d7a4fd23f5cb5b17261e6c5c5418f839e1f1420580d32b964dec0c7952c8fd3201cb238504850f0b841e288c1050e227417f42cb85c20fbc165466f8c2219ba143c7bf117e23044208973050d09be137919e866b056c19a972c84ef09dc859927f04de490239bc6990e6d1f8e1d2927082230e9408847df87c60eea0c7c18f2e311ece39f875501a509de13b826904ea430a13bd2bb04ce43fa135c7b304d609b413b90c084d74ae413590fc8d331f7c34c848e8fbf121c249849521b91ece97390d104de4a5a3b7d0eb2e8e120486f4737af0a43a2385cc750ede323a08dc70b1216046a149c5eb05251c2e31587b281db204407683db01a600e439b870a889f06cc9fe43f3878a09ec1f942e985d204b4a0642cfa85a13fc167844e80b320440ff95cb01a61b4402c47d7a14e34da3e7ccf105c233f23e4cdcf04a2349a3d5cde51c9e094469c43b187624dea3d2c8bb130d1dbe11c8c608a0313fc280844b098a00a23a7c40d0dab148470c404f87c2186ca36804e8d9f0c8caa043f38e5a0fca21ac23919f9109e13d88a1113a22344608291086a1c2220ac4032b9100e64088427007103b60ff8811082a53443d580ec8d871c5c3c746a986fe180a33ec3ed1261180e17193208a435c2469b44dd90ca5cb2105c20b09c1024e095813b005100565c7801516ee13741ad82db0126208ca4995dd01aa0ff433e86030a422ce416c87d68cfb0b6c36a860316762e145cc841905b22d2226ecb772942024c41194930c1e4a1416c867d01624d9c3b78b89170213745a246038c6a1b3a049cb7701260b6c16c8b81166e10645a241a5897e15b4a5895ee8127024c3428b948127528416c835b067e024c0d286030f9110863548b4101b22c5a0d2c2db01260b640d287d71671069641181a481270b641ad94f50d422e145a480930f4a2e62049c82305b20d6c07583d3250a5024a0780092da6108432b853b0e9e024c9b393e10d85148641182d9168a2cdc290851304f60f44443841d165a22441be846f16b91f265928b8103322d123d2c41905b62cea33bc79b16b9148659b8b0f171221845ab44dd89ba52c499e401596ce2e3c5bb87a50cee1f2c29087cf0f922e5c00a8b372c762e0233bc5210c7219dc5ca47c98f92)))) (q (q (ReplayFast.packedGroup 6 0x200c06a856d0a2a097c79a435f881a04ba18dc5ad0a4612fc3268923278e240c28c93cd2b990b461b5867c84e357646214187907e313a087cbdd17b61e145e840a18d0608640c3863f26f658cc15f80d5021e302461d80250c420d7c5ef854d2ba22fbc617855d0e520282087c1872a5a054415f863f10a6043c097841f0a9a206431080212b961e54ae68905106a25cc493942f04e21932087c40b2a5a18fc3e281cf0c2e5b5c252961f021d061e61f8011025e576442981872a860e040b782d92d765b040a681c084e314a461b4255881230da0efc5290811061ebc7818703bd08be3108781130626244b988a5285e0ee43264187abb2107c40a883f030d077eaec978f083e188400881a79806314420485291871061e1768c3482bb088c5fb412f84463062064c0311dfd02861f78187298100d62d6803481230dac38440398b5a1022008c0110bf617d42fb80390142024406495eb043e084458f40c9802217ec2fa85f7007202840488afe8143087c58395eb16e5024601c80912bd6525a048c039002219142f980c907b24d4c05080b705de189c097838d0b9617b40489661067e038c0ae863f084903262fa85fb043e2c2a01cc0110bee17d42fd85f90be60bbc9c08211007200845d38bb310362eaa01cc0110be64e0411185f70bf600e416c8c10807300442f993810bf617e401c80c907061e1c62640c9802217cc9c082230bf2206c0644039802217cc9c08682802300e4008949e81435d14af582ef0c4e5cdc0ae80b7012218fc071953705f2088c10f8b6b16c22d645b185290f05024e1118ca0804b08641118c14804718840d38878802300e4ad782ef00220f64a6e95eb026e4e049fa93570bb25b4c01188610042101ca9d937526c608fc40281a905f25b1cb0294e90282012c9d582d107660c8412a823503e61a34051882d0446340a011c011270217649ab93f52bd6537401c82ef10c20084203953b045e4d8ca5294e90282012c012802304465ce2011c641104a43ec01181012651008e32088250a7a02840118092814356240ef84b6804b0044a6e95eb05de2184010935727ea4e042ec840726c6529402594e900724dd432088252da61fb4b9e9565004a024e1118d0a80ab088c318401180720bbc38c8021080e54ec17c80550e724dec11f96332be60384008813b05a202842d98c0f0636024c22d821910a50286177871900424decb1984072a76591c11f87392be60b4431f93552c0a54b4a0e813b00220384b6b87c52b5e190443c80a12dce1114138845b8b321522138c2cd04e11116ba5845b00be111475190ae88b7116c2598c0f1d46028a22dc7590a6e21da138c38b0c390286177871900424decb1984072a7608fc39c95f305a25d2cb02813b002218fc4578647014218440f987b3035e140422d8041214d0286177871900424decb199647047e1ce4af982d12e9654b4a0e81f3035e0284318837125250286ba5827100be465425a80a1181d191e39c95f32c0a5b5c39d405585de00e438c8021073600e43208677104a10ec17787190042101ca9d82f90f6a01543d186470b664cd4607853701a2464411186808f4700e438c82ef0042101ca9d82f9087601543da86410cee20949a0467785de00e438c8021073600e43d1843b05de1c6401084072a760be402a86768f470bbc38c8021080e54ec3d188b90eaa5b4233bc0390876188417787190042101c43c934d13122294326851f0ff61c742a3881b02a221ea2a3c1fb0a8e19da43dc621269a2624452864d130a20d4ae6855c90f3088c60248778146303a430c0390b7d0e6e1bf839a887708641118c1c80ab015410d883e80730bbc01c82d90c4d10963da821f084a10ea399c21f0e6500e617788710071203e10c8bde8e774eac18f9195012517be10c8be4807321b49ab95eb10ee1f2c10882ef05b21acc01c857d0c425d4cb5185ef0e762184407864c8e7731e439d8c7090ef0bbc43888770422537466a487785de21b4438c2d9004121b610887bc8f0f04fc3c396228c0708a473345ef8706180a261c5ef09852186491892512fe25cc4309455192a32d49a68cbc90c3327466c934d199921766b185ad1ac9215e3ab875f28ad214e1af8c42908f36442d68d8a901f14a4660471b8e3642c4637479d809a504a36ed3ab2c39074e0e9879c832b5d3c37181948cff4fd49ab97772da6062a2a4c63f2c0a037411996751d464fb42a4423385f219fc36e90af0b6608cc10b8c1e8dbb19fc32086dd101e16cc0519747089614f22ccc3130b3120b685785ad1d3d203e68182171781024e07080e30125201631f83b68ff70864311455d8a5215723d1c2f92e72085c1af43b581761e8a115cb67101e2e52064c219183502de30c87fb0455028ebb583b50192028c05b43bd8c4a0ef223fc47f262d1f46a18867783ee07eca5e942c8a8f50b402686e2899320345cb44258cee2e5a1dcc52910090b46168964b2c1d0d2e2a385a280f701ec0d442018a523b82048c40704020e340a787d1012109361e8834a8073008401c83b9083e53742124039807220b41088021108e16ac264824d2d461acc2f4885310ae136c63848578d660084264824d2d46211c2f488eb09920934b5185ab0bd2214c9b78cc290a733644758c78908f1324126883ba9ba1ef2416c2111059202672988091ca1) (ReplayFast.packedGroup 6 0x3241f18025081618fc3e28023100a0374b23811109ea0384071808b025e15c43b394b92e3e00bc11881832f3252f40e389930465032601180c90049060eb2493d2828b0514a964161ad8e526c85b414588161f140e7810d2c5d04be30885750aee151422585088223073c0b7816d021a58141dd94bb0502022c2da809c81931c7402c40a18c2217c4262866e804b008c01280a1061257642ab40a18046009417c81530432088c07980a0812302442a0863d02e2168c308832300ee03a422085372c3502462a0863d02e2168c203857f064601dc07080c8804b009401183090222008c012830928a602441118e611cda58ec743412d83f6049e170836b08bd02460118025061209540484111844635a2048c25f04463a22012c091004a18ba048c21917ca08640128023025e313c0488c29022258ec61a411185b20eca048c57d0c26207c1ea94f724461d5c41f87b52669009610c8be504322054088947d004618440088c01078a049c2fc8025183e14dc0a2897112fe4d34606816f26ea0e042f18c3501224dbc2b740258c4216cc326892312fe4f1c481934d181a05bcaa18c3501aa4dbc22c856d17e6175435f8024824f5e3c62641118432313a048c1c50dae0242064c08b2d8902462e5812d038101561b6816080630efc16840238222008c01882bf00f60154b198091024e376475e8183033603220c1c8eb108d049e01f8eec812304440118031057e00fc03d80552a5a0544b198eed1d7a08040cd812712e2213c402879511660242093d4551b1502460ef809082230154011803100f600fc008811081930244064836b053a362a064ce3d04523562048c6031ac50156011803100f658cc15f8055067e54b40a8937b01aa00fc0cd80210192024411182c6812316b431085f50a520c6c04840c98b5a18840648dc31a8611746e940c98b5a188401085f50a520c6c2048dc8812317d43268409125e35fc7318e3b1186024202ac023006201eca968151057e0cfc0cd85ad0c4217d440287952b9a20d449380550c9901eea968167081618fcb4182bf0f8a073c30c82552c3e031c03d85f124ae0b340da95cb2be61d1c3a084b9035500c601881270306032411782a505da3b52152c0310306049c0648d451b8a376cb1d8dca845f3bc46c68ec111d63772064c1270046073c00887c327fa537c9d1843707c204a40679543014e08bc1fe80c8845f008c0188183024e10dc9fe81132a8600849d180b11dde0a941768d811c7a08bc73342ed89b64dbc6bb42a5844636ca093c0311daa0bb431280232706060c0188529054a4ed4aec80c3013a049a152c2230549049e48e80d51bb2049c396936f1312211c1c842ed80623bba152cdb326de358a0c1c031004609540c18d8b1d7a58ec76a42019c7a58ec6ac41df90ba58ec73341838062008c008810f1dd904466a68e051bfe58ec708410f84aa101c0e787c327fa186c0c183e10252583414080c987761dac087403180460324018811103be08041af427184463a1a100c0210c5e16b431285f508120e7c6f341df804600c421b9541067e550c08880c90c5e16b431285f50c9a248c4bf934d1b5a1c1472141118062032401180f3067e04440ef82230c5e16b431285f50c9a1024491897f269a3a1c10082ed1dc108063ca8e5102de0094aa141df8b5a18942fa80110d9a193422a89248223008c079833f0a7e16b401880c90c4a17d49fe94df04a6077c08888f904c605440da8903124a163c32684570a3e12ccb9940318192008c12a82a504e2008c12a80210c32032419f85ad0a7e097c71f81130062379c100853f0b5a00c431285f5073f1c14770438d9b721c147374271804609c4064435f867e0a96aec825f8446097a138c25504465e3c12fce6d1b6e4dbc6b44255a70604440b384f30139044620385cb03f604a407385e30221032601180c904460954aec954101e639946b68dbb086e23ac74542558046032419f853f0b5a18842fa86490c9a248c492888904c6077c12a84091b3a3b4477283c5017a12fc69f823905160e741cf87d884ab00446a98e0b1c0608a471041dfa7fa044c2af8773021f54a43aa85908193088c06495d91d11032611180230c32004419f83bd2ea214fc12a8021021e077c71f81130191043e0088255004217d49fe93a3022602c408789250c9a14a4bc78e70821f14fc44482630abe366c6f48773078a09ec08742558ac20a946fb81df9d16077c738422f84f60efc1b584270e12143c46087731112043eb2985908143043c60e402587020b141b14023843208bc40780230142308c61780252c760ec4620422f843208bc01080232a5a05449bd80d5057e0284baa8853025e0ec420f862104be0c6c297825484bf30ac3118408845f0864011966f025d008e0118219187d008e10c8022834f18c4326402386be097c01182710876043e5eb884317d5008e12f835f01425d5400886210b5a008c614822f071a069c08783b30ff61f821d9cbf526de30da1c6c3d5103e488a117c5ad0c420084008838d045e069a1c6c5ad0c4215f401080d10f6a313c0878781107e207c4c1919120ce1b6c393873c804716b4310802284bf03cc12f82d905f1097e050975506be03cc42983bd05b2008e614853f01a210ec5eb8c130c621f0405e84bf05da1934011879b0f2e248caa1816f278e)) (q (ReplayFast.packedGroup 6 0x88c9ad83dd03ce00942d582f90c4217e4b9c86610fa625ec45281a6854b061ca3e4271830e09c214bc223030e009400f8b668457036c5d4418785b60b64049818707a6206411582972e46087c0758025084246cc10882c0851b19c406d80d7198508ae01282db0021061ea4b8093804a0b6c00f40258456024c1468025043e061ca6e82a48457024c115402581260092146c28d0127088c0c380930b7908ae0c3822a804b061c01288291be90a363888187830e0844146802505b2008441d8090851b084401288711921061e0c3802504220b6401085e8837b0e0c1e8813729e6488c33f81bd075a5b0a0c3c1872d460b6404841db84122d5a0c3c093004a076a049c025100e591c01040258126061c19a8187004a192c04982ef100e190428282230422186c1f0952928ae0c44a2993a305fa552408280a5007a32a408795412a860c2c17c82b70452036c17f4187804a024c108821f030e1c04142c3871649061e01283d3100e488c0f3821105b2073417781870c3654a4a2b831127460bec0f586a72a921e3c14d80172aca01341fe8c8518c6326c397825106da104c91a4187804a0f4c403922304220b6404982ef0bd21be440495d905b6107c3da97230ea61bdc1c783c5047209449218fb10f360a3477f4025812608ac01282db0bdd009616c8093068a087c10c80250e662c1c3958b04804b0d1419b82d907aa201c911821904220a14068809305de2fcc61480bd004a10b461a402587aa2ed4aec8c450f6a061cb838025227d0d1619b80932f1e08aa1a0c89b276108ae10c822a866f024c10c87a8866b087c152430b9bd220346db42b79dc62034736422b9832203462741ff830e310a0f5d4cf25d607aa073cf1110623ec2030c1cf07ba5a0c1a980e700c104468ed91990b164732049c8070222034c39495cb0f2a591c049819b05b654b410f8219161e2fcc0b78be51796303415b82ec8223084404982db07fe0bbc4038cc118ee086410f8bb1164a0f4c16c922301d63214a088c9b01b6318cb9184228127201c1158223012655d4a3d4093844608ac17788072e6e084438c93a327fa0f84a94945706ee079c05881130ee61c0c049811103fe0be2173c30b0e3e1d9c37487b683ff18ec0ff952928ae5524173873f06890bfe3ab91da85ef0ed40b4422b85ee087c11542f78446084441396331c4e201cb2388e50d4a0f0429482ef070a342c128836d03e64a42176c36d066d0796a6792eb03c90ba63e087bf1dfd0b46170827b047209441b68fb3074101661e28058851b08e413d87bf07de0b841b6828d0f9a0e82163cc790472319a160c263162a08e458942b5973a08e45cd42a589922d9a114c2291d110a769f0923300ee07da05fc09d03f1015e08e843100ae02fa149c7c111e504462be975302223292140c43126cd00960128be684372c3c10d8b6684c702440108b1884bf196c6dd83ef1c5508fe3bf864c84670b841b6823280ab0b8402a423387e20cd2118c40d0a4108be2ff82f6803b0ec400e42298afa1e4205bd5eb016d06ae1f7882a83075cd4b1841459002005209ec3d30279050e355801481bb1acc6cf409185de189a026c7c70569008e11c9140803f0844011801f061206aa01ac59d048e52cca6796cc803f084400f8c770422013400f801101ba050c01a818303b608a43bb942f12ee21541088023003e00440a28c9b0122318a0a2c3d30702488c3af85c904025c8c397862f000100d60a18023003e004420f86210b5a051411481db006a102410881130a5214bc71f8619196508a61088cd4828b050c008801f04220512100d383276a030c2e241438046007c1ea881f2f1e060c9d182d924465b4c12d82110285077e11c8ce4828700440278c910e5e318c64281431935076e1088c908357007c3de40dd803e4d9c108801101ba14c42dc801f19aa324442f840881bb0844011818327fa044c9d180b101ba007cbc78cb88307007c43641698e7a301a0b0d2eb1062071a0a2cc911992332c5d88cd5023a00d20a1c251248904c61088ca0825f4c342ce9288822317dc29f855f11fe21643ba40e384223292070c2111955016613d805881230f1411c809081bb17dc29584310b720374492864d0ba617441ba40dd90a2098c1cb40c98eee3b3205ac13107ce5e32056c63b015a1f140e693852a1a4fec22594b9098a0a4a056c3e10a1502869a68773273502461b682fe80470844111802281174cac97e84d922e90166170836d280d013600f8cc8805f05a41744025980608e45e740239952007e017862f004a007c40c8023005e0c240f980d10115007e012840b0c7e008c0268503009a0094205863f0f8a008c0e7801100b24dec0b883410a82168c00f96bb03b601dc0a1949b01d202d405586130fbd0166012805900220f8c02680912d8258cc20587c5039e0584332408b9afa45f2026c0250c7e008c008808b28a6054c30a813926ea08fc3ed804d0aee15cc2a195e1100902469bd80248117016400883e3004a20149bd840b0f8a073ca96810d05810166012937b005e18fc3e28023039e184c0ff881100b2034cae587170da202b41c9402f804a00bca9681670c7e102cb4180230f8a073c05085431032576a017c023004a18fc205808b005e02449bd408b8fb60954b1a402f805e004406483e3004a0514332402f8022) (q (ReplayFast.packedGroup 6 0x13b474480391c4d006600880991b6e17fc9ad93d70c1e0f749a982ef012e0064234857d02621f1431b881711621014226953508560b340f041319d1204c4730409981c60014667800506120bbc00887cb0f1a10f416d820b042200146f083d305de15f410987b500b65c8c04c928700720662109c00507a60bbc1ff881901d65c8ca0891af237a58dc0ccc0050331084600280d901ae373a105c00506120f4c1e483fb0702488c4038819041625c4a178eea8417001431681cb0f7e218c44881df217e035c0f88151049e5bdc42041df800a378202dc0050ef901562ff8777099a133c195851c80730fd40e583c90f7e056c170879b2e5a4d84432886910ce1fd444a88a705620cea008c03900aa004201cc05b00720044a0d81452812083c66b8cc118ee10b465c4111800a5c32048c20f19a9016e66a820f002101561078c8480730014b868011807202440088de70072024400883d30042208c911805b193a330c396805518c9016e1e9882324460fdc3e081cb0d5e0b6c72884a305c25cb4b7e8d8480230c241e982ef0afa186cbc793a327fa537c129881f05f602c408981292a52515c91182452c165b4c381818b0022082caa493d100b631ec62a94b518d1016e2be87e50f6a016c088815b0f36074491280d903bd04466d48da51b4e0364088405b80b607446a0420b800a339c6a394b51b5500469fe83d3103e488c9d194572f1e0becb6981290afa062c38180b1041600441e2827b0522221c44882bb198100466388c6b0022314a105c3d3103e488c2be87e50f6a4e8ca2b87030c365e3c17d960b0162035c0e88d5d078a09ec148888711220aec72141d182b61e6c8cd4199886a356a0c3c0051dd5024604880e31d0e051640e8376812300e40a28cab1b72398c04893d71ad610b47374145a8a64e8c05880e328122074a2b8145194231f4636842d1945051638187c1028a36bc6d98db10a7e17f42928452828b0514730415d84f614320a2c1451ac610b473341458bfa04c60cc8e6c81c7001474040919cc639dc2fe81991cdd00e601c809101c63bfc00f88210db1038ebc780e281233a1c002803907c20244742927301861632048c0050d6e3a0201cc0910072038c77f40398072201c04883d324460c242be81cd0f8654a4a2b93a327fa094c085870301620a6c089812907760ffc17d84372da6062c77781310d420264177857d2dd655249e8814318f2327ca5a8c6682873b3c088c53f0a4a17f422981111ebe14ec14041319a56361ca5a8e4481c3001476f40919d0e00e440394570e0600940489453274602c4049941b1cf239946b68525097e17f41e284e12bce1ec2049c0051cbe36d47398d670a4a12fc2fe83c5041500e600280390c5203ac04983d3061203840718efd19b23b4477886a11046072c25f85fd0a7e3dd491187ff09ba3952071d4f5004103861e980eb05de15f40e687c327464ff4a6f8129103e0beca94945724460914b69829b0216062c1dd83ff0d4246cc8ce80e102b60b1a070cd5f04723402049ce8701d64e8ca2980b101262074a2b8703283632b473c8e650d4214fc2fe85251eea114a049c005194e397c7428e7301b2149445b853f0bfa515c7ba870308a500e601c809301c23b9400294f51db903861e9857d039a1f0c9d193fd29be207c21b97772da6033ca949223014e062c08583bb07fe1a846628e4502b6467204cc00519a637943d58d391c9e035c11940939cde0246738941b004500e616d8e6f004b0014a0484f71d09008e0028e6a8043001477c401f9df600161118219000a007c10f8b0e803f007c16c821f000a2d9a00fc005043e2d14012801f105e050a00fc143168a009441940118e5a0152002c0930046306401287cb003e16ac20f86210bf200449eb935b004202bc07181310b5a084429780048043009400f935b27ae1f2c2d5841f012202640108631028a00e473384db1cb9026601287cb003e16ac20f93d726b602441088ca10b6e084a048c211002232b473c8e65004214bc01c400580721934002892312fe324a011c09901c2313404c80e10422087c012864102ba2d94bc782d907aa207c583809104c60b6c06887310e262c04b83802282bb009400f82db01323064070c21f030e2e540c38025003e0b6c012801f26b64f5cb9d85ab0c4a038473e8e6302ba14bc1c641878422087c0c38285293e061e012801f05f6061c05785be830f009400f85ab27ae0becb9c935b2ece18940088631047d057601280af003d0266008821f013210ec0498b108133084410f80111dfe0044012809905f6007c1c38b28800b02bc13e83dd039a0b54645813706fe49940028742828b1a2c6dc80391b65050e0088b9681333a24008c099004a00443e281430816051401081d1030e4dec0a783d728f9050e0c385be8133088c0128271028a061c0ae822b0132007c3fc4099a6f60354a968151028a0084205863f030e00949ad85ab07ba02bc10f82f9093602640a18b4f16a20c6c5a94271828a061c115803f02bb08640ae422b828a061c1118211191500e631080250071086e1158b9e834f0e9c7e04145854a05140c3803f0b7d051610f8187004a0a5c13885f90792069c10d83dd26b61c8cb9b82f90c7e102c31080992e8616c43e9897b114a0514326421b830e086a0d3c27107920a5c1778187054a) (ReplayFast.packedGroup 6 0x366c0c38ece809b132c026807319aa394431c8407025901ce11e8030809b3bfc11e8cd68073009c005809d0996389c7448039195202bc12a810f1ad239843ee8e868073002c2658e891c4e4d344c4886b0431009e005809d27ba100402680270072083c039942f19924f5c0178c7728aa32e2039c4cb19ae0fb41df897d118610441b98c6280734f74048402f8272183c01c402780160274200804d27ba3a1c6548027027200bc9eb87db1ad239b4b1d80d900e63982013d3dd1952072c2658e8907f218ac1748a871d0e183c73a853f0bfe50bc4b8886312fe200c3f887ef097a1bd43cb879905ae35a410f8e610a724e0cb8d8e6d01b2141c26084eb000205640ab802680e7025c0638073024500e636380390bc65412026c60f039a0f84a299409028a20743ea804d2a521b0ca2b40318062326a111cd5d1c7258ec721421fac7639b210cc76d2e5902760028e19013a084e16c800a8417001469b41e1abde579c14741bd800a31d465b963b197d06761e484110552173c143409d800a038c005809d04aa5c3204ec19d000a038c04e87cb00161fa4b86419d800a038c04e80c102e608c476381878e0e02f4196945482e700146c940c5a156590c8d240c185ae002a04ec0050016024c057810f1df1020630d81cd2a52515caa48241010100660028cce8017002c00c95111b42026600c9511001602641ad83d329ea324470f88231c12488c2518dee81330064a88800b09da026404e956b1c3e03146a8936f1c11026600c80c10016544404c8e1c818b54449ad8e0109b63822060c0192a22002c04e80b5841e324204ec0192a22002c6fa407bad021f4a012c4db197d00660028de1000a002c00c807b004a0ff4033935727ea4e04a7983830bb20314b4d875b29e253a4bf087d6804b00142be800b003201ec05a87b500b602743e58505104a05cc9ab8025078603046c988eb1d8d030600293810bb24fd49ab83530182031401f80bf06d253c433e87ab258505ce00287cb0a0a37b470d87791be604c61e1867c816b00649bd952d016a4d5c9fa830f102502d6002800b1c310276002800b016901ee00293750bb24e0470c4019800a002c04e809300ce4fd49ab81310afa01ec3da805b05b619fc0de94a7100e00648818cce8263001405ad64f00cd0276002800b01260b6c3548e1881270014b8e407b8016019c08896a301c5019e0028e1880230014b93400b802213ec00540618746582a005c0050016378201fc005007e393a00cc0051c6e23ac6ad400b8032002c0308005081a1f2c28283e92d660014177874f0546019a030c005001600643e5801105de1f14b19863f0816024c40395cb2c6a01843ed8d9300f610f413d96a88127001420682ef2c661de4205863f07d20a8c281818680cf00149eb8eea8017001400c87cb00220bbc2be80670016201c28282db2f120f4c1848589070210a43c6843d00b60e3cb919107258259fc943400b800a006403387cb002207b4177857d03aa063401283d306121e3421e80930f6a016c9a8822510de250c16d87550e921d6c20d838f2e46002c9a7934525da4b0494386970d820994372409382de0e049ba85d927661e7c0e24025800a00947424067800a00440cd8e80803300646f38011016a00146f08019802200649ee8093013a04c403385390caa201c77f80311ca1019e00c80930262019c0b98d991d9a10b477041738032024c0988efe80cf4d6c9eb8eff0f8218ac7668eed00ce3b82098c011016b0bbc04c409d81260064008835b27ba0bbc114825f01323a2c3158e6f01b61cb43f98987112a20dca6083511ad64d6c73140998c1e18e40e694532746537c40e94090caa54a4a0f945681031da4040409389da0062033c53f0bfa4cf4b5784bf11de0e743ff403f9c82136c71b4025804a5ad46b34025800a4d6c0334019800a004401280191df2103430d803f100e0bf416e403f800a004420683bf05de15f4049803f00b61de4a2288bf12fe007c3159432807f4ff408993a328a60f843e183bf05de0734201816f2a8659ec03a84370e3a5a9c47087732a922544aae83bb06c60b7c1b4803e812700149fe811328a6186c1df82ef0afa0b0c3b99549016a557472680050c360b0c3b994df2746030404e93fd025208ec08983bf05de100c38683670e9e0b7c01fc301288900960028011004a201c77c800505de073430d83e128a64e8c1bb82fd062254a4a2b80b1014e55243818081009a0ff40498e6a804b001401f8ef9000a009404c978f2d6d02669fe83e10c36582c07183fd103e24740db841c804b001430d935b05a60094033ce5f09b639aa01fc005007e066c7414019800a00fc77c401180320044098809919ae3214405806719924f5c63b936f1981019e04c813119ae18ac00880191016019ca17897112fe1dc43f8413189da00146678099841e006600c8309013204c4664409981320064a7a83d31046488c18481311bb23b5477784a31c8d04c60088019061202641e9882324460bbc3e5878d250a15f43bb82db2e46195c29c853b0eba5b4c27c93e126ba096c05182771a31006600c8ca8812f13b430781390a7201a436385e30dfa534c0ce80390f1608a433a91db23c20abc230936708f6474a01cc7db03ce04e401780c702e606fc03787e280330b749eb8e750032004404c8db701ae))))) (q (q (q (ReplayFast.packedGroup 6 0x4e49c287db2a1a01a43ce40c3800a0194026803106d200f4012800b067e1e3421e80ad0a0a44249a380c32a9e54ec1f280fb0202463c9998133261a12440968e5681874d1c8849367092222ac13a812e815b0194018800b067e047c1c24069a70606fc92b80c30bd50196012803d0062002c19f838502462092026c00b067e01340a98092809b00140348031007a0094005833f0f1a10f40268065070a20c4282954f01530434944404d800a00f421e878d00d2002c19f8031004a01342829347221202a4aa08171037e04d407d8101231e4ccc29b94a48153001421e878d070a44240bb81bf25d60d74455404d80160cfc026803d00d2009415f863b2a2603ac05493830a6e1a6c014c619018e00a40d381e8815304440028d671d06397c4418db480d300c401e802500160cfc0e694a3104a18ec03280ad270a1f6ca868069088e505405480ce80cb06e40dd838500ca1eb433384390fc64d4a056c03d104a002c19f803106d202b4093817502d606dc0a080c724ad0506012803d100e002c19f8825057e05041078005037a33420a0c0051ace505c7414127800a002c19f82bf100e06fc08981270022083c6688cc7045e3262093c0051be639cc741822f1c4902b6012812680ef185409c85410fb61b5c27e85c9038205d40634031806200f4005833f00fa01dc15f81530a0a02d203bc02502c201f4018803d018214140869252806300f4005833f2946209415f863b00ee051401886150a8202b2018c005007a528c005833f104a0afc31d8077028a201c012878d087a055c3bc814125d24b8c018848126624b520abc1770f5a15aa0a2c02500160cfc0e6808f0b9217140b08115270a1f6ca8680a928290456002807d0f1a10f4928810d8122083c04b4077800a002c19f803d104a18ec15f94a3100e07340e285c9038e05d40bb8135027200a43bc878d087a434c07d803122ba1fdc086955e807b0094005833f0c360f849fe93a328a604540a281b700ee00f4a944145822a514c9fe800b067e01dca9494570d4e05140da80a2828b009403b952928a6552408a822127460ddcb6993df00fa0af4039408181024e8a03bd453022a08849fe8129004a4e8c1f0800b067e024c15f954f2a8205c421b871d2d4e031cb7580770ebe065208ac00b067e4ff40949453004a4e8c08a81bb028a119406384372a82024a08ad3a327fa04a4a6f8025009e002c19f85c5014a550408a81b500fa04440028ca7012e3efa08ad3a329be4ff409485c50152514c30d87c3039a071408a81458972095c25b4105a8ae54a41f0861b004a002c19f849f2a1a00f6aa48105007a0ddc2d396d327bd050e0028d4f1b2a0a8c6c44141800a395c6b88df91d5238bcb0a819c826713bc1a1412d800a35c46fc8ea9033a38ba093c00b067e048e03282dc821f1cdc34c810f091e122c97f410f892e5dc205ac005016902b636b80ad09f900c600283b71d023be4775962100610306012800b067e1a5416e40b58f1a10f497740818c7612bc04040a3aa921e3c3b384610b4d027637784a7095a169ca8696ef0f4e1e3a04bc0051ace5c546f94091800a1c2a03ec0050da901ce0028ea6809b04a40b581be804b0b6c012804b8c1e002c2e6833e806317fc154402585ae00141ee800b067e079c018843d0f1a00944038505057e0444002811f0ef236d465380d701d60e148e24025800a0f740f380310f1a10f49ad800b067e038c0258825041e0094aa78779070a4bba025c00b067e0afc08840318c3600c440382fc8063002c19f935b01c600c4025820f0049012e32193fd02524e8c11d83dd03ce1974aa795412dd601dc2d34031800a002c19f82bf2e3900960028c83196e0094669400b80160b640184039800a3932018c0312a22002c156857d00720304026935727ea101c3f493810d5217649b194a529d20504025807300b61ed44128845266a4c3c885928b0a7a1a74238875d058a4d2412192c280e7001402680312a22002c06086a907b2079c9fa9357080e4e042ec9363294a012c0a094e92da600e409b857d076e06a49aa960527560c8411a84b701463a9a026c00500625444b8e4039a9ba00c600582d90072002c12a80308073009c04e800b0996030401c804d2ade083c70f862b19224f740bf854f28650136013809d001608f405a4039804e37d2018c027016a37d2017c63906c9009e00582d9004e201c04e804d005e081c01881330072025c40580908073389c1148ca91d1239b472c815b0c5a036422c852726da13ac2ea807c806302740138807009a00bc103800b0afa08f4a2993fd274654a4a2b8377062250241108113025202c43b995490e065b4c0528467031600c401c820f193633246608cb10682143a01cc57d0f6a335c77180391ddd00c62be87b51c4e32a47448e6d01b20742017c04d004e201c04e800b27ba00c4039802f1016025e1078cd6805f02740138807001600c410393dd00e6342c736809727ae00bc6b48e610472078204bce6d1cb2116468580890c1e15f43c6866105ae35a40f2823924c642b4859407399aa083c743404d804e201c199809c807303640a140318802183c0e683e128a654a4a2b86a70f1e0bac13e86d90fa9009e109809d0016132c0138039041e01340398031015e18e412a840703f6049c11140739ca6335c1b580af04aa) (ReplayFast.packedGroup 6 0x187c0a8835b02ae1e6c228934d02722614af5883527120562043c029100e006c16d8033067e0d6c396936f0456114408d824f2bd6068a014c02906b601e406d813480f30b641ad81de80535e241b483d307fa0d6c19f800b006601d4afe82db05b2580c2ec960d003607d471f810901fa00a403c93b306c2021c0a5815504a2077a0aac03306b600e20a5c1bd03ce05f40a94087a10e021c042810102c614dc8dc401b867e002c01980752bfa0b6c07e82d907fa0d6c1e996030bb218fc0fa93b31c7e583408a80e106c2042401480db00f20b3400d817e80eb247406a952d05b60b64019833f00160d6c0a580750552050c11a800502ba0ada0a5c91d05b60354a9682d900660d6c13e8157050e08ac13d81650a1901d648e83fd05b207ec2ec93b3295201d43cf952d00660cfc1ad815502f2201c0a581a1067e05541fe81fb0c3e0b6c1ad879b08a24d344c288352712068caf5813926de093a0d1c21f26de05620d0c33f02aa0ff40fd861f2a5a0b641ad811501bb1e6c228934d01ba2614af58835271209c20bcc33f02aa24741fe82d903f617649d994a900ea1e7c06a952d00660d6cbc4836902f2052c0be81e7010a1ed4852414b859a052c0bf417d8f361cb42868399067105e60a982d30297021485140fd80660cfc00583fd07a6161c45a891d0ab607ea019c2d905b600ca024c01f053604d426d81de806b05ac0a984db03cd00ce1ad833f001600cca96891d07fa07ec2ec93b3014a03a403a822d0496052c3cf85e701aa0f4c0e696d301fa0b7c0249789006a007c3e0822f0416019c09a81df02e6021411c83c50e5a0fdc13d8f0d10e90126403801f009205ca07ec3bb06ce1694141404983be4dbc09a4033867e002c1e9817d11b60f4c1fe833f001605f40e680332d36179c2ec93b31c7e01240cb80a707764eec20e95ed069e05e411d937b06b6201c16c875b299e429c0bf815303ca4dbc0f34033867e002c0bc817d0b2600541ad8325006603f4bd2823b29d2060c0d1837d05921e3487b81a1242903f60be8033064a0cfc00581790b2600541ad83d3061a07a42ef831b01fa06b417e81b281fb0df40c182c90f1a15ec87b918301fa4c9a0d6c18329560b243c6804303590c6e16d830d02fa00cc192833f001605e42c9801506b60f4c0c1875f049a5e243ae87572e461654164878d069242bc93c918326760a240f241ada1ee06b4971430b842e01a2180c00b026e56c419f42ff85c60e6c20a42fd815657b20d4c1a9042e05d217dc4ad008e54ba175c48d275e1c52174c59107c21bec9d14005800a1faa08bc005022d0596002816485ab00143e742d3800a1f22166c0050f55005600280148593001421e42c7800a5c3a162c005217d0b0e00296928583001416442bd800a2c8a15bc00516690ac60028c82855300145a142a5800a3122151c0051d650a6e0028ec6852f00142e04291800a170a147c0050b8d0a1e0028daa850b00146054281800a37b213ec0051c9d09de0028b8684e300146eb4263800a2eba12fc005196d095e0028c9884ab00146474253800a397a127c0051a9d090e0028b5484830014706423f800a386a11ec00516b508d60028b92846700145864231800a2e42117c005171d08ae0028d5a844b001463a4223800a360a110c0051af5087e0028d88843300145954213800a34ca106c00519e1079e0028ce683cb001467141d1800a31820dec00519f906a60028d08834f00145f1419d800a312a0cac005184d062e0028bfe830f001461e417f800a34e20bac005179105ae0028d2282c7001468b4161800a3b720adc005186505660028ed282af00147204153800a349a0a2c00517e1050e0028b7e8283001465f4139800a381a09ac0051db504be0028cd0825b00147424127800a334a091c0051d95047e0028efc822b00146f24111800a365a086d26d0d7248e2082c0a52b49031e066935c8187183c9c0803c818318d429a40b5816a2edc05e8bc2816b02e405d8cde815b094460340a9800a36d410b8bf08147001460582171c4902760028c47042e3a0204bc6290a7e16bc22c858e8103001462582171d0900fe002803f1b5501f60028cd30406312a03bc0052e2101a60028c4680ab181c3df81c900a901960028d5b0f36363a02ac11d0a7e50bc4b8897b100620e402a83c680c3002c19f954100c254ea026c0051d923b7477e842d1bc5012e0879366807b012c0084031841e1812008c02500160cfc0188011009a00f4032850500ee0014034954f0ef20e1405a4077a70a54342b884ad12a610cc03b4069800a46b43c6843d0151019601e80c0809b002c19f93fd27460834a2981b5009a54a4040809d0209013610688110e9a164404e80a28023002c19f80110272071c0df817707090046005833f0022553c0b8838503890046002804d087a1e340328031004a0304282807d257e22ac9448091012e0fac0a1823900210196005833f009a00c401288250e820afc37092bf070a071c09c8114809b00c40b1803d8eb600c6005833f007a00c40268069037206ec0328615270a15040f387db2a1a1b5c1d286ad29720a64a8086790b4d0196002803100d206ec0268369007a1e3421e8065015a14149a3933f01c6030c6fc8ea91d3a3aac1f682a28187124c2469333261a04cc02391f080d30134005833f0186)) (q (ReplayFast.packedGroup 6 0x4ae20182250256537c096412b8f860f6caf68403044a04ac9b181f70bb2065c05381e9025b02a45b2412ba1360e52092d36f0229012e02580a8823f0b6c08c40a383da028c17181e7025604ec20a814f2a850466091820a822f1f2c1ea9223004501ce03981171cb101ce03982db1ae501ce08c8ead00e63a5c9b382ab1d22106416c8dc0823301cc3429366822f01cc206821d042e2dbc0618c1e821744548868585223103de07b82330486047413b40f7822e04640c540c984c209b4a7d40bd8576056a054c3d52d3d028e1e88248812f0fdc3d287f280af207407b402780ae18140188005004e028c04b8c3e814700143bb82151899015e0518209004f015c0138b8880af00c43bb80571729025e04b82151711025e013803d015230fa013c0311dda0b2441180970c0a009c2b18635024a02f2013c027017b080c61f40979046081c74f95d905b657741558ee71b16035475e81a51da9015e1648823040e00c43bb8ead012e313430082030c0a576416d82ab083e3664064853f0b5e015a04bc60f004e4d0c77a40318062300405e86610216025c1018604817b00c410b8c0080630b243078031100e387405e866102164d0c0058562817b103401e812c806300c47048e1d0592047c30282db1aa2076cb1d80bd0a72380208fc2ab05b63804b1d8d508217042c0ed86048063198408f8030825b08745ab411f812e09045ab410b812e2d5c0028215180102f61648e1d017a183c00594d70ac502f604b86050406300204bc2c9017a025c1558e00812f02f40028c0103920b2445681511c3a57642b18e091c1e14fc70e85ff0f7e0b2425f86290bae20d404b8dfb01db208c10340bd815200f460040a9842e1982051c20f0cc102068b091332616042c3e6915c80c30a14128814480b30874117404f93160052011c0ed045e0084116801305b600841168225002600940ca8021045a004c112802503520b5c0518023028a094402780810a66056a011c025042e02a41288023009e14cc096404f982e0f7c40895cb035a0b9a009c225009e08340f282d5037a05ac1e280bd0022207c01a827b07de01640ea800b0c36515c08f833f00261c0c0e5829302fd01660f281bd02ea072403c95d90762084c0bf83f302a5013e11280590c360f8401e93b32c16013c0cf806105b25b4c025825b042204d4b7c4059844a03441108011103e0f5416c80352e0e0164b4495d9071e063c2c4805b229e44fc12881990501016609e82c701223cdc12a8263050a01640c5425584f6080c1e5825704aa0a2c9a58886844b5374112881f29e6094e1fe8076845b0084bc780112f1e0892108c21100310656129821703290896a6e809c825f0a94101812e81db03b44c542218e4a099c11040ed84ea008410480ec83eb0954002818a81db03b40c682db07aa0b64bc78215044a00140fa818b028a2f940688195017a047c1c7822c844b0894131825504ae097c158827b017a0f14a2b952927fa0b841b787030ee6044ca2540ed831a0b6c10a82d901da098ca94831127fa5a3400b83170af6096c08f819f214d03b616c978f000a03b40a28be5033a065413ec42d02b509d640f80208477193c11d4271a1720acc84341a3ad76590a0d0c37f0601066e5b282bf182d05f60be81a10336068c870426fa99a3132135d3f50079099e05e80b90329092e10a8c28848308743304231881e194a08cc119048108b6b838251047244c205bc21d16ca02dc00a4229854a085411841f5850a085411e41e7823e085410c41e3833a085411a41df8236085411741b38aa60baa008c011013906b615f8b64834f069c84891bb04ce46aa0d3c1a7210e09a484241a784ea09ba0d1c1a108fa43d20d0c17d0336124c23d90e28337125c24a847e82fb1dbcba3849909064c4a0bcc5db054d059696692db09a6456a0b1c5dd2475058621c94d682bf19a4bb041598f2208a473f40b7ad0602da03dc607269a01ec4c1877310b615e418f415784ae080c1424155a90a001410a80688297062c1018254827b089410181a68123024410181a70472062a09ac03906da019a091c1730472019a08fc175000a074208dc019000a01a208ac15b04060502085d27529664afc418826a8213488c1c083a5082903f664280e184062fca06ec67b12a21baa043c20918cd01e60ba820303a1012e9fe978f07a6186c40f83311cd201e49df8005274606240cf87570976012a03cc3d30c36207c9df870f06621f0c0e6838127464ff408589510037104c1dd400585b6006c002815f01aa12a409e954f06b6066c16c812304fa044408f8115059a0fbc13d950f0a2501d6091811111d6047a01fc12302220384b1d811e8037006c03c403585b2077a019c04300825e92014d07b01fe43b200dc01b055a00140af83fd0c7a07ec1d584a9027a57641ad83d3039a5aecb0196350546058405581e303d252ac2ef8307083a0b6c40388eb0445006e15687e5000a057c06a83fd0c7a07ec1d5813d2a9e57641ad83d3039a5aecb0196350156078c0f494ab0bbe0c1c20e8807007e0ae41288034800b0ff41ad833f001600cc16c82db00ea57f4b01863f00360aa40a18235000a0adc06d815c8037006c1fe82d9067e002c01980752bfa580c30f815106b600a440380fd010e037414340fd80360ff416c833f001600cc03a95fd2c06) (q (ReplayFast.packedGroup 6 0x6c00280b5002a0824660401b800a017416d801b010a035400a82090236314ca7a842d010d035616d8099016a084c0f28419085a008c390817e810b001416c803518aa208c104803f0029006e00d8035104600fc00a820905b20014642403f8c1e05b200dc00505b203ac1e9805d05b6021400a809906120cfc05a80f32e46006c1fd92230e42012c40384db007d006e06d852500461064115821f049e09441b68777003601fc06f91b90eba069a00dc01b2bf60974aa490968037421c00d91b4816b208c0704085800a063410480850032036c00282d901d6017429282db29ea4a14058818902064234424884b10ae4f1c444933d18f2144c66c405d85b60b643dd80b5002a035406d811d000a03ac104825f18de316ca7a928504f6021465e80b12da6062415d872d1126425444487450f121d2c490819700ba421c13496a4823b02d4125801481ab02d400a80d5042a308206ac005041232ca05ac29b0f760b6c41180e101aa2f0c05a811d0406316a08ecd1f17860b6c06880ed10460b642f295dd115a1a14aec816707fa0a7469096bb083e53cc0a3815319da047489140d58f76208c07080ed05b60b64044819f27ba1794aee88ad0d0a57640b383fd053a0e3c06a96bb083e53cc0a39643048a05a40a98c211aea38cc7588eb71bfa07241e583ef0eee0b420b4c0d1213e41d413881d704a205a20cfc2db0f76208c07080d101da0b64075819f19661c6c06d8259222e1d2c271911f0e5a32f20cfc2db0f76208c07080ed01ae067c12c82030cae2f943a5875d04f6138c616872d0332477c11991e2833f080c610419985761cb444b889f033d0386307809901c105b600580e1a6860cfa013c2db05b203b46be80d101c21794aee88ad0d0a57640b682b32d76066404a83590f1a009c83f916b044a45c2070c2db01a235f416c86930e961d5c37980eb09c6503c88e911f052e1dc407082030ef50a8e1518263040630a2151c26319710a5e7678eff0e0e366a04bc6290e5a1e6c04b41b985c6017c7ac926482170f3c41e40a78036029c07680c7814e06ec00d93650372208c32b828f018e1d5ca0740c7a15a208c32b8539018e22b49c9841f1046195c29c88ad05b60b646be86f302150a4e21c9342851f4d0c143c5db08724cc40c94283902e081a0fdc1fb173509de31a809f094205e42d140cf8406033a0cac217032909ae90481d722d108ee0ca820f174d089e60a820f175507ee1078bbe81775efc05d4191a4ee49840ff9258815b18d40bc822702c1029e05697bf014e02b405d411f9946085c5d440cf842e329205dcbb1042e32a2056c0c30035029e00d80c3003606e4a9691a701aa18e40fd8407014e590c05d86390a6a4f741038807042e033c6278c3517e60ae426d80ac819f2f0c5e78bb909b62f1205dc0a70372006c8d381bb0c72590c29a947527ba07ec20395fb07ca0ebc1d180d52a5a0b742f282070a760e14403819106260a5405d80cf1a1a341426d8d0681772fac6d88daf1b6602ec292849c819f033c71597571cca39c41288525228d033e736872d05724f6c1288e22814f06e400d863903f6101cb5d91a6806700f460b401b80360dfc1c080108037006c11d80e280370e0c16d8831023e006c01c820b03760b6401a95fb04a247ac019913103ae01a2019c041297a5e64068919f0a6e497200dc38305b606ec0e683d32f4a00cc71f800b09d2176c2ec85df067e5ddc06784f12936029c00d411f8706047a11dc1bb0616074e206826b03a6002c9c0935705f2176c2ec80f305ca08ea13ac471052d099e238828e80e712340394089811201ca131c52d00e50966293807284af12240394255892a01ca124c48500e50906241807284671204039423188fa01ca116c47b00e5089623c8072844311dc03941ff88ea01ca0fbc47300e507a624c807283cf125c03941df892601ca0e1c1df0cb1032635d80c8803b070c00e41db85de04d2086c6df0219074e206803c81330ab404c41ad8d460bea0d4d0ad2f16043a0d2c48700e5067e28d85d30a2d061e2ff8607030d065e0cb91d501ea43aa0cbc10128b50656650820318210246048807881b303643738c5481b3035c06c8ce482bf18d411840fd81e654441c1882307a20b64b4480fd01e6208c0af940f0eae067a0afc0f307a20e0c411841d075a5a2491182d92a22057c0cb81990d3e06520cfc65701e5066641183d107065a2416c80ea832b03440ca9113222244841948c0d0406326a0cac2f7016a09440ca41978f6a19b4a4986dc82bf0974b89813f02bd06560688d7d222103ce0b980f3053505f61e6831d06321dcc11b87d3298e0a2a079c0f3032a068401181372bca17cc9fa80b10e0e05f440396ab006a1dcc1bd411b83aa046a079c195012604ac005841f27ea55040798812832b02741c18173025600d415696a3009a0a6c03b83d12d12201c0bec8eb006905aea4e94d6821f043c25d807282b31354b22415388b201ca065d5fd0b0e032a0a8c1ff042e05620a7c05f2f05051625c817d00e504b60b2915109a24552031c4b500c601ca095c7cb004608940959489103e0932095c2e3044a0f6c3e1812b055a074c0968259089e00d45b2412d839e1f0c095856707b657b4112837d16ca186c9fe975b0fa904ae20181cf05c608943e1812b06fa2d949fe831505d1) (ReplayFast.packedGroup 6 0x1840738fb101f6533c79c4023804257641058013003a0f243df803505b6009c115802307de0b84a5682ec804f0014105801f002600741e487bf006a0b640138061050a0fbc170836d26965bec4428887112609e4b5280ef0355009e00e8013079200d43df801f01720a2c443934b0071007e00f820a80471e5403286650221006e1fe800505b60b6400d402182aa08ba00fc01d04720b6c0b9401d85b20074010801f28f2078c33281af26f607cca96941d129a051200fc2db003a007c010802307a2002416c81cd000a1864af293b5004e1f141ff8819083a0c1c4a889af274d009e11a8209024d008e126881903c608d400282090031008600f83d1003a0024bc782db05b2008401183fb05c609341be84c30ebe1d5447496db0bc2037401380292e9e017c0a784432ced00a63e89478804f06e4b4c40238042007416d82d9004600141fe977d2cf659e40654023806a0fdc00e80130f7e0b6c0118027047a0af415b81cb01ae18cc13d83cd08de224c44b87f510d607c4197815d0285009e10481c28047074410482188043007400493b528ed007e00e82430412008a00ec01d00124d5c033401d85b600d4004978f05b200740c5820d049e052c05c827b07fa576420f801f004208fc013828102de04243aa8546804f09ec128809702710086004803505b6093c13d978f2bb2107c00f82d907fa587c10688190c7e199406987b32c662394b1a86d10e6a0b3c140940b04a20b248a6401f8a3e14dc0f98139047e036c0a98198803b094cb51838307a2004c16d810b006a0024bc782d929e6201c3af875b0eaa05cc13d801d046e0084013801f024a01f200fd4f3100e0e0c1e8810b0f7e576417f8547083e016c161838f003e429c31581b50fde0c7c18c89830ee60b7c4b987f50b9e1f4a013c38300f205d4051817f2bb206f403d841e804303fc14480b926564b6c1398174803b007405880ff09fe017c000401d821609ec1458887111a224400e80210c0e02f40ce402192f209ec08587bf0fa605f43b982df05c60c7c161805f0ffa13fc37182c72c224d8a00ec88f1072044c09f818703ba01a200dd3752a860424b0f96bb0bb252f43af962680270024bc780208013006c01a801300ba0b6c00e800901e60054114821517ca10640ad4023842a07d2004c023003a006c01a80090026017416d82d9004e00a4403881900ea23ac26d822280531c94068802903da070a014d5d904fe04240148417031e162402d8119227d00a61058123026a0202013c01b0041007600d803500120b6c02e8013003a207c08b8015042a2f9413e819c8047006c00482db00ba004c39280d1004e1f2c095881f022e008c00a80f70292553c0c19126804f006c01a800905b6017400982d9004e0b240b99697004608a4b19804c804f07b407981c28037208c32b805d05b6004c06887250012006c45686392bba0ff40e782d90eba580cb5d80ab004e012c83c802920da0244134959920dd00a602f824500c60c14838402780120b6402e82db00261a140148215004e0052014cbe5178a2ee420c8bcc8037577416c86930a76068a004c2db00ba004c06882d9003602a4411800900520354042872501b2021c88795ad235a1d82042c0a900520354004801b05b60174009872501a20b6429d80d90136443c07e88308053002405482db00ba004c39280d105b203ac06c808520d50026054882305b60174009872501a20b6402580b500be037c841907300c641c4123800920fe038483b80f909a241ac01480e5299103863ab80eb20f641ac3e6828c80c741cc031875d0a7641e4136822101c241ba031d07320ee134483d875120f2018c136833d20dd037e16d80b5015220c406f80fd85b652dc07e40df9046081c04d40b58152012c00d82db00ba004c39280d120da035405a9133014e24d404d853b0001035641182d9040e59aa05ac01b05b60174009872501a202a4025906d1046450416c910f126a00043a5875d227a138c89d86a104da1f9c898921d227d02a601a80b5058a0b6c02e8013003601e4163872501a20b64a3c813d00fa03cc13d87c102960f14b528887269621040ab83fb070202a409788eb2d2e201c1788080816b0b6c02e801300362064a3c8115027a045c0f0812e810f0364392874b0169006e00d82db00ba004c39280d105b203ac06c8079010a41ac04380b5a22e14945e2820318b9021e29d80270135021606c80eb0e4a034408091170eba14ec88d81e92231006e16d805d00261c9406882d90036012c04380d501be026c05a90790e9609a4075907d20de41ac042851101c30cf483a40df80ba0b6416d801301a21c9400d88230096021c06a853b01be1494042c085010e005400982d9042a2fb206fd07722ea59a41348273222e451c8aa81fd24420d342ac86a081ab208c3ae8656816b026c1319076810f021c00d4091a0e209cc83c408580360214043c013004d021600d804b10460b6c02e80130e4a034416c8015042a082415a8ba1049a2e8c1288207013641bca78821b20d5012e41182070111006e00988bd002a0b6c07980910027001416c801b002600d4411803f16820824640401387a60b6c0428087002a0c2400d805d05b2004c1fd92230096201c11188eb0041004e16d80f300ba008c00982c92d2e088a043c085003600141048140810b)))) (q (q (ReplayFast.packedGroup 6 0x6d40bb83550d12498c8f7810d0049004604280f3085e029c2be818d006e4b44008869101ee023425580ab01ba02f435e81b502ee0d5496a9201251e1aec01240f7885e03cc053801125a2011cb2181df237e4b3c09980f122a500de0d6808501e6011c07c8037001a003cb2180950bd602fc8e8806f245e07bcad492a6806f03e401b81ad010a03cc053808d095602ac06e80bd0d7a06d40bb8355063e4c7490780f7254d03e601b81ad010a03cc02380a70afa0634348827301fa58f4ad881c10956099c05e887f06aa250c07c86bb2cb903f613980f3008e06d406b80bd0956027c099800d2c8601bc07e884d228a03c48db40fda32e03c48974037835a03cc023818d262e03f490681b501ae48b405e84ab013e04cc9b9806f22da4c6401b92a481fb03cc0d6931704e6011c05381130a9658f4439893d2ac103e695391f92472152c9f7826681ef0bd4132979e807f00fc133401d84c2007413340258aaa009413a40f3808e01c4250809481d734bc1b88e4681c7169c365808500fa0d2a00bc01703be038a00bc017045a069497a401781d64bf2007c00f002e0252077c0ef03fe01cc90740efa41208cc90340eda5b201cc96b40eb83fe4c4a071c02b046601cc97840df8eb60052051c0150e9a028c04b80e301be0054067810f036a032cacb800901ce56b40744037806e0c9c17940e9836a06ec042804302f607e40d896c10299038e00480e3014e5954073c0cf0175039636780ba81c706fc0e38171019e005420d80ba81bf0144236406581b60dfc0db813b0376032c33680c300c9012606f80e3045a0122071d2c703fe4b3a070d337260a069499540dfa5a24b5c0fb92c8805700ac97d92f304624bfa015c02b26220884991402b83ee095c98b40238056008a00cc0190045019e033802280ef01dc01140dd84ee008a06dc28300450366076802281af064c01140d5a70e008a060c0c10045034e9ac802281a3057c01140cf83b2008a02bc0570045032e0b08022818705ac01140bd82f2008a05cc163004502de9a18022816b135c01140b1840e008a017c02f004502be0618022815b1b1c01140ab8a6a008a054c5e50045029623580228147535c01140a1928a008a04ed3dd0045026e8d38022813324dc0114097a9b2008a049d49d004502461d48022811351fc01140878f26008a042c63500450206304802280fb205c011407b8c72008a035c823004501a629c802280b7194c01140598ca2008a027c60d00450136305802280930694962403fa7ce5972018c26f006100f6050831c806706d4b6f402b8c1a532a00cc00d103a03b40bb8687104a003401c81d927ba02ea009c19504750036009875f0019004e00c8541009a524c009401982ee00ac011803f26860a4c0df81c5007a00643d7972f27bd00ae0bb828f0045003600680158cae008a006c177001a00ac0e28381007a535c00a402b82ee02b40114011a5a606b4962400d82ee003405386c8801b05dca83800d06c60e043f1843902c206fc032803300222094b538564801b201c01581770f5e166c2cb93df002e00343ad810f009207140df8381009e139cabd846b0029013e263829900b615a2024c049009e40a40f48f1a809f09540ef8f22809301ac78f4033804618d4019804f00921d7c3c94049804601243c6404f8046207401940138026024a019c0232926013c1bf80330f19013eab98177051d012e00480ba8093012c2e640338c1a4d0a011c013002b0274002809280230044011801500d1008e00481d5033500460048011004600cc1174023a91e0046008822f043a0122008c02300120042024c00901c5008e20580090c7e54b49bd809d009e02dc1878022802b0014024801501e60b6c04940158092001400a820902365222024c00526ae5212012d3e72cad001627d804f004a00140118058804b13ec00280250091013e00280e280934d6c0274025a6b60014012800b015e537415f8505009101e69828379265501de05d820f043a030c5924075819e089a035d02503ce40da033c6352a9a0d540c940658eb6043a031c75b028901866e28e3504a2348202fc371181901760b281590259016e335844907150136191818080970064025954f2941006600c817706fe0a1c0e24019809601a41018018807b17642ed803c8097186430781a1002a082400cd54f003100f6a4585a08073002429d85370072038c10e8015007a04dc0e940398a76038c29d830a806b19b43784029805247248e7822123b900a601491c700e64742014c1ff0466472a013c02722ce08848b64027846601cc8b1400b80160cfa011c03d26ae03ca010c11f041e080c609401f803e08cc0ff9308803f4ce41109302803b061448a401b814a51c40bd80e8801300242dd801385b600d4009827b02e5004e105801f004200741778013006a0024bc782db05b2008c1c0801b0052009c30c8099061238fc094833f003208043c682c90b26035c04491af00d642ca013c0090042008c00d80768047082c00f802100260074004978f05b6008c013807680535cac41894b3048a4c2c3af85372d7602241089092804f00d401383c90f7e18641848e3f276a044c058802903b60b2c181888b045500a617782c8804f0bbc163861907a60c240f5878d05923f32011c20b003e007417782db05b200141c780230392) (ReplayFast.packedGroup 6 0x144008800700360712008c0b9002a000c008926f0e9a502a00dd2330289001e028865f000d005e0e380472c79004e000800d8016012a003c0bb2c86026a001c0010016000c00680170066022400d80148007000400580032efa4f82001c001001600ac0268089123e0054035978b215a0acc16b829f0b061bcc0d3400180060004004875f015e02dc2ed80e48007001c000c039019e021406c8097017a0304009801d000207140bb8043021e0a541aa90a70b05000601c80bd002a036c047800108ae035c0bb875b000500769d482a108ae0002009c0c101b600e404b80a7003a032c009809d008619b4087867306ad004e01c8057012e029c00e81bf27c6005403280bd010a168c23280c1019e036401880210026149487780fb01ea45e4a3891d8806300c4330401d807205c4067801c808700e406f404181fe03ec878403f8012003a01dc03b16ce001403b403b8012520201bc01f263500d601a90e50466440201ac24103d24c7a019c081009a0d0a018c605040a00c2007c00b001e0542015c0cd27c100a687c933904924c6a013cc4f042e3a22012c75b002d006e03580ba802f005c0154019812e137c0d44011aeba06b402881c6801b1d6c3ae80148007021402c80bd0962024c33685a08003063405380110052009c06780bd00061b7c0068019012a095ca7f86cf00e6011407692110186000200cc0cf003a006436f84b108c6023c34780b90146034c05e80cf004a029c042857d031a4dd4aec81710b520afca6a95412dde006c01980350d760324136803f246100d69549147255a1544075868080674b7402e808325ad0066053808f0172028c06980cf001202ecaa0801b00320e2461482171cc100660478085019e1b7c00480bb2a82006c00a807d26ea02f4a6a817b0dda12c423181710b521a3c2be818d04ce243c43f93bd1286259c00c89632cae1ad48a540198afa0634133887f12861b7c25884630d1e005405e80cf011e595c35d86b5010a002403e80bb26ea05ec0b885a929aa1bb494c400d800600a40138011001a033c00c801d81b202ea00cc6df0962118c04780a7010a15f40c681710b52550400d801901fe4b1c97d9229003a4a7a00cd12d22a2459c00e9142801b00a40138007817a033c367804a800700a401380b90022028c06980bd019e000c00692f525fa001c36782a2800f028c982801924b21a5c0428059017a118c019859f000d00ce97f80a7259602142be818d087206d40bb835524124a8413382f5007609943dc890e80334bfc05392cb010a016402780bd004a15f40c6924f08c6001c0bb83550b3e4a8498486c50652099c48689610f421d8c3b297b9260d001e97f80a72596033c2be818d04ce24341a380d9245602142be80bb2f7e16a4003832725410036014802701bd000e01480270022000c06f808f0172028c0698015004a029c2588463001a002401997950032039cb2a95410dfe006c01a808b09a201e201ac03701fe4c8c9558035265900de8a4917f230e00d62a880608067023c017800901cd00362588015017a033c01280a7001201f4019800d29aa02ea006c08500b2013c067859f2d7200340e040338012033c007c09d0175003607480e6800700a401380b90022028c06980bd019e0094053818d001a003c04a94ff0d9e019cad280450382000c2cf843f01c200cc2688009002500ce00092d92556484cbb980dc8007005405e80850afa168402480030d9601f401a40298022029c042806d2e1601c4046806f01ae550400685db00b600cc0718029254e48bc0f792d3064e326a019c6df005201040198073244e00dc94e4033a45a4a9401981ef04da315a020d2c500e64b42013c011004a029c2be818d00fe023c020804500860034b2a81c1004e027c03a8099248e06cc926409fa40247fc901843f00e6481204cc0990afa01d436f809f2a9a02ac8a8928d03ae09a45e540ab8366455c0789393238101d604c80ab0b3e4b1403a92d0815702ac962843f259502ae055843f0eb20342055c09925c2154c8ac8c3e804f029c03f8043038259540208099011e00340228011004a0634013954d0b3e10fc05980bf018a030c05580d501bb09945de8bc70652154c99c40d5a566154c61f40ab8156075c2a9917e818b026405f80c301324c2413592a106523032061c2730b02041a05fc0c304e60314039920b017e47da062d21723f602fe19480be818748648fe832904ca02fe62b8203177902ce04c80c3016647b48fa807323e502ce05f81d70165030e89c913b00e644d205fd237247a0b0491f40b3817e030c92c80b324b5030e039855325020ca460440bfa4ee49ec059c26d06522ef203ac553001201d2013c75d004d02ae1018cc8804f029c0219655008202640478045002215f40c68003004e02ac077807303ae49541398107081a07ea055d20d24be075c139800903f5000e97a93170322483c8b782f50aa6000c9fb890f0521027e96292d125a606cc900407f80720252019c663245900960428081012e150436986d701aa00cc04a4011810a004404b86d3013d004602380110d6202cc0614011835a02140798047014e01fc008926124920094006800f2c86025406285eb017e01bc90f9239006f07bc13695a6804b021407981ad0022498492f80470afa063404684ab0156037405e80c30d7a)) (q (ReplayFast.packedGroup 3 0x4c2008c09d015e085c73a8e611d0e009c31583cf00aa009c6fa803d1c4d002e00180db000202743da803900f602b405880d90015003600180b101b6000404e87b5007201ec05680d9014e002e3ad80af001e0abc029804128ca4202003c00301b2000417c400380061d740008007056648cc005809b0095001e000800d000607cc04e80010f6a00fc003800300d20044054802c8023007c01b92f700e64c7a003c0010006004c04e800903e61ed400780350051000e00380150006031c031400380025e2c8568001002a000c08780110eaa0292008c01909c9001e0048001000e06a400380250029001e000800b002e) (q (ReplayFast.packedGroup 2 0x364057800f000e03fc96f92af0eb64cbc340826d0029001e00380030002036406d800f007201ec01180ad010e02d42f980b1100e0034005808f005e0044046809d04b61ed4057914f22be1d6c8c4826d1a16005610b8bca8023027403d80af020a02440fc80a102420eb40088bcb004e30646268c0d00be) (ReplayFast.packedGroup 1 0x900060004a414003800a0004a43803a8003004c001800b011a0274047802f04b6003406d80010f6a00e403d80ad0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35036 : (runProg 6 (evenMask 217) (s35036,get4 s35036 0) p35036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [12] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h84 h88 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3260,Z6540,(R u1 Z3 1)⟩,⟨(R u16 Z778 16),(R (R Z4244 u60 60) u124 124),Z7239,(R u16 Z778 16)⟩,⟨(R u93 Z1590 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z147 8),Z3505,Z6729,(R u8 Z147 8)⟩,⟨(R u93 Z1082 93),Z4531,Z7555,(R u93 Z1082 93)⟩,⟨Z1826,(R Z5227 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2518 113),(R (R Z5744 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3715,Z6872,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1330,(R Z4905 u84 84),(R Z7749 u108 108),Z1330⟩,⟨Z1974,(R Z5362 u84 84),Z1974,Z1974⟩,⟨Z2731,Z5922,Z2731,Z2731⟩⟩,⟨⟨Z557,Z3881,(R Z7017 u108 108),Z557⟩,⟨Z1445,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1445,Z1445⟩,⟨Z2196,(R Z5481 u103 103),Z2196,Z2196⟩,⟨Z2979,Z6193,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3306,Z6600,(R u65 Z29 65)⟩,⟨(R u16 Z796 16),Z4331,Z7312,(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5157 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),Z5652,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3568,(R Z6757 u108 108),(R u1 Z206 1)⟩,⟨(R u88 Z1134 88),Z4587,Z7591,(R u88 Z1134 88)⟩,⟨Z1848,Z5259,Z1848,Z1848⟩,⟨(R u113 Z2550 113),Z5772,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z481,Z3756,Z6899,Z481⟩,⟨Z1358,Z4931,Z7789,Z1358⟩,⟨Z2031,(R Z5383 u84 84),Z2031,Z2031⟩,⟨(R u120 Z2776 120),(R Z6004 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4083,Z7084,(R u16 Z576 16)⟩,⟨(R u29 Z1483 29),Z5060,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2236 u108 108),(R (R Z5518 u60 60) u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3023 u60 60),Z6264,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,(R Z6644 u108 108),(R u65 Z62 65)⟩,⟨Z907,(R (R Z4411 u60 60) u124 124),Z7498,Z907⟩,⟨Z1749,Z5176,Z1749,Z1749⟩,⟨Z2435,(R Z5682 u103 103),Z2435,Z2435⟩⟩,⟨⟨Z281,Z3615,Z6813,Z281⟩,⟨(R u88 Z1177 88),(R (R (R Z4640 u60 60) u103 103) u124 124),Z7630,(R u88 Z1177 88)⟩,⟨(R u45 Z1886 45),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2588 49),Z5801,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z502,Z3797,Z6958,Z502⟩,⟨Z1390,(R Z4971 u103 103),(R Z7832 u108 108),Z1390⟩,⟨(R u109 Z2110 109),Z5419,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2871 120),Z6068,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4130,(R Z7121 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5078 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2264,(R (R Z5548 u60 60) u124 124),Z2264,Z2264⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6370,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,Z6696,(R u1 Z100 1)⟩,⟨(R Z986 u84 84),Z4475,Z7533,(R Z986 u84 84)⟩,⟨Z1791,(R Z5203 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2496 49),(R (R Z5722 u60 60) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z340,Z3656,(R Z6849 u108 108),Z340⟩,⟨(R u29 Z1255 29),Z4691,(R Z7712 u108 108),(R u29 Z1255 29)⟩,⟨Z1948,(R Z5320 u84 84),Z1948,Z1948⟩,⟨Z2644,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2644,Z2644⟩⟩,⟨⟨Z535,Z3850,Z6991,Z535⟩,⟨Z1409,(R Z5004 u103 103),Z1409,Z1409⟩,⟨Z2160,(R Z5456 u103 103),Z2160,Z2160⟩,⟨(R u120 Z2887 120),Z6132,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z715,Z4186,(R Z7156 u108 108),Z715⟩,⟨(R u93 Z1536 93),Z5096,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2317 109),(R (R Z5578 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z6436,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3267,Z6556,(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z782 8) 16),Z4252,Z7251,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1594 93),Z5131,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3528,Z6737,(R u8 Z160 8)⟩,⟨Z1114,(R (R Z4542 u60 60) u124 124),Z7565,Z1114⟩,⟨Z1830,Z5234,Z1830,Z1830⟩,⟨Z2522,(R (R Z5751 u60 60) u124 124),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z434 65),Z3721,Z6882,(R u65 Z434 65)⟩,⟨Z1343,(R Z4913 u103 103),Z7757,Z1343⟩,⟨Z1983,(R Z5368 u84 84),Z1983,Z1983⟩,⟨(R Z2755 u56 56),Z5964,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z563,Z3885,Z7025,Z563⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5039 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2205,Z5489,Z2205,Z2205⟩,⟨(R Z2993 u124 124),Z6204,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,Z6606,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4350,Z7354,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5162 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2393 45),Z5661,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3577,Z6795,(R u65 Z227 65)⟩,⟨Z1140,Z4599,(R Z7605 u108 108),Z1140⟩,⟨Z1856,(R (R Z5265 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z5781,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z486,Z3761,Z6911,Z486⟩,⟨Z1369,Z4936,(R Z7802 u108 108),Z1369⟩,⟨(R u8 Z2039 8),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2787,Z6016,Z2787,Z2787⟩⟩,⟨⟨Z580,Z4099,(R Z7088 u108 108),Z580⟩,⟨(R u93 Z1487 93),(R Z5065 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2240 u108 108),Z5525,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3042,Z6280,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z6660,(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4435,Z7513,(R Z932 u84 84)⟩,⟨Z1755,Z5185,Z1755,Z1755⟩,⟨(R u16 Z2454 16),Z5693,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z293,Z3633,Z6830,Z293⟩,⟨(R u88 Z1182 88),Z4655,(R Z7690 u108 108),(R u88 Z1182 88)⟩,⟨Z1924,(R (R Z5295 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z5809,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z508,Z3813,Z6965,Z508⟩,⟨Z1394,Z4978,Z7842,Z1394⟩,⟨(R u109 Z2122 109),Z5432,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6080,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4147,(R Z7130 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5083 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2268 u60 60),Z5557,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6380,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,Z6712,(R u1 Z104 1)⟩,⟨Z993,(R (R Z4504 u60 60) u124 124),(R Z7539 u108 108),Z993⟩,⟨(R Z1813 u103 103),Z5208,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2506 113),(R Z5726 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3675,(R Z6856 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z4702,Z7720,(R u93 Z1292 93)⟩,⟨Z1957,(R Z5340 u84 84),Z1957,Z1957⟩,⟨(R Z2652 u60 60),Z5842,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z541,Z3857,Z6995,Z541⟩,⟨Z1413,Z5010,Z1413,Z1413⟩,⟨Z2171,(R (R Z5461 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z6148,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4207,Z7172,(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),Z5103,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3228,Z6496,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3292 120),Z6568,(R u65 Z21 65)⟩,⟨(R u16 (R u8 Z786 8) 16),(R Z4280 u84 84),(R Z7265 u108 108),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1628 u24 24),Z5139,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2360 109),Z5636,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3536,Z6742,(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1119 u24 24),Z4550,Z7580,(R Z1119 u24 24)⟩,⟨Z1834,(R (R Z5244 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2526 49),(R (R Z5758 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z455,Z3729,Z6888,Z455⟩,⟨Z1347,Z4920,(R Z7769 u108 108),Z1347⟩,⟨Z1996,(R (R Z5374 u84 84) u103 103),Z1996,Z1996⟩,⟨(R u120 Z2763 120),Z5977,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z568,Z4056,Z7036,Z568⟩,⟨(R u29 Z1472 29),Z5049,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2212,(R (R Z5496 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2997,Z6220,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,Z6620,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4363,(R Z7370 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R Z5166 u103 103),Z1723,Z1723⟩,⟨(R u45 Z2397 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z247,Z3589,Z6800,Z247⟩,⟨Z1161,Z4615,Z7611,Z1161⟩,⟨(R Z1865 u108 108),(R (R Z5274 u60 60) u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2558 113),(R Z5789 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z492,Z3765,Z6946,Z492⟩,⟨Z1377,Z4955,Z7810,Z1377⟩,⟨(R u8 Z2048 8),(R Z5401 u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2809 u56 56),Z6032,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4110 u60 60) u124 124),Z7093,(R u16 Z584 16)⟩,⟨(R u93 Z1492 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,(R Z5534 u103 103),Z2246,Z2246⟩,⟨(R Z3046 u124 124),Z6349,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z6676,(R u65 Z70 65)⟩,⟨Z941,Z4450,Z7519,Z941⟩,⟨Z1761,Z5192,Z1761,Z1761⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5705 u60 60) u124 124),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z297 u72 72),Z3641,Z6834,(R Z297 u72 72)⟩,⟨Z1193,Z4667,(R Z7698 u108 108),Z1193⟩,⟨Z1936,Z5305,Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z5816,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z3823,Z6982,Z512⟩,⟨Z1401,(R Z4983 u103 103),Z7852,Z1401⟩,⟨Z2150,(R (R Z5440 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6096,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4163,Z7139,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5088,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3180,Z6400,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z6720,(R u65 Z118 65)⟩,⟨Z1003,Z4515,Z7543,Z1003⟩,⟨Z1818,(R Z5214 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2510 113),(R Z5731 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3684,Z6861,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1311,(R (R Z4722 u60 60) u124 124),Z7733,Z1311⟩,⟨Z1965,(R Z5347 u84 84),Z1965,Z1965⟩,⟨(R (R Z2678 u84 84) u124 124),Z5852,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z545,Z3873,Z7006,Z545⟩,⟨Z1418,(R Z5021 u103 103),Z1418,Z1418⟩,⟨(R Z2183 u108 108),Z5468,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,Z6160,Z2942,Z2942⟩⟩,⟨⟨Z750,Z4219,Z7207,Z750⟩,⟨(R u29 Z1565 29),Z5110,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2328 109),(R Z5600 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3235,Z6512,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3299 120),Z6584,(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z792 8) 16),(R (R (R Z4303 u60 60) u84 84) u124 124),Z7281,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u88 Z1647 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2364 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3543,Z6746,(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1125 88),Z4567,Z7584,(R u88 Z1125 88)⟩,⟨Z1838,Z5253,Z1838,Z1838⟩,⟨(R u49 Z2530 49),(R Z5767 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z472,Z3735,(R Z6894 u108 108),Z472⟩,⟨Z1354,Z4924,(R Z7779 u108 108),Z1354⟩,⟨Z2001,(R (R (R Z5379 u60 60) u84 84) u124 124),Z2001,Z2001⟩,⟨(R u120 Z2772 120),Z5996,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z572 16),Z4071,Z7060,(R u16 Z572 16)⟩,⟨(R u29 Z1477 29),Z5056,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,(R (R Z5506 u60 60) u124 124),Z2230,Z2230⟩,⟨Z3016,Z6244,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R Z6632 u108 108),(R u1 Z42 1)⟩,⟨Z894,Z4395,Z7492,Z894⟩,⟨Z1734,(R Z5171 u103 103),Z1734,Z1734⟩,⟨(R u109 Z2412 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3595,Z6809,(R u8 Z261 8)⟩,⟨(R Z1171 u24 24),(R Z4627 u103 103),Z7618,(R Z1171 u24 24)⟩,⟨(R Z1869 u108 108),(R (R Z5282 u60 60) u124 124),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2578 49),(R Z5795 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z498,Z3774,(R Z6952 u108 108),Z498⟩,⟨Z1383,Z4964,(R Z7821 u108 108),Z1383⟩,⟨(R u120 Z2070 120),(R Z5411 u84 84),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2822 120),Z6049,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z599,Z4115,Z7099,Z599⟩,⟨(R u93 Z1498 93),(R Z5074 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2253,Z5540,Z2253,Z2253⟩,⟨(R Z3050 u124 124),Z6364,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,Z6683,(R u1 Z90 1)⟩,⟨Z979,Z4462,Z7525,Z979⟩,⟨Z1770,(R Z5197 u84 84),Z1770,Z1770⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z5714 u60 60) u124 124),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z309 8),Z3647,Z6840,(R u8 Z309 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4681 u60 60) u124 124),Z7706,(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1943,Z5312,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z5827 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z530,Z3842,Z6986,Z530⟩,⟨Z1405,Z4991,Z1405,Z1405⟩,⟨Z2156,Z5447,Z2156,Z2156⟩,⟨(R u120 Z2883 120),Z6116,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4179 u60 60) u124 124),Z7149,(R u16 Z683 16)⟩,⟨(R u93 Z1532 93),Z5092,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z6420,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,Z6725,(R u65 Z128 65)⟩,⟨(R Z1010 u24 24),(R Z4523 u103 103),(R Z7549 u108 108),(R Z1010 u24 24)⟩,⟨Z1822,Z5221,Z1822,Z1822⟩,⟨(R u113 Z2514 113),Z5737,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3707,(R Z6867 u108 108),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1323,(R (R Z4727 u60 60) u124 124),Z7740,Z1323⟩,⟨Z1969,(R (R Z5355 u84 84) u103 103),Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z550,Z3877,Z7013,Z550⟩,⟨(R Z1438 u60 60),Z5027,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2187,Z5475,Z2187,Z2187⟩,⟨(R Z2969 u60 60),Z6172,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4234,Z7218,(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),Z5118,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2332 45),Z5612,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3254,Z6528,Z3254,Z3254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3261,(R Z6544 u108 108),(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z779 8) 16),Z4246,(R Z7241 u108 108),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1591 93),Z5126,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2337 45),Z5624,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z153 8),Z3506,Z6730,(R u8 Z153 8)⟩,⟨Z1091,Z4534,Z7556,Z1091⟩,⟨Z1827,Z5230,Z1827,Z1827⟩,⟨(R u113 Z2519 113),Z5745,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3716,Z6873,(R (R u8 Z376 8) u24 24)⟩,⟨Z1333,Z4906,(R Z7752 u108 108),Z1333⟩,⟨Z1975,(R Z5363 u84 84),Z1975,Z1975⟩,⟨Z2734,(R Z5926 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z560,Z3882,(R Z7019 u108 108),Z560⟩,⟨Z1451,(R Z5034 u103 103),Z1451,Z1451⟩,⟨Z2197,(R Z5483 u103 103),Z2197,Z2197⟩,⟨Z2989,Z6196,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3310 120),(R Z6601 u108 108),(R u65 Z30 65)⟩,⟨(R u16 (R u8 Z797 8) 16),(R Z4339 u103 103),(R Z7313 u108 108),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5158,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2384 45),Z5654,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3570,Z6766,(R u1 Z207 1)⟩,⟨(R u88 Z1135 88),(R Z4591 u103 103),Z7597,(R u88 Z1135 88)⟩,⟨Z1850,(R Z5260 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z5774,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z482,Z3758,Z6908,Z482⟩,⟨Z1359,Z4932,(R Z7797 u108 108),Z1359⟩,⟨Z2032,(R Z5385 u84 84),Z2032,Z2032⟩,⟨Z2778,Z6006,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z577 16),Z4087,Z7085,(R u16 Z577 16)⟩,⟨(R u93 Z1484 93),Z5061,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2237 u108 108),Z5521,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3037,(R Z6268 u108 108),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R Z6648 u108 108),(R u65 Z63 65)⟩,⟨Z928,Z4415,Z7499,Z928⟩,⟨Z1750,(R (R Z5180 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u16 Z2442 16),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z282,Z3619,Z6815,Z282⟩,⟨(R u88 Z1179 88),(R Z4642 u103 103),Z7632,(R u88 Z1179 88)⟩,⟨(R u109 Z1905 109),(R Z5290 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z5802,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z503,Z3799,Z6961,Z503⟩,⟨Z1391,Z4974,Z7835,Z1391⟩,⟨(R u109 Z2115 109),(R Z5423 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2872 120),Z6072,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z615 u108 108),Z4131,Z7122,(R Z615 u108 108)⟩,⟨(R u29 Z1504 29),(R Z5079 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2265 u60 60),(R Z5551 u103 103),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6371,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,Z6700,(R u1 Z101 1)⟩,⟨Z988,Z4479,Z7536,Z988⟩,⟨Z1799,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2497 49),Z5723,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z343,Z3671,Z6850,Z343⟩,⟨(R u93 Z1281 93),(R (R Z4698 u60 60) u124 124),(R Z7715 u108 108),(R u93 Z1281 93)⟩,⟨Z1950,(R Z5322 u84 84),Z1950,Z1950⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z5836 u60 60) u103 103) u124 124),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z536,Z3854,Z6992,Z536⟩,⟨Z1410,Z5005,Z1410,Z1410⟩,⟨Z2161,Z5457,Z2161,Z2161⟩,⟨Z2893,Z6136,Z2893,Z2893⟩⟩,⟨⟨(R Z718 u80 80),Z4187,Z7159,(R Z718 u80 80)⟩,⟨Z1552,Z5097,Z1552,Z1552⟩,⟨(R u109 Z2318 109),Z5579,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z6440,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3268,Z6557,(R u1 Z18 1)⟩,⟨(R u16 Z783 16),(R Z4270 u84 84),Z7255,(R u16 Z783 16)⟩,⟨(R u93 Z1595 93),Z5133,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2357 109),(R Z5631 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z165,Z3530,Z6739,Z165⟩,⟨(R Z1116 u24 24),(R (R Z4543 u60 60) u124 124),Z7566,(R Z1116 u24 24)⟩,⟨Z1831,Z5236,Z1831,Z1831⟩,⟨(R u49 Z2523 49),Z5752,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,Z6883,(R u65 Z440 65)⟩,⟨Z1344,Z4914,Z7761,Z1344⟩,⟨Z1984,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1984,Z1984⟩,⟨(R Z2756 u56 56),Z5968,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z564,Z3886,Z7028,Z564⟩,⟨(R (R Z1465 u84 84) u124 124),Z5042,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2209,(R (R Z5491 u60 60) u124 124),Z2209,Z2209⟩,⟨(R Z2994 u124 124),(R Z6208 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z6608,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4351,Z7356,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5163,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2394 45),Z5662,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,Z6797,(R u65 Z232 65)⟩,⟨Z1146,Z4603,Z7606,Z1146⟩,⟨Z1857,Z5266,Z1857,Z1857⟩,⟨(R u113 Z2555 113),Z5782,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z488,Z3762,Z6914,Z488⟩,⟨Z1370,(R Z4947 u84 84),Z7803,Z1370⟩,⟨Z2041,(R (R Z5396 u84 84) u103 103),Z2041,Z2041⟩,⟨Z2801,Z6020,Z2801,Z2801⟩⟩,⟨⟨Z581,Z4102,Z7089,Z581⟩,⟨(R u93 Z1488 93),Z5066,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z5527,Z2241,Z2241⟩,⟨Z3043,Z6284,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,Z6664,(R u65 Z67 65)⟩,⟨(R Z933 u84 84),(R Z4439 u103 103),Z7514,(R Z933 u84 84)⟩,⟨Z1756,Z5186,Z1756,Z1756⟩,⟨(R u16 Z2455 16),(R (R Z5695 u60 60) u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z294 u72 72),Z3635,Z6831,(R Z294 u72 72)⟩,⟨(R u88 Z1184 88),(R (R Z4662 u60 60) u124 124),Z7691,(R u88 Z1184 88)⟩,⟨Z1930,(R (R Z5300 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2603 113),Z5810,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z509,Z3814,Z6967,Z509⟩,⟨Z1395,Z4980,Z7844,Z1395⟩,⟨Z2133,Z5434,Z2133,Z2133⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6084,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4151,Z7131,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),(R Z5559 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,Z6388,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,Z6713,(R u65 Z115 65)⟩,⟨Z997,Z4506,Z7540,Z997⟩,⟨(R Z1814 u103 103),Z5210,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2507 113),(R Z5727 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3677,Z6857,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z4703,Z7725,(R u93 Z1293 93)⟩,⟨Z1960,(R Z5342 u84 84),Z1960,Z1960⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z5844 u60 60) u124 124),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z542,Z3861,Z6998,Z542⟩,⟨Z1414,Z5011,Z1414,Z1414⟩,⟨Z2179,Z5462,Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z6152,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z722,Z4210,Z7202,Z722⟩,⟨(R u29 Z1556 29),Z5104,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),Z5592,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3229,Z6500,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,Z6572,(R u65 Z22 65)⟩,⟨(R u16 Z787 16),(R Z4288 u84 84),Z7266,(R u16 Z787 16)⟩,⟨(R u88 Z1637 88),(R Z5140 u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2361 109),Z5638,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3538,Z6743,(R Z189 u72 72)⟩,⟨(R Z1121 u24 24),Z4551,(R Z7581 u108 108),(R Z1121 u24 24)⟩,⟨Z1835,Z5247,Z1835,Z1835⟩,⟨(R u49 Z2527 49),Z5760,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z459,Z3730,Z6890,Z459⟩,⟨Z1348,(R Z4921 u84 84),Z7770,Z1348⟩,⟨Z1998,(R Z5375 u84 84),Z1998,Z1998⟩,⟨(R u120 Z2764 120),Z5980,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z569,(R Z4058 u84 84),Z7039,Z569⟩,⟨(R u29 Z1473 29),Z5050,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2213,(R (R Z5500 u60 60) u124 124),Z2213,Z2213⟩,⟨(R Z2998 u124 124),Z6224,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z6624,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4367,Z7390,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,(R Z5167 u103 103),Z1729,Z1729⟩,⟨(R u45 Z2398 45),(R Z5672 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3591,Z6803,(R u8 Z250 8)⟩,⟨Z1167,Z4616,(R Z7612 u108 108),Z1167⟩,⟨(R Z1866 u108 108),(R Z5277 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2575,(R Z5791 u103 103),Z2575,Z2575⟩⟩,⟨⟨Z495,Z3767,Z6948,Z495⟩,⟨Z1380,Z4957,Z7816,Z1380⟩,⟨(R Z2051 u56 56),(R Z5403 u84 84),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2810 u56 56),Z6036,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z585,(R (R Z4111 u60 60) u124 124),Z7094,Z585⟩,⟨(R u93 Z1493 93),Z5071,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z5535,Z2247,Z2247⟩,⟨(R Z3047 u124 124),Z6351,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3418,Z6680,(R u65 Z71 65)⟩,⟨Z959,Z4451,Z7521,Z959⟩,⟨Z1762,(R Z5193 u84 84),Z1762,Z1762⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z5706 u60 60) u124 124),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z299 u72 72),Z3642,Z6836,(R Z299 u72 72)⟩,⟨Z1200,Z4668,Z7699,Z1200⟩,⟨Z1937,Z5306,Z1937,Z1937⟩,⟨(R u113 Z2613 113),(R Z5818 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,Z3824,Z6983,Z519⟩,⟨Z1402,Z4984,Z1402,Z1402⟩,⟨Z2151,Z5442,Z2151,Z2151⟩,⟨(R u120 Z2880 120),Z6100,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4167,Z7143,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5089,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),(R Z5564 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3181,Z6408,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,Z6721,(R u65 Z125 65)⟩,⟨Z1004,Z4518,Z7544,Z1004⟩,⟨Z1819,Z5216,Z1819,Z1819⟩,⟨(R u113 Z2511 113),Z5733,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3686,Z6862,(R u8 Z357 8)⟩,⟨Z1315,(R (R Z4723 u60 60) u124 124),(R Z7734 u108 108),Z1315⟩,⟨Z1966,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,Z3874,(R Z7009 u108 108),Z546⟩,⟨Z1424,Z5022,Z1424,Z1424⟩,⟨(R Z2184 u108 108),(R (R Z5470 u60 60) u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,Z6164,Z2946,Z2946⟩⟩,⟨⟨Z767,(R Z4223 u103 103),(R Z7208 u108 108),Z767⟩,⟨(R u29 Z1566 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2329,Z5603,Z2329,Z2329⟩,⟨Z3237,Z6516,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3300,Z6588,(R u65 Z26 65)⟩,⟨(R u16 Z793 16),(R (R (R Z4304 u60 60) u84 84) u124 124),Z7285,(R u16 Z793 16)⟩,⟨(R u88 Z1650 88),Z5146,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2365 109),Z5646,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3563,Z6747,(R (R Z193 u72 72) u84 84)⟩,⟨Z1131,(R (R Z4579 u60 60) u124 124),Z7587,Z1131⟩,⟨Z1840,(R (R Z5255 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2531 49),Z5768,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z475,Z3737,Z6895,Z475⟩,⟨Z1355,Z4928,(R Z7780 u108 108),Z1355⟩,⟨Z2002,(R Z5380 u84 84),Z2002,Z2002⟩,⟨(R u120 Z2773 120),Z5998,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z573,Z4075,Z7066,Z573⟩,⟨(R u29 Z1478 29),(R Z5057 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2232,(R (R Z5507 u60 60) u124 124),Z2232,Z2232⟩,⟨Z3018,Z6252,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,(R Z6636 u108 108),(R u1 Z43 1)⟩,⟨Z900,Z4399,Z7493,Z900⟩,⟨Z1735,Z5172,Z1735,Z1735⟩,⟨(R u109 Z2420 109),Z5678,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3596,Z6810,(R u8 Z262 8)⟩,⟨(R Z1172 u24 24),(R Z4630 u103 103),Z7620,(R Z1172 u24 24)⟩,⟨(R Z1870 u108 108),Z5283,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2579 49),Z5797,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z499,Z3793,Z6953,Z499⟩,⟨Z1386,Z4965,(R Z7824 u108 108),Z1386⟩,⟨(R u120 Z2073 120),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2839 u103 103),Z6052,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z605,Z4119,Z7101,Z605⟩,⟨(R u93 Z1499 93),(R Z5075 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2255,Z5541,Z2255,Z2255⟩,⟨Z3051,Z6366,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z6684,(R u1 Z91 1)⟩,⟨(R Z983 u84 84),Z4463,Z7529,(R Z983 u84 84)⟩,⟨Z1786,(R Z5199 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2490 49),(R Z5717 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3649,(R Z6841 u108 108),(R u8 Z310 8)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z4683 u60 60) u124 124),Z7707,(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1945,(R Z5314 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z531,Z3843,Z6987,Z531⟩,⟨Z1406,Z4997,Z1406,Z1406⟩,⟨Z2157,Z5449,Z2157,Z2157⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6120,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z4180 u60 60) u124 124),Z7150,(R u16 Z684 16)⟩,⟨(R u93 Z1533 93),Z5093,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z5570,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z6424 u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,Z6726,(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4526,(R Z7550 u108 108),(R u29 Z1044 29)⟩,⟨Z1823,Z5223,Z1823,Z1823⟩,⟨(R u113 Z2515 113),(R (R Z5740 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3708,(R Z6868 u108 108),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1327,(R (R Z4728 u60 60) u124 124),(R Z7741 u108 108),Z1327⟩,⟨Z1971,(R Z5357 u84 84),Z1971,Z1971⟩,⟨(R u113 Z2714 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z551,Z3878,Z7014,Z551⟩,⟨(R Z1439 u60 60),Z5028,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2188 u108 108),Z5476,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2970 u60 60),Z6180,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4235,(R Z7220 u108 108),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5119 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3255,Z6532,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3263,Z6548,(R u1 Z6 1)⟩,⟨(R u16 Z780 16),Z4247,Z7242,(R u16 Z780 16)⟩,⟨(R u93 Z1592 93),Z5127,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2338 45),(R Z5625 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3508,Z6734,(R u8 Z158 8)⟩,⟨Z1095,Z4535,Z7559,Z1095⟩,⟨Z1828,(R (R Z5232 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2520 113),Z5746,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z406,Z3718,Z6876,Z406⟩,⟨Z1335,Z4907,Z7754,Z1335⟩,⟨Z1976,(R Z5364 u84 84),Z1976,Z1976⟩,⟨Z2742,Z5956,Z2742,Z2742⟩⟩,⟨⟨Z561,Z3883,Z7022,Z561⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5035 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2198,(R Z5486 u103 103),Z2198,Z2198⟩,⟨Z2990,Z6200,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3313 u124 124),(R Z6602 u108 108),(R u65 Z31 65)⟩,⟨(R u16 Z800 16),Z4343,Z7318,(R u16 Z800 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2385 45),Z5658,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,Z6777,(R u65 Z221 65)⟩,⟨(R u88 Z1137 88),(R Z4592 u103 103),(R Z7598 u108 108),(R u88 Z1137 88)⟩,⟨Z1851,Z5261,Z1851,Z1851⟩,⟨(R u113 Z2552 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z483,Z3759,Z6909,Z483⟩,⟨Z1360,(R (R Z4934 u60 60) u124 124),(R Z7798 u108 108),Z1360⟩,⟨(R u8 Z2034 8),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2780,Z6008,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z578 16),(R Z4091 u103 103),Z7086,(R u16 Z578 16)⟩,⟨(R u93 Z1485 93),Z5062,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2238 u108 108),Z5523,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3038,Z6272,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R Z6652 u108 108),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4426,Z7500,(R Z930 u84 84)⟩,⟨Z1751,Z5182,Z1751,Z1751⟩,⟨(R u16 Z2448 16),(R Z5686 u103 103),(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z290,Z3620,Z6817,Z290⟩,⟨(R u88 Z1180 88),(R Z4643 u103 103),Z7688,(R u88 Z1180 88)⟩,⟨(R u109 Z1906 109),(R Z5291 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z504,Z3800,Z6962,Z504⟩,⟨Z1392,(R (R Z4976 u60 60) u124 124),Z7840,Z1392⟩,⟨(R u109 Z2116 109),Z5424,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6074 u108 108),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4134,Z7125,(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z5080 u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2266 u60 60),Z5552,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6372,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,Z6708,(R u1 Z102 1)⟩,⟨Z991,Z4494,Z7537,Z991⟩,⟨Z1800,(R Z5206 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2502 49),Z5724,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3672,Z6854,(R Z347 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z4699 u60 60) u124 124),(R Z7716 u108 108),(R u93 Z1286 93)⟩,⟨Z1954,(R (R Z5332 u84 84) u103 103),Z1954,Z1954⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z5837 u103 103),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z537,Z3855,Z6993,Z537⟩,⟨Z1411,Z5007,Z1411,Z1411⟩,⟨Z2162,Z5458,Z2162,Z2162⟩,⟨(R u49 Z2895 49),Z6140,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z719 u80 80),Z4195,Z7165,(R Z719 u80 80)⟩,⟨Z1553,(R (R Z5099 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z5580,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z6444,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3274,Z6560,(R u65 Z19 65)⟩,⟨(R u16 Z784 16),(R Z4274 u84 84),(R Z7258 u108 108),(R u16 Z784 16)⟩,⟨Z1606,(R (R Z5135 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2358 109),Z5633,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z176,Z3531,Z6740,Z176⟩,⟨(R Z1117 u24 24),(R (R Z4544 u60 60) u124 124),Z7578,(R Z1117 u24 24)⟩,⟨Z1832,Z5241,Z1832,Z1832⟩,⟨(R u49 Z2524 49),(R Z5753 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3725,Z6885,(R u65 Z446 65)⟩,⟨Z1345,Z4916,Z7767,Z1345⟩,⟨Z1987,(R Z5372 u84 84),Z1987,Z1987⟩,⟨(R Z2757 u56 56),Z5973,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z565,Z4051,Z7029,Z565⟩,⟨(R u29 Z1470 29),(R (R Z5044 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2210,Z5493,Z2210,Z2210⟩,⟨(R Z2995 u124 124),Z6212,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,Z6612,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4358 u60 60) u124 124),(R Z7363 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5164,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2395 45),Z5666,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,Z6798,(R u65 Z233 65)⟩,⟨Z1148,(R (R Z4611 u60 60) u124 124),Z7609,Z1148⟩,⟨Z1860,Z5267,Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z489,Z3763,Z6922,Z489⟩,⟨Z1374,(R (R (R Z4949 u60 60) u84 84) u124 124),Z7805,Z1374⟩,⟨(R u8 Z2043 8),(R Z5397 u84 84),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2807,Z6024,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z582 16),Z4103,Z7091,(R u16 Z582 16)⟩,⟨(R u93 Z1489 93),Z5067,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,(R (R Z5529 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3044,Z6288,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,Z6668,(R u65 Z68 65)⟩,⟨Z934,Z4442,(R Z7515 u108 108),Z934⟩,⟨Z1759,(R (R Z5190 u60 60) u124 124),Z1759,Z1759⟩,⟨Z2456,(R (R Z5699 u60 60) u124 124),Z2456,Z2456⟩⟩,⟨⟨(R Z295 u72 72),Z3637,(R Z6832 u108 108),(R Z295 u72 72)⟩,⟨Z1186,(R (R Z4663 u60 60) u124 124),Z7692,Z1186⟩,⟨Z1931,Z5301,Z1931,Z1931⟩,⟨(R u113 Z2604 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z510,Z3816,Z6968,Z510⟩,⟨Z1396,Z4981,Z7846,Z1396⟩,⟨Z2136,Z5436,Z2136,Z2136⟩,⟨(R u120 Z2877 120),Z6088,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4155,Z7137,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5086 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2299 45),(R Z5560 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3169,Z6389,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,Z6717,(R u65 Z116 65)⟩,⟨Z998,Z4511,Z7541,Z998⟩,⟨Z1815,Z5211,Z1815,Z1815⟩,⟨(R u113 Z2508 113),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3680,Z6858,(R (R Z351 u72 72) u103 103)⟩,⟨Z1304,Z4706,Z7730,Z1304⟩,⟨Z1962,(R Z5343 u84 84),Z1962,Z1962⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z5850 u60 60) u124 124),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z543,Z3866,(R Z7002 u108 108),Z543⟩,⟨Z1415,Z5014,Z1415,Z1415⟩,⟨Z2180,Z5463,Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z6154,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z724,Z4211,Z7205,Z724⟩,⟨(R u29 Z1557 29),(R Z5107 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2325 109),Z5593,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3232,Z6504,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,(R Z6576 u108 108),(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z788 8) 16),(R Z4294 u84 84),(R Z7275 u108 108),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u88 Z1641 88),Z5141,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2362 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3540,Z6744,(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1122 88),Z4555,Z7582,(R u88 Z1122 88)⟩,⟨Z1836,Z5249,Z1836,Z1836⟩,⟨(R u49 Z2528 49),(R Z5762 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z469,Z3732,Z6892,Z469⟩,⟨Z1349,Z4922,Z7775,Z1349⟩,⟨Z1999,(R Z5376 u84 84),Z1999,Z1999⟩,⟨Z2768,Z5988,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z570 16),Z4063,Z7054,(R u16 Z570 16)⟩,⟨(R u29 Z1474 29),(R (R Z5054 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2215,Z5501,Z2215,Z2215⟩,⟨Z2999,Z6229,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3333,Z6628,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4378,Z7490,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1730,Z1730⟩,⟨(R u109 Z2409 109),Z5673,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z256,Z3593,Z6805,Z256⟩,⟨(R Z1169 u24 24),Z4619,(R Z7616 u108 108),(R Z1169 u24 24)⟩,⟨Z1867,Z5279,Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z496,Z3769,Z6949,Z496⟩,⟨Z1381,Z4961,Z7817,Z1381⟩,⟨Z2067,(R (R (R Z5405 u60 60) u84 84) u124 124),Z2067,Z2067⟩,⟨(R u120 Z2815 120),Z6037,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z593,(R (R Z4112 u60 60) u124 124),Z7096,Z593⟩,⟨(R u93 Z1495 93),Z5072,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2249,Z5537,Z2249,Z2249⟩,⟨(R Z3048 u124 124),Z6352,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3422,Z6681,Z88⟩,⟨Z960,(R (R Z4458 u60 60) u124 124),Z7522,Z960⟩,⟨Z1763,(R Z5194 u84 84),Z1763,Z1763⟩,⟨(R Z2485 u80 80),Z5707,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z300,Z3644,Z6838,Z300⟩,⟨(R u88 Z1229 88),Z4671,Z7702,(R u88 Z1229 88)⟩,⟨Z1940,(R (R Z5310 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2614 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z522,Z3825,Z6984,Z522⟩,⟨Z1403,Z4986,Z1403,Z1403⟩,⟨Z2152,Z5443,Z2152,Z2152⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6108,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z671,Z4170,Z7146,Z671⟩,⟨(R u93 Z1530 93),Z5090,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2306 45),(R Z5565 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3182,Z6412,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,Z6722,(R u65 Z126 65)⟩,⟨Z1005,Z4519,Z7545,Z1005⟩,⟨Z1820,Z5217,Z1820,Z1820⟩,⟨(R u113 Z2512 113),(R (R Z5735 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3688,(R Z6863 u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1321,(R (R Z4724 u60 60) u124 124),Z7735,Z1321⟩,⟨Z1967,(R Z5350 u84 84),Z1967,Z1967⟩,⟨(R u49 Z2693 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z547,Z3875,Z7010,Z547⟩,⟨(R Z1436 u60 60),Z5024,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2185 u108 108),(R Z5473 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2952,Z6167,Z2952,Z2952⟩⟩,⟨⟨Z768,Z4227,Z7209,Z768⟩,⟨(R u29 Z1567 29),Z5113,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),(R (R Z5605 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3243,Z6520,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3304 120),Z6592,(R u65 Z27 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4326,Z7309,(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1655 u80 80),Z5147,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2381,(R (R Z5650 u60 60) u124 124),Z2381,Z2381⟩⟩,⟨⟨Z194,Z3564,Z6753,Z194⟩,⟨(R u88 Z1132 88),(R (R Z4580 u60 60) u124 124),Z7588,(R u88 Z1132 88)⟩,⟨Z1845,Z5256,Z1845,Z1845⟩,⟨(R u49 Z2532 49),Z5769,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z478,Z3738,Z6896,Z478⟩,⟨Z1356,(R Z4929 u103 103),Z7784,Z1356⟩,⟨Z2003,(R Z5381 u84 84),Z2003,Z2003⟩,⟨(R u120 Z2774 120),Z6000,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z574,Z4078,Z7067,Z574⟩,⟨(R u29 Z1480 29),Z5058,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2233,Z5508,Z2233,Z2233⟩,⟨(R Z3020 u60 60),Z6256,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R Z6640 u108 108),(R u1 Z44 1)⟩,⟨Z901,Z4402,(R Z7494 u108 108),Z901⟩,⟨Z1736,Z5173,Z1736,Z1736⟩,⟨(R u109 Z2421 109),(R Z5680 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3613,(R Z6811 u108 108),(R u8 Z263 8)⟩,⟨(R Z1173 u24 24),(R Z4631 u103 103),Z7622,(R Z1173 u24 24)⟩,⟨Z1871,Z5284,Z1871,Z1871⟩,⟨(R u49 Z2586 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z500,Z3794,Z6955,Z500⟩,⟨Z1388,Z4968,(R Z7825 u108 108),Z1388⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5416 u60 60) u84 84) u124 124),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2867 120),Z6060,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4123,Z7104,(R Z612 u80 80)⟩,⟨Z1500,(R Z5076 u84 84),Z1500,Z1500⟩,⟨Z2257,(R Z5543 u103 103),Z2257,Z2257⟩,⟨Z3105,Z6368,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,Z6688,(R u1 Z92 1)⟩,⟨(R Z984 u84 84),Z4467,Z7531,(R Z984 u84 84)⟩,⟨Z1788,(R (R Z5200 u84 84) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2492 49),Z5718,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z320,Z3651,Z6842,Z320⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z4684 u60 60) u124 124),Z7709,(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1946,(R Z5317 u84 84),Z1946,Z1946⟩,⟨Z2626,(R Z5830 u103 103),Z2626,Z2626⟩⟩,⟨⟨Z533,Z3847,Z6989,Z533⟩,⟨Z1407,(R (R Z4999 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2158,(R (R Z5451 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6128,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z696,Z4182,(R Z7152 u108 108),Z696⟩,⟨(R u93 Z1534 93),(R Z5094 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z5571,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z6428,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z6727,(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),Z4527,(R Z7551 u108 108),(R u93 Z1070 93)⟩,⟨Z1824,Z5224,Z1824,Z1824⟩,⟨(R u113 Z2516 113),Z5741,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3710,Z6869,(R u8 Z366 8)⟩,⟨Z1328,Z4731,Z7742,Z1328⟩,⟨Z1972,(R Z5358 u84 84),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z5868,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z555,Z3879,Z7015,Z555⟩,⟨Z1440,(R Z5030 u103 103),Z1440,Z1440⟩,⟨Z2189,(R (R Z5478 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2972 u60 60),Z6184,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4242 u60 60) u124 124),Z7221,(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5120,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2334 45),(R Z5617 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,Z6533,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3264,Z6552,(R u1 Z9 1)⟩,⟨(R u16 Z781 16),Z4251,Z7248,(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),Z5129,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2339 45),(R Z5627 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3527,Z6735,(R u8 Z159 8)⟩,⟨Z1102,(R (R Z4541 u60 60) u124 124),Z7564,Z1102⟩,⟨Z1829,Z5233,Z1829,Z1829⟩,⟨(R u113 Z2521 113),(R (R Z5750 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,Z6881,(R u1 Z408 1)⟩,⟨Z1336,Z4912,Z7756,Z1336⟩,⟨Z1980,(R (R Z5365 u84 84) u103 103),Z1980,Z1980⟩,⟨Z2754,Z5960,Z2754,Z2754⟩⟩,⟨⟨Z562,Z3884,Z7024,Z562⟩,⟨(R (R Z1463 u84 84) u124 124),Z5037,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2199,(R Z5487 u103 103),Z2199,Z2199⟩,⟨Z2991,Z6201,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R Z6604 u108 108),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4347,Z7353,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z5660 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,Z6793,(R u65 Z226 65)⟩,⟨Z1138,Z4595,Z7599,Z1138⟩,⟨Z1854,Z5263,Z1854,Z1854⟩,⟨(R u113 Z2553 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z485,Z3760,(R Z6910 u108 108),Z485⟩,⟨Z1368,Z4935,(R Z7800 u108 108),Z1368⟩,⟨(R u8 Z2037 8),(R (R Z5392 u84 84) u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2785,Z6012,Z2785,Z2785⟩⟩,⟨⟨Z579,Z4095,Z7087,Z579⟩,⟨(R u93 Z1486 93),Z5064,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2239 u108 108),(R Z5524 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3041,Z6276,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,Z6656,(R u65 Z65 65)⟩,⟨(R Z931 u84 84),Z4427,Z7512,(R Z931 u84 84)⟩,⟨Z1753,(R (R Z5184 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u16 Z2453 16),(R (R Z5690 u60 60) u124 124),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z291,Z3632,Z6829,Z291⟩,⟨(R u88 Z1181 88),(R Z4647 u103 103),Z7689,(R u88 Z1181 88)⟩,⟨(R Z1920 u103 103),Z5293,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z5808 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z507,Z3811,Z6963,Z507⟩,⟨Z1393,Z4977,Z7841,Z1393⟩,⟨(R u109 Z2121 109),Z5426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2874 120),(R Z6076 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4146,Z7128,(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R Z5081 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2267 u60 60),(R (R Z5556 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6376 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,Z6709,(R u1 Z103 1)⟩,⟨Z992,(R (R Z4503 u60 60) u124 124),Z7538,Z992⟩,⟨(R Z1812 u103 103),(R Z5207 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2505 49),(R Z5725 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3674,Z6855,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z4700 u60 60) u124 124),Z7718,(R u93 Z1287 93)⟩,⟨Z1956,(R Z5335 u84 84),Z1956,Z1956⟩,⟨(R Z2651 u56 56),(R (R Z5840 u60 60) u124 124),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z539,Z3856,(R Z6994 u108 108),Z539⟩,⟨Z1412,(R (R Z5009 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2170,Z5459,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R Z6144 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4203,Z7169,(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z5101,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2320 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3216,Z6448,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3280,Z6564,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z785 8) 16),(R Z4276 u84 84),Z7259,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u16 Z1625 16),Z5138,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2359 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z182,Z3533,(R Z6741 u108 108),Z182⟩,⟨(R Z1118 u24 24),Z4547,Z7579,(R Z1118 u24 24)⟩,⟨Z1833,Z5242,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z5754,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3726,Z6887,(R u65 Z447 65)⟩,⟨Z1346,(R (R Z4918 u60 60) u124 124),Z7768,Z1346⟩,⟨Z1989,(R Z5373 u84 84),Z1989,Z1989⟩,⟨(R u120 Z2762 120),Z5976,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z567,Z4055,Z7035,Z567⟩,⟨(R u29 Z1471 29),(R (R Z5048 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2211,Z5494,Z2211,Z2211⟩,⟨(R Z2996 u124 124),Z6216,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z6616,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4362,Z7364,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R Z5165 u103 103),Z1712,Z1712⟩,⟨(R u45 Z2396 45),Z5667,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z244,Z3585,(R Z6799 u108 108),Z244⟩,⟨Z1160,(R (R Z4612 u60 60) u124 124),Z7610,Z1160⟩,⟨Z1863,Z5271,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z491,Z3764,Z6923,Z491⟩,⟨Z1376,Z4952,Z7806,Z1376⟩,⟨(R u8 Z2045 8),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2808 u56 56),Z6028,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u16 Z583 16),Z4104,Z7092,(R u16 Z583 16)⟩,⟨(R u93 Z1490 93),Z5068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z5533,Z2244,Z2244⟩,⟨Z3045,Z6292,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,Z6672,(R u65 Z69 65)⟩,⟨Z936,Z4447,Z7516,Z936⟩,⟨Z1760,(R (R Z5191 u60 60) u124 124),Z1760,Z1760⟩,⟨(R Z2482 u108 108),Z5701,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z296 u72 72),Z3639,Z6833,(R Z296 u72 72)⟩,⟨Z1190,(R (R Z4664 u60 60) u124 124),Z7697,Z1190⟩,⟨Z1934,(R (R Z5304 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2605 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z511,Z3818,Z6969,Z511⟩,⟨Z1400,Z4982,Z7849,Z1400⟩,⟨Z2145,Z5438,Z2145,Z2145⟩,⟨(R u120 Z2878 120),Z6092,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4158 u103 103),(R Z7138 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5087 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),(R Z5561 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3176,Z6392,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3473,Z6718,(R u65 Z117 65)⟩,⟨Z999,Z4514,Z7542,Z999⟩,⟨(R Z1817 u103 103),Z5213,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),(R Z5730 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3682,Z6860,(R u8 Z354 8)⟩,⟨Z1307,Z4707,Z7731,Z1307⟩,⟨Z1963,(R Z5345 u84 84),Z1963,Z1963⟩,⟨(R u120 Z2660 120),(R (R Z5851 u60 60) u124 124),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z544,Z3868,Z7003,Z544⟩,⟨Z1416,(R (R Z5018 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2182,Z5464,Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z6156,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z729 16),Z4215,Z7206,(R u16 Z729 16)⟩,⟨(R u29 Z1564 29),Z5108,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3234,(R Z6508 u108 108),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z3298 120),Z6580,(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z791 8) 16),(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z7276 u108 108),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u88 Z1643 88),Z5143,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2363 109),Z5642,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3542,Z6745,(R Z191 u84 84)⟩,⟨(R u88 Z1124 88),Z4566,Z7583,(R u88 Z1124 88)⟩,⟨Z1837,Z5252,Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z471,Z3733,Z6893,Z471⟩,⟨Z1353,Z4923,(R Z7776 u108 108),Z1353⟩,⟨Z2000,(R Z5377 u84 84),Z2000,Z2000⟩,⟨(R u120 Z2771 120),Z5992,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z571 16),Z4067,Z7059,(R u16 Z571 16)⟩,⟨(R u29 Z1475 29),(R (R Z5055 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2229,Z5502,Z2229,Z2229⟩,⟨Z3011,Z6232,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,(R Z6630 u108 108),(R u1 Z41 1)⟩,⟨Z883,Z4387,Z7491,Z883⟩,⟨Z1733,(R Z5170 u103 103),Z1733,Z1733⟩,⟨(R u109 Z2411 109),Z5675,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z257,Z3594,Z6807,Z257⟩,⟨(R Z1170 u24 24),(R Z4623 u103 103),(R Z7617 u108 108),(R Z1170 u24 24)⟩,⟨(R Z1868 u108 108),Z5280,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2577 49),(R Z5794 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z497,Z3773,Z6951,Z497⟩,⟨Z1382,(R (R Z4963 u60 60) u124 124),(R Z7818 u108 108),Z1382⟩,⟨(R u120 Z2068 120),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2818 120),Z6047,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z594,Z4114,Z7098,Z594⟩,⟨(R u93 Z1497 93),(R Z5073 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2251,(R (R Z5539 u60 60) u124 124),Z2251,Z2251⟩,⟨(R Z3049 u124 124),Z6360,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,Z6682,(R u1 Z89 1)⟩,⟨Z962,(R (R Z4459 u60 60) u124 124),Z7523,Z962⟩,⟨Z1765,(R Z5196 u84 84),Z1765,Z1765⟩,⟨(R (R Z2486 u80 80) u108 108),Z5712,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z308 8),Z3645,Z6839,(R u8 Z308 8)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4675,(R Z7705 u108 108),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1941,(R (R Z5311 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2615 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z525,Z3830,(R Z6985 u108 108),Z525⟩,⟨Z1404,(R (R Z4988 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2154,Z5445,Z2154,Z2154⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6114,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4178 u60 60) u124 124),Z7147,(R u16 Z682 16)⟩,⟨(R u93 Z1531 93),Z5091,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z5567,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,Z6416,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z6723,(R u65 Z127 65)⟩,⟨Z1009,(R Z4522 u103 103),(R Z7546 u108 108),Z1009⟩,⟨Z1821,(R (R Z5219 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2513 113),Z5736,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3691,(R Z6866 u108 108),(R u8 Z360 8)⟩,⟨Z1322,(R (R Z4726 u60 60) u124 124),Z7739,Z1322⟩,⟨Z1968,(R Z5353 u84 84),Z1968,Z1968⟩,⟨(R u113 Z2708 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z548,Z3876,Z7012,Z548⟩,⟨(R Z1437 u60 60),(R (R Z5026 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2186 u108 108),Z5474,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,Z6168,Z2965,Z2965⟩⟩,⟨⟨(R Z771 u80 80),Z4231,Z7217,(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),Z5116,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),Z5607,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3244,Z6524,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z3305 120),Z6596,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4327,Z7311,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5154 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,(R (R Z5651 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3566,Z6755,(R u1 Z195 1)⟩,⟨(R u88 Z1133 88),Z4583,Z7589,(R u88 Z1133 88)⟩,⟨Z1847,Z5257,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z479,Z3739,Z6897,Z479⟩,⟨Z1357,Z4930,Z7785,Z1357⟩,⟨Z2030,(R (R Z5382 u84 84) u103 103),Z2030,Z2030⟩,⟨(R u120 Z2775 120),(R Z6002 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z575,Z4079,Z7082,Z575⟩,⟨(R u29 Z1481 29),Z5059,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2235,Z5516,Z2235,Z2235⟩,⟨(R Z3021 u60 60),Z6260,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R Z6641 u108 108),(R u1 Z45 1)⟩,⟨Z906,(R (R Z4410 u60 60) u124 124),Z7495,Z906⟩,⟨Z1737,(R (R Z5175 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u109 Z2424 109),(R Z5681 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z267,Z3614,Z6812,Z267⟩,⟨(R u88 Z1175 88),(R (R (R Z4639 u60 60) u103 103) u124 124),Z7625,(R u88 Z1175 88)⟩,⟨(R u45 Z1873 45),(R Z5287 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),Z5800,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z501,Z3795,Z6957,Z501⟩,⟨Z1389,Z4970,(R Z7831 u108 108),Z1389⟩,⟨(R u45 Z2084 45),(R Z5417 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6064,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4124,Z7119,(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R Z5077 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2260,Z5545,Z2260,Z2260⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6369,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,Z6692,(R u1 Z99 1)⟩,⟨(R Z985 u84 84),Z4474,(R Z7532 u108 108),(R Z985 u84 84)⟩,⟨Z1789,(R Z5202 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2494 49),Z5720,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z326,Z3652,Z6848,Z326⟩,⟨Z1254,Z4687,Z7710,Z1254⟩,⟨Z1947,(R Z5318 u84 84),Z1947,Z1947⟩,⟨Z2628,(R Z5831 u103 103),Z2628,Z2628⟩⟩,⟨⟨Z534,Z3848,Z6990,Z534⟩,⟨Z1408,Z5003,Z1408,Z1408⟩,⟨Z2159,Z5453,Z2159,Z2159⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6131,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z714,Z4183,(R Z7154 u108 108),Z714⟩,⟨(R u93 Z1535 93),Z5095,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),(R (R Z5574 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z6432,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z6728,Z141⟩,⟨(R u93 Z1076 93),Z4530,Z7554,(R u93 Z1076 93)⟩,⟨Z1825,Z5225,Z1825,Z1825⟩,⟨(R u113 Z2517 113),Z5742,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3712,Z6871,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1329,Z4904,(R Z7748 u108 108),Z1329⟩,⟨Z1973,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z556,Z3880,(R Z7016 u108 108),Z556⟩,⟨Z1442,(R Z5031 u103 103),Z1442,Z1442⟩,⟨Z2193,Z5479,Z2193,Z2193⟩,⟨Z2978,Z6192,Z2978,Z2978⟩⟩,⟨⟨Z776,(R (R Z4243 u60 60) u124 124),Z7238,Z776⟩,⟨(R u93 Z1583 93),Z5122,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2335 45),Z5618,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3259,Z6536,Z3259,Z3259⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35036 ok35036)
